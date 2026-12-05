module

/- Source paper attribution (adapted work):
Title: Eigenvalue bounds for the quantum chromatic number of graph powers
Authors: Aida Abiad, Benjamin Jany
Source: arXiv:2503.02367 (v1), https://arxiv.org/abs/2503.02367
Copyright: Copyright (c) 2025 Aida Abiad, Benjamin Jany
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Basic

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.PartiallyWalkRegular
import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Hoffman Ratio-Type Bounds for Quantum and Classical Distance-`k` Chromatic Numbers

This module formalizes the Lovász-$\vartheta$ monotonicity framework and Hoffman ratio-type
eigenvalue lower bounds for the quantum and classical distance-$k$ chromatic numbers from
`arXiv:2503.02367v1` (Abiad and Jany):

1. **Quantum homomorphism monotonicity for $\overline{\vartheta}$**: if $G \to_q H$, then
   $\vartheta(G^c) \le \vartheta(H^c)$, together with $\vartheta(K_c^c) = c$ and
   $\vartheta((G^k)^c) \le \chi_{kq}(G)$.
2. **Polynomial spectral parameters $W(p)$ and $\lambda(p)$**: for a finite simple graph $G$ on a
   nontrivial vertex set and a real polynomial $p \in \mathbb{R}[X]$,
   `hoffmanMaxDiag G p` $= \max_{u \in V} (p(A))_{uu}$ and
   `hoffmanMinEval G p` $= \min_{i \ne 0} p(\lambda_i)$, together with the strict denominator
   positivity $\lambda(p) < W(p)$ whenever $\lambda(p) < p(\lambda_0)$.
3. **Lovász-$\vartheta$, quantum, and classical Hoffman ratio-type bounds**: for any real
   polynomial $p$ of degree at most $k$ with $\lambda(p) < p(\lambda_0)$,
   $$(p(\lambda_0) - \lambda(p)) / (W(p) - \lambda(p)) \le \vartheta((G^k)^c) \le \chi_{kq}(G)
     \le \chi(G^k).$$
4. **Classical and quantum $k = 1$ Hoffman bounds**: specializing to $p = X$ yields
   $1 - \lambda_0 / \lambda_{n-1} \le \vartheta(G^c) \le \chi_q(G) \le \chi(G)$ for every
   non-edgeless finite simple graph $G \ne \bot$.
5. **Sharpness and joint non-vacuity witnesses**: exact attainment of the $k = 1$ bound on
   $K_3$ ($\chi_q(K_3) = 3$) and $C_6$ ($\chi_q(C_6) = 2$), and of the $k = 2$ polynomial ratio
   bound on the $6$-cycle `cycleGraph 6` with $p(x) = x^2 + x$
   ($\chi_{2q}(C_6) = \chi_2(C_6) = 3$).

## Main declarations

- **Quantum homomorphism monotonicity**:
  `Papers.arxiv_2503_02367.quantumHom_lovaszTheta_compl_le`,
  `Papers.arxiv_2503_02367.lovaszTheta_compl_top_eq`,
  `Papers.arxiv_2503_02367.lovaszTheta_compl_graphPower_le_quantumDistChromaticNumber`.
- **Hoffman polynomial parameters**:
  `Papers.arxiv_2503_02367.hoffmanMaxDiag`, `Papers.arxiv_2503_02367.hoffmanMaxDiag_def`,
  `Papers.arxiv_2503_02367.aeval_adjMatrix_diag_le_hoffmanMaxDiag`,
  `Papers.arxiv_2503_02367.hoffmanMaxDiag_le_iff`, `Papers.arxiv_2503_02367.hoffmanMaxDiag_X`,
  `Papers.arxiv_2503_02367.hoffmanMinEval`, `Papers.arxiv_2503_02367.hoffmanMinEval_def`,
  `Papers.arxiv_2503_02367.hoffmanMinEval_le_eval_adjEigenvalues`,
  `Papers.arxiv_2503_02367.le_hoffmanMinEval_iff`,
  `Papers.arxiv_2503_02367.hoffmanMinEval_lt_of_forall_lt`,
  `Papers.arxiv_2503_02367.hoffmanMinEval_X`,
  `Papers.arxiv_2503_02367.hoffmanMinEval_lt_hoffmanMaxDiag`.
- **Hoffman ratio-type bounds**:
  `Papers.arxiv_2503_02367.hoffmanRatio_le_lovaszTheta_compl_graphPower`,
  `Papers.arxiv_2503_02367.hoffmanRatio_le_quantumDistChromaticNumber_of_min_lt`,
  `Papers.arxiv_2503_02367.hoffmanRatio_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.hoffmanRatio_le_distChromaticNumber`,
  `Papers.arxiv_2503_02367.hoffmanRatio_le_distChromaticNumber_of_forall_lt`.
- **Distance-`1` Hoffman corollaries**:
  `Papers.arxiv_2503_02367.hoffman_le_lovaszTheta_compl`,
  `Papers.arxiv_2503_02367.hoffman_le_quantumChromaticNumber`,
  `Papers.arxiv_2503_02367.hoffman_le_chromaticNumber`.
- **Sharpness and non-vacuity witnesses**:
  `Papers.arxiv_2503_02367.hoffman_sharp_top_fin_three`,
  `Papers.arxiv_2503_02367.hoffman_sharp_cycleGraph_six`,
  `Papers.arxiv_2503_02367.hoffmanRatio_sharp_cycleGraph_six_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02367v1`):
- `\label{thm:quantumboundtheta}` (L630–632):
  `Papers.arxiv_2503_02367.quantumHom_lovaszTheta_compl_le`.
- Section 5 (`\label{sec:hoffman}`, L635–636 & L649):
  `Papers.arxiv_2503_02367.lovaszTheta_compl_top_eq`,
  `Papers.arxiv_2503_02367.lovaszTheta_compl_graphPower_le_quantumDistChromaticNumber`.
- Section 5 Lovász-$\vartheta$ ratio bound (L652):
  `Papers.arxiv_2503_02367.hoffmanRatio_le_lovaszTheta_compl_graphPower`.
- `\label{thm:ratiotype}` & `\label{eq:qtmratiotype}` (L640–646):
  `Papers.arxiv_2503_02367.hoffmanRatio_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.hoffmanRatio_le_quantumDistChromaticNumber_of_min_lt`.
- `\label{thm:ratio_chi}` & `\label{eq:ratio_chi}` (L380–385):
  `Papers.arxiv_2503_02367.hoffmanRatio_le_distChromaticNumber`,
  `Papers.arxiv_2503_02367.hoffmanRatio_le_distChromaticNumber_of_forall_lt`.
- Distance-$1$ Hoffman corollaries (L387, L621, L662):
  `Papers.arxiv_2503_02367.hoffman_le_lovaszTheta_compl`,
  `Papers.arxiv_2503_02367.hoffman_le_quantumChromaticNumber`,
  `Papers.arxiv_2503_02367.hoffman_le_chromaticNumber`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2503_02367

/-! ### 1. Quantum Homomorphism Monotonicity for $\overline{\vartheta}$ -/

section QuantumHomMonotonicity

variable {V W : Type*}

/-- **Mančinska–Roberson monotonicity**: if there exists a quantum homomorphism from `G` to `H`,
then `Gᶜ.lovaszTheta ≤ Hᶜ.lovaszTheta`. -/
theorem quantumHom_lovaszTheta_compl_le [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} {P : V → W → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumHom H d P) :
    Gᶜ.lovaszTheta ≤ Hᶜ.lovaszTheta :=
  hP.lovaszTheta_compl_le

/-- The Lovász $\vartheta$-number of the complement of the complete graph on `Fin c` equals `c`. -/
theorem lovaszTheta_compl_top_eq (c : ℕ) :
    (⊤ : SimpleGraph (Fin c))ᶜ.lovaszTheta = (c : ℝ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hempty : ((⊤ : SimpleGraph (Fin 0))ᶜ).lovaszThetaSet = ∅ := by
      ext B
      simp only [SimpleGraph.mem_lovaszThetaSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, htr, _⟩
      simp [Matrix.trace] at htr
    rw [SimpleGraph.lovaszTheta_def, hempty, Set.image_empty, Real.sSup_empty, Nat.cast_zero]
  · have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
    rw [compl_top, SimpleGraph.lovaszTheta_bot, Fintype.card_fin]

/-- For every finite simple graph `G` and distance threshold `k`, the Lovász $\vartheta$-number of
`(G.graphPower k)ᶜ` bounds the quantum distance-`k` chromatic number from below. -/
theorem lovaszTheta_compl_graphPower_le_quantumDistChromaticNumber [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    (G.graphPower k)ᶜ.lovaszTheta ≤ (G.quantumDistChromaticNumber k : ℝ) :=
  G.lovaszTheta_compl_graphPower_le_quantumDistChromaticNumber k

end QuantumHomMonotonicity

/-! ### 2. Polynomial Diagonal Maximum `W(p)` and Non-Leading Spectral Minimum `λ(p)` -/

section HoffmanParameters

variable {V : Type*}

/-- The maximum diagonal entry $W(p) := \max_{u \in V} (p(A_G))_{uu}$ of a real polynomial `p`
evaluated at the real adjacency matrix of a nonempty finite simple graph `G`. -/
noncomputable def hoffmanMaxDiag [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) u u

/-- Definitional unfolding of `Arxiv2503_02367.hoffmanMaxDiag`. -/
theorem hoffmanMaxDiag_def [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    hoffmanMaxDiag G p =
      Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
  rfl

/-- Every diagonal entry `(p(A_G))_{uu}` is bounded above by `hoffmanMaxDiag G p`. -/
theorem aeval_adjMatrix_diag_le_hoffmanMaxDiag [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) (u : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ hoffmanMaxDiag G p :=
  Finset.le_sup' (f := fun v : V ↦ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) (Finset.mem_univ u)

/-- Upper-bound characterization of `hoffmanMaxDiag G p`. -/
theorem hoffmanMaxDiag_le_iff [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) {c : ℝ} :
    hoffmanMaxDiag G p ≤ c ↔ ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u ≤ c := by
  simp [hoffmanMaxDiag_def]

/-- For the linear monomial `p = X`, every diagonal entry of `G.adjMatrix ℝ` vanishes, so
`hoffmanMaxDiag G X = 0`. -/
@[simp]
theorem hoffmanMaxDiag_X [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    hoffmanMaxDiag G Polynomial.X = 0 := by
  refine le_antisymm ?_ ?_
  · rw [hoffmanMaxDiag_le_iff]
    intro u
    simp
  · obtain ⟨u⟩ := ‹Nonempty V›
    simpa using aeval_adjMatrix_diag_le_hoffmanMaxDiag G Polynomial.X u

/-- The non-leading spectral minimum $\lambda(p) := \min_{i \ne 0} p(\lambda_i)$ of a real
polynomial `p` over the non-leading real adjacency eigenvalues of a nontrivial finite simple graph
`G`. -/
noncomputable def hoffmanMinEval [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) : ℝ :=
  (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))).inf'
    ⟨⟨1, Fintype.one_lt_card⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
    fun i ↦ p.eval (G.adjEigenvalues i)

/-- Definitional unfolding of `Arxiv2503_02367.hoffmanMinEval`. -/
theorem hoffmanMinEval_def [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    hoffmanMinEval G p =
      (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))).inf'
        ⟨⟨1, Fintype.one_lt_card⟩,
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
        fun i ↦ p.eval (G.adjEigenvalues i) :=
  rfl

/-- Every non-leading eigenvalue image `p(λᵢ)` (`i ≠ 0`) is bounded below by
`hoffmanMinEval G p`. -/
theorem hoffmanMinEval_le_eval_adjEigenvalues [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) {i : Fin (Fintype.card V)}
    (hi : i ≠ ⟨0, Fintype.card_pos⟩) :
    hoffmanMinEval G p ≤ p.eval (G.adjEigenvalues i) :=
  Finset.inf'_le (f := fun j : Fin (Fintype.card V) ↦ p.eval (G.adjEigenvalues j))
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

/-- Lower-bound characterization of `hoffmanMinEval G p`. -/
theorem le_hoffmanMinEval_iff [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) {c : ℝ} :
    c ≤ hoffmanMinEval G p ↔
      ∀ i : Fin (Fintype.card V), i ≠ ⟨0, Fintype.card_pos⟩ → c ≤ p.eval (G.adjEigenvalues i) := by
  simp [hoffmanMinEval_def]

/-- If every non-leading eigenvalue image `p(λᵢ)` (`i ≠ 0`) is strictly less than `c`, then
`hoffmanMinEval G p < c`. -/
theorem hoffmanMinEval_lt_of_forall_lt [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) {c : ℝ}
    (hlt : ∀ i : Fin (Fintype.card V), i ≠ ⟨0, Fintype.card_pos⟩ →
      p.eval (G.adjEigenvalues i) < c) :
    hoffmanMinEval G p < c := by
  have hi : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≠ ⟨0, Fintype.card_pos⟩ := by
    simp [Fin.ext_iff]
  exact (hoffmanMinEval_le_eval_adjEigenvalues G p hi).trans_lt (hlt _ hi)

/-- For the linear monomial `p = X`, antitonicity of `G.adjEigenvalues` implies
`hoffmanMinEval G X = G.adjEigenvalues ⟨Fintype.card V - 1, _⟩`. -/
@[simp]
theorem hoffmanMinEval_X [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    hoffmanMinEval G Polynomial.X =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  refine le_antisymm ?_ ?_
  · have hlast_ne :
        (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card V)) ≠
          ⟨0, Fintype.card_pos⟩ := by
      have h2 : 1 < Fintype.card V := Fintype.one_lt_card
      simp only [ne_eq, Fin.mk.injEq]
      omega
    simpa using hoffmanMinEval_le_eval_adjEigenvalues G Polynomial.X hlast_ne
  · rw [le_hoffmanMinEval_iff]
    intro i _
    simpa using G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)

/-- Strict denominator positivity: whenever `hoffmanMinEval G p < p.eval (G.adjEigenvalues 0)`, the
trace identity `tr(p(A)) = ∑ i, p(λᵢ)` forces `hoffmanMinEval G p < hoffmanMaxDiag G p`. -/
theorem hoffmanMinEval_lt_hoffmanMaxDiag [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ[X]}
    (hgt : hoffmanMinEval G p < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) :
    hoffmanMinEval G p < hoffmanMaxDiag G p := by
  let z0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have htr_lt :
      (Fintype.card V : ℝ) * hoffmanMinEval G p < (Polynomial.aeval (G.adjMatrix ℝ) p).trace := by
    rw [G.aeval_adjMatrix_trace_eq_sum_eval_adjEigenvalues p,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hcard :
        (Fintype.card V : ℝ) * hoffmanMinEval G p =
          hoffmanMinEval G p +
            ∑ _i ∈ Finset.univ.erase z0, hoffmanMinEval G p := by
      have hsz : (Finset.univ.erase z0).card = Fintype.card V - 1 := by
        simp [Finset.card_erase_of_mem]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      rw [Finset.sum_const, hsz, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]
      ring
    rw [hcard]
    exact add_lt_add_of_lt_of_le hgt (Finset.sum_le_sum fun i hi ↦
      hoffmanMinEval_le_eval_adjEigenvalues G p (Finset.mem_erase.mp hi).1)
  have htr_le :
      (Polynomial.aeval (G.adjMatrix ℝ) p).trace ≤ (Fintype.card V : ℝ) * hoffmanMaxDiag G p := by
    calc (Polynomial.aeval (G.adjMatrix ℝ) p).trace
        = ∑ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u := rfl
      _ ≤ ∑ _u : V, hoffmanMaxDiag G p :=
        Finset.sum_le_sum fun u _ ↦ aeval_adjMatrix_diag_le_hoffmanMaxDiag G p u
      _ = (Fintype.card V : ℝ) * hoffmanMaxDiag G p := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact lt_of_mul_lt_mul_left (htr_lt.trans_le htr_le) hcard_pos.le

end HoffmanParameters

/-! ### 3. Hoffman Ratio-Type Bounds for $\overline{\vartheta}(G^k)$, $\chi_{kq}(G)$, and
$\chi_k(G)$ -/

section HoffmanRatioBounds

variable {V : Type*}

/-- **Lovász-$\vartheta$ Hoffman ratio lower bound**: for any nontrivial finite simple graph `G`,
distance threshold `k`, and polynomial `p : ℝ[X]` of degree at most `k` satisfying
`hoffmanMinEval G p < p.eval (G.adjEigenvalues 0)`,
`(p(λ₀) - λ(p)) / (W(p) - λ(p)) ≤ (G.graphPower k)ᶜ.lovaszTheta`. -/
theorem hoffmanRatio_le_lovaszTheta_compl_graphPower [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hgt : hoffmanMinEval G p < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) :
    (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
        (hoffmanMaxDiag G p - hoffmanMinEval G p) ≤
      (G.graphPower k)ᶜ.lovaszTheta := by
  let hA := G.isHermitian_adjMatrix_real
  let z0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let lam : ℝ := hoffmanMinEval G p
  let Wp : ℝ := hoffmanMaxDiag G p
  let M : Matrix V V ℝ := Polynomial.aeval (G.adjMatrix ℝ) p - lam • (1 : Matrix V V ℝ)
  have heig_eq : ∀ i : V, hA.eigenvalues i = G.adjEigenvalues (e.symm i) := fun i ↦ by
    simp [Matrix.IsHermitian.eigenvalues, SimpleGraph.adjEigenvalues_def, e]
  have hM_psd : M.PosSemidef := by
    let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
    have hU_mul : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    have hM_diag :
        M = U * Matrix.diagonal (fun i : V ↦ p.eval (hA.eigenvalues i) - lam) * Uᴴ := by
      have hspec : Polynomial.aeval (G.adjMatrix ℝ) p =
          U * Matrix.diagonal (fun i : V ↦ p.eval (hA.eigenvalues i)) * Uᴴ := by
        simpa [U, RCLike.ofReal_real_eq_id] using hA.aeval_eq_conj_diagonal p
      have hsub : Matrix.diagonal (fun i : V ↦ p.eval (hA.eigenvalues i) - lam) =
          Matrix.diagonal (fun i : V ↦ p.eval (hA.eigenvalues i)) -
            lam • (1 : Matrix V V ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU_mul, ← hspec]
    have hD_psd : (Matrix.diagonal (fun i : V ↦ p.eval (hA.eigenvalues i) - lam)).PosSemidef := by
      refine Matrix.PosSemidef.diagonal ?_
      intro i
      change 0 ≤ p.eval (hA.eigenvalues i) - lam
      rw [heig_eq i, sub_nonneg]
      by_cases hi : e.symm i = z0
      · rw [hi]; exact hgt.le
      · exact hoffmanMinEval_le_eval_adjEigenvalues G p hi
    rw [hM_diag]
    simpa [Matrix.conjTranspose_conjTranspose] using hD_psd.conjTranspose_mul_mul_same Uᴴ
  let j0 : V := e z0
  let v1 : V → ℝ := (hA.eigenvectorBasis j0).ofLp
  have hv1_norm : v1 ⬝ᵥ v1 = 1 := by
    have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one j0)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [v1, dotProduct, sq] using hsq
  have hv1_eig : M *ᵥ v1 = (p.eval (G.adjEigenvalues z0) - lam) • v1 := by
    have hpv := hA.aeval_mulVec_eigenvectorBasis p j0
    have hj0_eig : hA.eigenvalues j0 = G.adjEigenvalues z0 := by
      simpa [j0] using heig_eq (e z0)
    rw [hj0_eig] at hpv
    change (Polynomial.aeval (G.adjMatrix ℝ) p - lam • (1 : Matrix V V ℝ)) *ᵥ v1 = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hpv, sub_smul]
  let N : Matrix V V ℝ := Matrix.diagonal v1 * M * Matrix.diagonal v1
  have hN_psd : N.PosSemidef := by
    have hD : (Matrix.diagonal v1)ᴴ = Matrix.diagonal v1 := by
      rw [Matrix.diagonal_conjTranspose]; rfl
    simpa only [N, hD] using hM_psd.conjTranspose_mul_mul_same (Matrix.diagonal v1)
  have hN_apply : ∀ u v : V, N u v = v1 u * M u v * v1 v := fun u v ↦ by
    simp [N, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hN_sum : (∑ u : V, ∑ v : V, N u v) = p.eval (G.adjEigenvalues z0) - lam := by
    calc ∑ u : V, ∑ v : V, N u v
        = ∑ u : V, ∑ v : V, v1 u * (M u v * v1 v) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [hN_apply, mul_assoc]
      _ = v1 ⬝ᵥ (M *ᵥ v1) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = p.eval (G.adjEigenvalues z0) - lam := by
          rw [hv1_eig, dotProduct_smul, smul_eq_mul, hv1_norm, mul_one]
  have hN_tr_pos : 0 < N.trace := by
    have hnn : ∀ u : V, 0 ≤ N u u := fun u ↦ hN_psd.diag_nonneg
    have htr_nn : 0 ≤ N.trace := Finset.sum_nonneg fun u _ ↦ hnn u
    refine lt_of_le_of_ne htr_nn fun hzero ↦ ?_
    have hdiag0 : ∀ u : V, N u u = 0 := fun u ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnn w).mp hzero.symm u (Finset.mem_univ u)
    have hN0 : ∀ u v : V, N u v = 0 := fun u v ↦ by
      have hu := hdiag0 u
      rw [hN_apply] at hu ⊢
      rcases mul_eq_zero.mp hu with hvM | hv0
      · rcases mul_eq_zero.mp hvM with hv0 | hM0
        · simp [hv0]
        · rw [hM_psd.eq_zero_of_apply_self_eq_zero_left hM0, mul_zero, zero_mul]
      · simp [hv0]
    have hsum0 : (∑ u : V, ∑ v : V, N u v) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ hN0 u v
    linarith
  have hN_tr_le : N.trace ≤ Wp - lam := by
    calc N.trace
        = ∑ u : V, (v1 u * v1 u) * ((Polynomial.aeval (G.adjMatrix ℝ) p) u u - lam) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Matrix.diag_apply, hN_apply, M, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one]
          ring
      _ ≤ ∑ u : V, (v1 u * v1 u) * (Wp - lam) :=
          Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left
              (sub_le_sub_right (aeval_adjMatrix_diag_le_hoffmanMaxDiag G p u) lam)
              (mul_self_nonneg (v1 u))
      _ = (v1 ⬝ᵥ v1) * (Wp - lam) := by
          rw [← Finset.sum_mul]; rfl
      _ = Wp - lam := by rw [hv1_norm, one_mul]
  let B : Matrix V V ℝ := N.trace⁻¹ • N
  have hB_mem : B ∈ (G.graphPower k)ᶜ.lovaszThetaSet := by
    refine (SimpleGraph.mem_lovaszThetaSet_iff).mpr ⟨?_, ?_, ?_⟩
    · exact hN_psd.smul (inv_nonneg.mpr hN_tr_pos.le)
    · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hN_tr_pos.ne']
    · intro u v huv
      rw [SimpleGraph.compl_adj, SimpleGraph.graphPower_adj] at huv
      rcases huv with ⟨hne, hnot⟩
      have hlt : (k : ℕ∞) < G.edist u v := by
        rw [not_and, not_le] at hnot
        exact hnot hne
      have hp0 : (Polynomial.aeval (G.adjMatrix ℝ) p) u v = 0 :=
        G.aeval_adjMatrix_apply_eq_zero_of_lt_edist hp hlt
      simp [B, hN_apply, M, hp0, Matrix.one_apply_ne hne]
  have hB_sum :
      (∑ u : V, ∑ v : V, B u v) = (p.eval (G.adjEigenvalues z0) - lam) / N.trace := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hN_sum, div_eq_inv_mul]
  have hdiv_le :
      (p.eval (G.adjEigenvalues z0) - lam) / (Wp - lam) ≤
        (p.eval (G.adjEigenvalues z0) - lam) / N.trace :=
    div_le_div_of_nonneg_left (sub_pos.mpr hgt).le hN_tr_pos hN_tr_le
  exact hdiv_le.trans (hB_sum ▸ SimpleGraph.sum_le_lovaszTheta hB_mem)

/-- **Hoffman ratio-type bound for $\chi_{kq}(G)$ (weakened hypothesis)**: if `p : ℝ[X]` has
degree at most `k` and `hoffmanMinEval G p < p.eval (G.adjEigenvalues 0)`, then
`(p(λ₀) - λ(p)) / (W(p) - λ(p)) ≤ (G.quantumDistChromaticNumber k : ℝ)`. -/
theorem hoffmanRatio_le_quantumDistChromaticNumber_of_min_lt
    [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hgt : hoffmanMinEval G p < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) :
    (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
        (hoffmanMaxDiag G p - hoffmanMinEval G p) ≤
      (G.quantumDistChromaticNumber k : ℝ) :=
  (hoffmanRatio_le_lovaszTheta_compl_graphPower G hp hgt).trans
    (lovaszTheta_compl_graphPower_le_quantumDistChromaticNumber G k)

/-- **Hoffman ratio-type bound for the quantum distance-`k` chromatic number**: for any nontrivial
finite simple graph `G` and real polynomial `p` of degree at most `k` satisfying
`p(λᵢ) < p(λ₀)` for all `i ≠ 0`,
`(p(λ₀) - λ(p)) / (W(p) - λ(p)) ≤ (G.quantumDistChromaticNumber k : ℝ)`. -/
theorem hoffmanRatio_le_quantumDistChromaticNumber [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hgt : ∀ i : Fin (Fintype.card V), i ≠ ⟨0, Fintype.card_pos⟩ →
      p.eval (G.adjEigenvalues i) < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) :
    (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
        (hoffmanMaxDiag G p - hoffmanMinEval G p) ≤
      (G.quantumDistChromaticNumber k : ℝ) :=
  hoffmanRatio_le_quantumDistChromaticNumber_of_min_lt G hp
    (hoffmanMinEval_lt_of_forall_lt G p hgt)

/-- **Hoffman ratio-type bound for the classical distance-`k` chromatic number**: for any nontrivial
finite simple graph `G` and real polynomial `p` of degree at most `k` satisfying
`hoffmanMinEval G p < p.eval (G.adjEigenvalues 0)`,
`(p(λ₀) - λ(p)) / (W(p) - λ(p)) ≤ ((G.graphPower k).chromaticNumber.toNat : ℝ)`. -/
theorem hoffmanRatio_le_distChromaticNumber [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hgt : hoffmanMinEval G p < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) :
    (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
        (hoffmanMaxDiag G p - hoffmanMinEval G p) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) :=
  (hoffmanRatio_le_quantumDistChromaticNumber_of_min_lt G hp hgt).trans
    (Nat.cast_le.mpr (G.quantumDistChromaticNumber_le_distChromaticNumber k))

/-- **Hoffman ratio-type bound for the classical distance-`k` chromatic number (pointwise form)**:
for any nontrivial finite simple graph `G` and real polynomial `p` of degree at most `k`
satisfying `p(λᵢ) < p(λ₀)` for all `i ≠ 0`,
`(p(λ₀) - λ(p)) / (W(p) - λ(p)) ≤ ((G.graphPower k).chromaticNumber.toNat : ℝ)`. -/
theorem hoffmanRatio_le_distChromaticNumber_of_forall_lt [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hgt : ∀ i : Fin (Fintype.card V), i ≠ ⟨0, Fintype.card_pos⟩ →
      p.eval (G.adjEigenvalues i) < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) :
    (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
        (hoffmanMaxDiag G p - hoffmanMinEval G p) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) :=
  hoffmanRatio_le_distChromaticNumber G hp (hoffmanMinEval_lt_of_forall_lt G p hgt)

end HoffmanRatioBounds

/-! ### 4. Distance-`1` Classical and Quantum Hoffman Bounds -/

section DistanceOneHoffman

variable {V : Type*}

private lemma nontrivial_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hG (by ext u v; simp [Subsingleton.elim u v])

private lemma adjMatrix_real_ne_zero_of_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : G.adjMatrix ℝ ≠ 0 := by
  intro h0
  apply hG
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have huv := congrFun (congrFun h0 u) v
  simp [SimpleGraph.adjMatrix_apply, hadj] at huv

/-- **Distance-`1` Hoffman bound for $\vartheta(G^c)$**: for every non-edgeless nonempty finite
simple graph `G ≠ ⊥`, `1 - λ₀ / λ_{n-1} ≤ Gᶜ.lovaszTheta`. -/
theorem hoffman_le_lovaszTheta_compl [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    1 - G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      Gᶜ.lovaszTheta := by
  have : Nontrivial V := nontrivial_of_ne_bot hG
  have hAne : G.adjMatrix ℝ ≠ 0 := adjMatrix_real_ne_zero_of_ne_bot hG
  have hlast_neg :
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
    simpa [SimpleGraph.adjEigenvalues_def] using
      SimpleGraph.eigenvalues₀_last_lt_zero_of_trace_eq_zero (G.isSymm_adjMatrix (α := ℝ))
        (G.trace_adjMatrix ℝ) hAne
  have htop_pos : 0 < G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    simpa [SimpleGraph.adjEigenvalues_def] using
      SimpleGraph.eigenvalues₀_zero_pos_of_trace_eq_zero (G.isSymm_adjMatrix (α := ℝ))
        (G.trace_adjMatrix ℝ) hAne
  have hgt :
      hoffmanMinEval G Polynomial.X <
        Polynomial.X.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) := by
    rw [hoffmanMinEval_X, Polynomial.eval_X]
    exact hlast_neg.trans htop_pos
  have hbound := hoffmanRatio_le_lovaszTheta_compl_graphPower G
    (k := 1) (p := Polynomial.X) (by simp) hgt
  rw [SimpleGraph.graphPower_one, hoffmanMaxDiag_X, hoffmanMinEval_X, Polynomial.eval_X] at hbound
  have hrew :
      (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ -
          G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        (0 - G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) =
      1 - G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    have hne : G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≠ 0 := hlast_neg.ne
    field_simp [hne]
    ring
  rwa [hrew] at hbound

/-- **Quantum Hoffman bound (`k = 1`)**: for every non-edgeless nonempty finite simple graph
`G ≠ ⊥`, `1 - λ₀ / λ_{n-1} ≤ (G.quantumChromaticNumber : ℝ)`. -/
theorem hoffman_le_quantumChromaticNumber [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    1 - G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (G.quantumChromaticNumber : ℝ) :=
  (hoffman_le_lovaszTheta_compl hG).trans G.lovaszTheta_compl_le_quantumChromaticNumber

/-- **Classical Hoffman bound (`k = 1`)**: for every non-edgeless nonempty finite simple graph
`G ≠ ⊥`, `1 - λ₀ / λ_{n-1} ≤ (G.chromaticNumber.toNat : ℝ)`. -/
theorem hoffman_le_chromaticNumber [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    1 - G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (G.chromaticNumber.toNat : ℝ) :=
  (hoffman_le_quantumChromaticNumber hG).trans
    (Nat.cast_le.mpr G.quantumChromaticNumber_le_chromaticNumber_toNat)

end DistanceOneHoffman

/-! ### 5. Sharpness and Joint Non-Vacuity Witnesses -/

section Witnesses

private def cycleSixEigenval (k : ℕ) : ℝ :=
  if k = 0 then 2 else if k ≤ 2 then 1 else if k ≤ 4 then -1 else -2

private lemma cycleGraph_six_freq_eval (k : Fin 6) :
    2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq 6 k : ℝ) / ((6 : ℕ) : ℝ)) =
      (if k.val = 0 then 2 else if k.val = 1 ∨ k.val = 5 then 1
        else if k.val = 2 ∨ k.val = 4 then -1 else -2) := by
  have hcast6 : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
  rw [hcast6]
  fin_cases k
  · simp [SimpleGraph.cycleFourierFreq_apply]
  · change 2 * Real.cos (2 * Real.pi * ((if 2 * 1 ≤ 6 then 1 else 6 - 1 : ℕ) : ℝ) / (6 : ℝ)) =
      if (1 : ℕ) = 0 then 2 else if (1 : ℕ) = 1 ∨ (1 : ℕ) = 5 then 1
        else if (1 : ℕ) = 2 ∨ (1 : ℕ) = 4 then -1 else -2
    norm_num
    rw [show 2 * Real.pi / (6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  · change 2 * Real.cos (2 * Real.pi * ((if 2 * 2 ≤ 6 then 2 else 6 - 2 : ℕ) : ℝ) / (6 : ℝ)) =
      if (2 : ℕ) = 0 then 2 else if (2 : ℕ) = 1 ∨ (2 : ℕ) = 5 then 1
        else if (2 : ℕ) = 2 ∨ (2 : ℕ) = 4 then -1 else -2
    norm_num
    rw [show 2 * Real.pi * 2 / (6 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · change 2 * Real.cos (2 * Real.pi * ((if 2 * 3 ≤ 6 then 3 else 6 - 3 : ℕ) : ℝ) / (6 : ℝ)) =
      if (3 : ℕ) = 0 then 2 else if (3 : ℕ) = 1 ∨ (3 : ℕ) = 5 then 1
        else if (3 : ℕ) = 2 ∨ (3 : ℕ) = 4 then -1 else -2
    norm_num
    rw [show 2 * Real.pi * 3 / (6 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num
  · change 2 * Real.cos (2 * Real.pi * ((if 2 * 4 ≤ 6 then 4 else 6 - 4 : ℕ) : ℝ) / (6 : ℝ)) =
      if (4 : ℕ) = 0 then 2 else if (4 : ℕ) = 1 ∨ (4 : ℕ) = 5 then 1
        else if (4 : ℕ) = 2 ∨ (4 : ℕ) = 4 then -1 else -2
    norm_num
    rw [show 2 * Real.pi * 2 / (6 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · change 2 * Real.cos (2 * Real.pi * ((if 2 * 5 ≤ 6 then 5 else 6 - 5 : ℕ) : ℝ) / (6 : ℝ)) =
      if (5 : ℕ) = 0 then 2 else if (5 : ℕ) = 1 ∨ (5 : ℕ) = 5 then 1
        else if (5 : ℕ) = 2 ∨ (5 : ℕ) = 4 then -1 else -2
    norm_num
    rw [show 2 * Real.pi / (6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num

private lemma adjEigenvalues_cycleGraph_six (i : Fin (Fintype.card (Fin 6))) :
    (SimpleGraph.cycleGraph 6).adjEigenvalues i = cycleSixEigenval i.val := by
  suffices h : (SimpleGraph.cycleGraph 6).adjEigenvalues =
      fun k : Fin (Fintype.card (Fin 6)) ↦ cycleSixEigenval k.val from congrFun h i
  let A : Matrix (Fin 6) (Fin 6) ℝ := (SimpleGraph.cycleGraph 6).adjMatrix ℝ
  let lam : Fin 6 → ℝ := fun k ↦
    if k.val = 0 then 2 else if k.val = 1 ∨ k.val = 5 then 1
      else if k.val = 2 ∨ k.val = 4 then -1 else -2
  let lamSort : Fin (Fintype.card (Fin 6)) → ℝ := fun k ↦ cycleSixEigenval k.val
  let B := SimpleGraph.cycleFourierBasis 6
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin 6)) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis T = A := by
    ext a b
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal lam := by
    ext a j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hBeig : A *ᵥ ⇑(B j) = lam j • ⇑(B j) := by
      have hv := SimpleGraph.adjMatrix_mulVec_cycleFourierVec (n := 6) (by decide) j
      rw [cycleGraph_six_freq_eval j] at hv
      have hsc := SimpleGraph.cycleFourierBasis_apply 6 j
      change A *ᵥ ⇑(B j) = lam j • ⇑(B j)
      rw [show B j = (if j.val = 0 ∨ 2 * j.val = 6 then 1 / Real.sqrt ((6 : ℕ) : ℝ)
          else Real.sqrt (2 / ((6 : ℕ) : ℝ))) • SimpleGraph.cycleFourierVec 6 j from hsc]
      change A *ᵥ ((if j.val = 0 ∨ 2 * j.val = 6 then 1 / Real.sqrt ((6 : ℕ) : ℝ)
          else Real.sqrt (2 / ((6 : ℕ) : ℝ))) • ⇑(SimpleGraph.cycleFourierVec 6 j)) = _
      rw [Matrix.mulVec_smul, hv, smul_comm]
      rfl
    have hTj : T (B j) = lam j • B j := by
      apply PiLp.ext
      intro x
      simpa [T, Matrix.toLpLin_apply] using congrFun hBeig x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal a j]
    by_cases hij : a = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin 6, (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal lam).charpoly = T.charpoly := by
      rw [← hT_B, LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
  let σ : Fin 6 ≃ Fin (Fintype.card (Fin 6)) :=
    (Equiv.swap (2 : Fin 6) (5 : Fin 6)).trans
      ((Equiv.swap (3 : Fin 6) (5 : Fin 6)).trans (finCongr (Fintype.card_fin 6).symm))
  have hσ_eq : ∀ k : Fin 6, lam k = lamSort (σ k) := by
    intro k
    fin_cases k <;> simp [lam, lamSort, cycleSixEigenval, σ, Equiv.swap_apply_def]
  have hroots : A.charpoly.roots = Multiset.map lamSort Finset.univ.val := by
    have hprod : A.charpoly =
        ∏ k : Fin (Fintype.card (Fin 6)), (Polynomial.X - Polynomial.C (lamSort k)) := by
      rw [hchar]
      exact Fintype.prod_equiv σ _ _ fun k ↦ by rw [hσ_eq k]
    rw [hprod, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone lamSort := by
    intro a b (hab : a.val ≤ b.val)
    dsimp [lamSort, cycleSixEigenval]
    split_ifs <;> first | omega | norm_num
  rw [SimpleGraph.adjEigenvalues_def]
  have hsort :=
    (SimpleGraph.cycleGraph 6).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ lamSort = lamSort from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hanti.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

private lemma adjEigenvalues_top_fin_three (i : Fin (Fintype.card (Fin 3))) :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = if i.val = 0 then 2 else -1 := by
  suffices h : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues =
      fun k : Fin (Fintype.card (Fin 3)) ↦ if k.val = 0 then (2 : ℝ) else -1 from congrFun h i
  let lamSort : Fin (Fintype.card (Fin 3)) → ℝ := fun k ↦ if k.val = 0 then 2 else -1
  have hchar : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      ∏ k : Fin (Fintype.card (Fin 3)), (Polynomial.X - Polynomial.C (lamSort k)) := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ))
      SimpleGraph.signedAdjCharpoly_completeGraph_fin_three
    rw [SimpleGraph.signedAdjCharpoly_map] at hmap
    change (⊤ : SimpleGraph (Fin 3)).signedAdjCharpoly ℝ = _ at hmap
    have hcard3 : (-1 : ℝ[X]) ^ Fintype.card (Fin 3) = (-1 : ℝ[X]) ^ 3 := by
      rw [Fintype.card_fin]
    rw [(⊤ : SimpleGraph (Fin 3)).charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly ℝ,
      hmap, hcard3]
    have hprod_fin3 :
        (∏ k : Fin (Fintype.card (Fin 3)), (Polynomial.X - Polynomial.C (lamSort k))) =
          ∏ k : Fin 3, (Polynomial.X - Polynomial.C (if k.val = 0 then (2 : ℝ) else -1)) :=
      Fintype.prod_equiv (finCongr (Fintype.card_fin 3)) _ _ fun _ ↦ rfl
    rw [hprod_fin3, Fin.prod_univ_three]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero,
      Polynomial.map_add, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_X, map_neg, Polynomial.C_1]
    have hC2 : Polynomial.C (2 : ℝ) = (2 : ℝ[X]) := Polynomial.C_ofNat 2
    rw [hC2]
    ring
  have hroots : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly.roots =
      Multiset.map lamSort Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone lamSort := by
    intro a b (hab : a.val ≤ b.val)
    dsimp [lamSort]
    split_ifs <;> first | omega | norm_num
  rw [SimpleGraph.adjEigenvalues_def]
  have hsort :=
    (⊤ : SimpleGraph (Fin 3)).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ lamSort = lamSort from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hanti.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

/-- **Sharpness and joint non-vacuity witness on $K_3$ (`k = 1`, `p = X`)**: on
`⊤ : SimpleGraph (Fin 3)`, every hypothesis of `hoffmanRatio_le_quantumDistChromaticNumber`
holds jointly with `p = X`, and both the general ratio bound and the `k = 1` Hoffman bound equal
`3 = χ_q(K_3) = χ(K_3)`. -/
theorem hoffman_sharp_top_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let p : ℝ[X] := Polynomial.X
    p.natDegree ≤ 1 ∧
      (∀ i : Fin (Fintype.card (Fin 3)), i ≠ ⟨0, Fintype.card_pos⟩ →
        p.eval (G.adjEigenvalues i) < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) ∧
      (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
          (hoffmanMaxDiag G p - hoffmanMinEval G p) = 3 ∧
      1 - G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          G.adjEigenvalues ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        3 ∧
      G.quantumChromaticNumber = 3 ∧
      G.chromaticNumber.toNat = 3 := by
  intro G p
  have htop : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 := by
    rw [adjEigenvalues_top_fin_three]; simp
  have hpos : ∀ i : Fin (Fintype.card (Fin 3)), i ≠ ⟨0, Fintype.card_pos⟩ →
      G.adjEigenvalues i = -1 := by
    intro i hi
    have hval : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    rw [adjEigenvalues_top_fin_three]; simp [hval]
  have hlast : G.adjEigenvalues
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -1 :=
    hpos _ (by simp [Fin.ext_iff])
  refine ⟨by simp [p], fun i hi ↦ ?_, ?_, ?_, by simp [G], by simp [G]⟩
  · rw [Polynomial.eval_X, Polynomial.eval_X, htop, hpos i hi]; norm_num
  · rw [hoffmanMaxDiag_X, hoffmanMinEval_X, Polynomial.eval_X, htop, hlast]; norm_num
  · rw [htop, hlast]; norm_num

/-- **Sharpness witness on the `6`-cycle `cycleGraph 6` at `k = 1`**: `cycleGraph 6` is non-empty,
has `1 - λ₀ / λ₅ = 2`, and satisfies `χ_q(C_6) = χ(C_6) = 2`. -/
theorem hoffman_sharp_cycleGraph_six :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    G ≠ ⊥ ∧
      1 - G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          G.adjEigenvalues ⟨Fintype.card (Fin 6) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        2 ∧
      G.quantumChromaticNumber = 2 ∧
      G.chromaticNumber.toNat = 2 := by
  intro G
  have hne : G ≠ ⊥ := by
    intro h
    have hadj : G.Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  have htop : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 := by
    rw [adjEigenvalues_cycleGraph_six]; simp [cycleSixEigenval]
  have hlast : G.adjEigenvalues
      ⟨Fintype.card (Fin 6) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -2 := by
    rw [adjEigenvalues_cycleGraph_six]; simp [cycleSixEigenval]
  have hratio :
      1 - G.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          G.adjEigenvalues ⟨Fintype.card (Fin 6) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        2 := by
    rw [htop, hlast]; norm_num
  have hcol2 : G.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin 6 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    revert u v huv
    decide
  have hchi_le : G.chromaticNumber.toNat ≤ 2 :=
    ENat.toNat_le_of_le_natCast hcol2.chromaticNumber_le
  have hq_ge : 2 ≤ G.quantumChromaticNumber := by
    have h := hoffman_le_quantumChromaticNumber hne
    rw [hratio] at h
    exact_mod_cast h
  have hq_le : G.quantumChromaticNumber ≤ G.chromaticNumber.toNat :=
    G.quantumChromaticNumber_le_chromaticNumber_toNat
  exact ⟨hne, hratio, by omega, by omega⟩

/-- **Sharpness and joint non-vacuity witness on `cycleGraph 6` at `k = 2` with `p(x) = x^2 + x`**:
all hypotheses of `hoffmanRatio_le_quantumDistChromaticNumber` hold jointly on the connected
non-complete `6`-cycle, with `W(p) = 2`, `λ(p) = 0`, ratio `3`, and exact attainment
`χ_{2q}(C_6) = χ((C_6)^2) = 3`. -/
theorem hoffmanRatio_sharp_cycleGraph_six_two :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.X
    p.natDegree ≤ 2 ∧
      (∀ i : Fin (Fintype.card (Fin 6)), i ≠ ⟨0, Fintype.card_pos⟩ →
        p.eval (G.adjEigenvalues i) < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)) ∧
      hoffmanMaxDiag G p = 2 ∧
      hoffmanMinEval G p = 0 ∧
      (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
          (hoffmanMaxDiag G p - hoffmanMinEval G p) = 3 ∧
      G.quantumDistChromaticNumber 2 = 3 ∧
      (G.graphPower 2).chromaticNumber.toNat = 3 := by
  intro G p
  have hdeg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp
  have htop : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 := by
    rw [adjEigenvalues_cycleGraph_six]; simp [cycleSixEigenval]
  have hgt : ∀ i : Fin (Fintype.card (Fin 6)), i ≠ ⟨0, Fintype.card_pos⟩ →
      p.eval (G.adjEigenvalues i) < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) := by
    intro i hi
    have hval : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    rw [adjEigenvalues_cycleGraph_six i, htop]
    dsimp [cycleSixEigenval]
    split_ifs <;> first | exact absurd ‹_› hval | norm_num [p]
  have hdiag : ∀ u : Fin 6, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 2 := fun u ↦ by
    have hsq : (G.adjMatrix ℝ ^ 2) u u = 2 := by
      have hreg : G.IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph (by decide)
      rw [sq, Matrix.mul_apply]
      have hsum : (∑ w : Fin 6, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u) =
          (G.degree u : ℝ) := by
        rw [SimpleGraph.degree]
        have hsym : ∀ w : Fin 6, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u =
            if w ∈ G.neighborFinset u then (1 : ℝ) else 0 := fun w ↦ by
          by_cases h : G.Adj u w
          · have hw : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr h
            simp [SimpleGraph.adjMatrix_apply, h, h.symm, hw]
          · have hw : w ∉ G.neighborFinset u := fun hm ↦ h ((G.mem_neighborFinset u w).mp hm)
            simp [SimpleGraph.adjMatrix_apply, h, hw]
        simp_rw [hsym, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum, hreg u]
      norm_num
    have hlin : (G.adjMatrix ℝ) u u = 0 := by simp
    simp only [p, map_add, map_pow, Polynomial.aeval_X, Matrix.add_apply, hsq, hlin, add_zero]
  have hWp : hoffmanMaxDiag G p = 2 := by
    refine le_antisymm ?_ ?_
    · rw [hoffmanMaxDiag_le_iff]; intro u; rw [hdiag u]
    · simpa [hdiag 0] using aeval_adjMatrix_diag_le_hoffmanMaxDiag G p 0
  have hlam : hoffmanMinEval G p = 0 := by
    refine le_antisymm ?_ ?_
    · have h3 : (⟨3, by simp⟩ : Fin (Fintype.card (Fin 6))) ≠ ⟨0, Fintype.card_pos⟩ := by
        simp [Fin.ext_iff]
      have hle := hoffmanMinEval_le_eval_adjEigenvalues G p h3
      rw [adjEigenvalues_cycleGraph_six] at hle
      have h3val : cycleSixEigenval 3 = -1 := by norm_num [cycleSixEigenval]
      change hoffmanMinEval G p ≤ p.eval (cycleSixEigenval 3) at hle
      rw [h3val] at hle
      norm_num [p] at hle
      exact hle
    · rw [le_hoffmanMinEval_iff]
      intro i hi
      have hval : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      rw [adjEigenvalues_cycleGraph_six i]
      dsimp [cycleSixEigenval]
      split_ifs <;> first | exact absurd ‹_› hval | norm_num [p]
  have hratio :
      (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - hoffmanMinEval G p) /
          (hoffmanMaxDiag G p - hoffmanMinEval G p) = 3 := by
    rw [htop, hWp, hlam]
    norm_num [p]
  have hcol3 : (G.graphPower 2).Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin 6 ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    rw [SimpleGraph.graphPower_adj] at huv
    rcases huv with ⟨hne, hed⟩
    have hreach : G.Reachable u v :=
      SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hed)
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    have hlen : w.length ≤ 2 := by
      rw [← ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach)] at hed
      exact hw ▸ Nat.cast_le.mp hed
    have h12 : G.Adj u v ∨ ∃ m : Fin 6, G.Adj u m ∧ G.Adj m v := by
      rcases w with _ | ⟨h1, w1⟩
      · exact (hne rfl).elim
      · rcases w1 with _ | ⟨h2, w2⟩
        · exact Or.inl h1
        · rcases w2 with _ | ⟨_, _⟩
          · exact Or.inr ⟨_, h1, h2⟩
          · simp at hlen
    have hvalid : ∀ a b : Fin 6, a ≠ b →
        (G.Adj a b ∨ ∃ m : Fin 6, G.Adj a m ∧ G.Adj m b) →
          (⟨a.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) ≠
            ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩ := by
      decide
    exact hvalid u v hne h12
  have hchi_le : (G.graphPower 2).chromaticNumber.toNat ≤ 3 :=
    ENat.toNat_le_of_le_natCast hcol3.chromaticNumber_le
  have hq_ge : 3 ≤ G.quantumDistChromaticNumber 2 := by
    have h := hoffmanRatio_le_quantumDistChromaticNumber G hdeg hgt
    rw [hratio] at h
    exact_mod_cast h
  have hq_le : G.quantumDistChromaticNumber 2 ≤ (G.graphPower 2).chromaticNumber.toNat :=
    G.quantumDistChromaticNumber_le_distChromaticNumber 2
  exact ⟨hdeg, hgt, hWp, hlam, hratio, by omega, by omega⟩

end Witnesses

end Papers.arxiv_2503_02367
