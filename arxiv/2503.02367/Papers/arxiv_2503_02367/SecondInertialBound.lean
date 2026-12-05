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

public import PaperLib.Combinatorics.SpectralGraph.PartiallyWalkRegular
public import PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Basic

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Analysis.Matrix.PosSemidefProjection
import PaperLib.Analysis.Matrix.RankTraceInequality
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Second Inertial-Type Bounds for Quantum and Classical Distance-`k` Colorings

This module formalizes the second inertial-type eigenvalue bounds for the quantum and classical
distance-$k$ chromatic numbers from `arXiv:2503.02367v1` (Abiad and Jany) under standard Lean
axioms:

1. **Polynomial spectral inertia counts**: for a finite simple graph $G$ and a real polynomial
   $p \in \mathbb{R}[X]$, `polyPosEvalCount G p` $= |\{j : p(\lambda_j) > 0\}|$ and
   `polyNegEvalCount G p` $= |\{j : p(\lambda_j) < 0\}|$, together with sign-negation symmetries
   and closed-form evaluations on graphs with three distinct eigenvalues.
2. **Elphick–Wocjan unitary averaging with trace offset**: for any $k$-partially walk-regular
   graph $G$ (`G.IsWalkRegularUpTo k`), polynomial $p$ of degree at most $k$, and
   $(k, d, c)$-quantum distance-$k$ coloring $P$ with Fourier unitary $U$,
   $$-(p(A) \otimes I_d) + (c \alpha) I_{nd}
     = \sum_{r = 1}^{c - 1} U^r (p(A) \otimes I_d) (U^r)^*,$$
   where $\alpha = |V|^{-1} \sum_i p(\lambda_i)$.
3. **Spectral decomposition and positive-semidefinite rank inequality**: decomposing
   $p(A) \otimes I_d = B - C$ into its positive and negative spectral parts ($B, C \succeq 0$,
   $\mathrm{rank}(B) = d \cdot |\{j : p(\lambda_j) > 0\}|$,
   $\mathrm{rank}(C) = d \cdot |\{j : p(\lambda_j) < 0\}|$) and compressing by the negative
   spectral projection $P^-$ yields
   $$|\{j : p(\lambda_j) < 0\}| \le (c - 1)\,|\{j : p(\lambda_j) > 0\}|$$
   whenever $0 \le \sum_i p(\lambda_i)$ (and the swapped inequality whenever
   $\sum_i p(\lambda_i) \le 0$).
4. **Quantum and classical second inertial-type bounds**:
   - When $0 \le \sum_i p(\lambda_i)$:
     $1 + |\{j : p(\lambda_j) < 0\}| / |\{j : p(\lambda_j) > 0\}| \le \chi_{kq}(G) \le \chi_k(G)$.
   - When $\sum_i p(\lambda_i) \le 0$:
     $1 + |\{j : p(\lambda_j) > 0\}| / |\{j : p(\lambda_j) < 0\}| \le \chi_{kq}(G) \le \chi_k(G)$.
   - When $\sum_i p(\lambda_i) = 0$: both bounds hold simultaneously, yielding the symmetric
     `1 + max(...)` bound; unconditionally for any $p \in \mathbb{R}_k[X]$, the `1 + min(...)`
     bound holds for $p$ and the full `1 + max(...)` bound holds for the trace-centered
     polynomial $p - \alpha$.
   - At $k = 1$ with $p(x) = x$, this recovers the Elphick–Wocjan inertial lower bounds on
     $\chi_q(G)$ and $\chi(G)$.
5. **Counterexample and sharpness witnesses**: an explicit counterexample on `cycleGraph 4` at
   $k = 1$ with $p(x) = 2x - 1$ ($\sum_i p(\lambda_i) = -4 < 0$, where $1 + n^- / n^+ = 4 > 2 =
   \chi_{1q}(C_4)$), together with exact sharpness witnesses on `cycleGraph 4` ($k = 1$,
   $p(x) = x$, bound $= 2 = \chi_q(C_4) = \chi(C_4)$) and the Petersen graph
   `generalizedPetersenGraph 5 2` ($k = 2$, $p(x) = x^2 + x - 3$, bound $= 10 =
   \chi_{2q}(\mathrm{GP}(5, 2)) = \chi_2(\mathrm{GP}(5, 2))$).

## Main declarations

- **Polynomial spectral inertia counts**:
  `Papers.arxiv_2503_02367.polyPosEvalCount`, `Papers.arxiv_2503_02367.polyPosEvalCount_def`,
  `Papers.arxiv_2503_02367.polyNegEvalCount`, `Papers.arxiv_2503_02367.polyNegEvalCount_def`,
  `Papers.arxiv_2503_02367.polyPosEvalCount_neg`,
  `Papers.arxiv_2503_02367.polyNegEvalCount_neg`,
  `Papers.arxiv_2503_02367.polyPosEvalCount_X`,
  `Papers.arxiv_2503_02367.polyNegEvalCount_X`.
- **Unitary averaging and rank inequalities**:
  `Papers.arxiv_2503_02367.neg_aeval_adjMatrix_kronecker_one_add_smul_eq_sum_unitary`,
`Papers.arxiv_2503_02367.polyNegEvalCount_le_pred_mul_polyPosEvalCount_of_isQuantumDistColoring`,
`Papers.arxiv_2503_02367.polyPosEvalCount_le_pred_mul_polyNegEvalCount_of_isQuantumDistColoring`.
- **Second inertial-type bounds**:
  `Papers.arxiv_2503_02367.secondInertial_neg_div_pos_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_pos_div_neg_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_max_le_quantumDistChromaticNumber_of_sum_eq_zero`,
  `Papers.arxiv_2503_02367.secondInertial_min_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_centered_max_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_le_distChromaticNumber`,
  `Papers.arxiv_2503_02367.elphickWocjan_le_quantumChromaticNumber`,
  `Papers.arxiv_2503_02367.elphickWocjan_le_chromaticNumber`.
- **Counterexample and sharpness witnesses**:
  `Papers.arxiv_2503_02367.remarkFive_counterexample_cycleGraph_four`,
  `Papers.arxiv_2503_02367.elphickWocjan_sharp_cycleGraph_four`,
  `Papers.arxiv_2503_02367.secondInertial_sharp_generalizedPetersenGraph_five_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02367v1`):
- Section 2 Theorem 4 (`\label{theo:extended-EW}`, L397–403):
  `Papers.arxiv_2503_02367.secondInertial_le_distChromaticNumber`.
- Section 2 Remark 5 (L405–407):
  `Papers.arxiv_2503_02367.secondInertial_neg_div_pos_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_pos_div_neg_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_min_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_centered_max_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.remarkFive_counterexample_cycleGraph_four`.
- Section 2 Theorem 6 (`\label{theo:bound-EW}`, L414–420):
  `Papers.arxiv_2503_02367.elphickWocjan_le_chromaticNumber`,
  `Papers.arxiv_2503_02367.elphickWocjan_le_quantumChromaticNumber`.
- Section 4.2 Theorem 12 (`\label{thmquantum:2nd_inertial_chi}`, L546–596):
  `Papers.arxiv_2503_02367.neg_aeval_adjMatrix_kronecker_one_add_smul_eq_sum_unitary`,
`Papers.arxiv_2503_02367.polyNegEvalCount_le_pred_mul_polyPosEvalCount_of_isQuantumDistColoring`,
  `Papers.arxiv_2503_02367.secondInertial_neg_div_pos_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.secondInertial_max_le_quantumDistChromaticNumber_of_sum_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2 Theorem 4 / Remark 5 and Section 4.2 Theorem 12:
omission of the trace-sign hypothesis `0 ≤ ∑_i p(λ_i)` / `∑_i p(λ_i) = 0`, witnessed by
`Papers.arxiv_2503_02367.remarkFive_counterexample_cycleGraph_four`).
-/

@[expose] public section

open scoped ComplexOrder Finset Kronecker Matrix MatrixOrder Polynomial

namespace Papers.arxiv_2503_02367

/-! ### 1. Polynomial Spectral Inertia Counts -/

section PolyInertiaCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of real adjacency eigenvalues $\lambda_j$ of `G` (counted with multiplicity) at
which a real polynomial `p : ℝ[X]` is strictly positive (`0 < p.eval (G.adjEigenvalues j)`). -/
noncomputable def polyPosEvalCount (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) : ℕ :=
  #{j : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues j)}

/-- Definitional unfolding of `Papers.arxiv_2503_02367.polyPosEvalCount`. -/
theorem polyPosEvalCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyPosEvalCount G p = #{j : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues j)} :=
  rfl

/-- The number of real adjacency eigenvalues $\lambda_j$ of `G` (counted with multiplicity) at
which a real polynomial `p : ℝ[X]` is strictly negative (`p.eval (G.adjEigenvalues j) < 0`). -/
noncomputable def polyNegEvalCount (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) : ℕ :=
  #{j : Fin (Fintype.card V) | p.eval (G.adjEigenvalues j) < 0}

/-- Definitional unfolding of `Papers.arxiv_2503_02367.polyNegEvalCount`. -/
theorem polyNegEvalCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyNegEvalCount G p = #{j : Fin (Fintype.card V) | p.eval (G.adjEigenvalues j) < 0} :=
  rfl

/-- Negating `p` swaps `polyPosEvalCount` into `polyNegEvalCount`. -/
@[simp]
theorem polyPosEvalCount_neg (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyPosEvalCount G (-p) = polyNegEvalCount G p := by
  simp only [polyPosEvalCount_def, polyNegEvalCount_def, Polynomial.eval_neg, Left.neg_pos_iff]

/-- Negating `p` swaps `polyNegEvalCount` into `polyPosEvalCount`. -/
@[simp]
theorem polyNegEvalCount_neg (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    polyNegEvalCount G (-p) = polyPosEvalCount G p := by
  simp only [polyNegEvalCount_def, polyPosEvalCount_def, Polynomial.eval_neg, Left.neg_neg_iff]

/-- For the linear monomial `p = X`, `polyPosEvalCount G X` counts the strictly positive adjacency
eigenvalues of `G`. -/
@[simp]
theorem polyPosEvalCount_X (G : SimpleGraph V) [DecidableRel G.Adj] :
    polyPosEvalCount G Polynomial.X =
      #{j : Fin (Fintype.card V) | 0 < G.adjEigenvalues j} := by
  simp [polyPosEvalCount_def]

/-- For the linear monomial `p = X`, `polyNegEvalCount G X` counts the strictly negative adjacency
eigenvalues of `G`. -/
@[simp]
theorem polyNegEvalCount_X (G : SimpleGraph V) [DecidableRel G.Adj] :
    polyNegEvalCount G Polynomial.X =
      #{j : Fin (Fintype.card V) | G.adjEigenvalues j < 0} := by
  simp [polyNegEvalCount_def]

end PolyInertiaCounts

/-! ### 2. Unitary Averaging with Trace Offset and PSD Spectral Decomposition -/

section UnitaryAveragingAndSpectralDecomp

private lemma pos_of_isQuantumDistColoring {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {k d c : ℕ} {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) :
    0 < d ∧ 0 < c := by
  obtain ⟨hd, _, hsum, _⟩ := SimpleGraph.isQuantumDistColoring_iff.mp hP
  refine ⟨hd, ?_⟩
  by_contra hc0
  have hc_eq : c = 0 := Nat.eq_zero_of_not_pos hc0
  subst hc_eq
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv := hsum v₀
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hv
  have h00 := congrFun (congrFun hv ⟨0, hd⟩) ⟨0, hd⟩
  simp at h00

private lemma elphickWocjanUnitary_pow_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℕ} {P : Fin c → Matrix n n ℂ} (hP : ∀ s, IsStarProjection (P s))
    (hsum : ∑ s, P s = 1) (m : ℕ) :
    (Matrix.elphickWocjanUnitary P ^ m) * (Matrix.elphickWocjanUnitary P ^ m)ᴴ = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.elphickWocjanUnitary P),
      Matrix.elphickWocjanUnitary_mul_conjTranspose hP hsum, Matrix.one_mul, ih]

private lemma rank_le_of_posSemidef_sub {n : Type*} [Fintype n]
    {C S : Matrix n n ℂ} (hC : C.PosSemidef) (hSC : (S - C).PosSemidef) :
    C.rank ≤ S.rank := by
  have hS_psd : S.PosSemidef := by
    simpa [add_sub_cancel] using hC.add hSC
  have hle := hC.isHermitian.neg.negInertia_le_rank_of_add_posSemidef hS_psd
    (by rwa [neg_add_eq_sub])
  have hrk := hC.isHermitian.posInertia_add_negInertia_eq_rank
  rw [hC.negInertia_eq_zero, add_zero] at hrk
  rwa [hC.isHermitian.negInertia_neg, hrk] at hle

private lemma rank_finset_sum_le {ι n : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma posSemidef_finset_sum {ι n : Type*}
    (s : Finset ι) {f : ι → Matrix n n ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma rank_posSemidefPart_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.posSemidefPart.rank = hB.posSemidefPart.rank := by
  subst h
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma adjMatrix_complex_pow (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    (G.adjMatrix ℂ) ^ n = ((G.adjMatrix ℝ) ^ n).map (algebraMap ℝ ℂ) := by
  induction n with
  | zero =>
    ext u v
    by_cases h : u = v <;> simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    ext u v
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : G.Adj w v <;> simp [SimpleGraph.adjMatrix_apply, hadj]

private lemma aeval_adjMatrix_complex_eq_map (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X]) :
    Polynomial.aeval (G.adjMatrix ℂ) p =
      (Polynomial.aeval (G.adjMatrix ℝ) p).map (algebraMap ℝ ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    ext u v
    simp
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.one_mul, adjMatrix_complex_pow]
    ext u v
    simp

/-- **Elphick–Wocjan unitary averaging identity for polynomials on partially walk-regular graphs**:
if `G` is `k`-partially walk-regular on a nonempty finite vertex set `V`, `p : ℝ[X]` has
`p.natDegree ≤ k`, and `P` is a `(k, d, c)`-quantum distance-`k` coloring of `G` with Fourier
unitary `U = Matrix.elphickWocjanUnitary (SimpleGraph.blockDiagProj P)`, then
$$-(p(A) \otimes I_d) + (c \alpha) \cdot 1 = \sum_{r : r \ne 0} U^r (p(A) \otimes I_d) (U^r)^*,$$
where $\alpha = \frac{1}{|V|} \sum_i p(\lambda_i)$. -/
theorem neg_aeval_adjMatrix_kronecker_one_add_smul_eq_sum_unitary [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ}
    (hP : G.IsQuantumDistColoring k d c P) :
    let Q := SimpleGraph.blockDiagProj P;
    let U := Matrix.elphickWocjanUnitary Q;
    let M : Matrix (V × Fin d) (V × Fin d) ℂ :=
      Polynomial.aeval (G.adjMatrix ℂ) p ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ);
    let α : ℝ :=
      (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) / (Fintype.card V : ℝ);
    -M + (((c : ℝ) * α : ℝ) : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ) =
      ∑ r ∈ (Finset.univ : Finset (Fin c)).filter (fun r : Fin c ↦ r.1 ≠ 0),
        (U ^ r.1) * M * (U ^ r.1)ᴴ := by
  intro Q U M α
  obtain ⟨_, hc_pos⟩ := pos_of_isQuantumDistColoring hP
  let zeroCol : Fin c := ⟨0, hc_pos⟩
  have hfilt : (Finset.univ : Finset (Fin c)).filter (fun r : Fin c ↦ r.1 ≠ 0) =
      (Finset.univ : Finset (Fin c)).erase zeroCol := by
    ext r
    simp [zeroCol, Fin.ext_iff]
  rw [hfilt]
  have hne_c : NeZero c := ⟨hc_pos.ne'⟩
  have hQ_proj : ∀ s : Fin c, IsStarProjection (Q s) := fun s ↦
    hP.isStarProjection_blockDiagProj s
  have hQ_sum : ∑ s : Fin c, Q s = 1 := hP.sum_blockDiagProj_eq_one
  have hdiag_entry : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℂ) p) u u = (α : ℂ) := by
    intro u
    rw [aeval_adjMatrix_complex_eq_map, Matrix.map_apply,
      hG.aeval_adjMatrix_diag_eq_sum_adjEigenvalues_div hp u]
    rfl
  have hdiag_mat :
      Matrix.diagonal (Polynomial.aeval (G.adjMatrix ℂ) p).diag ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ) =
      (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ) := by
    ext ⟨u, a⟩ ⟨v, b⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.diag_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.ext_iff]
    by_cases huv : u = v
    · subst huv
      by_cases hab : a = b <;> simp [hab, hdiag_entry u]
    · simp [huv]
  have hpinch : Matrix.pinching Q (M - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ)) = 0 := by
    have hsub : M - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ) =
        (Polynomial.aeval (G.adjMatrix ℂ) p -
          Matrix.diagonal (Polynomial.aeval (G.adjMatrix ℂ) p).diag) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [← hdiag_mat]
      ext ⟨u, a⟩ ⟨v, b⟩
      simp [M, sub_mul]
    rw [hsub]
    exact hP.pinching_aeval_adjMatrix_sub_diag_eq_zero (R := ℝ) hp
  have havg :=
    (Matrix.pinching_eq_zero_iff_neg_eq_sum_unitary hQ_proj hQ_sum
      (M - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ))).mp hpinch
  have hzero_eq : (0 : Fin c) = zeroCol := Fin.ext rfl
  rw [hzero_eq] at havg
  have hterm : ∀ r : Fin c,
      (U ^ r.1) * (M - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ)) * (U ^ r.1)ᴴ =
        (U ^ r.1) * M * (U ^ r.1)ᴴ - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ) := by
    intro r
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      elphickWocjanUnitary_pow_mul_conjTranspose hQ_proj hQ_sum r.1]
  have hsum_term :
      ∑ r ∈ (Finset.univ : Finset (Fin c)).erase zeroCol,
        (U ^ r.1) * (M - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ)) * (U ^ r.1)ᴴ =
      ∑ r ∈ (Finset.univ : Finset (Fin c)).erase zeroCol,
        ((U ^ r.1) * M * (U ^ r.1)ᴴ - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ)) :=
    Finset.sum_congr rfl fun r _ ↦ hterm r
  rw [hsum_term, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ zeroCol), Finset.card_univ,
    Fintype.card_fin] at havg
  have hshift :
      -M + (((c : ℝ) * α : ℝ) : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ) =
        -(M - (α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ)) +
          (c - 1) • ((α : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ)) := by
    have hc1 : ((c - 1 : ℕ) : ℂ) + 1 = (c : ℂ) := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one, sub_add_cancel]
    have hsc : (((c : ℝ) * α : ℝ) : ℂ) = (α : ℂ) + ((c - 1 : ℕ) : ℂ) * (α : ℂ) := by
      calc (((c : ℝ) * α : ℝ) : ℂ) = (c : ℂ) * (α : ℂ) := by push_cast; ring
        _ = (((c - 1 : ℕ) : ℂ) + 1) * (α : ℂ) := by rw [hc1]
        _ = (α : ℂ) + ((c - 1 : ℕ) : ℂ) * (α : ℂ) := by ring
    ext ⟨u, a⟩ ⟨v, b⟩
    by_cases h : (u, a) = (v, b) <;> simp [hsc, h, Matrix.natCast_apply]
    ring
  rw [hshift, havg, sub_add_cancel]

private lemma isHermitian_aeval_adjMatrix_complex (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) :
    (Polynomial.aeval (G.adjMatrix ℂ) p).IsHermitian := by
  have h1 : ((Polynomial.aeval (G.adjMatrix ℝ) p).map (algebraMap ℝ ℂ)).IsHermitian :=
    (G.isHermitian_adjMatrix_real.aeval p).map_algebraMap_real
  rwa [← aeval_adjMatrix_complex_eq_map] at h1

private lemma eigenvalues_eq_of_eq_map_algebraMap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n n ℂ} (hAB : B = A.map (algebraMap ℝ ℂ))
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hB.eigenvalues = hA.eigenvalues := by
  subst hAB
  exact hA.eigenvalues_map_algebraMap_real (𝕜 := ℂ)

private lemma isHermitian_aeval_adjMatrix_kronecker_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (d : ℕ) :
    (Polynomial.aeval (G.adjMatrix ℂ) p ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian :=
  (isHermitian_aeval_adjMatrix_complex G p).kronecker_one

private lemma rank_posSemidefPart_aeval_kronecker_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (d : ℕ) :
    (isHermitian_aeval_adjMatrix_kronecker_one G p d).posSemidefPart.rank =
      d * polyPosEvalCount G p := by
  let hM := isHermitian_aeval_adjMatrix_kronecker_one G p d
  have hAR : (Polynomial.aeval (G.adjMatrix ℝ) p).IsHermitian :=
    G.isHermitian_adjMatrix_real.aeval p
  have hAC : (Polynomial.aeval (G.adjMatrix ℂ) p).IsHermitian :=
    isHermitian_aeval_adjMatrix_complex G p
  have hspec : hM.posSemidefPart =
      (hM.eigenvectorUnitary : Matrix (V × Fin d) (V × Fin d) ℂ) *
        Matrix.diagonal (fun ij ↦ ((max (hM.eigenvalues ij) 0 : ℝ) : ℂ)) *
        (hM.eigenvectorUnitary : Matrix (V × Fin d) (V × Fin d) ℂ)ᴴ :=
    hM.posSemidefPart_eq_conjStarAlgAut
  have hU : IsUnit ((hM.eigenvectorUnitary : Matrix (V × Fin d) (V × Fin d) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have hUH : IsUnit ((hM.eigenvectorUnitary : Matrix (V × Fin d) (V × Fin d) ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hU.star
  have hrk : hM.posSemidefPart.rank =
      #{ij : V × Fin d | 0 < hM.eigenvalues ij} := by
    rw [hspec, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUH,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU, Matrix.rank_diagonal, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun ij _ ↦ ?_)
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact ⟨fun h ↦ by by_contra hle; push Not at hle; exact h (max_eq_right hle),
      fun h ↦ (h.trans_le (le_max_left _ _)).ne'⟩
  have hkron : #{ij : V × Fin d | 0 < hM.eigenvalues ij} =
      d * #{v : V | 0 < hAC.eigenvalues v} := by
    simpa [Fintype.card_fin] using hAC.card_eigenvalues_kronecker_one (m := Fin d) (fun x ↦ 0 < x)
  have hmap : #{v : V | 0 < hAC.eigenvalues v} = #{v : V | 0 < hAR.eigenvalues v} := by
    have heig : hAC.eigenvalues = hAR.eigenvalues :=
      eigenvalues_eq_of_eq_map_algebraMap (aeval_adjMatrix_complex_eq_map G p) hAR hAC
    simp [heig]
  have haeval : #{v : V | 0 < hAR.eigenvalues v} = polyPosEvalCount G p := by
    have h1 := Eq.trans
      (G.isHermitian_adjMatrix_real.card_eigenvalues_aeval p (fun x ↦ 0 < x))
      (G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀
        (fun x ↦ 0 < p.eval x))
    convert h1 using 2
    rw [polyPosEvalCount_def, SimpleGraph.adjEigenvalues_def]
  rw [hrk, hkron, hmap, haeval]

private lemma rank_neg_posSemidefPart_aeval_kronecker_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (d : ℕ) :
    (isHermitian_aeval_adjMatrix_kronecker_one G p d).neg.posSemidefPart.rank =
      d * polyNegEvalCount G p := by
  have heq : -(Polynomial.aeval (G.adjMatrix ℂ) p ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Polynomial.aeval (G.adjMatrix ℂ) (-p) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [map_neg]
    ext ⟨u, a⟩ ⟨v, b⟩
    simp
  rw [rank_posSemidefPart_congr heq (isHermitian_aeval_adjMatrix_kronecker_one G p d).neg
    (isHermitian_aeval_adjMatrix_kronecker_one G (-p) d),
    rank_posSemidefPart_aeval_kronecker_one G (-p) d, polyPosEvalCount_neg]

private lemma posEigenProj_neg_mul_neg_mul_posEigenProj {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    hM.neg.posEigenProj * (-M) * hM.neg.posEigenProj = hM.neg.posSemidefPart := by
  let hN := hM.neg
  let U : Matrix n n ℂ := (hN.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hN.eigenvectorUnitary
  have hN_spec : -M = U * Matrix.diagonal (fun i ↦ (hN.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [hN, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hN.spectral_theorem
  have hP_spec : hN.posEigenProj =
      U * Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) * Uᴴ := by
    rw [hN.posEigenProj_def]
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    simp only [U, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_filter]
  have hC_spec : hN.posSemidefPart =
      U * Matrix.diagonal (fun i ↦ ((max (hN.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ :=
    hN.posSemidefPart_eq_conjStarAlgAut
  have hdiag :
      Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) *
        Matrix.diagonal (fun i ↦ (hN.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) =
      Matrix.diagonal (fun i ↦ ((max (hN.eigenvalues i) 0 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : 0 < hN.eigenvalues i
    · simp [hi, max_eq_left hi.le]
    · have hle : hN.eigenvalues i ≤ 0 := not_lt.mp hi
      simp [hi, max_eq_right hle]
  rw [hP_spec]
  conv_lhs => arg 1; arg 2; rw [hN_spec]
  calc (U * Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) * Uᴴ) *
          (U * Matrix.diagonal (fun i ↦ (hN.eigenvalues i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) * Uᴴ)
      = U * (Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) *
          ((Uᴴ * U) * (Matrix.diagonal (fun i ↦ (hN.eigenvalues i : ℂ)) *
          ((Uᴴ * U) * (Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) *
            Uᴴ))))) := by
        simp only [Matrix.mul_assoc]
    _ = U *
          (Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0) *
            Matrix.diagonal (fun i ↦ (hN.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i ↦ if 0 < hN.eigenvalues i then (1 : ℂ) else 0)) *
          Uᴴ := by
        rw [hU, Matrix.one_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = hN.posSemidefPart := by
        rw [hdiag, hC_spec]

/-- **Core rank inequality for quantum distance-`k` colorings (`0 ≤ ∑ i, p(λ_i)`)**: if `G` is
`k`-partially walk-regular on a nonempty finite vertex set `V`, `p : ℝ[X]` has `p.natDegree ≤ k`
and `0 ≤ ∑ i, p.eval (G.adjEigenvalues i)`, and `G` admits a `(k, d, c)`-quantum distance-`k`
coloring, then `polyNegEvalCount G p ≤ (c - 1) * polyPosEvalCount G p`. -/
theorem polyNegEvalCount_le_pred_mul_polyPosEvalCount_of_isQuantumDistColoring [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hsum : 0 ≤ ∑ i, p.eval (G.adjEigenvalues i))
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P) :
    polyNegEvalCount G p ≤ (c - 1) * polyPosEvalCount G p := by
  obtain ⟨hd_pos, hc_pos⟩ := pos_of_isQuantumDistColoring hP
  let zeroCol : Fin c := ⟨0, hc_pos⟩
  let Q := SimpleGraph.blockDiagProj P
  let U := Matrix.elphickWocjanUnitary Q
  let M : Matrix (V × Fin d) (V × Fin d) ℂ :=
    Polynomial.aeval (G.adjMatrix ℂ) p ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  have hM : M.IsHermitian := isHermitian_aeval_adjMatrix_kronecker_one G p d
  let B := (isHermitian_aeval_adjMatrix_kronecker_one G p d).posSemidefPart
  let C := (isHermitian_aeval_adjMatrix_kronecker_one G p d).neg.posSemidefPart
  let P_neg := (isHermitian_aeval_adjMatrix_kronecker_one G p d).neg.posEigenProj
  let α : ℝ := (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) / (Fintype.card V : ℝ)
  have hα_nn : 0 ≤ α := div_nonneg hsum (Nat.cast_nonneg _)
  have hcα_nn : 0 ≤ (c : ℝ) * α := mul_nonneg (Nat.cast_nonneg c) hα_nn
  have havg := neg_aeval_adjMatrix_kronecker_one_add_smul_eq_sum_unitary hG hp hP
  have hfilt : (Finset.univ : Finset (Fin c)).filter (fun r : Fin c ↦ r.1 ≠ 0) =
      (Finset.univ : Finset (Fin c)).erase zeroCol := by
    ext r
    simp [zeroCol, Fin.ext_iff]
  change -M + (((c : ℝ) * α : ℝ) : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ) =
    ∑ r ∈ (Finset.univ : Finset (Fin c)).filter (fun r : Fin c ↦ r.1 ≠ 0),
      (U ^ r.1) * M * (U ^ r.1)ᴴ at havg
  rw [hfilt] at havg
  have hP_proj : IsStarProjection P_neg := hM.neg.isStarProjection_posEigenProj
  have hP_herm : P_negᴴ = P_neg := hP_proj.isHermitian.eq
  have hP_idem : P_neg * P_neg = P_neg := hP_proj.isIdempotentElem.eq
  have hP_psd : P_neg.PosSemidef := by
    have h1 : P_negᴴ * P_neg = P_neg := by rw [hP_herm, hP_idem]
    exact h1 ▸ Matrix.posSemidef_conjTranspose_mul_self P_neg
  have hconj := congrArg (fun X : Matrix (V × Fin d) (V × Fin d) ℂ ↦ P_neg * X * P_neg) havg
  have hLHS : P_neg * (-M + (((c : ℝ) * α : ℝ) : ℂ) • (1 : Matrix (V × Fin d) (V × Fin d) ℂ)) *
      P_neg = C + (((c : ℝ) * α : ℝ) : ℂ) • P_neg := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hP_idem]
    exact congrArg (· + (((c : ℝ) * α : ℝ) : ℂ) • P_neg)
      (posEigenProj_neg_mul_neg_mul_posEigenProj hM)
  let S : Matrix (V × Fin d) (V × Fin d) ℂ :=
    ∑ r ∈ (Finset.univ : Finset (Fin c)).erase zeroCol,
      P_neg * ((U ^ r.1) * B * (U ^ r.1)ᴴ) * P_neg
  let T : Matrix (V × Fin d) (V × Fin d) ℂ :=
    ∑ r ∈ (Finset.univ : Finset (Fin c)).erase zeroCol,
      P_neg * ((U ^ r.1) * C * (U ^ r.1)ᴴ) * P_neg
  have hRHS : P_neg *
      (∑ r ∈ (Finset.univ : Finset (Fin c)).erase zeroCol, (U ^ r.1) * M * (U ^ r.1)ᴴ) *
      P_neg = S - T := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hM_eq : M = B - C := hM.posSemidefPart_sub_neg.symm
    rw [hM_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
  have hSC : S - C = (((c : ℝ) * α : ℝ) : ℂ) • P_neg + T := by
    have heq : C + (((c : ℝ) * α : ℝ) : ℂ) • P_neg = S - T := hLHS.symm.trans (hconj.trans hRHS)
    calc S - C = (S - T) + T - C := by abel
      _ = (C + (((c : ℝ) * α : ℝ) : ℂ) • P_neg) + T - C := by rw [← heq]
      _ = (((c : ℝ) * α : ℝ) : ℂ) • P_neg + T := by abel
  have hT_psd : T.PosSemidef := by
    refine posSemidef_finset_sum _ fun r _ ↦ ?_
    have hterm_eq : P_neg * ((U ^ r.1) * C * (U ^ r.1)ᴴ) * P_neg =
        (P_neg * U ^ r.1) * C * (P_neg * U ^ r.1)ᴴ := by
      rw [Matrix.conjTranspose_mul, hP_herm]
      simp only [Matrix.mul_assoc]
    rw [hterm_eq]
    exact hM.neg.posSemidef_posSemidefPart.mul_mul_conjTranspose_same (P_neg * U ^ r.1)
  have hSC_psd : (S - C).PosSemidef := by
    rw [hSC]
    exact (hP_psd.smul hcα_nn).add hT_psd
  have hrk_CS : C.rank ≤ S.rank :=
    rank_le_of_posSemidef_sub hM.neg.posSemidef_posSemidefPart hSC_psd
  have hrk_S : S.rank ≤ (c - 1) * B.rank := by
    calc S.rank
        ≤ ∑ r ∈ (Finset.univ : Finset (Fin c)).erase zeroCol,
            (P_neg * ((U ^ r.1) * B * (U ^ r.1)ᴴ) * P_neg).rank := rank_finset_sum_le _ _
      _ ≤ ∑ _r ∈ (Finset.univ : Finset (Fin c)).erase zeroCol, B.rank := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact (Matrix.rank_mul_le_left _ _).trans
            ((Matrix.rank_mul_le_right _ _).trans
              ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
      _ = (c - 1) * B.rank := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ zeroCol),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show C.rank = d * polyNegEvalCount G p from
    rank_neg_posSemidefPart_aeval_kronecker_one G p d] at hrk_CS
  rw [show B.rank = d * polyPosEvalCount G p from
    rank_posSemidefPart_aeval_kronecker_one G p d] at hrk_S
  have hmul_le : d * polyNegEvalCount G p ≤ d * ((c - 1) * polyPosEvalCount G p) := by
    calc d * polyNegEvalCount G p
        ≤ (c - 1) * (d * polyPosEvalCount G p) := hrk_CS.trans hrk_S
      _ = d * ((c - 1) * polyPosEvalCount G p) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le hd_pos

/-- **Core rank inequality for quantum distance-`k` colorings (`∑ i, p(λ_i) ≤ 0`)**: applying
`polyNegEvalCount_le_pred_mul_polyPosEvalCount_of_isQuantumDistColoring` to `-p` shows that
`polyPosEvalCount G p ≤ (c - 1) * polyNegEvalCount G p`. -/
theorem polyPosEvalCount_le_pred_mul_polyNegEvalCount_of_isQuantumDistColoring [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d c : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hsum : ∑ i, p.eval (G.adjEigenvalues i) ≤ 0)
    {P : V → Fin c → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumDistColoring k d c P) :
    polyPosEvalCount G p ≤ (c - 1) * polyNegEvalCount G p := by
  have hneg_deg : (-p).natDegree ≤ k := by simpa using hp
  have hneg_sum : 0 ≤ ∑ i, (-p).eval (G.adjEigenvalues i) := by
    simp only [Polynomial.eval_neg, Finset.sum_neg_distrib, neg_nonneg]
    exact hsum
  have h := polyNegEvalCount_le_pred_mul_polyPosEvalCount_of_isQuantumDistColoring
    hG hneg_deg hneg_sum hP
  simpa using h

end UnitaryAveragingAndSpectralDecomp

/-! ### 3. Quantum and Classical Second Inertial-Type Bounds -/

section SecondInertialBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_add_div_le_of_le_pred_mul {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h : a ≤ (c - 1) * b) :
    1 + (a : ℝ) / (b : ℝ) ≤ (c : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h_real : (a : ℝ) ≤ ((c : ℝ) - 1) * (b : ℝ) := by
    have hle1 : (a : ℝ) ≤ (((c - 1) * b : ℕ) : ℝ) := Nat.cast_le.mpr h
    rwa [Nat.cast_mul, Nat.cast_sub hc, Nat.cast_one] at hle1
  rw [one_add_div hb_pos.ne', div_le_iff₀ hb_pos]
  linarith

/-- **Quantum second inertial-type bound (`0 ≤ ∑ i, p(λ_i)`)**: for a `k`-partially walk-regular
finite simple graph `G` on a nonempty vertex set `V` and any real polynomial `p : ℝ[X]` of degree
`p.natDegree ≤ k` with `0 ≤ ∑ i, p.eval (G.adjEigenvalues i)` and `0 < polyPosEvalCount G p`,
$$1 + \frac{|\{j : p(\lambda_j) < 0\}|}{|\{j : p(\lambda_j) > 0\}|} \le \chi_{kq}(G).$$ -/
theorem secondInertial_neg_div_pos_le_quantumDistChromaticNumber [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hsum : 0 ≤ ∑ i, p.eval (G.adjEigenvalues i))
    (hpos : 0 < polyPosEvalCount G p) :
    1 + (polyNegEvalCount G p : ℝ) / (polyPosEvalCount G p : ℝ) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  obtain ⟨d, P, hP⟩ := (G.graphPower k).isQuantumColorable_quantumChromaticNumber
  obtain ⟨_, hc_pos⟩ := pos_of_isQuantumDistColoring (P := P) hP
  exact one_add_div_le_of_le_pred_mul hpos hc_pos
    (polyNegEvalCount_le_pred_mul_polyPosEvalCount_of_isQuantumDistColoring hG hp hsum hP)

/-- **Quantum second inertial-type bound (`∑ i, p(λ_i) ≤ 0`)**: for a `k`-partially walk-regular
finite simple graph `G` on a nonempty vertex set `V` and any real polynomial `p : ℝ[X]` of degree
`p.natDegree ≤ k` with `∑ i, p.eval (G.adjEigenvalues i) ≤ 0` and `0 < polyNegEvalCount G p`,
$$1 + \frac{|\{j : p(\lambda_j) > 0\}|}{|\{j : p(\lambda_j) < 0\}|} \le \chi_{kq}(G).$$ -/
theorem secondInertial_pos_div_neg_le_quantumDistChromaticNumber [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hsum : ∑ i, p.eval (G.adjEigenvalues i) ≤ 0)
    (hneg : 0 < polyNegEvalCount G p) :
    1 + (polyPosEvalCount G p : ℝ) / (polyNegEvalCount G p : ℝ) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  obtain ⟨d, P, hP⟩ := (G.graphPower k).isQuantumColorable_quantumChromaticNumber
  obtain ⟨_, hc_pos⟩ := pos_of_isQuantumDistColoring (P := P) hP
  exact one_add_div_le_of_le_pred_mul hneg hc_pos
    (polyPosEvalCount_le_pred_mul_polyNegEvalCount_of_isQuantumDistColoring hG hp hsum hP)

/-- **Symmetric quantum second inertial-type bound (`∑ i, p(λ_i) = 0`)**: when `p : ℝ[X]` has
`p.natDegree ≤ k` and vanishing eigenvalue sum `∑ i, p.eval (G.adjEigenvalues i) = 0`, both ratios
are bounded by `χ_{kq}(G)`:
$$1 + \max\left(\frac{|\{j : p(\lambda_j) < 0\}|}{|\{j : p(\lambda_j) > 0\}|},\,
  \frac{|\{j : p(\lambda_j) > 0\}|}{|\{j : p(\lambda_j) < 0\}|}\right) \le \chi_{kq}(G).$$ -/
theorem secondInertial_max_le_quantumDistChromaticNumber_of_sum_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hsum : ∑ i, p.eval (G.adjEigenvalues i) = 0)
    (hpos : 0 < polyPosEvalCount G p) (hneg : 0 < polyNegEvalCount G p) :
    1 + max ((polyNegEvalCount G p : ℝ) / (polyPosEvalCount G p : ℝ))
      ((polyPosEvalCount G p : ℝ) / (polyNegEvalCount G p : ℝ)) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  rw [← max_add_add_left]
  exact max_le
    (secondInertial_neg_div_pos_le_quantumDistChromaticNumber hG hp hsum.ge hpos)
    (secondInertial_pos_div_neg_le_quantumDistChromaticNumber hG hp hsum.le hneg)

/-- **Unconditional minimum-ratio bound for arbitrary `p ∈ ℝ_k[X]`**: without any trace condition on
`p : ℝ[X]` (`p.natDegree ≤ k`), at least one of the two inertia ratios is bounded by `χ_{kq}(G)`,
so
$$1 + \min\left(\frac{|\{j : p(\lambda_j) < 0\}|}{|\{j : p(\lambda_j) > 0\}|},\,
  \frac{|\{j : p(\lambda_j) > 0\}|}{|\{j : p(\lambda_j) < 0\}|}\right) \le \chi_{kq}(G).$$ -/
theorem secondInertial_min_le_quantumDistChromaticNumber [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hpos : 0 < polyPosEvalCount G p) (hneg : 0 < polyNegEvalCount G p) :
    1 + min ((polyNegEvalCount G p : ℝ) / (polyPosEvalCount G p : ℝ))
      ((polyPosEvalCount G p : ℝ) / (polyNegEvalCount G p : ℝ)) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  rw [← min_add_add_left]
  rcases le_total 0 (∑ i, p.eval (G.adjEigenvalues i)) with hge | hle
  · exact (min_le_left _ _).trans
      (secondInertial_neg_div_pos_le_quantumDistChromaticNumber hG hp hge hpos)
  · exact (min_le_right _ _).trans
      (secondInertial_pos_div_neg_le_quantumDistChromaticNumber hG hp hle hneg)

/-- **Unconditional trace-centered second inertial-type bound**: for ANY polynomial `p : ℝ[X]`
with `p.natDegree ≤ k`, subtracting its spectral average
`α := (∑ i, p.eval (G.adjEigenvalues i)) / (Fintype.card V : ℝ)` produces a zero-trace polynomial
`p₀ := p - Polynomial.C α` of degree `≤ k` that satisfies the full symmetric `1 + max(...)`
bound on `χ_{kq}(G)`. -/
theorem secondInertial_centered_max_le_quantumDistChromaticNumber [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    let α : ℝ := (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) / (Fintype.card V : ℝ)
    let p₀ : ℝ[X] := p - Polynomial.C α
    0 < polyPosEvalCount G p₀ → 0 < polyNegEvalCount G p₀ →
      1 + max ((polyNegEvalCount G p₀ : ℝ) / (polyPosEvalCount G p₀ : ℝ))
        ((polyPosEvalCount G p₀ : ℝ) / (polyNegEvalCount G p₀ : ℝ)) ≤
        (G.quantumDistChromaticNumber k : ℝ) := by
  intro α p₀ hpos hneg
  have hp₀_deg : p₀.natDegree ≤ k := by
    refine (Polynomial.natDegree_sub_le p (Polynomial.C α)).trans ?_
    simpa using hp
  have hp₀_sum : ∑ i : Fin (Fintype.card V), p₀.eval (G.adjEigenvalues i) = 0 := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [p₀, Polynomial.eval_sub, Polynomial.eval_C, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [α]
    field_simp [hcard]
    ring
  exact secondInertial_max_le_quantumDistChromaticNumber_of_sum_eq_zero hG hp₀_deg hp₀_sum hpos hneg

/-- **Classical second inertial-type bound**: for a `k`-partially
walk-regular finite simple graph `G` on a nonempty vertex set `V` and any `p : ℝ[X]` with
`p.natDegree ≤ k`, `0 ≤ ∑ i, p.eval (G.adjEigenvalues i)`, and `0 < polyPosEvalCount G p`,
$$1 + \frac{|\{j : p(\lambda_j) < 0\}|}{|\{j : p(\lambda_j) > 0\}|} \le \chi(G^k).$$ -/
theorem secondInertial_le_distChromaticNumber [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hsum : 0 ≤ ∑ i, p.eval (G.adjEigenvalues i))
    (hpos : 0 < polyPosEvalCount G p) :
    1 + (polyNegEvalCount G p : ℝ) / (polyPosEvalCount G p : ℝ) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) :=
  (secondInertial_neg_div_pos_le_quantumDistChromaticNumber hG hp hsum hpos).trans
    (Nat.cast_le.mpr (G.quantumDistChromaticNumber_le_distChromaticNumber k))

/-- **Quantum Elphick–Wocjan inertial bound (`k = 1`, `p = X`)**: for every finite simple graph `G`
on a nonempty vertex set `V` with positive and negative inertia counts `n⁺ = #{j | 0 < λ_j}` and
`n⁻ = #{j | λ_j < 0}` both positive,
$$1 + \max\left(\frac{n^-}{n^+},\, \frac{n^+}{n^-}\right) \le \chi_q(G).$$ -/
theorem elphickWocjan_le_quantumChromaticNumber [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < #{j : Fin (Fintype.card V) | 0 < G.adjEigenvalues j})
    (hneg : 0 < #{j : Fin (Fintype.card V) | G.adjEigenvalues j < 0}) :
    1 + max ((#{j : Fin (Fintype.card V) | G.adjEigenvalues j < 0} : ℝ) /
      (#{j : Fin (Fintype.card V) | 0 < G.adjEigenvalues j} : ℝ))
      ((#{j : Fin (Fintype.card V) | 0 < G.adjEigenvalues j} : ℝ) /
      (#{j : Fin (Fintype.card V) | G.adjEigenvalues j < 0} : ℝ)) ≤
      (G.quantumChromaticNumber : ℝ) := by
  have h := secondInertial_max_le_quantumDistChromaticNumber_of_sum_eq_zero
    G.isWalkRegularUpTo_one (p := Polynomial.X) (by simp)
    (by simpa using G.sum_adjEigenvalues_eq_zero)
    (by simpa using hpos) (by simpa using hneg)
  simpa using h

/-- **Classical Elphick–Wocjan inertial bound (`\label{theo:bound-EW}`, `k = 1`, `p = X`)**: for
every finite simple graph `G` on a nonempty vertex set `V` with `0 < n⁺` and `0 < n⁻`,
$$1 + \max\left(\frac{n^-}{n^+},\, \frac{n^+}{n^-}\right) \le \chi(G).$$ -/
theorem elphickWocjan_le_chromaticNumber [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < #{j : Fin (Fintype.card V) | 0 < G.adjEigenvalues j})
    (hneg : 0 < #{j : Fin (Fintype.card V) | G.adjEigenvalues j < 0}) :
    1 + max ((#{j : Fin (Fintype.card V) | G.adjEigenvalues j < 0} : ℝ) /
      (#{j : Fin (Fintype.card V) | 0 < G.adjEigenvalues j} : ℝ))
      ((#{j : Fin (Fintype.card V) | 0 < G.adjEigenvalues j} : ℝ) /
      (#{j : Fin (Fintype.card V) | G.adjEigenvalues j < 0} : ℝ)) ≤
      (G.chromaticNumber.toNat : ℝ) :=
  (elphickWocjan_le_quantumChromaticNumber G hpos hneg).trans
    (Nat.cast_le.mpr G.quantumChromaticNumber_le_chromaticNumber_toNat)

end SecondInertialBounds

/-! ### 4. Counterexample and Sharpness / Non-Vacuity Witnesses -/

section Witnesses

private lemma roots_charpoly_eq_of_hasThreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ}
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    Multiset.map G.adjEigenvalues Finset.univ.val =
      ({θ₀} : Multiset ℝ) + Multiset.replicate (G.eigenvalueMultiplicity θ₁) θ₁ +
        Multiset.replicate (G.eigenvalueMultiplicity θ₂) θ₂ := by
  rw [(SimpleGraph.roots_charpoly_adjMatrix_real G).symm, h.charpoly_eq, Polynomial.roots_mul,
    Polynomial.roots_mul, Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  · simp [Multiset.nsmul_singleton]
  · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero θ₀)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero θ₁))
  · exact mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero θ₀)
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero θ₁)))
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero θ₂))

private lemma sum_eval_adjEigenvalues_of_hasThreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ}
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) (p : ℝ[X]) :
    ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) =
      p.eval θ₀ + (G.eigenvalueMultiplicity θ₁ : ℝ) * p.eval θ₁ +
        (G.eigenvalueMultiplicity θ₂ : ℝ) * p.eval θ₂ := by
  have hmap := congrArg (fun m : Multiset ℝ ↦ (m.map fun x ↦ p.eval x).sum)
    (roots_charpoly_eq_of_hasThreeEigenvalues h)
  simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum,
    Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul] at hmap
  linarith

private lemma card_filter_replicate {α : Type*} (P : α → Prop) [DecidablePred P] (n : ℕ) (a : α) :
    (Multiset.filter P (Multiset.replicate n a)).card = if P a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons]
    by_cases h : P a <;> simp [h, ih, add_comm]

private lemma card_filter_adjEigenvalues_of_hasThreeEigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ}
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) (Q : ℝ → Prop) [DecidablePred Q]
    {inst : DecidablePred fun i : Fin (Fintype.card V) ↦ Q (G.adjEigenvalues i)} :
    @Finset.card _ (@Finset.filter _ (fun i : Fin (Fintype.card V) ↦ Q (G.adjEigenvalues i))
      inst Finset.univ) =
      (if Q θ₀ then 1 else 0) +
        (if Q θ₁ then G.eigenvalueMultiplicity θ₁ else 0) +
        (if Q θ₂ then G.eigenvalueMultiplicity θ₂ else 0) := by
  have hmap := congrArg (fun m : Multiset ℝ ↦ Multiset.countP Q m)
    (roots_charpoly_eq_of_hasThreeEigenvalues h)
  have hleft : Multiset.countP Q (Multiset.map G.adjEigenvalues Finset.univ.val) =
      @Finset.card _ (@Finset.filter _ (fun i : Fin (Fintype.card V) ↦ Q (G.adjEigenvalues i))
        inst Finset.univ) := by
    rw [Finset.card_def, Finset.filter_val, Multiset.countP_eq_card_filter,
      Multiset.filter_map, Multiset.card_map]
    congr 2
  rw [hleft, Multiset.countP_add, Multiset.countP_add,
    Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
    Multiset.countP_eq_card_filter, Multiset.filter_singleton,
    card_filter_replicate, card_filter_replicate] at hmap
  simpa [apply_ite Multiset.card] using hmap

/-- **Counterexample to trace-unrestricted `1 + n⁻/n⁺` on `cycleGraph 4`**: at `k = 1` with
`p(x) = 2x - 1`, `cycleGraph 4` is `1`-partially walk-regular and `p.natDegree ≤ 1`, yet
`∑ i, p(λ_i) = -4 < 0`, `polyPosEvalCount = 1`, `polyNegEvalCount = 3`, and
`1 + 3 / 1 = 4 > 2 = χ_{1q}(C_4)`. -/
theorem remarkFive_counterexample_cycleGraph_four :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let p : ℝ[X] := 2 * Polynomial.X - 1
    G.IsWalkRegularUpTo 1 ∧
      p.natDegree ≤ 1 ∧
      ∑ i : Fin (Fintype.card (Fin 4)), p.eval (G.adjEigenvalues i) = -4 ∧
      polyPosEvalCount G p = 1 ∧
      polyNegEvalCount G p = 3 ∧
      (G.quantumDistChromaticNumber 1 : ℝ) = 2 ∧
      ¬ (1 + (polyNegEvalCount G p : ℝ) / (polyPosEvalCount G p : ℝ) ≤
        (G.quantumDistChromaticNumber 1 : ℝ)) := by
  intro G p
  have hthree : G.HasThreeEigenvalues 2 0 (-2) := SimpleGraph.hasThreeEigenvalues_cycleGraph_four
  have hm0 : G.eigenvalueMultiplicity 0 = 2 :=
    SimpleGraph.eigenvalueMultiplicity_cycleGraph_four_zero
  have hm2 : G.eigenvalueMultiplicity (-2) = 1 :=
    SimpleGraph.eigenvalueMultiplicity_cycleGraph_four_neg_two
  have hdeg : p.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hsum : ∑ i : Fin (Fintype.card (Fin 4)), p.eval (G.adjEigenvalues i) = -4 := by
    rw [sum_eval_adjEigenvalues_of_hasThreeEigenvalues hthree p, hm0, hm2]
    norm_num [p]
  have hpos : polyPosEvalCount G p = 1 := by
    rw [polyPosEvalCount_def,
      card_filter_adjEigenvalues_of_hasThreeEigenvalues hthree (fun x ↦ 0 < p.eval x), hm0, hm2]
    norm_num [p]
  have hneg : polyNegEvalCount G p = 3 := by
    rw [polyNegEvalCount_def,
      card_filter_adjEigenvalues_of_hasThreeEigenvalues hthree (fun x ↦ p.eval x < 0), hm0, hm2]
    norm_num [p]
  have hq : (G.quantumDistChromaticNumber 1 : ℝ) = 2 := by
    rw [SimpleGraph.quantumDistChromaticNumber_one,
      SimpleGraph.quantumChromaticNumber_cycleGraph_four]
    norm_num
  refine ⟨G.isWalkRegularUpTo_one, hdeg, hsum, hpos, hneg, hq, ?_⟩
  rw [hpos, hneg, hq]
  norm_num

/-- **Sharpness witness on `cycleGraph 4` (`k = 1`, `p = X`)**: `cycleGraph 4` has inertia counts
`n⁺ = 1`, `n⁻ = 1`, achieving equality `1 + max(1/1, 1/1) = 2 = χ_q(C_4) = χ(C_4)`. -/
theorem elphickWocjan_sharp_cycleGraph_four :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let nPos := #{j : Fin (Fintype.card (Fin 4)) | 0 < G.adjEigenvalues j}
    let nNeg := #{j : Fin (Fintype.card (Fin 4)) | G.adjEigenvalues j < 0}
    nPos = 1 ∧
      nNeg = 1 ∧
      1 + max ((nNeg : ℝ) / (nPos : ℝ)) ((nPos : ℝ) / (nNeg : ℝ)) = 2 ∧
      G.quantumChromaticNumber = 2 ∧
      G.chromaticNumber.toNat = 2 := by
  intro G nPos nNeg
  have hthree : G.HasThreeEigenvalues 2 0 (-2) := SimpleGraph.hasThreeEigenvalues_cycleGraph_four
  have hm0 : G.eigenvalueMultiplicity 0 = 2 :=
    SimpleGraph.eigenvalueMultiplicity_cycleGraph_four_zero
  have hm2 : G.eigenvalueMultiplicity (-2) = 1 :=
    SimpleGraph.eigenvalueMultiplicity_cycleGraph_four_neg_two
  have hnPos : nPos = 1 := by
    dsimp [nPos]
    rw [card_filter_adjEigenvalues_of_hasThreeEigenvalues hthree (fun x ↦ 0 < x), hm0, hm2]
    norm_num
  have hnNeg : nNeg = 1 := by
    dsimp [nNeg]
    rw [card_filter_adjEigenvalues_of_hasThreeEigenvalues hthree (fun x ↦ x < 0), hm0, hm2]
    norm_num
  have hcol2 : G.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    revert u v huv
    decide
  have hchi_le : G.chromaticNumber.toNat ≤ 2 :=
    ENat.toNat_le_of_le_natCast hcol2.chromaticNumber_le
  have hq : G.quantumChromaticNumber = 2 := SimpleGraph.quantumChromaticNumber_cycleGraph_four
  have hq_le : G.quantumChromaticNumber ≤ G.chromaticNumber.toNat :=
    G.quantumChromaticNumber_le_chromaticNumber_toNat
  refine ⟨hnPos, hnNeg, ?_, hq, by omega⟩
  rw [hnPos, hnNeg]
  norm_num

private lemma card_commonNeighbors_gp_five_two (u v : ZMod 5 ⊕ ZMod 5) :
    Fintype.card ((SimpleGraph.generalizedPetersenGraph 5 2).commonNeighbors u v) =
      #{w : ZMod 5 ⊕ ZMod 5 |
        (SimpleGraph.generalizedPetersenGraph 5 2).Adj u w ∧
          (SimpleGraph.generalizedPetersenGraph 5 2).Adj v w} := by
  rw [← Set.toFinset_card]
  congr 1
  ext w
  simp [SimpleGraph.mem_commonNeighbors]

private lemma isSRGWith_generalizedPetersenGraph_five_two :
    (SimpleGraph.generalizedPetersenGraph 5 2).IsSRGWith 10 3 0 1 where
  card := by decide
  regular :=
    SimpleGraph.isRegularOfDegree_generalizedPetersenGraph (by decide) (by decide) (by decide)
  of_adj u v huv := by
    rw [card_commonNeighbors_gp_five_two]
    revert u v huv
    decide
  of_not_adj u v hne hnadj := by
    rw [card_commonNeighbors_gp_five_two]
    revert u v hne hnadj
    decide

private lemma sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma hasThreeEigenvalues_generalizedPetersenGraph_five_two :
    (SimpleGraph.generalizedPetersenGraph 5 2).HasThreeEigenvalues 3 1 (-2) := by
  have h := isSRGWith_generalizedPetersenGraph_five_two.hasThreeEigenvalues (by decide) (by decide)
  have hp : SimpleGraph.srgEigPos 3 0 1 = 1 := by
    rw [SimpleGraph.srgEigPos_def, SimpleGraph.srgDiscriminant_def]
    norm_num [sqrt_nine]
  have hn : SimpleGraph.srgEigNeg 3 0 1 = -2 := by
    rw [SimpleGraph.srgEigNeg_def, SimpleGraph.srgDiscriminant_def]
    norm_num [sqrt_nine]
  rwa [hp, hn, Nat.cast_ofNat] at h

private lemma eigenvalueMultiplicity_gp_five_two_one :
    (SimpleGraph.generalizedPetersenGraph 5 2).eigenvalueMultiplicity 1 = 5 := by
  have h := isSRGWith_generalizedPetersenGraph_five_two.eigenvalueMultiplicity_srgEigPos_eq
    (by decide) (by decide)
  have hp : SimpleGraph.srgEigPos 3 0 1 = 1 := by
    rw [SimpleGraph.srgEigPos_def, SimpleGraph.srgDiscriminant_def]
    norm_num [sqrt_nine]
  rw [hp, SimpleGraph.srgDiscriminant_def] at h
  norm_num [sqrt_nine] at h
  exact_mod_cast h

private lemma eigenvalueMultiplicity_gp_five_two_neg_two :
    (SimpleGraph.generalizedPetersenGraph 5 2).eigenvalueMultiplicity (-2) = 4 := by
  have h := isSRGWith_generalizedPetersenGraph_five_two.eigenvalueMultiplicity_srgEigNeg_eq
    (by decide) (by decide)
  have hn : SimpleGraph.srgEigNeg 3 0 1 = -2 := by
    rw [SimpleGraph.srgEigNeg_def, SimpleGraph.srgDiscriminant_def]
    norm_num [sqrt_nine]
  rw [hn, SimpleGraph.srgDiscriminant_def] at h
  norm_num [sqrt_nine] at h
  exact_mod_cast h

/-- **Sharpness and joint non-vacuity witness on the Petersen graph `GP(5, 2)` at `k = 2` with
`p(x) = x^2 + x - 3`**: `GP(5, 2)` is `2`-partially walk-regular with spectrum `{3^1, 1^5, (-2)^4}`,
`∑ i, p(λ_i) = 0`, `polyPosEvalCount = 1`, `polyNegEvalCount = 9`, and the second inertial-type
bound attains exact equality `1 + 9 / 1 = 10 = χ_{2q}(GP(5, 2)) = χ_2(GP(5, 2))`. -/
theorem secondInertial_sharp_generalizedPetersenGraph_five_two :
    let G : SimpleGraph (ZMod 5 ⊕ ZMod 5) := SimpleGraph.generalizedPetersenGraph 5 2
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.X - 3
    G.IsWalkRegularUpTo 2 ∧
      p.natDegree ≤ 2 ∧
      ∑ i : Fin (Fintype.card (ZMod 5 ⊕ ZMod 5)), p.eval (G.adjEigenvalues i) = 0 ∧
      polyPosEvalCount G p = 1 ∧
      polyNegEvalCount G p = 9 ∧
      1 + (polyNegEvalCount G p : ℝ) / (polyPosEvalCount G p : ℝ) = 10 ∧
      G.quantumDistChromaticNumber 2 = 10 ∧
      (G.graphPower 2).chromaticNumber.toNat = 10 := by
  intro G p
  have hthree : G.HasThreeEigenvalues 3 1 (-2) :=
    hasThreeEigenvalues_generalizedPetersenGraph_five_two
  have hm1 : G.eigenvalueMultiplicity 1 = 5 := eigenvalueMultiplicity_gp_five_two_one
  have hm2 : G.eigenvalueMultiplicity (-2) = 4 := eigenvalueMultiplicity_gp_five_two_neg_two
  have hdeg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    refine max_le ((Polynomial.natDegree_add_le _ _).trans ?_) (by simp)
    simp
  have hsum : ∑ i : Fin (Fintype.card (ZMod 5 ⊕ ZMod 5)), p.eval (G.adjEigenvalues i) = 0 := by
    rw [sum_eval_adjEigenvalues_of_hasThreeEigenvalues hthree p, hm1, hm2]
    norm_num [p]
  have hpos : polyPosEvalCount G p = 1 := by
    rw [polyPosEvalCount_def,
      card_filter_adjEigenvalues_of_hasThreeEigenvalues hthree (fun x ↦ 0 < p.eval x), hm1, hm2]
    norm_num [p]
  have hneg : polyNegEvalCount G p = 9 := by
    rw [polyNegEvalCount_def,
      card_filter_adjEigenvalues_of_hasThreeEigenvalues hthree (fun x ↦ p.eval x < 0), hm1, hm2]
    norm_num [p]
  have hratio : 1 + (polyNegEvalCount G p : ℝ) / (polyPosEvalCount G p : ℝ) = 10 := by
    rw [hpos, hneg]
    norm_num
  have hpow_top : G.graphPower 2 = ⊤ := by
    ext u v
    simp only [SimpleGraph.graphPower_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro _
    have hconn := SimpleGraph.connected_generalizedPetersenGraph (n := 5) (k := 2) (by decide)
    have htop : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
    have hle : G.dist u v ≤ 2 :=
      SimpleGraph.diam_generalizedPetersenGraph_five_two ▸ SimpleGraph.dist_le_diam htop
    rw [← ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn u v))]
    exact Nat.cast_le.mpr hle
  have hq : G.quantumDistChromaticNumber 2 = 10 := by
    rw [SimpleGraph.quantumDistChromaticNumber_def, hpow_top,
      SimpleGraph.quantumChromaticNumber_top]
    decide
  have hchi : (G.graphPower 2).chromaticNumber.toNat = 10 := by
    rw [hpow_top, SimpleGraph.chromaticNumber_top, ENat.toNat_natCast]
    decide
  exact ⟨SimpleGraph.isWalkRegularUpTo_generalizedPetersenGraph_five_two 2,
    hdeg, hsum, hpos, hneg, hratio, hq, hchi⟩

end Witnesses

end Papers.arxiv_2503_02367
