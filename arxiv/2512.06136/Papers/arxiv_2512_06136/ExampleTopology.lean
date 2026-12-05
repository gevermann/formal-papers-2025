module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2512_06136.Defs
public import Papers.arxiv_2512_06136.NetworkDynamics

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Graph Interconnection Topologies and Illustrative Network Plant and Spectrum

This module formalizes the graph-theoretic interconnection topology families and the plant and
spectral properties of the four-agent illustrative example from Yongzhang Li and M. Kanat
Camlibel, *Data-driven Synchronization for Network Systems with Noiseless Data*
(`arXiv:2512.06136v1`), under standard Lean axioms.

## Main results

1. **General connected graph Laplacians**: for every connected simple graph $G$ on `Fin p`, its
   real Laplacian matrix `G.lapMatrix ℝ` satisfies `IsInterconnectionTopology (G.lapMatrix ℝ) 0`
   (`isInterconnectionTopology_lapMatrix_of_connected`).
2. **Symmetric row-stochastic and asymmetric random-walk Laplacian topologies**: concrete
   instantiations of a symmetric row-stochastic matrix with positive synchronization eigenvalue
   $\mu = 1$ (`exampleRowStochastic`, `isSymm_exampleRowStochastic`,
   `exampleRowStochastic_nonneg`, `sum_exampleRowStochastic`,
   `isInterconnectionTopology_exampleRowStochastic`) and a non-symmetric left random-walk Laplacian
   of the three-vertex path graph (`exampleRandomWalkLaplacian`,
   `not_isSymm_exampleRandomWalkLaplacian`,
   `isInterconnectionTopology_exampleRandomWalkLaplacian`).
3. **Illustrative four-agent plant, paw-graph topology, and spectrum**: the open-loop-unstable
   triple-integrator Jordan plant `(exampleATrue, exampleBTrue)` (`not_isSchurStable_exampleATrue`),
   the four-vertex paw graph `exampleGraph` (`exampleGraph_connected`) whose Laplacian equals
   `exampleC` (`lapMatrix_exampleGraph`, `isInterconnectionTopology_exampleC`), its characteristic
   polynomial (`charpoly_exampleC`), and its non-synchronization spectrum $\{1, 3, 4\}$
   (`spectrum_exampleC_diff_zero`, `exampleEig`, `injective_exampleEig`, `range_exampleEig`).

## Source correspondence

- Common interconnection topology families (`ifacconf.tex`, lines 178–180):
  `isInterconnectionTopology_lapMatrix_of_connected`, `exampleRowStochastic`,
  `isSymm_exampleRowStochastic`, `exampleRowStochastic_nonneg`, `sum_exampleRowStochastic`,
  `isInterconnectionTopology_exampleRowStochastic`, `exampleRandomWalkLaplacian`,
  `not_isSymm_exampleRandomWalkLaplacian`,
  `isInterconnectionTopology_exampleRandomWalkLaplacian`.
- Illustrative true system, four-vertex paw-graph topology, and eigenvalues (`ifacconf.tex`,
  lines 405–431): `exampleATrue`, `not_isSchurStable_exampleATrue`, `exampleBTrue`, `exampleC`,
  `exampleGraph`, `exampleGraph_connected`, `lapMatrix_exampleGraph`,
  `isInterconnectionTopology_exampleC`, `charpoly_exampleC`, `spectrum_exampleC_diff_zero`,
  `exampleEig`, `injective_exampleEig`, `range_exampleEig`.

## Formalization notes

None.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2512_06136

/-! ### Connected Simple Graph Laplacians -/

/-- For every connected simple graph `G` on `Fin p`, its real Laplacian matrix `G.lapMatrix ℝ`
satisfies `IsInterconnectionTopology (G.lapMatrix ℝ) 0`: the all-ones vector lies in its kernel,
`0` has algebraic multiplicity `1`, and all remaining eigenvalues are real and strictly
positive. -/
theorem isInterconnectionTopology_lapMatrix_of_connected {p : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hG : G.Connected) :
    IsInterconnectionTopology (G.lapMatrix ℝ) 0 := by
  classical
  let L : Matrix (Fin p) (Fin p) ℝ := G.lapMatrix ℝ
  have hones_eq : onesVec p = (1 : Fin p → ℝ) := by
    ext i
    simp
  have hmul_ones : L *ᵥ onesVec p = (0 : ℝ) • onesVec p := by
    rw [hones_eq, zero_smul]
    exact G.lapMatrix_mulVec_one_eq_zero ℝ
  have hH : L.IsHermitian := G.isHermitian_lapMatrix ℝ
  have hPSD : L.PosSemidef := G.posSemidef_lapMatrix ℝ
  have hker_eq : L.mulVecLin.ker = (Matrix.toLin' L).ker := by
    ext v
    simp
  have hker_dim : Module.finrank ℝ L.mulVecLin.ker = 1 := by
    rw [hker_eq, ← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
      ← Nat.card_eq_fintype_card]
    exact G.card_connectedComponent_eq_one_iff.mpr hG
  have hrn : L.rank + Module.finrank ℝ L.mulVecLin.ker = p := by
    simpa [Matrix.rank, Module.finrank_fin_fun] using L.mulVecLin.finrank_range_add_finrank_ker
  have hrank_card :
      L.rank = (Finset.univ.filter fun i : Fin p ↦ ¬ hH.eigenvalues i = 0).card := by
    simpa [Fintype.card_subtype, ne_eq] using hH.rank_eq_card_non_zero_eigs
  have hpart :
      (Finset.univ.filter fun i : Fin p ↦ hH.eigenvalues i = 0).card +
        (Finset.univ.filter fun i : Fin p ↦ ¬ hH.eigenvalues i = 0).card = p := by
    simpa using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
        (p := fun i : Fin p ↦ hH.eigenvalues i = 0)
  have hzero_card : (Finset.univ.filter fun i : Fin p ↦ hH.eigenvalues i = 0).card = 1 := by
    omega
  have hmult : L.charpoly.rootMultiplicity 0 = 1 := by
    rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues]
    have hcomp : (RCLike.ofReal : ℝ → ℝ) ∘ hH.eigenvalues = hH.eigenvalues := rfl
    rw [hcomp, Multiset.count_map]
    change (Finset.univ.filter fun i : Fin p ↦ (0 : ℝ) = hH.eigenvalues i).card = 1
    have heq_filter :
        (Finset.univ.filter fun i : Fin p ↦ (0 : ℝ) = hH.eigenvalues i) =
          Finset.univ.filter fun i : Fin p ↦ hH.eigenvalues i = 0 := by
      ext i
      simp [eq_comm]
    rw [heq_filter]
    exact hzero_card
  refine ⟨hmul_ones, hmult, fun z hz hz0 ↦ ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hH.charpoly_eq,
    Polynomial.map_prod, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  have hzi : z = (hH.eigenvalues i : ℂ) := hi
  subst hzi
  have hne : hH.eigenvalues i ≠ 0 := by
    intro h0
    apply hz0
    simp [h0]
  have hnonneg : 0 ≤ hH.eigenvalues i := hPSD.eigenvalues_nonneg i
  have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne hnonneg hne.symm
  exact ⟨Complex.ofReal_im _, by simpa using hpos⟩

/-! ### Private Spectral Helpers for Concrete Topologies -/

private lemma charpoly_eq_of_mul_diagonal {n : ℕ} {M V W : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hVW : V * W = 1) (hMV : M * V = V * Matrix.diagonal d) :
    M.charpoly = ∏ i : Fin n, (X - Polynomial.C (d i)) := by
  have hWV : W * V = 1 := mul_eq_one_comm.mp hVW
  have hsim : W * M * V = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, hMV, ← Matrix.mul_assoc, hWV, Matrix.one_mul]
  calc M.charpoly
      = (V * (W * M)).charpoly := by rw [← Matrix.mul_assoc, hVW, Matrix.one_mul]
    _ = (W * M * V).charpoly := by rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc]
    _ = (Matrix.diagonal d).charpoly := by rw [hsim]
    _ = ∏ i : Fin n, (X - Polynomial.C (d i)) := Matrix.charpoly_diagonal d

private lemma isInterconnectionTopology_fin3_of_charpoly {C : Matrix (Fin 3) (Fin 3) ℝ}
    {μ r₁ r₂ : ℝ} (hones : C *ᵥ onesVec 3 = μ • onesVec 3)
    (hchar : C.charpoly = (X - Polynomial.C μ) * (X - Polynomial.C r₁) * (X - Polynomial.C r₂))
    (hr₁_ne : r₁ ≠ μ) (hr₂_ne : r₂ ≠ μ) (hr₁_pos : 0 < r₁) (hr₂_pos : 0 < r₂) :
    IsInterconnectionTopology C μ := by
  refine ⟨hones, ?_, ?_⟩
  · have hchar' :
        C.charpoly = (X - Polynomial.C μ) * ((X - Polynomial.C r₁) * (X - Polynomial.C r₂)) := by
      rw [hchar, mul_assoc]
    have hne1 : (X - Polynomial.C μ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero μ
    have hne2 : ((X - Polynomial.C r₁) * (X - Polynomial.C r₂) : ℝ[X]) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)
    rw [hchar', Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_eq_zero]
    · simp
    · simp [Polynomial.IsRoot, sub_eq_zero, hr₁_ne.symm, hr₂_ne.symm]
  · intro z hz hzμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hchar] at hz
    simp only [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with (hz_eq | hz_eq) | hz_eq
    · exact absurd hz_eq hzμ
    · subst hz_eq
      exact ⟨Complex.ofReal_im _, by simpa using hr₁_pos⟩
    · subst hz_eq
      exact ⟨Complex.ofReal_im _, by simpa using hr₂_pos⟩

/-! ### Symmetric Row-Stochastic and Asymmetric Random-Walk Laplacian Examples -/

/-- Symmetric row-stochastic interconnection matrix on three agents (the lazy random-walk matrix on
the three-vertex path graph) with simple synchronization eigenvalue $\mu = 1$ and strictly positive
remaining eigenvalues $3 / 4$ and $1 / 4$. -/
noncomputable def exampleRowStochastic : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3 / 4, 1 / 4, 0], ![1 / 4, 1 / 2, 1 / 4], ![0, 1 / 4, 3 / 4]]

/-- Definitional formula for `exampleRowStochastic`. -/
theorem exampleRowStochastic_def :
    exampleRowStochastic =
      Matrix.of ![![3 / 4, 1 / 4, 0], ![1 / 4, 1 / 2, 1 / 4], ![0, 1 / 4, 3 / 4]] := by
  rfl

/-- Entrywise evaluation of `exampleRowStochastic`. -/
@[simp, grind =]
theorem exampleRowStochastic_apply (i j : Fin 3) :
    exampleRowStochastic i j =
      (![![3 / 4, 1 / 4, 0], ![1 / 4, 1 / 2, 1 / 4], ![0, 1 / 4, 3 / 4]] :
        Fin 3 → Fin 3 → ℝ) i j := by
  rfl

/-- `exampleRowStochastic` is symmetric. -/
theorem isSymm_exampleRowStochastic : exampleRowStochastic.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `exampleRowStochastic` is nonnegative. -/
theorem exampleRowStochastic_nonneg (i j : Fin 3) : 0 ≤ exampleRowStochastic i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Every row of `exampleRowStochastic` sums to `1`. -/
theorem sum_exampleRowStochastic (i : Fin 3) : ∑ j : Fin 3, exampleRowStochastic i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `exampleRowStochastic` satisfies `IsInterconnectionTopology` with positive synchronization
eigenvalue $\mu = 1$. -/
theorem isInterconnectionTopology_exampleRowStochastic :
    IsInterconnectionTopology exampleRowStochastic 1 := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 0, -2], ![1, -1, 1]]
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 3, 1 / 3, 1 / 3], ![1 / 2, 0, -1 / 2], ![1 / 6, -1 / 3, 1 / 6]]
  have hVW : V * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hMV : exampleRowStochastic * V = V * Matrix.diagonal ![1, 3 / 4, 1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;> norm_num
  have hchar :
      exampleRowStochastic.charpoly =
        (X - Polynomial.C 1) * (X - Polynomial.C (3 / 4)) * (X - Polynomial.C (1 / 4)) := by
    rw [charpoly_eq_of_mul_diagonal hVW hMV, Fin.prod_univ_three]
    simp [mul_assoc]
  have hones : exampleRowStochastic *ᵥ onesVec 3 = (1 : ℝ) • onesVec 3 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  exact isInterconnectionTopology_fin3_of_charpoly hones hchar
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Left random-walk Laplacian $D^{-1} L$ of the three-vertex path graph $0 - 1 - 2$. -/
noncomputable def exampleRandomWalkLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -1, 0], ![-1 / 2, 1, -1 / 2], ![0, -1, 1]]

/-- Definitional formula for `exampleRandomWalkLaplacian`. -/
theorem exampleRandomWalkLaplacian_def :
    exampleRandomWalkLaplacian =
      Matrix.of ![![1, -1, 0], ![-1 / 2, 1, -1 / 2], ![0, -1, 1]] := by
  rfl

/-- Entrywise evaluation of `exampleRandomWalkLaplacian`. -/
@[simp, grind =]
theorem exampleRandomWalkLaplacian_apply (i j : Fin 3) :
    exampleRandomWalkLaplacian i j =
      (![![1, -1, 0], ![-1 / 2, 1, -1 / 2], ![0, -1, 1]] : Fin 3 → Fin 3 → ℝ) i j := by
  rfl

/-- The left random-walk Laplacian `exampleRandomWalkLaplacian` is not symmetric. -/
theorem not_isSymm_exampleRandomWalkLaplacian : ¬ exampleRandomWalkLaplacian.IsSymm := by
  intro h
  have h01 : exampleRandomWalkLaplacianᵀ 0 1 = exampleRandomWalkLaplacian 0 1 :=
    congrFun (congrFun h.eq 0) 1
  norm_num at h01

/-- The non-symmetric left random-walk Laplacian `exampleRandomWalkLaplacian` satisfies
`IsInterconnectionTopology exampleRandomWalkLaplacian 0` with eigenvalues $\{0, 1, 2\}$. -/
theorem isInterconnectionTopology_exampleRandomWalkLaplacian :
    IsInterconnectionTopology exampleRandomWalkLaplacian 0 := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 0, -1], ![1, -1, 1]]
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 4, 1 / 2, 1 / 4], ![1 / 2, 0, -1 / 2], ![1 / 4, -1 / 2, 1 / 4]]
  have hVW : V * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hMV : exampleRandomWalkLaplacian * V = V * Matrix.diagonal ![0, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;> norm_num
  have hchar :
      exampleRandomWalkLaplacian.charpoly =
        (X - Polynomial.C 0) * (X - Polynomial.C 1) * (X - Polynomial.C 2) := by
    rw [charpoly_eq_of_mul_diagonal hVW hMV, Fin.prod_univ_three]
    simp [mul_assoc]
  have hones : exampleRandomWalkLaplacian *ᵥ onesVec 3 = (0 : ℝ) • onesVec 3 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  exact isInterconnectionTopology_fin3_of_charpoly hones hchar
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Illustrative Example Plant, Four-Vertex Paw Graph, and Spectrum -/

/-- True open-loop state transition matrix $A_{\mathrm{true}} \in \mathbb{R}^{3 \times 3}$ of the
illustrative network example (a $3 \times 3$ Jordan block at eigenvalue $1$). -/
def exampleATrue : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]

/-- Definitional formula for `exampleATrue`. -/
theorem exampleATrue_def :
    exampleATrue = Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] := by
  rfl

/-- Entrywise evaluation of `exampleATrue`. -/
@[simp, grind =]
theorem exampleATrue_apply (i j : Fin 3) :
    exampleATrue i j =
      (![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) i j := by
  rfl

/-- The open-loop plant matrix `exampleATrue` is not Schur stable, as `1` lies in its complex
spectrum. -/
theorem not_isSchurStable_exampleATrue : ¬ exampleATrue.IsSchurStable := by
  intro hschur
  have htri : (exampleATrue.map Complex.ofRealHom).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  have hmem : (1 : ℂ) ∈ spectrum ℂ (exampleATrue.map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_of_isUpperTriangular _ htri, Polynomial.IsRoot.def]
    simp [Fin.prod_univ_three]
  have hlt := isSchurStable_iff_spectrum.mp hschur 1 hmem
  norm_num at hlt

/-- True input matrix $B_{\mathrm{true}} \in \mathbb{R}^{3 \times 2}$ of the illustrative network
example. -/
def exampleBTrue : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![1, 0], ![0, 1]]

/-- Definitional formula for `exampleBTrue`. -/
theorem exampleBTrue_def :
    exampleBTrue = Matrix.of ![![1, 1], ![1, 0], ![0, 1]] := by
  rfl

/-- Entrywise evaluation of `exampleBTrue`. -/
@[simp, grind =]
theorem exampleBTrue_apply (i : Fin 3) (j : Fin 2) :
    exampleBTrue i j = (![![1, 1], ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) i j := by
  rfl

/-- Interconnection matrix $C \in \mathbb{R}^{4 \times 4}$ of the four-agent illustrative network
example. -/
def exampleC : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -1, 0, 0], ![-1, 3, -1, -1], ![0, -1, 2, -1], ![0, -1, -1, 2]]

/-- Definitional formula for `exampleC`. -/
theorem exampleC_def :
    exampleC =
      Matrix.of ![![1, -1, 0, 0], ![-1, 3, -1, -1], ![0, -1, 2, -1], ![0, -1, -1, 2]] := by
  rfl

/-- Entrywise evaluation of `exampleC`. -/
@[simp, grind =]
theorem exampleC_apply (i j : Fin 4) :
    exampleC i j =
      (![![1, -1, 0, 0], ![-1, 3, -1, -1], ![0, -1, 2, -1], ![0, -1, -1, 2]] :
        Fin 4 → Fin 4 → ℝ) i j := by
  rfl

/-- Undirected four-vertex paw graph on `Fin 4` with edge set
$\{\{0, 1\}, \{1, 2\}, \{1, 3\}, \{2, 3\}\}$ representing the illustrative network topology. -/
def exampleGraph : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `exampleGraph`. -/
@[simp, grind =]
theorem exampleGraph_adj_iff (i j : Fin 4) :
    exampleGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  rfl

/-- Decidable adjacency relation on `exampleGraph`. -/
instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (exampleGraph_adj_iff i j)

/-- The four-vertex paw graph `exampleGraph` is connected. -/
theorem exampleGraph_connected : exampleGraph.Connected := by
  refine SimpleGraph.Connected.of_isUniversal (v := 1) fun v hv ↦ ?_
  fin_cases v <;> simp_all

/-- The real graph Laplacian of `exampleGraph` equals `exampleC`. -/
theorem lapMatrix_exampleGraph : exampleGraph.lapMatrix ℝ = exampleC := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      SimpleGraph.degree, SimpleGraph.neighborFinset_def] <;>
    norm_cast

/-- `exampleC` satisfies the standing interconnection topology assumption with $\mu = 0$. -/
theorem isInterconnectionTopology_exampleC : IsInterconnectionTopology exampleC 0 := by
  rw [← lapMatrix_exampleGraph]
  exact isInterconnectionTopology_lapMatrix_of_connected exampleGraph exampleGraph_connected

/-- Exact characteristic polynomial $X (X - 1) (X - 3) (X - 4)$ of `exampleC`. -/
theorem charpoly_exampleC :
    exampleC.charpoly =
      X * (X - Polynomial.C 1) * (X - Polynomial.C 3) * (X - Polynomial.C 4) := by
  let V : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 2, 0, 1], ![1, 0, 0, -3], ![1, -1, 1, 1], ![1, -1, -1, 1]]
  let W : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of
      ![![1 / 4, 1 / 4, 1 / 4, 1 / 4],
        ![1 / 3, 0, -1 / 6, -1 / 6],
        ![0, 0, 1 / 2, -1 / 2],
        ![1 / 12, -1 / 4, 1 / 12, 1 / 12]]
  have hVW : V * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hMV : exampleC * V = V * Matrix.diagonal ![0, 1, 3, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> norm_num
  rw [charpoly_eq_of_mul_diagonal hVW hMV, Fin.prod_univ_four]
  simp [mul_assoc]

/-- The non-synchronization real spectrum $\sigma(C) \setminus \{0\}$ of `exampleC` is
$\{1, 3, 4\}$. -/
theorem spectrum_exampleC_diff_zero :
    spectrum ℝ exampleC \ {0} = ({1, 3, 4} : Set ℝ) := by
  ext r
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
    Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_exampleC, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨((rfl | rfl) | rfl) | rfl, h0⟩
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Indexed enumeration $(\lambda_1, \lambda_2, \lambda_3) = (1, 3, 4)$ of the non-synchronization
eigenvalues of `exampleC`. -/
def exampleEig : Fin 3 → ℝ :=
  ![1, 3, 4]

/-- Definitional formula for `exampleEig`. -/
theorem exampleEig_def : exampleEig = ![1, 3, 4] := by
  rfl

/-- Entrywise evaluation of `exampleEig`. -/
@[simp, grind =]
theorem exampleEig_apply (i : Fin 3) : exampleEig i = (![1, 3, 4] : Fin 3 → ℝ) i := by
  rfl

/-- The eigenvalue enumeration `exampleEig` is injective. -/
theorem injective_exampleEig : Function.Injective exampleEig := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The range of `exampleEig` equals $\sigma(C) \setminus \{0\}$ for `exampleC`. -/
theorem range_exampleEig : Set.range exampleEig = spectrum ℝ exampleC \ {0} := by
  rw [spectrum_exampleC_diff_zero]
  ext r
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

end Papers.arxiv_2512_06136
