module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.InverseTrace
public import Papers.arxiv_2509_24173.SaddleClosedForm
public import Papers.arxiv_2509_24173.SubspaceDecomp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.IsLUB

/-!
# Score Functions, Fisher Information, Degradedness, and Extremal ULDP Mechanisms

This module formalizes the score function, Fisher information bilinear form and Fisher information
matrix, basis invariance of $\mathrm{tr}_{-1}(J_{P, Q})$, statistical degradedness and the Fisher
information data processing inequality, and the Fisher information ratio bound between two interior
simplex distributions from `arXiv:2509.24173v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.scoreVec`, `Papers.arxiv_2509_24173.scoreDir`,
  `Papers.arxiv_2509_24173.hasDerivAt_log_outputMarginal`,
  `Papers.arxiv_2509_24173.sum_outputMarginal_mul_scoreDir`:
  score vector $\eta_{P, Q}(y)$, directional score $\eta_{P, Q; h}(y)$, directional log-likelihood
  derivative identity, and zero-mean score identity.
- `Papers.arxiv_2509_24173.fisherInfo`, `Papers.arxiv_2509_24173.fisherMatrix`,
  `Papers.arxiv_2509_24173.isHermitian_fisherMatrix`,
  `Papers.arxiv_2509_24173.posSemidef_fisherMatrix`,
  `Papers.arxiv_2509_24173.continuousOn_fisherMatrix`,
  `Papers.arxiv_2509_24173.trInv_fisherMatrix_eq_of_orthonormal`,
  `Papers.arxiv_2509_24173.trInv_fisherMatrix_eq_of_onb`:
  Fisher information bilinear form $\mathcal{J}_{P, Q}$ and Fisher information matrix
  $J_{P, Q; \mathcal{B}}$, positive semidefiniteness, continuity in $Q$, and invariance of
  $\mathrm{tr}_{-1}(J_{P, Q; \mathcal{B}})$ across orthonormal bases of $\vec{\Delta}_w$.
- `Papers.arxiv_2509_24173.Degrades`, `Papers.arxiv_2509_24173.fisherInfo_le_of_degrades`,
  `Papers.arxiv_2509_24173.posSemidef_fisherMatrix_sub_of_degrades`,
  `Papers.arxiv_2509_24173.fisherInfo_le_max_ratio`,
  `Papers.arxiv_2509_24173.posSemidef_smul_fisherMatrix_sub`:
  statistical degradedness $Q \sqsupseteq \tilde{Q}$, Fisher information data processing
  inequality, and Loewner domination between interior distributions $P, P' \in \Delta_w^\circ$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section V-A, Definitions 4–5 and Remark 4: `scoreVec`, `scoreDir`,
  `hasDerivAt_log_outputMarginal`,
  `sum_outputMarginal_mul_scoreDir`, `fisherInfo`, `fisherMatrix`, `posSemidef_fisherMatrix`,
  `continuousOn_fisherMatrix`, `trInv_fisherMatrix_eq_of_onb`.
- Section V-A, Definitions 6–7 (lines 525–530) and Appendix C-A, Proposition 15: `Degrades`,
  `fisherInfo_le_of_degrades`,
  `posSemidef_fisherMatrix_sub_of_degrades`, `fisherInfo_le_max_ratio`,
  `posSemidef_smul_fisherMatrix_sub`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Score Function, Fisher Information, and Basis Invariance -/

/-- The score vector $\eta_{P, Q}(y) \in \mathbb{R}^w$ of a mechanism $Q$ at input distribution
$P$ and output $y$, defined coordinatewise by $(\eta_{P, Q}(y))_x = Q(y \mid x) / Q_P(y)$ (equal
to $0$ when $Q_P(y) = 0$). -/
noncomputable def scoreVec {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (y : Y)
    (x : Fin w) : ℝ :=
  Q x y / outputMarginal Q P y

/-- Definitional unfolding of `scoreVec`. -/
lemma scoreVec_def {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (y : Y) :
    scoreVec Q P y = fun x ↦ Q x y / outputMarginal Q P y := by rfl

/-- Coordinate evaluation of `scoreVec`. -/
@[simp, grind =]
lemma scoreVec_apply {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (y : Y)
    (x : Fin w) :
    scoreVec Q P y x = Q x y / outputMarginal Q P y := by rfl

/-- Directional score $\eta_{P, Q; h}(y) = \langle \eta_{P, Q}(y), h \rangle$ of $Q$ at $P$ in
direction $h \in \mathbb{R}^w$. -/
noncomputable def scoreDir {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P h : Fin w → ℝ)
    (y : Y) : ℝ :=
  dotProduct (scoreVec Q P y) h

/-- Definitional unfolding of `scoreDir`. -/
lemma scoreDir_def {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P h : Fin w → ℝ) :
    scoreDir Q P h = fun y ↦ dotProduct (scoreVec Q P y) h := by rfl

/-- Pointwise evaluation of `scoreDir`. -/
@[simp, grind =]
lemma scoreDir_apply {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P h : Fin w → ℝ) (y : Y) :
    scoreDir Q P h y = dotProduct (scoreVec Q P y) h := by rfl

/-- Explicit quotient formula for `scoreDir Q P h y`. -/
lemma scoreDir_eq_sum_div {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P h : Fin w → ℝ) (y : Y) :
    scoreDir Q P h y = (∑ x : Fin w, h x * Q x y) / outputMarginal Q P y := by
  rw [scoreDir_apply, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [scoreVec_apply, div_mul_eq_mul_div, mul_comm]

/-- Linearity of `scoreDir Q P` in addition of directions. -/
lemma scoreDir_add {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P h₁ h₂ : Fin w → ℝ) (y : Y) :
    scoreDir Q P (h₁ + h₂) y = scoreDir Q P h₁ y + scoreDir Q P h₂ y := by
  rw [scoreDir_apply, scoreDir_apply, scoreDir_apply, dotProduct_add]

/-- Linearity of `scoreDir Q P` in scalar multiplication of directions. -/
lemma scoreDir_smul {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (c : ℝ)
    (h : Fin w → ℝ) (y : Y) :
    scoreDir Q P (c • h) y = c * scoreDir Q P h y := by
  rw [scoreDir_apply, scoreDir_apply, dotProduct_smul, smul_eq_mul]

/-- Directional score of a finite linear combination of directions. -/
lemma scoreDir_sum {w : ℕ} {Y ι : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (s : Finset ι)
    (c : ι → ℝ) (B : ι → Fin w → ℝ) (y : Y) :
    scoreDir Q P (∑ i ∈ s, c i • B i) y = ∑ i ∈ s, c i * scoreDir Q P (B i) y := by
  rw [scoreDir_apply, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, ← scoreDir_apply]

/-- Perturbation in a simplex direction stays in the relative interior $\Delta_w^\circ$ for
sufficiently small step size $|\delta| < r$. -/
theorem exists_pos_add_smul_mem_probSimplexInterior {w : ℕ} {P h : Fin w → ℝ}
    (hP : P ∈ probSimplexInterior w) (hh : h ∈ directionSubspace w) :
    ∃ r > 0, ∀ δ : ℝ, |δ| < r → P + δ • h ∈ probSimplexInterior w := by
  rcases mem_probSimplexInterior_iff.mp hP with ⟨hPs, hPpos⟩
  by_cases hw : w = 0
  · subst hw
    refine ⟨1, zero_lt_one, fun δ _ ↦ ?_⟩
    have h0 := (mem_probSimplex_iff.mp hPs).2
    norm_num at h0
  · have hne : (Finset.univ : Finset (Fin w)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hw⟩⟩
    let pmin : ℝ := Finset.univ.inf' hne P
    have hpmin : 0 < pmin := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hPpos x
    let hmax : ℝ := Finset.univ.sup' hne (fun x ↦ |h x|)
    have hhmax_nonneg : 0 ≤ hmax :=
      le_trans (abs_nonneg (h ⟨0, Nat.pos_of_ne_zero hw⟩))
        (Finset.le_sup' (fun x ↦ |h x|) (Finset.mem_univ _))
    refine ⟨pmin / (hmax + 1), div_pos hpmin (by linarith), fun δ hδ ↦ ?_⟩
    have hcoord_pos : ∀ x : Fin w, 0 < (P + δ • h) x := by
      intro x
      have hPx : pmin ≤ P x := Finset.inf'_le P (Finset.mem_univ x)
      have hhx : |h x| ≤ hmax := Finset.le_sup' (fun i ↦ |h i|) (Finset.mem_univ x)
      have hprod : |δ * h x| < pmin := by
        rw [abs_mul]
        calc
          |δ| * |h x| ≤ |δ| * hmax := mul_le_mul_of_nonneg_left hhx (abs_nonneg δ)
          _ ≤ |δ| * (hmax + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg δ)
          _ < (pmin / (hmax + 1)) * (hmax + 1) := mul_lt_mul_of_pos_right hδ (by linarith)
          _ = pmin := div_mul_cancel₀ pmin (by linarith)
      have hneg := (abs_lt.mp hprod).1
      change 0 < P x + δ * h x
      linarith
    rw [mem_probSimplexInterior_iff, mem_probSimplex_iff]
    refine ⟨⟨fun x ↦ (hcoord_pos x).le, ?_⟩, hcoord_pos⟩
    change ∑ x : Fin w, (P x + δ * h x) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mem_directionSubspace.mp hh,
      mul_zero, add_zero, (mem_probSimplex_iff.mp hPs).2]

/-- Directional log-likelihood derivative: for a mechanism $Q$, $P \in \Delta_w^\circ$,
$y \in \mathrm{supp}(Q)$, and any direction $h \in \mathbb{R}^w$, the map
$\delta \mapsto \log Q_{P + \delta h}(y)$ has derivative $\eta_{P, Q; h}(y)$ at $\delta = 0$. -/
theorem hasDerivAt_log_outputMarginal {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w) (h : Fin w → ℝ)
    {y : Y} (hy : y ∈ mechSupport Q) :
    HasDerivAt (fun δ : ℝ ↦ Real.log (outputMarginal Q (P + δ • h) y))
      (scoreDir Q P h y) 0 := by
  have hpos : 0 < outputMarginal Q P y := outputMarginal_pos_of_mem_mechSupport hQ hP hy
  have hlin : HasDerivAt (fun δ : ℝ ↦ outputMarginal Q (P + δ • h) y)
      (∑ x : Fin w, h x * Q x y) 0 := by
    have heq : (fun δ : ℝ ↦ outputMarginal Q (P + δ • h) y) =
        fun δ : ℝ ↦ ∑ x : Fin w, (P x + δ * h x) * Q x y := by
      ext δ
      simp [outputMarginal_apply]
    rw [heq]
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h x)).const_add (P x)).mul_const (Q x y)
  have h0 : outputMarginal Q (P + (0 : ℝ) • h) y = outputMarginal Q P y := by simp
  have hlog := hlin.log (by rw [h0]; exact hpos.ne')
  rw [h0, ← scoreDir_eq_sum_div] at hlog
  exact hlog

private lemma outputMarginal_mul_scoreDir_eq {w : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (h : Fin w → ℝ) (y : Y) :
    outputMarginal Q P y * scoreDir Q P h y = ∑ x : Fin w, h x * Q x y := by
  classical
  by_cases hy : y ∈ mechSupport Q
  · have hpos := outputMarginal_pos_of_mem_mechSupport hQ hP hy
    rw [scoreDir_eq_sum_div, mul_div_cancel₀ _ hpos.ne']
  · rw [outputMarginal_eq_zero_of_notMem_mechSupport hQ P hy, zero_mul]
    symm
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [eq_zero_of_notMem_mechSupport hQ hy x, mul_zero]

/-- Zero-mean property of the directional score: for a mechanism $Q$, $P \in \Delta_w^\circ$,
and $h \in \vec{\Delta}_w$, $\mathbb{E}_{Y \sim Q_P}[\eta_{P, Q; h}(Y)] = 0$. -/
theorem sum_outputMarginal_mul_scoreDir {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P h : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (hh : h ∈ directionSubspace w) :
    ∑ y : Y, outputMarginal Q P y * scoreDir Q P h y = 0 := by
  simp_rw [outputMarginal_mul_scoreDir_eq hQ hP h]
  rw [Finset.sum_comm]
  calc
    ∑ x : Fin w, ∑ y : Y, h x * Q x y
      = ∑ x : Fin w, h x * ∑ y : Y, Q x y :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x : Fin w, h x := by simp [hQ.sum_eq_one]
    _ = 0 := mem_directionSubspace.mp hh

/-- Fisher information bilinear form
$\mathcal{J}_{P, Q}(h, h') = \sum_{y \in Y} Q_P(y) \eta_{P, Q; h}(y) \eta_{P, Q; h'}(y)$. -/
noncomputable def fisherInfo {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (P h h' : Fin w → ℝ) : ℝ :=
  ∑ y : Y, outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h' y)

/-- Definitional unfolding of `fisherInfo`. -/
lemma fisherInfo_def {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) :
    fisherInfo Q P =
      fun h h' ↦ ∑ y : Y, outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h' y) := by rfl

/-- Evaluation of `fisherInfo`. -/
@[simp, grind =]
lemma fisherInfo_apply {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (P h h' : Fin w → ℝ) :
    fisherInfo Q P h h' =
      ∑ y : Y, outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h' y) := by rfl

/-- Symmetry of Fisher information: $\mathcal{J}_{P, Q}(h, h') = \mathcal{J}_{P, Q}(h', h)$. -/
lemma fisherInfo_comm {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (P h h' : Fin w → ℝ) :
    fisherInfo Q P h h' = fisherInfo Q P h' h := by
  simp only [fisherInfo_apply]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Nonnegativity of $\mathcal{J}_{P, Q}(h, h)$ when $Q$ is a mechanism and $P \in \Delta_w$. -/
lemma fisherInfo_self_nonneg {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (h : Fin w → ℝ) :
    0 ≤ fisherInfo Q P h h := by
  rw [fisherInfo_apply]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  exact mul_nonneg (outputMarginal_nonneg hQ hP y) (mul_self_nonneg _)

/-- On $\vec{\Delta}_w$, Fisher information equals the covariance of the directional scores under
$Y \sim Q_P$ because the directional scores have zero mean. -/
theorem fisherInfo_eq_covariance {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P h h' : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (hh : h ∈ directionSubspace w) (hh' : h' ∈ directionSubspace w) :
    fisherInfo Q P h h' =
      ∑ y : Y, outputMarginal Q P y *
        ((scoreDir Q P h y - ∑ y₁ : Y, outputMarginal Q P y₁ * scoreDir Q P h y₁) *
          (scoreDir Q P h' y - ∑ y₂ : Y, outputMarginal Q P y₂ * scoreDir Q P h' y₂)) := by
  rw [sum_outputMarginal_mul_scoreDir hQ hP hh, sum_outputMarginal_mul_scoreDir hQ hP hh']
  simp [fisherInfo_apply]

/-- Explicit support-sum representation of the diagonal Fisher information: for a mechanism $Q$
and $P \in \Delta_w^\circ$,
$\mathcal{J}_{P, Q}(h, h) = \sum_{y \in \mathrm{supp}(Q)} (\sum_x h_x Q(y \mid x))^2 / Q_P(y)$. -/
theorem fisherInfo_self_eq_sum_support {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) [DecidablePred (· ∈ mechSupport Q)] {P : Fin w → ℝ}
    (hP : P ∈ probSimplexInterior w) (h : Fin w → ℝ) :
    fisherInfo Q P h h =
      ∑ y ∈ Finset.univ.filter (· ∈ mechSupport Q),
        (∑ x : Fin w, h x * Q x y) ^ 2 / outputMarginal Q P y := by
  rw [fisherInfo_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · have hpos := outputMarginal_pos_of_mem_mechSupport hQ hP hy
    rw [scoreDir_eq_sum_div]
    field_simp [hpos.ne']
  · rw [outputMarginal_eq_zero_of_notMem_mechSupport hQ P hy, zero_mul]

/-- Bilinearity of `fisherInfo Q P` over finite linear combinations. -/
lemma fisherInfo_sum_sum {w : ℕ} {Y ι₁ ι₂ : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (P : Fin w → ℝ) (s₁ : Finset ι₁) (s₂ : Finset ι₂) (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ)
    (B₁ : ι₁ → Fin w → ℝ) (B₂ : ι₂ → Fin w → ℝ) :
    fisherInfo Q P (∑ i ∈ s₁, c₁ i • B₁ i) (∑ j ∈ s₂, c₂ j • B₂ j) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, c₁ i * c₂ j * fisherInfo Q P (B₁ i) (B₂ j) := by
  rw [fisherInfo_apply]
  simp_rw [scoreDir_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fisherInfo_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Fisher information matrix $J_{P, Q; \mathcal{B}}$ with respect to an indexed family of
directions $\mathcal{B} : m \to \mathbb{R}^w$, with entries
$(J_{P, Q; \mathcal{B}})_{i, j} = \mathcal{J}_{P, Q}(\mathcal{B}_i, \mathcal{B}_j)$. -/
noncomputable def fisherMatrix {w : ℕ} {Y m : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (B : m → Fin w → ℝ) (P : Fin w → ℝ) : Matrix m m ℝ :=
  Matrix.of (fun i j ↦ fisherInfo Q P (B i) (B j))

/-- Definitional unfolding of `fisherMatrix`. -/
lemma fisherMatrix_def {w : ℕ} {Y m : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (B : m → Fin w → ℝ) (P : Fin w → ℝ) :
    fisherMatrix Q B P = Matrix.of (fun i j ↦ fisherInfo Q P (B i) (B j)) := by rfl

/-- Entrywise evaluation of `fisherMatrix`. -/
@[simp, grind =]
lemma fisherMatrix_apply {w : ℕ} {Y m : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (B : m → Fin w → ℝ) (P : Fin w → ℝ) (i j : m) :
    fisherMatrix Q B P i j = fisherInfo Q P (B i) (B j) := by rfl

/-- Quadratic form identity for `fisherMatrix`:
$c^T J_{P, Q; \mathcal{B}} c =
\mathcal{J}_{P, Q}(\sum_i c_i \mathcal{B}_i, \sum_i c_i \mathcal{B}_i)$. -/
lemma dotProduct_mulVec_fisherMatrix {w : ℕ} {Y m : Type*} [Fintype Y] [Fintype m]
    (Q : Fin w → Y → ℝ) (B : m → Fin w → ℝ) (P : Fin w → ℝ) (c : m → ℝ) :
    dotProduct c (fisherMatrix Q B P *ᵥ c) =
      fisherInfo Q P (∑ i : m, c i • B i) (∑ i : m, c i • B i) := by
  rw [fisherInfo_sum_sum]
  simp only [dotProduct, Matrix.mulVec, fisherMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Fisher information matrix $J_{P, Q; \mathcal{B}}$ is symmetric (`IsHermitian`). -/
theorem isHermitian_fisherMatrix {w : ℕ} {Y m : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (B : m → Fin w → ℝ) (P : Fin w → ℝ) :
    (fisherMatrix Q B P).IsHermitian := by
  ext i j
  simpa using fisherInfo_comm Q P (B j) (B i)

/-- The Fisher information matrix $J_{P, Q; \mathcal{B}}$ is positive semidefinite whenever $Q$ is
a mechanism and $P \in \Delta_w$. -/
theorem posSemidef_fisherMatrix {w : ℕ} {Y m : Type*} [Fintype Y] [Finite m]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (B : m → Fin w → ℝ) {P : Fin w → ℝ}
    (hP : P ∈ probSimplex w) :
    (fisherMatrix Q B P).PosSemidef := by
  cases nonempty_fintype m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fisherMatrix Q B P, fun c ↦ ?_⟩
  simpa using (dotProduct_mulVec_fisherMatrix Q B P c).symm ▸ fisherInfo_self_nonneg hQ hP _

private lemma abs_scoreDir_le {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (h : Fin w → ℝ) (y : Y) :
    |scoreDir Q P h y| ≤ ∑ x : Fin w, |h x| / P x := by
  rcases mem_probSimplexInterior_iff.mp hP with ⟨hPs, hPpos⟩
  have hscore_le : ∀ x : Fin w, |scoreVec Q P y x| ≤ 1 / P x := by
    intro x
    have hPx : 0 < P x := hPpos x
    have hQx : 0 ≤ Q x y := hQ.nonneg x y
    have hout : 0 ≤ outputMarginal Q P y := outputMarginal_nonneg hQ hPs y
    rw [scoreVec_apply, abs_of_nonneg (div_nonneg hQx hout)]
    by_cases hy0 : outputMarginal Q P y = 0
    · rw [hy0, div_zero]
      exact div_nonneg zero_le_one hPx.le
    · have hy_pos : 0 < outputMarginal Q P y := lt_of_le_of_ne hout (Ne.symm hy0)
      have hterm : P x * Q x y ≤ outputMarginal Q P y := by
        rw [outputMarginal_apply]
        exact Finset.single_le_sum
          (fun x' _ ↦ mul_nonneg ((mem_probSimplex_iff.mp hPs).1 x') (hQ.nonneg x' y))
          (Finset.mem_univ x)
      rw [div_le_div_iff₀ hy_pos hPx, one_mul, mul_comm]
      exact hterm
  rw [scoreDir_apply, dotProduct]
  calc
    |∑ x : Fin w, scoreVec Q P y x * h x|
      ≤ ∑ x : Fin w, |scoreVec Q P y x * h x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin w, |scoreVec Q P y x| * |h x| :=
        Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
    _ ≤ ∑ x : Fin w, (1 / P x) * |h x| :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hscore_le x) (abs_nonneg _)
    _ = ∑ x : Fin w, |h x| / P x :=
        Finset.sum_congr rfl fun x _ ↦ one_div_mul_eq_div (P x) |h x|

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ t, f i a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun a ↦ ∑ i ∈ t, f i a) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of $Q \mapsto \mathcal{J}_{P, Q}(h, h')$ on the set of mechanisms
$\{Q : \mathrm{Fin}\,w \to Y \to \mathbb{R} \mid \mathrm{IsMechanism}\,Q\}$ for fixed
$P \in \Delta_w^\circ$. -/
theorem continuousOn_fisherInfo {w : ℕ} {Y : Type*} [Fintype Y] {P : Fin w → ℝ}
    (hP : P ∈ probSimplexInterior w) (h h' : Fin w → ℝ) :
    ContinuousOn (fun Q : Fin w → Y → ℝ ↦ fisherInfo Q P h h') {Q | IsMechanism Q} := by
  rcases mem_probSimplexInterior_iff.mp hP with ⟨hPs, hPpos⟩
  simp only [fisherInfo_apply]
  refine continuousOn_sum_finset Finset.univ fun y _ ↦ ?_
  intro Q₀ _hQ₀
  have hcont_out : Continuous (fun Q : Fin w → Y → ℝ ↦ outputMarginal Q P y) := by
    simp only [outputMarginal_apply]
    exact continuous_sum_finset Finset.univ fun x _ ↦
      continuous_const.mul ((continuous_apply y).comp (continuous_apply x))
  by_cases hy0 : outputMarginal Q₀ P y = 0
  · rw [ContinuousWithinAt, hy0, zero_mul]
    let M : ℝ := (∑ x : Fin w, |h x| / P x) * (∑ x : Fin w, |h' x| / P x)
    have hupper : Filter.Tendsto (fun Q : Fin w → Y → ℝ ↦ outputMarginal Q P y * M)
        (nhdsWithin Q₀ {Q | IsMechanism Q}) (nhds 0) := by
      have ht : Filter.Tendsto (fun Q : Fin w → Y → ℝ ↦ outputMarginal Q P y * M)
          (nhds Q₀) (nhds (outputMarginal Q₀ P y * M)) :=
        (hcont_out.mul (continuous_const (y := M))).tendsto Q₀
      rw [hy0, zero_mul] at ht
      exact tendsto_nhdsWithin_of_tendsto_nhds ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper)
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun Q hQ ↦ ?_
    have hout_nonneg : 0 ≤ outputMarginal Q P y := outputMarginal_nonneg hQ hPs y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hout_nonneg, abs_mul]
    have hprod_le : |scoreDir Q P h y| * |scoreDir Q P h' y| ≤ M :=
      mul_le_mul (abs_scoreDir_le hQ hP h y) (abs_scoreDir_le hQ hP h' y)
        (abs_nonneg _) (Finset.sum_nonneg fun x _ ↦ div_nonneg (abs_nonneg _) (hPpos x).le)
    exact mul_le_mul_of_nonneg_left hprod_le hout_nonneg
  · have hcont_dir :
        ∀ u : Fin w → ℝ, ContinuousAt (fun Q : Fin w → Y → ℝ ↦ scoreDir Q P u y) Q₀ := by
      intro u
      simp only [scoreDir_eq_sum_div]
      have hnum : Continuous (fun Q : Fin w → Y → ℝ ↦ ∑ x : Fin w, u x * Q x y) :=
        continuous_sum_finset Finset.univ fun x _ ↦
          continuous_const.mul ((continuous_apply y).comp (continuous_apply x))
      exact (hnum.continuousAt).div hcont_out.continuousAt hy0
    exact ((hcont_out.continuousAt.mul ((hcont_dir h).mul (hcont_dir h')))).continuousWithinAt

/-- Continuity of $Q \mapsto J_{P, Q; \mathcal{B}}$ on the set of mechanisms
$\{Q : \mathrm{Fin}\,w \to Y \to \mathbb{R} \mid \mathrm{IsMechanism}\,Q\}$ for fixed
$P \in \Delta_w^\circ$. -/
theorem continuousOn_fisherMatrix {w : ℕ} {Y m : Type*} [Fintype Y] (B : m → Fin w → ℝ)
    {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w) :
    ContinuousOn (fun Q : Fin w → Y → ℝ ↦ fisherMatrix Q B P) {Q | IsMechanism Q} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun i j ↦
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_fisherInfo hP (B i) (B j))

private lemma eq_sum_dotProduct_of_orthonormal {w : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {B : m → Fin w → ℝ} (hcard : Fintype.card m = w - 1)
    (hmem : ∀ i : m, B i ∈ directionSubspace w)
    (horth : ∀ i j : m, dotProduct (B i) (B j) = if i = j then 1 else 0)
    {u : Fin w → ℝ} (hu : u ∈ directionSubspace w) :
    u = ∑ i : m, dotProduct (B i) u • B i := by
  rcases isEmpty_or_nonempty m with hempty | hne
  · have hcard0 : Fintype.card m = 0 := Fintype.card_eq_zero
    have hw1 : w ≤ 1 := by omega
    ext x
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply]
    have hx0 : w = 1 := by
      have hpos : 0 < w := Nat.zero_lt_of_lt x.2
      omega
    subst hx0
    have hsum := mem_directionSubspace.mp hu
    rw [Fin.sum_univ_one] at hsum
    simpa [Subsingleton.elim x 0] using hsum
  · let b : m → toEuclideanSubmodule (directionSubspace w) :=
      fun i ↦ ⟨(WithLp.linearEquiv 2 ℝ (Fin w → ℝ)).symm (B i), ⟨B i, hmem i, rfl⟩⟩
    have hb_orth : Orthonormal ℝ b := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [Submodule.coe_inner, PiLp.inner_apply]
      have hdot := horth i j
      unfold dotProduct at hdot
      rw [← hdot]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hfinrank :
        Fintype.card m = Module.finrank ℝ (toEuclideanSubmodule (directionSubspace w)) := by
      rw [LinearEquiv.finrank_map_eq, finrank_directionSubspace, hcard]
    let bas : Module.Basis m ℝ (toEuclideanSubmodule (directionSubspace w)) :=
      basisOfOrthonormalOfCardEqFinrank hb_orth hfinrank
    let uE : toEuclideanSubmodule (directionSubspace w) :=
      ⟨(WithLp.linearEquiv 2 ℝ (Fin w → ℝ)).symm u, ⟨u, hu, rfl⟩⟩
    have hexp := (bas.sum_repr uE).symm
    have hcoe : (bas : m → toEuclideanSubmodule (directionSubspace w)) = b :=
      coe_basisOfOrthonormalOfCardEqFinrank hb_orth hfinrank
    have hrepr : ∀ j : m, bas.repr uE j = dotProduct (B j) u := by
      intro j
      have hinner : ⟪b j, uE⟫ = ⟪b j, ∑ i : m, bas.repr uE i • bas i⟫ :=
        congrArg (fun v ↦ ⟪b j, v⟫) hexp
      rw [inner_sum] at hinner
      have hrhs : ∑ i : m, ⟪b j, bas.repr uE i • bas i⟫ = bas.repr uE j := by
        calc
          ∑ i : m, ⟪b j, bas.repr uE i • bas i⟫
            = ∑ i : m, bas.repr uE i * ⟪b j, b i⟫ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [inner_smul_right, hcoe]
          _ = ∑ i : m, bas.repr uE i * (if j = i then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [orthonormal_iff_ite.mp hb_orth j i]
          _ = bas.repr uE j := by simp
      rw [hrhs] at hinner
      rw [← hinner, Submodule.coe_inner, PiLp.inner_apply]
      unfold dotProduct
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hx := congrArg (fun v : toEuclideanSubmodule (directionSubspace w) ↦
      (WithLp.linearEquiv 2 ℝ (Fin w → ℝ)) v.1) hexp
    have huE : (WithLp.linearEquiv 2 ℝ (Fin w → ℝ)) uE.1 = u :=
      (WithLp.linearEquiv 2 ℝ (Fin w → ℝ)).apply_symm_apply u
    rw [huE, Submodule.coe_sum, map_sum] at hx
    refine hx.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Submodule.coe_smul, map_smul, hcoe, hrepr i]
    exact congrArg ((dotProduct (B i) u) • ·)
      ((WithLp.linearEquiv 2 ℝ (Fin w → ℝ)).apply_symm_apply (B i))

/-- Invariance of $\mathrm{tr}_{-1}(J_{P, Q; \mathcal{B}})$ between any two orthonormal bases of
$\vec{\Delta}_w$ indexed by finite types $m_1, m_2$ of cardinality $w - 1$. -/
theorem trInv_fisherMatrix_eq_of_orthonormal {w : ℕ} {Y m₁ m₂ : Type*} [Fintype Y]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (Q : Fin w → Y → ℝ) (P : Fin w → ℝ)
    {B₁ : m₁ → Fin w → ℝ} {B₂ : m₂ → Fin w → ℝ}
    (hcard₁ : Fintype.card m₁ = w - 1) (hcard₂ : Fintype.card m₂ = w - 1)
    (hmem₁ : ∀ i : m₁, B₁ i ∈ directionSubspace w)
    (horth₁ : ∀ i j : m₁, dotProduct (B₁ i) (B₁ j) = if i = j then 1 else 0)
    (hmem₂ : ∀ i : m₂, B₂ i ∈ directionSubspace w)
    (horth₂ : ∀ i j : m₂, dotProduct (B₂ i) (B₂ j) = if i = j then 1 else 0) :
    trInv (fisherMatrix Q B₁ P) = trInv (fisherMatrix Q B₂ P) := by
  let U : Matrix m₁ m₂ ℝ := Matrix.of (fun i j ↦ dotProduct (B₁ i) (B₂ j))
  have hB₂_exp : ∀ j : m₂, B₂ j = ∑ i : m₁, U i j • B₁ i :=
    fun j ↦ eq_sum_dotProduct_of_orthonormal hcard₁ hmem₁ horth₁ (hmem₂ j)
  have hB₁_exp : ∀ i : m₁, B₁ i = ∑ j : m₂, U i j • B₂ j := by
    intro i
    have hexp := eq_sum_dotProduct_of_orthonormal hcard₂ hmem₂ horth₂ (hmem₁ i)
    refine hexp.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [dotProduct_comm]
    rfl
  have hU1 : Uᵀ * U = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply, ← horth₂ j k]
    conv_rhs => rw [hB₂_exp j, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    rfl
  have hU2 : U * Uᵀ = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply, ← horth₁ i₁ i₂]
    conv_rhs => rw [hB₁_exp i₁, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (B₂ j) (B₁ i₂)]
    rfl
  have hconj : fisherMatrix Q B₂ P = Uᵀ * fisherMatrix Q B₁ P * U := by
    ext j k
    rw [fisherMatrix_apply, hB₂_exp j, hB₂_exp k, fisherInfo_sum_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, fisherMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp [U]
    ring
  rw [hconj, trInv_transpose_mul_mul _ U hU1 hU2]

/-- Basis invariance of $\mathrm{tr}_{-1}(J_{P, Q; \mathcal{B}})$ for any two $(w - 1)$-element
orthonormal bases $\mathcal{B}_1, \mathcal{B}_2 : \mathrm{Fin}(w - 1) \to \mathbb{R}^w$ of
$\vec{\Delta}_w$. -/
theorem trInv_fisherMatrix_eq_of_onb {w : ℕ} {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (P : Fin w → ℝ)
    {B₁ B₂ : Fin (w - 1) → Fin w → ℝ}
    (hmem₁ : ∀ i : Fin (w - 1), B₁ i ∈ directionSubspace w)
    (horth₁ : ∀ i j : Fin (w - 1), dotProduct (B₁ i) (B₁ j) = if i = j then 1 else 0)
    (hmem₂ : ∀ i : Fin (w - 1), B₂ i ∈ directionSubspace w)
    (horth₂ : ∀ i j : Fin (w - 1), dotProduct (B₂ i) (B₂ j) = if i = j then 1 else 0) :
    trInv (fisherMatrix Q B₁ P) = trInv (fisherMatrix Q B₂ P) :=
  trInv_fisherMatrix_eq_of_orthonormal Q P (Fintype.card_fin _) (Fintype.card_fin _)
    hmem₁ horth₁ hmem₂ horth₂

/-! ### Section 2: Degradedness, Fisher Information DPI, and Interior Ratio Bound -/

/-- A mechanism $Q : X \to Y \to \mathbb{R}$ statistically degrades $\tilde{Q} : X \to \tilde{Y}
\to \mathbb{R}$ ($Q \sqsupseteq \tilde{Q}$) if there exists a discrete Markov kernel
$T : Y \to \tilde{Y} \to \mathbb{R}$ (`InformationTheory.IsDiscreteMarkovKernel T`) such that
$\tilde{Q}(\tilde{y} \mid x) = \sum_{y \in Y} Q(y \mid x) T(\tilde{y} \mid y)$ for all
$x, \tilde{y}$ (equivalently, $\tilde{Q} = \mathrm{compKernel}\,Q\,T$). -/
def Degrades {X Y Ytilde : Type*} [Fintype Y] [Fintype Ytilde]
    (Q : X → Y → ℝ) (Qtilde : X → Ytilde → ℝ) : Prop :=
  ∃ T : Y → Ytilde → ℝ, InformationTheory.IsDiscreteMarkovKernel T ∧
    ∀ x ytilde, Qtilde x ytilde = ∑ y : Y, Q x y * T y ytilde

/-- Definitional unfolding of `Degrades`. -/
lemma degrades_def {X Y Ytilde : Type*} [Fintype Y] [Fintype Ytilde]
    (Q : X → Y → ℝ) (Qtilde : X → Ytilde → ℝ) :
    Degrades Q Qtilde =
      (∃ T : Y → Ytilde → ℝ, InformationTheory.IsDiscreteMarkovKernel T ∧
        ∀ x ytilde, Qtilde x ytilde = ∑ y : Y, Q x y * T y ytilde) := by rfl

/-- Characterization of `Degrades` in terms of `InformationTheory.compKernel`. -/
@[simp, grind =]
lemma degrades_iff_compKernel {X Y Ytilde : Type*} [Fintype Y] [Fintype Ytilde]
    {Q : X → Y → ℝ} {Qtilde : X → Ytilde → ℝ} :
    Degrades Q Qtilde ↔
      ∃ T : Y → Ytilde → ℝ, InformationTheory.IsDiscreteMarkovKernel T ∧
        Qtilde = InformationTheory.compKernel Q T := by
  rw [degrades_def]
  refine ⟨fun ⟨T, hT, h⟩ ↦ ⟨T, hT, funext fun x ↦ funext fun yt ↦ ?_⟩,
    fun ⟨T, hT, h⟩ ↦ ⟨T, hT, fun x yt ↦ ?_⟩⟩
  · rw [InformationTheory.compKernel_apply, h x yt]
  · rw [h, InformationTheory.compKernel_apply]

/-- Post-processing a mechanism $Q$ via `Degrades Q Qtilde` yields a valid mechanism `Qtilde`. -/
lemma isMechanism_of_degrades {w : ℕ} {Y Ytilde : Type*} [Fintype Y] [Fintype Ytilde]
    {Q : Fin w → Y → ℝ} {Qtilde : Fin w → Ytilde → ℝ}
    (hQ : IsMechanism Q) (hdeg : Degrades Q Qtilde) :
    IsMechanism Qtilde := by
  rcases hdeg with ⟨T, hT, hQT⟩
  rw [isMechanism_iff]
  refine ⟨fun x yt ↦ ?_, fun x ↦ ?_⟩
  · rw [hQT x yt]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hQ.nonneg x y) (hT.nonneg y yt)
  · simp_rw [hQT x]
    rw [Finset.sum_comm]
    calc
      ∑ y : Y, ∑ yt : Ytilde, Q x y * T y yt
        = ∑ y : Y, Q x y * ∑ yt : Ytilde, T y yt :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y : Y, Q x y := by simp [hT.sum_eq_one]
      _ = 1 := hQ.sum_eq_one x

/-- Fisher information data processing inequality: if $Q$ is a mechanism, $P \in \Delta_w^\circ$,
and $Q$ degrades $\tilde{Q}$, then $\mathcal{J}_{P, \tilde{Q}}(h, h) \le \mathcal{J}_{P, Q}(h, h)$
for every direction $h \in \mathbb{R}^w$. -/
theorem fisherInfo_le_of_degrades {w : ℕ} {Y Ytilde : Type*} [Fintype Y] [Fintype Ytilde]
    {Q : Fin w → Y → ℝ} {Qtilde : Fin w → Ytilde → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (hdeg : Degrades Q Qtilde) (h : Fin w → ℝ) :
    fisherInfo Qtilde P h h ≤ fisherInfo Q P h h := by
  rcases mem_probSimplexInterior_iff.mp hP with ⟨hPs, _hPpos⟩
  have hQt : IsMechanism Qtilde := isMechanism_of_degrades hQ hdeg
  rcases hdeg with ⟨T, hT, hQT⟩
  have hmarg : ∀ yt : Ytilde,
      outputMarginal Qtilde P yt = ∑ y : Y, outputMarginal Q P y * T y yt := by
    intro yt
    simp only [outputMarginal_apply, hQT]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
  have hpoint : ∀ yt : Ytilde,
      outputMarginal Qtilde P yt * (scoreDir Qtilde P h yt * scoreDir Qtilde P h yt) ≤
        ∑ y : Y, T y yt * (outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h y)) := by
    intro yt
    have hnonneg_rhs :
        0 ≤ ∑ y : Y, T y yt * (outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h y)) :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hT.nonneg y yt)
        (mul_nonneg (outputMarginal_nonneg hQ hPs y) (mul_self_nonneg _))
    by_cases hyt0 : outputMarginal Qtilde P yt = 0
    · rw [hyt0, zero_mul]
      exact hnonneg_rhs
    · have hyt_pos : 0 < outputMarginal Qtilde P yt :=
        lt_of_le_of_ne (outputMarginal_nonneg hQt hPs yt) (Ne.symm hyt0)
      have hnum_eq : ∑ x : Fin w, h x * Qtilde x yt =
          ∑ y : Y, Real.sqrt (outputMarginal Q P y * T y yt) *
            (Real.sqrt (outputMarginal Q P y * T y yt) * scoreDir Q P h y) := by
        simp_rw [hQT, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hw_nonneg : 0 ≤ outputMarginal Q P y * T y yt :=
          mul_nonneg (outputMarginal_nonneg hQ hPs y) (hT.nonneg y yt)
        calc
          ∑ x : Fin w, h x * (Q x y * T y yt)
            = (∑ x : Fin w, h x * Q x y) * T y yt := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
          _ = (outputMarginal Q P y * scoreDir Q P h y) * T y yt := by
                rw [outputMarginal_mul_scoreDir_eq hQ hP h y]
          _ = (outputMarginal Q P y * T y yt) * scoreDir Q P h y := by ring
          _ = Real.sqrt (outputMarginal Q P y * T y yt) *
                (Real.sqrt (outputMarginal Q P y * T y yt) * scoreDir Q P h y) := by
                rw [← mul_assoc, Real.mul_self_sqrt hw_nonneg]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun y : Y ↦ Real.sqrt (outputMarginal Q P y * T y yt))
        (fun y : Y ↦ Real.sqrt (outputMarginal Q P y * T y yt) * scoreDir Q P h y)
      rw [← hnum_eq] at hcs
      have hsq1 : ∑ y : Y, Real.sqrt (outputMarginal Q P y * T y yt) ^ 2 =
          outputMarginal Qtilde P yt := by
        rw [hmarg yt]
        refine Finset.sum_congr rfl fun y _ ↦
          Real.sq_sqrt (mul_nonneg (outputMarginal_nonneg hQ hPs y) (hT.nonneg y yt))
      have hsq2 : ∑ y : Y,
            (Real.sqrt (outputMarginal Q P y * T y yt) * scoreDir Q P h y) ^ 2 =
          ∑ y : Y, T y yt * (outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h y)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_pow,
          Real.sq_sqrt (mul_nonneg (outputMarginal_nonneg hQ hPs y) (hT.nonneg y yt)), sq]
        ring
      rw [hsq1, hsq2] at hcs
      have hlhs_eq :
          outputMarginal Qtilde P yt * (scoreDir Qtilde P h yt * scoreDir Qtilde P h yt) =
            (∑ x : Fin w, h x * Qtilde x yt) ^ 2 / outputMarginal Qtilde P yt := by
        rw [scoreDir_eq_sum_div]
        field_simp [hyt_pos.ne']
      rw [hlhs_eq, div_le_iff₀ hyt_pos, mul_comm]
      exact hcs
  rw [fisherInfo_apply, fisherInfo_apply]
  calc
    ∑ yt : Ytilde,
        outputMarginal Qtilde P yt * (scoreDir Qtilde P h yt * scoreDir Qtilde P h yt)
      ≤ ∑ yt : Ytilde,
          ∑ y : Y, T y yt * (outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h y)) :=
        Finset.sum_le_sum fun yt _ ↦ hpoint yt
    _ = ∑ y : Y,
          (∑ yt : Ytilde, T y yt) *
            (outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h y)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ y : Y, outputMarginal Q P y * (scoreDir Q P h y * scoreDir Q P h y) := by
        simp [hT.sum_eq_one]

/-- Matrix Loewner form of the Fisher information data processing inequality: if $Q$ is a
mechanism, $P \in \Delta_w^\circ$, and $Q$ degrades $\tilde{Q}$, then
$J_{P, Q; \mathcal{B}} - J_{P, \tilde{Q}; \mathcal{B}}$ is positive semidefinite for any family of
directions $\mathcal{B} : m \to \mathbb{R}^w$. -/
theorem posSemidef_fisherMatrix_sub_of_degrades {w : ℕ} {Y Ytilde m : Type*}
    [Fintype Y] [Fintype Ytilde] [Finite m]
    {Q : Fin w → Y → ℝ} {Qtilde : Fin w → Ytilde → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (hdeg : Degrades Q Qtilde) (B : m → Fin w → ℝ) :
    (fisherMatrix Q B P - fisherMatrix Qtilde B P).PosSemidef := by
  cases nonempty_fintype m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_fisherMatrix Q B P).sub (isHermitian_fisherMatrix Qtilde B P), fun c ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_fisherMatrix,
    sub_nonneg]
  exact fisherInfo_le_of_degrades hQ hP hdeg _

/-- Ratio bound between Fisher informations at two interior simplex distributions
$P, P' \in \Delta_w^\circ$: for $w \ge 2$, any mechanism $Q$, and
$r = \max_{x \in [w]} (P_x / P'_x)$,
$\mathcal{J}_{P', Q}(h, h) \le r \mathcal{J}_{P, Q}(h, h)$ for all $h \in \mathbb{R}^w$. -/
theorem fisherInfo_le_max_ratio {w : ℕ} (hw : 2 ≤ w) {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {P P' : Fin w → ℝ}
    (hP : P ∈ probSimplexInterior w) (hP' : P' ∈ probSimplexInterior w)
    (h : Fin w → ℝ) :
    fisherInfo Q P' h h ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun x : Fin w ↦ P x / P' x) * fisherInfo Q P h h := by
  classical
  rcases mem_probSimplexInterior_iff.mp hP with ⟨_hPs, hPpos⟩
  rcases mem_probSimplexInterior_iff.mp hP' with ⟨_hP's, hP'pos⟩
  let hne : (Finset.univ : Finset (Fin w)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let r : ℝ := Finset.univ.sup' hne (fun x : Fin w ↦ P x / P' x)
  have hr_pos : 0 < r := by
    let x₀ : Fin w := ⟨0, by omega⟩
    exact lt_of_lt_of_le (div_pos (hPpos x₀) (hP'pos x₀))
      (Finset.le_sup' (fun x : Fin w ↦ P x / P' x) (Finset.mem_univ x₀))
  have hP_le : ∀ x : Fin w, P x / r ≤ P' x := by
    intro x
    have hx_le : P x / P' x ≤ r := Finset.le_sup' (fun i : Fin w ↦ P i / P' i) (Finset.mem_univ x)
    rw [div_le_iff₀ hr_pos, mul_comm]
    exact (div_le_iff₀ (hP'pos x)).mp hx_le
  have hmarg_ge : ∀ y : Y, outputMarginal Q P y / r ≤ outputMarginal Q P' y := by
    intro y
    rw [outputMarginal_apply, outputMarginal_apply, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hP_le x) (hQ.nonneg x y)
  change fisherInfo Q P' h h ≤ r * fisherInfo Q P h h
  rw [fisherInfo_self_eq_sum_support hQ hP', fisherInfo_self_eq_sum_support hQ hP, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hy_mem : y ∈ mechSupport Q := (Finset.mem_filter.mp hy).2
  have hQP_pos : 0 < outputMarginal Q P y := outputMarginal_pos_of_mem_mechSupport hQ hP hy_mem
  have hQP'_pos : 0 < outputMarginal Q P' y := outputMarginal_pos_of_mem_mechSupport hQ hP' hy_mem
  have hsq_nonneg : 0 ≤ (∑ x : Fin w, h x * Q x y) ^ 2 := sq_nonneg _
  calc
    (∑ x : Fin w, h x * Q x y) ^ 2 / outputMarginal Q P' y
      ≤ (∑ x : Fin w, h x * Q x y) ^ 2 / (outputMarginal Q P y / r) :=
        div_le_div_of_nonneg_left hsq_nonneg (div_pos hQP_pos hr_pos) (hmarg_ge y)
    _ = r * ((∑ x : Fin w, h x * Q x y) ^ 2 / outputMarginal Q P y) := by
        field_simp [hQP_pos.ne', hr_pos.ne']

/-- Matrix Loewner ratio bound between interior simplex distributions: for $w \ge 2$,
$P, P' \in \Delta_w^\circ$, any mechanism $Q$, and $r = \max_{x \in [w]} (P_x / P'_x)$, the matrix
$r J_{P, Q; \mathcal{B}} - J_{P', Q; \mathcal{B}}$ is positive semidefinite. -/
theorem posSemidef_smul_fisherMatrix_sub {w : ℕ} (hw : 2 ≤ w) {Y m : Type*}
    [Fintype Y] [Finite m] {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q)
    {P P' : Fin w → ℝ} (hP : P ∈ probSimplexInterior w) (hP' : P' ∈ probSimplexInterior w)
    (B : m → Fin w → ℝ) :
    (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun x : Fin w ↦ P x / P' x) • fisherMatrix Q B P -
      fisherMatrix Q B P').PosSemidef := by
  cases nonempty_fintype m
  let r : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (fun x : Fin w ↦ P x / P' x)
  change (r • fisherMatrix Q B P - fisherMatrix Q B P').PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsmul_herm : (r • fisherMatrix Q B P).IsHermitian := by
    ext i j
    simpa using congrArg (r * ·) (fisherInfo_comm Q P (B j) (B i))
  refine ⟨hsmul_herm.sub (isHermitian_fisherMatrix Q B P'), fun c ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_mulVec_fisherMatrix, sub_nonneg]
  exact fisherInfo_le_max_ratio hw hQ hP hP' _

end Papers.arxiv_2509_24173
