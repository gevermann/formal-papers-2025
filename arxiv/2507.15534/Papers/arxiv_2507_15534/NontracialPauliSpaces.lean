module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15534.CanonLineStabilizers

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Classification of Nontracial $q$-Adjusted Pauli Spaces in $\mathbb{C}^4$

Classification of one-dimensional subspaces (lines) and two-dimensional subspaces (planes not
orthogonal to $e_1$) in `EuclideanSpace ℂ (Fin 4)` up to the block-diagonal rotation action
$\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$) of the middle two coordinates, under standard
Lean axioms (`arXiv:2507.15534v2`).

## Main declarations
* `Papers.arxiv_2507_15534.qPauliVec1A`, `Papers.arxiv_2507_15534.qPauliSpace1A`,
  `Papers.arxiv_2507_15534.qPauliVec1B`, `Papers.arxiv_2507_15534.qPauliSpace1B`,
  `Papers.arxiv_2507_15534.qPauliVec1C`, `Papers.arxiv_2507_15534.qPauliSpace1C`,
  `Papers.arxiv_2507_15534.InIndexSetQ1C`: canonical spanning vectors, one-dimensional subspaces,
  and parameter domain $J^{(q,1C)}$ for nontracial one-edge Pauli spaces.
* `Papers.arxiv_2507_15534.classification_of_lines_C4_so2`: mutually exclusive classification and
  parameter uniqueness of all lines in $\mathbb{C}^4$ up to $\mathrm{diag}(1, R, 1)$
  ($R \in \mathrm{SO}(2)$).
* `Papers.arxiv_2507_15534.qPauliVec2Fst`, `Papers.arxiv_2507_15534.qPauliVec2Snd`,
  `Papers.arxiv_2507_15534.qPauliSpace2`, `Papers.arxiv_2507_15534.InIndexSetQ2`: canonical
  orthogonal spanning vectors, planes $V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$, and parameter
  domain $J^{(q,2)}$.
* `Papers.arxiv_2507_15534.qPauliSpace2Diag`, `Papers.arxiv_2507_15534.qPauliVec2DiagOff`,
  `Papers.arxiv_2507_15534.qPauliSpace2DiagOff`, `Papers.arxiv_2507_15534.InIndexSetQ2DiagOff`,
  `Papers.arxiv_2507_15534.not_exists_qPauliSpace2_for_qPauliSpace2Diag`: planes containing $e_4$
  and counterexample showing $\mathrm{span}\{e_1, e_4\}$ lies outside the
  $V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$ orbits.
* `Papers.arxiv_2507_15534.classification_of_planes_C4_so2_nondeg`,
  `Papers.arxiv_2507_15534.classification_of_planes_C4_so2_complete`: classification of
  non-degenerate planes ($e_4 \notin V$) and complete trichotomy of all planes $V \not\perp e_1$ in
  $\mathbb{C}^4$ up to $\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$).

## Source correspondence
* `\label{ntg::lemma:Pauli_spaces_for_qgraphs_with_one_edge_on_M2,psi_q}`,
  `\label{tra::eq:J^(1,qC)}`
  (`Chapter/7_nontracial_1edge.tex`):
  `qPauliSpace1A`, `qPauliSpace1B`, `qPauliSpace1C`, `InIndexSetQ1C`,
  `qPauliSpace1B_eq_iff`, `qPauliSpace1C_orbit_eq_iff`, `classification_of_lines_C4_so2`.
* `\label{ntg::lemma:2edges_plane_classification}`, `\label{8::eq:J^(q,2)}`
  (`Chapter/8_nontracial_2edges.tex`):
  `qPauliSpace2`, `InIndexSetQ2`, `qPauliSpace2_orbit_eq_iff`,
  `classification_of_planes_C4_so2_nondeg`, `classification_of_planes_C4_so2_complete`.

## Formalization Notes
* In `arXiv:2507.15534v2`, `\label{ntg::lemma:2edges_plane_classification}`
  (`Chapter/8_nontracial_2edges.tex`, lines 8–41), the proof step normalizing a nonzero vector
  $v = (0, v_1, v_2, v_3)^t \in V \cap e_1^\perp$ via an $\mathrm{SO}(2)$ rotation of $(v_1, v_2)$
  implicitly assumes $(v_1, v_2) \neq (0, 0)$, i.e., $e_4 = (0, 0, 0, 1)^t \notin V$. When
  $e_4 \in V$ (for instance $V = \mathrm{span}\{e_1, e_4\}$, formalized as `qPauliSpace2Diag`),
  $\mathrm{diag}(1, R, 1) V$ contains no vector with middle-first coordinate $1$, so it cannot
  equal $V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$ (`not_exists_qPauliSpace2_for_qPauliSpace2Diag`).
  Both the non-degenerate classification under $e_4 \notin V$
  (`classification_of_planes_C4_so2_nondeg`) and the complete repaired classification of all planes
  $V \not\perp e_1$ (`classification_of_planes_C4_so2_complete`) are proved here.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2507_15534

/-! ### 1. Shared Orbit, Stabilizer, and Dimension Helpers in `ℂ⁴` -/

section SharedHelpers

private lemma map_blockDiag1SO21_map (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) :
    (U.map (blockDiag1SO21 R₂).toLinearMap).map (blockDiag1SO21 R₁).toLinearMap =
      U.map (blockDiag1SO21 (R₁ * R₂)).toLinearMap := by
  rw [← Submodule.map_comp]
  congr 1; ext u; simp [blockDiag1SO21_mul]

private lemma map_blockDiag1SO21_eq_iff (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (U W : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) :
    U.map (blockDiag1SO21 R).toLinearMap = W ↔
      W.map (blockDiag1SO21 R⁻¹).toLinearMap = U := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, map_blockDiag1SO21_map, inv_mul_cancel, blockDiag1SO21_one]; exact Submodule.map_id U
  · rw [← h, map_blockDiag1SO21_map, mul_inv_cancel, blockDiag1SO21_one]; exact Submodule.map_id W

private lemma orbit_eq_of_common_source {V W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    {R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ}
    (h₁ : V.map (blockDiag1SO21 R₁).toLinearMap = W₁)
    (h₂ : V.map (blockDiag1SO21 R₂).toLinearMap = W₂) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      W₁.map (blockDiag1SO21 R).toLinearMap = W₂ :=
  ⟨R₂ * R₁⁻¹, by rw [← map_blockDiag1SO21_map, (map_blockDiag1SO21_eq_iff R₁ V W₁).mp h₁, h₂]⟩

private lemma mem_map_blockDiag1SO21_iff (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) (x : EuclideanSpace ℂ (Fin 4)) :
    x ∈ U.map (blockDiag1SO21 R).toLinearMap ↔ blockDiag1SO21 R⁻¹ x ∈ U := by
  rw [Submodule.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨blockDiag1SO21 R⁻¹ x, hx, ?_⟩⟩
  · have hsymm : blockDiag1SO21 R⁻¹ x = y := by
      rw [← blockDiag1SO21_symm, LinearIsometryEquiv.symm_apply_eq]; exact hyx.symm
    rwa [hsymm]
  · change blockDiag1SO21 R (blockDiag1SO21 R⁻¹ x) = x
    rw [← blockDiag1SO21_symm]
    exact (blockDiag1SO21 R).apply_symm_apply x

private lemma finrank_span_pair_of_li {u v : EuclideanSpace ℂ (Fin 4)}
    (hli : LinearIndependent ℂ ![u, v]) :
    Module.finrank ℂ (Submodule.span ℂ {u, v}) = 2 := by
  have hrange : Set.range ![u, v] = {u, v} := by simp [Matrix.range_cons, Set.pair_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_span_singleton_of_finrank_one
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))} (hV : Module.finrank ℂ V = 1) :
    ∃ v : EuclideanSpace ℂ (Fin 4), v ≠ 0 ∧ V = Submodule.span ℂ {v} := by
  obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_all⟩ := (finrank_eq_one_iff' (K := ℂ) (V := V)).mp hV
  refine ⟨v, fun h0 ↦ hv_ne (Subtype.ext h0),
    le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))⟩
  obtain ⟨c, hc⟩ := hv_all ⟨w, hw⟩
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

private def so2StabBoundary (β : ℝ) (hβ : β = 1 ∨ β = -1) (c : ℂ) (hc : ‖c‖ = 1) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![c.re, -β * c.im], ![β * c.im, c.re]], by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    have hcsq : c.re ^ 2 + c.im ^ 2 = 1 := by
      have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc, one_pow]
      simpa [Complex.normSq_apply, sq] using hn
    have hβsq : β ^ 2 = 1 := by rcases hβ with rfl | rfl <;> norm_num
    refine ⟨rfl, by simp, ?_⟩
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith⟩

private lemma smul_so2StabBoundary_c2CanonVec {β : ℝ} (hβ : β = 1 ∨ β = -1) {c : ℂ}
    (hc : ‖c‖ = 1) :
    c • soActLinearIsometryEquiv (so2StabBoundary β hβ c hc) (c2CanonVec β) = c2CanonVec β := by
  have hβ_mem : β ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hβ with rfl | rfl <;> rw [Set.mem_Icc] <;> norm_num
  have hcsq : c.re ^ 2 + c.im ^ 2 = 1 := by
    have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc, one_pow]
    simpa [Complex.normSq_apply, sq] using hn
  have hcreim : c = ↑c.re + Complex.I * ↑c.im := by rw [mul_comm Complex.I, Complex.re_add_im]
  exact (smul_so2_c2CanonVec_eq_iff hβ_mem hβ_mem c (so2StabBoundary β hβ c hc)).mpr
    ⟨rfl, Or.inl ⟨hβ, c.re, c.im, hcsq, hcreim, rfl⟩⟩

private def so2Sign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨ε • (1 : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; rcases hε with rfl | rfl <;> simp⟩

private lemma soAct_so2Sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : EuclideanSpace ℂ (Fin 2)) :
    soActLinearIsometryEquiv (so2Sign ε hε) u = (ε : ℂ) • u := by
  ext i; rw [soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two]; fin_cases i <;> simp [so2Sign]

end SharedHelpers

/-! ### 2. Classification of Lines in `ℂ⁴` up to `diag(1, R, 1)` (`R ∈ SO(2)`) -/

section OneEdgePauliSpaces

/-- Canonical basis vector $e_1 = (1, 0, 0, 0)^t \in \mathbb{C}^4$ spanning $V^{(q,1A)}$. -/
def qPauliVec1A : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]

/-- Definitional formula for `qPauliVec1A`. -/
theorem qPauliVec1A_def : qPauliVec1A = WithLp.toLp 2 ![1, 0, 0, 0] := by rfl

@[simp, grind =] theorem qPauliVec1A_zero : qPauliVec1A 0 = 1 := by rfl
@[simp, grind =] theorem qPauliVec1A_one : qPauliVec1A 1 = 0 := by rfl
@[simp, grind =] theorem qPauliVec1A_two : qPauliVec1A 2 = 0 := by rfl
@[simp, grind =] theorem qPauliVec1A_three : qPauliVec1A 3 = 0 := by rfl

/-- `qPauliVec1A` is nonzero. -/
@[simp]
theorem qPauliVec1A_ne_zero : qPauliVec1A ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) h

/-- Inner product with `qPauliVec1A` extracts coordinate `0`. -/
@[simp, grind =]
theorem inner_qPauliVec1A_right (u : EuclideanSpace ℂ (Fin 4)) : ⟪qPauliVec1A, u⟫_ℂ = u 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp

/-- Every block rotation `blockDiag1SO21 R` fixes `qPauliVec1A`. -/
@[simp, grind =]
theorem blockDiag1SO21_qPauliVec1A (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    blockDiag1SO21 R qPauliVec1A = qPauliVec1A := by ext i; fin_cases i <;> simp

/-- Canonical one-dimensional subspace $V^{(q,1A)} = \mathrm{span}\{e_1\} \le \mathbb{C}^4$. -/
def qPauliSpace1A : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := Submodule.span ℂ {qPauliVec1A}

/-- Definitional formula for `qPauliSpace1A`. -/
theorem qPauliSpace1A_def : qPauliSpace1A = Submodule.span ℂ {qPauliVec1A} := by rfl

/-- Coordinate characterization of membership in `qPauliSpace1A`. -/
@[simp, grind =]
theorem mem_qPauliSpace1A_iff (u : EuclideanSpace ℂ (Fin 4)) :
    u ∈ qPauliSpace1A ↔ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 := by
  rw [qPauliSpace1A_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun ⟨h1, h2, h3⟩ ↦ ⟨u 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h1, h2, h3]

/-- `qPauliSpace1A` has complex dimension `1`. -/
@[simp]
theorem finrank_qPauliSpace1A : Module.finrank ℂ qPauliSpace1A = 1 := by
  rw [qPauliSpace1A_def]; exact finrank_span_singleton qPauliVec1A_ne_zero

/-- Every block rotation `blockDiag1SO21 R` fixes `qPauliSpace1A`. -/
@[simp, grind =]
theorem map_blockDiag1SO21_qPauliSpace1A (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    qPauliSpace1A.map (blockDiag1SO21 R).toLinearMap = qPauliSpace1A := by
  rw [qPauliSpace1A_def, Submodule.map_span, Set.image_singleton]; simp

/-- Canonical vector $(\alpha, 0, 0, 1)^t \in \mathbb{C}^4$ spanning $V^{(q,1B)}_\alpha$. -/
def qPauliVec1B (α : ℂ) : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![α, 0, 0, 1]

/-- Definitional formula for `qPauliVec1B`. -/
theorem qPauliVec1B_def (α : ℂ) : qPauliVec1B α = WithLp.toLp 2 ![α, 0, 0, 1] := by rfl

@[simp, grind =] theorem qPauliVec1B_zero (α : ℂ) : qPauliVec1B α 0 = α := by rfl
@[simp, grind =] theorem qPauliVec1B_one (α : ℂ) : qPauliVec1B α 1 = 0 := by rfl
@[simp, grind =] theorem qPauliVec1B_two (α : ℂ) : qPauliVec1B α 2 = 0 := by rfl
@[simp, grind =] theorem qPauliVec1B_three (α : ℂ) : qPauliVec1B α 3 = 1 := by rfl

/-- `qPauliVec1B α` is nonzero for every $\alpha \in \mathbb{C}$. -/
@[simp]
theorem qPauliVec1B_ne_zero (α : ℂ) : qPauliVec1B α ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 3) h

/-- Every block rotation `blockDiag1SO21 R` fixes `qPauliVec1B α`. -/
@[simp, grind =]
theorem blockDiag1SO21_qPauliVec1B (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (α : ℂ) :
    blockDiag1SO21 R (qPauliVec1B α) = qPauliVec1B α := by ext i; fin_cases i <;> simp

/-- Canonical one-dimensional subspace $V^{(q,1B)}_\alpha = \mathrm{span}\{(\alpha, 0, 0, 1)^t\} \le
\mathbb{C}^4$. -/
def qPauliSpace1B (α : ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {qPauliVec1B α}

/-- Definitional formula for `qPauliSpace1B`. -/
theorem qPauliSpace1B_def (α : ℂ) : qPauliSpace1B α = Submodule.span ℂ {qPauliVec1B α} := by rfl

/-- Coordinate characterization of membership in `qPauliSpace1B α`. -/
@[simp, grind =]
theorem mem_qPauliSpace1B_iff (α : ℂ) (u : EuclideanSpace ℂ (Fin 4)) :
    u ∈ qPauliSpace1B α ↔ u 0 = α * u 3 ∧ u 1 = 0 ∧ u 2 = 0 := by
  rw [qPauliSpace1B_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp [mul_comm], fun ⟨h0, h1, h2⟩ ↦ ⟨u 3, ?_⟩⟩
  ext i; fin_cases i <;> simp [h0, h1, h2, mul_comm]

/-- `qPauliSpace1B α` has complex dimension `1`. -/
@[simp]
theorem finrank_qPauliSpace1B (α : ℂ) : Module.finrank ℂ (qPauliSpace1B α) = 1 := by
  rw [qPauliSpace1B_def]; exact finrank_span_singleton (qPauliVec1B_ne_zero α)

/-- Every block rotation `blockDiag1SO21 R` fixes `qPauliSpace1B α`. -/
@[simp, grind =]
theorem map_blockDiag1SO21_qPauliSpace1B (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (α : ℂ) :
    (qPauliSpace1B α).map (blockDiag1SO21 R).toLinearMap = qPauliSpace1B α := by
  rw [qPauliSpace1B_def, Submodule.map_span, Set.image_singleton]; simp

/-- Canonical vector $(\alpha, 1, i\beta, \gamma)^t \in \mathbb{C}^4$ spanning
$V^{(q,1C)}_{\alpha,\beta,\gamma}$. -/
def qPauliVec1C (α : ℂ) (β : ℝ) (γ : ℂ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![α, 1, Complex.I * β, γ]

/-- Definitional formula for `qPauliVec1C`. -/
theorem qPauliVec1C_def (α : ℂ) (β : ℝ) (γ : ℂ) :
    qPauliVec1C α β γ = WithLp.toLp 2 ![α, 1, Complex.I * β, γ] := by rfl

@[simp, grind =] theorem qPauliVec1C_zero (α : ℂ) (β : ℝ) (γ : ℂ) : qPauliVec1C α β γ 0 = α := by
  rfl
@[simp, grind =] theorem qPauliVec1C_one (α : ℂ) (β : ℝ) (γ : ℂ) : qPauliVec1C α β γ 1 = 1 := by
  rfl
@[simp, grind =] theorem qPauliVec1C_two (α : ℂ) (β : ℝ) (γ : ℂ) :
    qPauliVec1C α β γ 2 = Complex.I * β := by rfl
@[simp, grind =] theorem qPauliVec1C_three (α : ℂ) (β : ℝ) (γ : ℂ) : qPauliVec1C α β γ 3 = γ := by
  rfl

/-- `qPauliVec1C α β γ` is nonzero for all $\alpha, \gamma \in \mathbb{C}$ and $\beta \in
\mathbb{R}$. -/
@[simp]
theorem qPauliVec1C_ne_zero (α : ℂ) (β : ℝ) (γ : ℂ) : qPauliVec1C α β γ ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 1) h

/-- Canonical one-dimensional subspace
$V^{(q,1C)}_{\alpha,\beta,\gamma} = \mathrm{span}\{(\alpha, 1, i\beta, \gamma)^t\} \le
\mathbb{C}^4$. -/
def qPauliSpace1C (α : ℂ) (β : ℝ) (γ : ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {qPauliVec1C α β γ}

/-- Definitional formula for `qPauliSpace1C`. -/
theorem qPauliSpace1C_def (α : ℂ) (β : ℝ) (γ : ℂ) :
    qPauliSpace1C α β γ = Submodule.span ℂ {qPauliVec1C α β γ} := by rfl

/-- Coordinate characterization of membership in `qPauliSpace1C α β γ`. -/
@[simp, grind =]
theorem mem_qPauliSpace1C_iff (α : ℂ) (β : ℝ) (γ : ℂ) (u : EuclideanSpace ℂ (Fin 4)) :
    u ∈ qPauliSpace1C α β γ ↔
      u 0 = α * u 1 ∧ u 2 = Complex.I * β * u 1 ∧ u 3 = γ * u 1 := by
  rw [qPauliSpace1C_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp [mul_comm], fun ⟨h0, h2, h3⟩ ↦ ⟨u 1, ?_⟩⟩
  ext i; fin_cases i <;> simp [h0, h2, h3, mul_comm]

/-- `qPauliSpace1C α β γ` has complex dimension `1`. -/
@[simp]
theorem finrank_qPauliSpace1C (α : ℂ) (β : ℝ) (γ : ℂ) :
    Module.finrank ℂ (qPauliSpace1C α β γ) = 1 := by
  rw [qPauliSpace1C_def]; exact finrank_span_singleton (qPauliVec1C_ne_zero α β γ)

/-- Canonical parameter domain $J^{(q,1C)}$ for nontracial one-edge Pauli spaces of family (C),
normalizing complex phases at $\beta = \pm 1$ and signs on $\beta \in (-1, 1)$. -/
def InIndexSetQ1C (α : ℂ) (β : ℝ) (γ : ℂ) : Prop :=
  β ∈ Set.Icc (-1 : ℝ) 1 ∧
    ((β = 1 ∨ β = -1) ∧ α ≠ 0 → IsPosRealComplex α) ∧
    ((β = 1 ∨ β = -1) ∧ α = 0 → IsNonnegRealComplex γ) ∧
    (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ α ≠ 0 → InArgHalfPlane α) ∧
    (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ α = 0 → InArgHalfPlane γ)

/-- Definitional formula for `InIndexSetQ1C`. -/
theorem inIndexSetQ1C_def (α : ℂ) (β : ℝ) (γ : ℂ) :
    InIndexSetQ1C α β γ ↔
      β ∈ Set.Icc (-1 : ℝ) 1 ∧
        ((β = 1 ∨ β = -1) ∧ α ≠ 0 → IsPosRealComplex α) ∧
        ((β = 1 ∨ β = -1) ∧ α = 0 → IsNonnegRealComplex γ) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ α ≠ 0 → InArgHalfPlane α) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ α = 0 → InArgHalfPlane γ) := by rfl

/-- Unfolding characterization of `InIndexSetQ1C`. -/
@[simp, grind =]
theorem inIndexSetQ1C_iff (α : ℂ) (β : ℝ) (γ : ℂ) :
    InIndexSetQ1C α β γ ↔
      β ∈ Set.Icc (-1 : ℝ) 1 ∧
        ((β = 1 ∨ β = -1) ∧ α ≠ 0 → IsPosRealComplex α) ∧
        ((β = 1 ∨ β = -1) ∧ α = 0 → IsNonnegRealComplex γ) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ α ≠ 0 → InArgHalfPlane α) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ α = 0 → InArgHalfPlane γ) :=
  inIndexSetQ1C_def α β γ

/-- `qPauliSpace1A` and `qPauliSpace1B α` are distinct one-dimensional subspaces. -/
theorem qPauliSpace1A_ne_qPauliSpace1B (α : ℂ) : qPauliSpace1A ≠ qPauliSpace1B α := fun h ↦ by
  have hmem : qPauliVec1B α ∈ qPauliSpace1A := by
    rw [h, qPauliSpace1B_def]; exact Submodule.subset_span rfl
  simp at hmem

/-- No $\mathrm{diag}(1, R, 1)$-image of `qPauliSpace1C α β γ` equals `qPauliSpace1A`. -/
theorem map_qPauliSpace1C_ne_qPauliSpace1A (α : ℂ) (β : ℝ) (γ : ℂ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (qPauliSpace1C α β γ).map (blockDiag1SO21 R).toLinearMap ≠ qPauliSpace1A := fun h ↦ by
  have hinv := (map_blockDiag1SO21_eq_iff R (qPauliSpace1C α β γ) qPauliSpace1A).mp h
  rw [map_blockDiag1SO21_qPauliSpace1A] at hinv
  have hmem : qPauliVec1C α β γ ∈ qPauliSpace1A := by
    rw [hinv, qPauliSpace1C_def]; exact Submodule.subset_span rfl
  simp at hmem

/-- No $\mathrm{diag}(1, R, 1)$-image of `qPauliSpace1C α' β γ` equals `qPauliSpace1B α`. -/
theorem map_qPauliSpace1C_ne_qPauliSpace1B (α α' : ℂ) (β : ℝ) (γ : ℂ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (qPauliSpace1C α' β γ).map (blockDiag1SO21 R).toLinearMap ≠ qPauliSpace1B α := fun h ↦ by
  have hinv := (map_blockDiag1SO21_eq_iff R (qPauliSpace1C α' β γ) (qPauliSpace1B α)).mp h
  rw [map_blockDiag1SO21_qPauliSpace1B] at hinv
  have hmem : qPauliVec1C α' β γ ∈ qPauliSpace1B α := by
    rw [hinv, qPauliSpace1C_def]; exact Submodule.subset_span rfl
  simp at hmem

/-- Parameter injectivity of the family `qPauliSpace1B`. -/
@[simp, grind =]
theorem qPauliSpace1B_eq_iff (α α' : ℂ) : qPauliSpace1B α = qPauliSpace1B α' ↔ α = α' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : qPauliVec1B α ∈ qPauliSpace1B α' := by
    rw [← h, qPauliSpace1B_def]; exact Submodule.subset_span rfl
  simpa using (mem_qPauliSpace1B_iff α' (qPauliVec1B α)).mp hmem

/-- Orbit parameter uniqueness within family (B) under `blockDiag1SO21 R`. -/
@[grind =]
theorem qPauliSpace1B_orbit_eq_iff (α α' : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (qPauliSpace1B α).map (blockDiag1SO21 R).toLinearMap = qPauliSpace1B α' ↔ α = α' := by
  rw [map_blockDiag1SO21_qPauliSpace1B, qPauliSpace1B_eq_iff]

private lemma pair_eq_of_stabilizer_scale {β : ℝ} {z₁ z₂ w₁ w₂ c : ℂ}
    (hz : InIndexSetQ1C z₁ β z₂) (hw : InIndexSetQ1C w₁ β w₂)
    (hstab : ((β = 1 ∨ β = -1) ∧ ‖c‖ = 1) ∨
      (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ (c = 1 ∨ c = -1)))
    (h1 : w₁ = c * z₁) (h2 : w₂ = c * z₂) :
    z₁ = w₁ ∧ z₂ = w₂ := by
  obtain ⟨_, hz_b1, hz_b2, hz_i1, hz_i2⟩ := (inIndexSetQ1C_def z₁ β z₂).mp hz
  obtain ⟨_, hw_b1, hw_b2, hw_i1, hw_i2⟩ := (inIndexSetQ1C_def w₁ β w₂).mp hw
  rcases hstab with ⟨hβ, hc⟩ | ⟨hβ, hc⟩
  · have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    by_cases hz1 : z₁ = 0
    · have hw1 : w₁ = 0 := by simp [h1, hz1]
      exact ⟨hz1.trans hw1.symm, eq_of_isNonnegRealComplex_of_norm_eq_one_mul hc
        (hz_b2 ⟨hβ, hz1⟩) (hw_b2 ⟨hβ, hw1⟩) h2⟩
    · have hw1 : w₁ ≠ 0 := by rw [h1]; exact mul_ne_zero hc_ne hz1
      have hc1 : c = 1 := eq_one_of_norm_eq_one_of_isPosRealComplex hc
        (hz_b1 ⟨hβ, hz1⟩) (h1 ▸ hw_b1 ⟨hβ, hw1⟩)
      simp [h1, h2, hc1]
  · by_cases hz1 : z₁ = 0
    · have hw1 : w₁ = 0 := by rcases hc with rfl | rfl <;> simp [h1, hz1]
      have hor : z₂ = w₂ ∨ z₂ = -w₂ := by
        rcases hc with rfl | rfl
        · exact Or.inl (by simpa using h2.symm)
        · exact Or.inr (by linear_combination h2)
      exact ⟨hz1.trans hw1.symm,
        eq_of_inArgHalfPlane_of_eq_or_eq_neg (hz_i2 ⟨hβ, hz1⟩) (hw_i2 ⟨hβ, hw1⟩) hor⟩
    · have hw1 : w₁ ≠ 0 := by rcases hc with rfl | rfl <;> simpa [h1] using hz1
      have hor1 : z₁ = w₁ ∨ z₁ = -w₁ := by
        rcases hc with rfl | rfl
        · exact Or.inl (by simpa using h1.symm)
        · exact Or.inr (by linear_combination h1)
      have heq1 : z₁ = w₁ :=
        eq_of_inArgHalfPlane_of_eq_or_eq_neg (hz_i1 ⟨hβ, hz1⟩) (hw_i1 ⟨hβ, hw1⟩) hor1
      have hc1 : c = 1 := by
        rcases hc with rfl | rfl
        · rfl
        · exfalso; exact hz1 (by linear_combination (heq1 + h1) / 2)
      simp [h1, h2, hc1]

private lemma exists_stabilizer_scale_inIndexSetQ1C {β : ℝ} (hβ : β ∈ Set.Icc (-1 : ℝ) 1)
    (z₁ z₂ : ℂ) :
    ∃ (c : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
      c • soActLinearIsometryEquiv R (c2CanonVec β) = c2CanonVec β ∧
        InIndexSetQ1C (c * z₁) β (c * z₂) := by
  by_cases hβ1 : β = 1 ∨ β = -1
  · by_cases hz1 : z₁ = 0
    · obtain ⟨c, hc, hcz2⟩ := exists_norm_eq_one_isNonnegRealComplex_mul z₂
      refine ⟨c, so2StabBoundary β hβ1 c hc, smul_so2StabBoundary_c2CanonVec hβ1 hc,
        (inIndexSetQ1C_def _ _ _).mpr ⟨hβ, ?_, fun _ ↦ hcz2, ?_, ?_⟩⟩
      · rintro ⟨_, hne⟩; exact absurd (by simp [hz1]) hne
      · rintro ⟨hioo, _⟩; exfalso; rcases hβ1 with rfl | rfl <;> linarith [hioo.1, hioo.2]
      · rintro ⟨hioo, _⟩; exfalso; rcases hβ1 with rfl | rfl <;> linarith [hioo.1, hioo.2]
    · obtain ⟨c, hc, hcz1⟩ := exists_norm_eq_one_isNonnegRealComplex_mul z₁
      have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
      have hpos : IsPosRealComplex (c * z₁) :=
        (isPosRealComplex_iff_isNonnegRealComplex_and_ne_zero _).mpr ⟨hcz1, mul_ne_zero hc_ne hz1⟩
      refine ⟨c, so2StabBoundary β hβ1 c hc, smul_so2StabBoundary_c2CanonVec hβ1 hc,
        (inIndexSetQ1C_def _ _ _).mpr ⟨hβ, fun _ ↦ hpos, ?_, ?_, ?_⟩⟩
      · rintro ⟨_, h0⟩; exact absurd h0 (mul_ne_zero hc_ne hz1)
      · rintro ⟨hioo, _⟩; exfalso; rcases hβ1 with rfl | rfl <;> linarith [hioo.1, hioo.2]
      · rintro ⟨hioo, _⟩; exfalso; rcases hβ1 with rfl | rfl <;> linarith [hioo.1, hioo.2]
  · push Not at hβ1
    have hioo : β ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hβ.1 hβ1.2.symm, lt_of_le_of_ne hβ.2 hβ1.1⟩
    by_cases hz1 : z₁ = 0
    · obtain ⟨ε, hε, hεz2⟩ := exists_sign_mul_inArgHalfPlane z₂
      refine ⟨(ε : ℂ), so2Sign ε hε, ?_,
        (inIndexSetQ1C_def _ _ _).mpr ⟨hβ, ?_, ?_, ?_, fun _ ↦ hεz2⟩⟩
      · rw [soAct_so2Sign hε, smul_smul]; rcases hε with rfl | rfl <;> simp
      · rintro ⟨hb, _⟩; exfalso; rcases hb with rfl | rfl <;> linarith [hioo.1, hioo.2]
      · rintro ⟨hb, _⟩; exfalso; rcases hb with rfl | rfl <;> linarith [hioo.1, hioo.2]
      · rintro ⟨_, hne⟩; exact absurd (by simp [hz1]) hne
    · obtain ⟨ε, hε, hεz1⟩ := exists_sign_mul_inArgHalfPlane z₁
      have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      refine ⟨(ε : ℂ), so2Sign ε hε, ?_,
        (inIndexSetQ1C_def _ _ _).mpr ⟨hβ, ?_, ?_, fun _ ↦ hεz1, ?_⟩⟩
      · rw [soAct_so2Sign hε, smul_smul]; rcases hε with rfl | rfl <;> simp
      · rintro ⟨hb, _⟩; exfalso; rcases hb with rfl | rfl <;> linarith [hioo.1, hioo.2]
      · rintro ⟨hb, _⟩; exfalso; rcases hb with rfl | rfl <;> linarith [hioo.1, hioo.2]
      · rintro ⟨_, h0⟩; exact absurd h0 (mul_ne_zero hε_ne hz1)

/-- Orbit parameter uniqueness within family (C): two canonical parameters in $J^{(q,1C)}$ lie in
the same $\mathrm{diag}(1, R, 1)$ orbit ($R \in \mathrm{SO}(2)$) if and only if they are equal. -/
theorem qPauliSpace1C_orbit_eq_iff {α α' : ℂ} {β β' : ℝ} {γ γ' : ℂ}
    (h : InIndexSetQ1C α β γ) (h' : InIndexSetQ1C α' β' γ') :
    (∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      (qPauliSpace1C α β γ).map (blockDiag1SO21 R).toLinearMap = qPauliSpace1C α' β' γ') ↔
      α = α' ∧ β = β' ∧ γ = γ' := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨hα, hβ, hγ⟩ ↦ ⟨1, by subst hα hβ hγ; simp⟩⟩
  have hmem : blockDiag1SO21 R (qPauliVec1C α β γ) ∈ qPauliSpace1C α' β' γ' := by
    rw [← hR]
    exact Submodule.mem_map_of_mem (by rw [qPauliSpace1C_def]; exact Submodule.subset_span rfl)
  rw [qPauliSpace1C_def, Submodule.mem_span_singleton] at hmem
  obtain ⟨μ, hμ⟩ := hmem
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    ((blockDiag1SO21 R).map_ne_zero_iff.mpr (qPauliVec1C_ne_zero α β γ))
      (by simpa [h0] using hμ.symm)
  have hc_vec : μ⁻¹ • blockDiag1SO21 R (qPauliVec1C α β γ) = qPauliVec1C α' β' γ' := by
    rw [← hμ, inv_smul_smul₀ hμ_ne]
  have hc2 : μ⁻¹ • soActLinearIsometryEquiv R (c2CanonVec β) = c2CanonVec β' := by
    have hmid : WithLp.toLp 2 ![blockDiag1SO21 R (qPauliVec1C α β γ) 1,
        blockDiag1SO21 R (qPauliVec1C α β γ) 2] = soActLinearIsometryEquiv R (c2CanonVec β) := by
      simpa [c2CanonVec_def] using blockDiag1SO21_middle R (qPauliVec1C α β γ)
    ext i; rw [← hmid]; fin_cases i
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 1) hc_vec
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 2) hc_vec
  obtain ⟨hβ_eq, hcases⟩ := (smul_so2_c2CanonVec_eq_iff
    ((inIndexSetQ1C_def α β γ).mp h).1 ((inIndexSetQ1C_def α' β' γ').mp h').1 μ⁻¹ R).mp hc2
  subst hβ_eq
  have hα_eq : α' = μ⁻¹ * α := by
    simpa using (congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hc_vec).symm
  have hγ_eq : γ' = μ⁻¹ * γ := by
    simpa using (congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 3) hc_vec).symm
  have hstab : ((β = 1 ∨ β = -1) ∧ ‖μ⁻¹‖ = 1) ∨
      (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ (μ⁻¹ = 1 ∨ μ⁻¹ = -1)) := by
    rcases hcases with ⟨hβ1, x, y, hxy, hc_eq, -⟩ | ⟨hioo, ε, hε, hc_eq, -⟩
    · refine Or.inl ⟨hβ1, ?_⟩
      rw [hc_eq, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; simpa [sq] using hxy
    · refine Or.inr ⟨hioo, ?_⟩; rw [hc_eq]; rcases hε with rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := pair_eq_of_stabilizer_scale h h' hstab hα_eq hγ_eq
  exact ⟨h1, rfl, h2⟩

/-- **Classification of lines in $\mathbb{C}^4$ up to $\mathrm{diag}(1, R, 1)$
($R \in \mathrm{SO}(2)$)**: every one-dimensional subspace $V \le \mathbb{C}^4$ satisfies
exclusively one of:
(A) $V = V^{(q,1A)}$,
(B) $V = V^{(q,1B)}_\alpha$ for a unique $\alpha \in \mathbb{C}$, or
(C) $\mathrm{diag}(1, R, 1) V = V^{(q,1C)}_{\alpha,\beta,\gamma}$ for a unique
$(\alpha, \beta, \gamma) \in J^{(q,1C)}$ and some $R \in \mathrm{SO}(2)$. -/
theorem classification_of_lines_C4_so2
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))} (hV : Module.finrank ℂ V = 1) :
    (V = qPauliSpace1A ∧
      (¬ ∃ α : ℂ, V = qPauliSpace1B α) ∧
      (¬ ∃ (p : ℂ × ℝ × ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace1C p.1 p.2.1 p.2.2)) ∨
    ((∃! α : ℂ, V = qPauliSpace1B α) ∧
      V ≠ qPauliSpace1A ∧
      (¬ ∃ (p : ℂ × ℝ × ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace1C p.1 p.2.1 p.2.2)) ∨
    ((∃! p : ℂ × ℝ × ℂ, InIndexSetQ1C p.1 p.2.1 p.2.2 ∧
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace1C p.1 p.2.1 p.2.2) ∧
      V ≠ qPauliSpace1A ∧
      (¬ ∃ α : ℂ, V = qPauliSpace1B α)) := by
  obtain ⟨v, hv_ne, hv_span⟩ := exists_span_singleton_of_finrank_one hV
  by_cases hmid : v 1 = 0 ∧ v 2 = 0
  · by_cases hv3 : v 3 = 0
    · have hVA : V = qPauliSpace1A := Submodule.eq_of_le_of_finrank_eq
        (by rw [hv_span, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
              mem_qPauliSpace1A_iff]
            exact ⟨hmid.1, hmid.2, hv3⟩)
        (by rw [hV, finrank_qPauliSpace1A])
      refine Or.inl ⟨hVA, fun ⟨α, hB⟩ ↦ qPauliSpace1A_ne_qPauliSpace1B α (hVA.symm.trans hB), ?_⟩
      rintro ⟨p, R, hC⟩
      rw [hVA, map_blockDiag1SO21_qPauliSpace1A] at hC
      exact map_qPauliSpace1C_ne_qPauliSpace1A p.1 p.2.1 p.2.2 1 (by simpa using hC.symm)
    · let α₀ := v 0 / v 3
      have hVB : V = qPauliSpace1B α₀ := Submodule.eq_of_le_of_finrank_eq
        (by rw [hv_span, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
              mem_qPauliSpace1B_iff]
            exact ⟨(div_mul_cancel₀ (v 0) hv3).symm, hmid.1, hmid.2⟩)
        (by rw [hV, finrank_qPauliSpace1B])
      refine Or.inr (Or.inl ⟨⟨α₀, hVB,
        fun α hα ↦ (qPauliSpace1B_eq_iff α α₀).mp (hα.symm.trans hVB)⟩,
        fun hA ↦ qPauliSpace1A_ne_qPauliSpace1B α₀ (hA.symm.trans hVB), ?_⟩)
      rintro ⟨p, R, hC⟩
      rw [hVB, map_blockDiag1SO21_qPauliSpace1B] at hC
      exact map_qPauliSpace1C_ne_qPauliSpace1B α₀ p.1 p.2.1 p.2.2 1 (by simpa using hC.symm)
  · let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![v 1, v 2]
    have hu_ne : u ≠ 0 := fun hu0 ↦ hmid
      ⟨congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hu0,
        congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hu0⟩
    obtain ⟨c₀, R₀, β, hβ_mem, hc₀⟩ := exists_so2_smul_eq_c2CanonVec hu_ne
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ (c2CanonVec_ne_zero β) (by simpa [h0] using hc₀.symm)
    obtain ⟨c₁, R₁, hc₁_stab, hJ⟩ :=
      exists_stabilizer_scale_inIndexSetQ1C hβ_mem (c₀ * v 0) (c₀ * v 3)
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ (c2CanonVec_ne_zero β) (by simpa [h0] using hc₁_stab.symm)
    let R := R₁ * R₀; let α := c₁ * (c₀ * v 0); let γ := c₁ * (c₀ * v 3)
    have hvec : (c₁ * c₀) • blockDiag1SO21 R v = qPauliVec1C α β γ := by
      have hmid_eq : (c₁ * c₀) • WithLp.toLp 2 ![blockDiag1SO21 R v 1, blockDiag1SO21 R v 2] =
          c2CanonVec β := by
        rw [blockDiag1SO21_middle]
        change (c₁ * c₀) • soActLinearIsometryEquiv (R₁ * R₀) u = c2CanonVec β
        rw [soActLinearIsometryEquiv_mul, LinearIsometryEquiv.trans_apply, mul_smul,
          ← map_smul, hc₀, hc₁_stab]
      ext i; fin_cases i
      · simp [α, mul_assoc]
      · simpa using congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hmid_eq
      · simpa using congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hmid_eq
      · simp [γ, mul_assoc]
    have hmap : V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace1C α β γ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [hv_span, Submodule.map_span, Set.image_singleton, Submodule.span_le,
          Set.singleton_subset_iff, SetLike.mem_coe, qPauliSpace1C_def,
          Submodule.mem_span_singleton]
        exact ⟨(c₁ * c₀)⁻¹, by rw [← hvec, inv_smul_smul₀ (mul_ne_zero hc₁_ne hc₀_ne)]; rfl⟩
      · rw [LinearEquiv.finrank_map_eq (blockDiag1SO21 R).toLinearEquiv, hV, finrank_qPauliSpace1C]
    refine Or.inr (Or.inr ⟨⟨(α, β, γ), ⟨hJ, R, hmap⟩,
      fun ⟨p1, p2, p3⟩ ⟨hpJ, Rp, hRp⟩ ↦ ?_⟩, ?_, ?_⟩)
    · obtain ⟨h1, h2, h3⟩ :=
        (qPauliSpace1C_orbit_eq_iff hpJ hJ).mp (orbit_eq_of_common_source hRp hmap)
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro hA; rw [hA, map_blockDiag1SO21_qPauliSpace1A] at hmap
      exact map_qPauliSpace1C_ne_qPauliSpace1A α β γ 1 (by simpa using hmap.symm)
    · rintro ⟨α', hB⟩; rw [hB, map_blockDiag1SO21_qPauliSpace1B] at hmap
      exact map_qPauliSpace1C_ne_qPauliSpace1B α' α β γ 1 (by simpa using hmap.symm)

end OneEdgePauliSpaces

/-! ### 3. Classification of Planes $V \not\perp e_1$ in `ℂ⁴` up to `diag(1, R, 1)` -/

section TwoEdgePauliSpaces

/-- First canonical spanning vector $(0, 1, i\beta, \delta)^t \in \mathbb{C}^4$ of
$V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$. -/
def qPauliVec2Fst (β : ℝ) (δ : ℂ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![0, 1, Complex.I * β, δ]

/-- Definitional formula for `qPauliVec2Fst`. -/
theorem qPauliVec2Fst_def (β : ℝ) (δ : ℂ) :
    qPauliVec2Fst β δ = WithLp.toLp 2 ![0, 1, Complex.I * β, δ] := by rfl

@[simp, grind =] theorem qPauliVec2Fst_zero (β : ℝ) (δ : ℂ) : qPauliVec2Fst β δ 0 = 0 := by rfl
@[simp, grind =] theorem qPauliVec2Fst_one (β : ℝ) (δ : ℂ) : qPauliVec2Fst β δ 1 = 1 := by rfl
@[simp, grind =] theorem qPauliVec2Fst_two (β : ℝ) (δ : ℂ) :
    qPauliVec2Fst β δ 2 = Complex.I * β := by rfl
@[simp, grind =] theorem qPauliVec2Fst_three (β : ℝ) (δ : ℂ) : qPauliVec2Fst β δ 3 = δ := by rfl

/-- `qPauliVec2Fst β δ` is nonzero for all $\beta \in \mathbb{R}$ and $\delta \in \mathbb{C}$. -/
@[simp]
theorem qPauliVec2Fst_ne_zero (β : ℝ) (δ : ℂ) : qPauliVec2Fst β δ ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 1) h

/-- Second canonical spanning vector
$(1, i\alpha\beta - \gamma\overline{\delta}, \alpha, \gamma)^t \in \mathbb{C}^4$ of
$V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$. -/
def qPauliVec2Snd (α : ℂ) (β : ℝ) (γ δ : ℂ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![1, Complex.I * α * β - γ * star δ, α, γ]

/-- Definitional formula for `qPauliVec2Snd`. -/
theorem qPauliVec2Snd_def (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliVec2Snd α β γ δ = WithLp.toLp 2 ![1, Complex.I * α * β - γ * star δ, α, γ] := by rfl

@[simp, grind =] theorem qPauliVec2Snd_zero (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliVec2Snd α β γ δ 0 = 1 := by rfl
@[simp, grind =] theorem qPauliVec2Snd_one (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliVec2Snd α β γ δ 1 = Complex.I * α * β - γ * star δ := by rfl
@[simp, grind =] theorem qPauliVec2Snd_two (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliVec2Snd α β γ δ 2 = α := by rfl
@[simp, grind =] theorem qPauliVec2Snd_three (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliVec2Snd α β γ δ 3 = γ := by rfl

/-- `qPauliVec2Snd α β γ δ` is nonzero. -/
@[simp]
theorem qPauliVec2Snd_ne_zero (α : ℂ) (β : ℝ) (γ δ : ℂ) : qPauliVec2Snd α β γ δ ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) h

/-- The canonical spanning vectors `qPauliVec2Fst β δ` and `qPauliVec2Snd α β γ δ` are mutually
orthogonal in `EuclideanSpace ℂ (Fin 4)`. -/
@[simp, grind =]
theorem inner_qPauliVec2Fst_qPauliVec2Snd (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    ⟪qPauliVec2Fst β δ, qPauliVec2Snd α β γ δ⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [qPauliVec2Fst_zero, qPauliVec2Snd_zero, qPauliVec2Fst_one, qPauliVec2Snd_one,
    qPauliVec2Fst_two, qPauliVec2Snd_two, qPauliVec2Fst_three, qPauliVec2Snd_three,
    RCLike.inner_apply, map_zero, mul_zero, map_one, mul_one, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  change 0 + (Complex.I * α * ↑β - γ * star δ) + α * (-Complex.I * ↑β) + γ * star δ = 0
  ring

private lemma eq_qPauliVec2Snd_of_orth {β : ℝ} {δ : ℂ} {w : EuclideanSpace ℂ (Fin 4)}
    (hw0 : w 0 = 1) (horth : ⟪qPauliVec2Fst β δ, w⟫_ℂ = 0) :
    w = qPauliVec2Snd (w 2) β (w 3) δ := by
  have hw1 : w 1 = Complex.I * w 2 * β - w 3 * star δ := by
    rw [PiLp.inner_apply, Fin.sum_univ_four] at horth
    simp only [qPauliVec2Fst_zero, qPauliVec2Fst_one, qPauliVec2Fst_two, qPauliVec2Fst_three,
      RCLike.inner_apply, map_zero, mul_zero, map_one, mul_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal] at horth
    change 0 + w 1 + w 2 * (-Complex.I * ↑β) + w 3 * star δ = 0 at horth
    linear_combination horth
  ext i; fin_cases i <;> simp [hw0, hw1]

/-- Canonical two-dimensional subspace $V^{(q,2)}_{\alpha,\beta,\gamma,\delta} \le \mathbb{C}^4$
spanned by `qPauliVec2Fst β δ` and `qPauliVec2Snd α β γ δ`. -/
def qPauliSpace2 (α : ℂ) (β : ℝ) (γ δ : ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {qPauliVec2Fst β δ, qPauliVec2Snd α β γ δ}

/-- Definitional formula for `qPauliSpace2`. -/
theorem qPauliSpace2_def (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliSpace2 α β γ δ = Submodule.span ℂ {qPauliVec2Fst β δ, qPauliVec2Snd α β γ δ} := by rfl

/-- Span characterization of membership in `qPauliSpace2 α β γ δ`. -/
@[simp, grind =]
theorem mem_qPauliSpace2_iff (α : ℂ) (β : ℝ) (γ δ : ℂ) (u : EuclideanSpace ℂ (Fin 4)) :
    u ∈ qPauliSpace2 α β γ δ ↔
      ∃ c₁ c₂ : ℂ, c₁ • qPauliVec2Fst β δ + c₂ • qPauliVec2Snd α β γ δ = u := by
  rw [qPauliSpace2_def, Submodule.mem_span_pair]

private lemma span_eq_plane_of_zero_one {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    (hV : Module.finrank ℂ V = 2) {v w : EuclideanSpace ℂ (Fin 4)}
    (hv_mem : v ∈ V) (hw_mem : w ∈ V) (hv_ne : v ≠ 0) (hv0 : v 0 = 0) (hw0 : w 0 = 1) :
    V = Submodule.span ℂ {v, w} := by
  have hli : LinearIndependent ℂ ![v, w] := LinearIndependent.pair_iff.mpr fun s t hst ↦ by
    have ht : t = 0 := by
      simpa [hv0, hw0] using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hst
    subst ht
    simp only [zero_smul, add_zero, smul_eq_zero, hv_ne, or_false] at hst
    exact ⟨hst, rfl⟩
  apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
  · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  · rw [finrank_span_pair_of_li hli, hV]

/-- `qPauliSpace2 α β γ δ` has complex dimension `2`. -/
@[simp]
theorem finrank_qPauliSpace2 (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    Module.finrank ℂ (qPauliSpace2 α β γ δ) = 2 := by
  rw [qPauliSpace2_def]
  refine finrank_span_pair_of_li (LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_)
  have ht : t = 0 := by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hst
  subst ht
  simp only [zero_smul, add_zero, smul_eq_zero, qPauliVec2Fst_ne_zero, or_false] at hst
  exact ⟨hst, rfl⟩

/-- `qPauliSpace2 α β γ δ` is not orthogonal to $e_1 = \mathrm{qPauliVec1A}$. -/
theorem exists_mem_qPauliSpace2_inner_qPauliVec1A_ne_zero (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    ∃ w ∈ qPauliSpace2 α β γ δ, ⟪qPauliVec1A, w⟫_ℂ ≠ 0 :=
  ⟨qPauliVec2Snd α β γ δ,
    by rw [qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl), by simp⟩

/-- The vector $e_4 = (0, 0, 0, 1)^t$ never belongs to `qPauliSpace2 α β γ δ`. -/
theorem e4_notMem_qPauliSpace2 (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    (WithLp.toLp 2 ![0, 0, 0, 1] : EuclideanSpace ℂ (Fin 4)) ∉ qPauliSpace2 α β γ δ := by
  rw [mem_qPauliSpace2_iff]
  rintro ⟨c₁, c₂, hc⟩
  have hc2 : c₂ = 0 := by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hc
  have hc1 : c₁ = 0 := by simpa [hc2] using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 1) hc
  have h3 := congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 3) hc
  simp [hc1, hc2] at h3

/-- Canonical parameter domain $J^{(q,2)}$ for non-degenerate nontracial two-edge Pauli spaces. -/
def InIndexSetQ2 : ℂ → ℝ → ℂ → ℂ → Prop := fun α β _ δ ↦
  β ∈ Set.Icc (-1 : ℝ) 1 ∧
    ((β = 1 ∨ β = -1) ∧ δ ≠ 0 → IsPosRealComplex δ) ∧
    ((β = 1 ∨ β = -1) ∧ δ = 0 → IsNonnegRealComplex α) ∧
    (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ ≠ 0 → InArgHalfPlane δ) ∧
    (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ = 0 → InArgHalfPlane α)

/-- Definitional formula for `InIndexSetQ2`. -/
theorem inIndexSetQ2_def (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    InIndexSetQ2 α β γ δ ↔
      β ∈ Set.Icc (-1 : ℝ) 1 ∧
        ((β = 1 ∨ β = -1) ∧ δ ≠ 0 → IsPosRealComplex δ) ∧
        ((β = 1 ∨ β = -1) ∧ δ = 0 → IsNonnegRealComplex α) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ ≠ 0 → InArgHalfPlane δ) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ = 0 → InArgHalfPlane α) := by rfl

/-- Unfolding characterization of `InIndexSetQ2`. -/
@[simp, grind =]
theorem inIndexSetQ2_iff (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    InIndexSetQ2 α β γ δ ↔
      β ∈ Set.Icc (-1 : ℝ) 1 ∧
        ((β = 1 ∨ β = -1) ∧ δ ≠ 0 → IsPosRealComplex δ) ∧
        ((β = 1 ∨ β = -1) ∧ δ = 0 → IsNonnegRealComplex α) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ ≠ 0 → InArgHalfPlane δ) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ = 0 → InArgHalfPlane α) :=
  inIndexSetQ2_def α β γ δ

private lemma inIndexSetQ2_iff_inIndexSetQ1C (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    InIndexSetQ2 α β γ δ ↔ InIndexSetQ1C δ β α :=
  Iff.rfl

/-- Diagonal two-dimensional subspace $\mathrm{span}\{e_1, e_4\} \le \mathbb{C}^4$ fixed pointwise
by all rotations $\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$). -/
def qPauliSpace2Diag : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {qPauliVec1A, WithLp.toLp 2 ![0, 0, 0, 1]}

/-- Definitional formula for `qPauliSpace2Diag`. -/
theorem qPauliSpace2Diag_def :
    qPauliSpace2Diag = Submodule.span ℂ {qPauliVec1A, WithLp.toLp 2 ![0, 0, 0, 1]} := by rfl

/-- Coordinate characterization of membership in `qPauliSpace2Diag`. -/
@[simp, grind =]
theorem mem_qPauliSpace2Diag_iff (u : EuclideanSpace ℂ (Fin 4)) :
    u ∈ qPauliSpace2Diag ↔ u 1 = 0 ∧ u 2 = 0 := by
  rw [qPauliSpace2Diag_def, Submodule.mem_span_pair]
  refine ⟨fun ⟨c₁, c₂, hc⟩ ↦ by subst hc; simp, fun ⟨h1, h2⟩ ↦ ⟨u 0, u 3, ?_⟩⟩
  ext i; fin_cases i <;> simp [h1, h2]

/-- `qPauliSpace2Diag` has complex dimension `2`. -/
@[simp]
theorem finrank_qPauliSpace2Diag : Module.finrank ℂ qPauliSpace2Diag = 2 := by
  rw [qPauliSpace2Diag_def]
  refine finrank_span_pair_of_li (LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_)
  exact ⟨by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hst,
    by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 3) hst⟩

/-- Every block rotation `blockDiag1SO21 R` fixes `qPauliSpace2Diag`. -/
@[simp, grind =]
theorem map_blockDiag1SO21_qPauliSpace2Diag (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    qPauliSpace2Diag.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2Diag := by
  rw [qPauliSpace2Diag_def, Submodule.map_span, Set.image_pair]
  have he4 : blockDiag1SO21 R (WithLp.toLp 2 ![0, 0, 0, 1]) = WithLp.toLp 2 ![0, 0, 0, 1] := by
    ext i; fin_cases i <;> simp
  simp [he4]

/-- `qPauliSpace2Diag` is not orthogonal to $e_1 = \mathrm{qPauliVec1A}$. -/
theorem exists_mem_qPauliSpace2Diag_inner_qPauliVec1A_ne_zero :
    ∃ w ∈ qPauliSpace2Diag, ⟪qPauliVec1A, w⟫_ℂ ≠ 0 :=
  ⟨qPauliVec1A, (mem_qPauliSpace2Diag_iff qPauliVec1A).mpr ⟨rfl, rfl⟩, by simp⟩

/-- Counterexample showing that `qPauliSpace2Diag` ($\mathrm{span}\{e_1, e_4\}$) is a
two-dimensional subspace of $\mathbb{C}^4$ not orthogonal to $e_1$ that does not belong to the
$\mathrm{diag}(1, R, 1)$-orbit of `qPauliSpace2 α β γ δ` for any parameters
$\alpha, \beta, \gamma, \delta$. -/
theorem not_exists_qPauliSpace2_for_qPauliSpace2Diag :
    Module.finrank ℂ qPauliSpace2Diag = 2 ∧
      (∃ w ∈ qPauliSpace2Diag, ⟪qPauliVec1A, w⟫_ℂ ≠ 0) ∧
      ¬ ∃ (α : ℂ) (β : ℝ) (γ δ : ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        qPauliSpace2Diag.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2 α β γ δ := by
  refine ⟨finrank_qPauliSpace2Diag, exists_mem_qPauliSpace2Diag_inner_qPauliVec1A_ne_zero, ?_⟩
  rintro ⟨α, β, γ, δ, R, hR⟩
  rw [map_blockDiag1SO21_qPauliSpace2Diag] at hR
  have hmem : qPauliVec2Fst β δ ∈ qPauliSpace2Diag := by
    rw [hR, qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert _ _)
  simp at hmem

/-- Canonical second generator $(1, \kappa, i\beta\kappa, 0)^t \in \mathbb{C}^4$ for planes
containing $e_4$ with nonzero middle projection. -/
def qPauliVec2DiagOff (κ : ℂ) (β : ℝ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![1, κ, Complex.I * β * κ, 0]

/-- Definitional formula for `qPauliVec2DiagOff`. -/
theorem qPauliVec2DiagOff_def (κ : ℂ) (β : ℝ) :
    qPauliVec2DiagOff κ β = WithLp.toLp 2 ![1, κ, Complex.I * β * κ, 0] := by rfl

@[simp, grind =] theorem qPauliVec2DiagOff_zero (κ : ℂ) (β : ℝ) : qPauliVec2DiagOff κ β 0 = 1 := by
  rfl
@[simp, grind =] theorem qPauliVec2DiagOff_one (κ : ℂ) (β : ℝ) : qPauliVec2DiagOff κ β 1 = κ := by
  rfl
@[simp, grind =] theorem qPauliVec2DiagOff_two (κ : ℂ) (β : ℝ) :
    qPauliVec2DiagOff κ β 2 = Complex.I * β * κ := by rfl
@[simp, grind =] theorem qPauliVec2DiagOff_three (κ : ℂ) (β : ℝ) :
    qPauliVec2DiagOff κ β 3 = 0 := by rfl

/-- `qPauliVec2DiagOff κ β` is nonzero. -/
@[simp]
theorem qPauliVec2DiagOff_ne_zero (κ : ℂ) (β : ℝ) : qPauliVec2DiagOff κ β ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) h

/-- Canonical two-dimensional subspace
$\mathrm{span}\{e_4, (1, \kappa, i\beta\kappa, 0)^t\} \le \mathbb{C}^4$ for planes containing
$e_4$ with off-diagonal middle components. -/
def qPauliSpace2DiagOff (κ : ℂ) (β : ℝ) : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {WithLp.toLp 2 ![0, 0, 0, 1], qPauliVec2DiagOff κ β}

/-- Definitional formula for `qPauliSpace2DiagOff`. -/
theorem qPauliSpace2DiagOff_def (κ : ℂ) (β : ℝ) :
    qPauliSpace2DiagOff κ β =
      Submodule.span ℂ {WithLp.toLp 2 ![0, 0, 0, 1], qPauliVec2DiagOff κ β} := by rfl

/-- Coordinate characterization of membership in `qPauliSpace2DiagOff κ β`. -/
@[simp, grind =]
theorem mem_qPauliSpace2DiagOff_iff (κ : ℂ) (β : ℝ) (u : EuclideanSpace ℂ (Fin 4)) :
    u ∈ qPauliSpace2DiagOff κ β ↔ u 1 = κ * u 0 ∧ u 2 = Complex.I * β * κ * u 0 := by
  rw [qPauliSpace2DiagOff_def, Submodule.mem_span_pair]
  refine ⟨fun ⟨c₁, c₂, hc⟩ ↦ by subst hc; simp [mul_comm, mul_left_comm],
    fun ⟨h1, h2⟩ ↦ ⟨u 3, u 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h1, h2, mul_comm]

private lemma qPauliVec2DiagOff_mem (κ : ℂ) (β : ℝ) :
    qPauliVec2DiagOff κ β ∈ qPauliSpace2DiagOff κ β :=
  (mem_qPauliSpace2DiagOff_iff κ β _).mpr ⟨by simp, by simp⟩

/-- `qPauliSpace2DiagOff κ β` has complex dimension `2`. -/
@[simp]
theorem finrank_qPauliSpace2DiagOff (κ : ℂ) (β : ℝ) :
    Module.finrank ℂ (qPauliSpace2DiagOff κ β) = 2 := by
  rw [qPauliSpace2DiagOff_def]
  refine finrank_span_pair_of_li (LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_)
  exact ⟨by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 3) hst,
    by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hst⟩

/-- `qPauliSpace2DiagOff κ β` is not orthogonal to $e_1 = \mathrm{qPauliVec1A}$. -/
theorem exists_mem_qPauliSpace2DiagOff_inner_qPauliVec1A_ne_zero (κ : ℂ) (β : ℝ) :
    ∃ w ∈ qPauliSpace2DiagOff κ β, ⟪qPauliVec1A, w⟫_ℂ ≠ 0 :=
  ⟨qPauliVec2DiagOff κ β, qPauliVec2DiagOff_mem κ β, by simp⟩

/-- Canonical parameter domain for planes `qPauliSpace2DiagOff κ β` containing $e_4$ with
nonzero middle projection ($\kappa \neq 0$). -/
def InIndexSetQ2DiagOff (κ : ℂ) (β : ℝ) : Prop :=
  κ ≠ 0 ∧ β ∈ Set.Icc (-1 : ℝ) 1 ∧
    ((β = 1 ∨ β = -1) → IsPosRealComplex κ) ∧
    (β ∈ Set.Ioo (-1 : ℝ) 1 → InArgHalfPlane κ)

/-- Definitional formula for `InIndexSetQ2DiagOff`. -/
theorem inIndexSetQ2DiagOff_def (κ : ℂ) (β : ℝ) :
    InIndexSetQ2DiagOff κ β ↔
      κ ≠ 0 ∧ β ∈ Set.Icc (-1 : ℝ) 1 ∧
        ((β = 1 ∨ β = -1) → IsPosRealComplex κ) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 → InArgHalfPlane κ) := by rfl

/-- Unfolding characterization of `InIndexSetQ2DiagOff`. -/
@[simp, grind =]
theorem inIndexSetQ2DiagOff_iff (κ : ℂ) (β : ℝ) :
    InIndexSetQ2DiagOff κ β ↔
      κ ≠ 0 ∧ β ∈ Set.Icc (-1 : ℝ) 1 ∧
        ((β = 1 ∨ β = -1) → IsPosRealComplex κ) ∧
        (β ∈ Set.Ioo (-1 : ℝ) 1 → InArgHalfPlane κ) :=
  inIndexSetQ2DiagOff_def κ β

private lemma inIndexSetQ2DiagOff_iff_inIndexSetQ1C {κ : ℂ} (hκ : κ ≠ 0) (β : ℝ) :
    InIndexSetQ2DiagOff κ β ↔ InIndexSetQ1C κ β 0 := by
  rw [inIndexSetQ2DiagOff_def, inIndexSetQ1C_def]
  refine ⟨fun ⟨_, hβ, hb, hi⟩ ↦ ⟨hβ, fun ⟨h1, _⟩ ↦ hb h1, ?_, fun ⟨h1, _⟩ ↦ hi h1, ?_⟩,
    fun ⟨hβ, hb, _, hi, _⟩ ↦ ⟨hκ, hβ, fun h1 ↦ hb ⟨h1, hκ⟩, fun h1 ↦ hi ⟨h1, hκ⟩⟩⟩ <;>
    (rintro ⟨_, h0⟩; exact absurd h0 hκ)

/-- Orbit parameter uniqueness for `qPauliSpace2DiagOff`: two canonical parameters in
`InIndexSetQ2DiagOff` lie in the same $\mathrm{diag}(1, R, 1)$ orbit ($R \in \mathrm{SO}(2)$) if
and only if they are equal. -/
theorem qPauliSpace2DiagOff_orbit_eq_iff {κ κ' : ℂ} {β β' : ℝ}
    (h : InIndexSetQ2DiagOff κ β) (h' : InIndexSetQ2DiagOff κ' β') :
    (∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      (qPauliSpace2DiagOff κ β).map (blockDiag1SO21 R).toLinearMap =
        qPauliSpace2DiagOff κ' β') ↔
      κ = κ' ∧ β = β' := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨hκ, hβ⟩ ↦ ⟨1, by subst hκ hβ; simp⟩⟩
  obtain ⟨hκ, hβ_icc, _, _⟩ := (inIndexSetQ2DiagOff_def κ β).mp h
  obtain ⟨hκ', hβ'_icc, _, _⟩ := (inIndexSetQ2DiagOff_def κ' β').mp h'
  have hQ1 := (inIndexSetQ2DiagOff_iff_inIndexSetQ1C hκ β).mp h
  have hQ1' := (inIndexSetQ2DiagOff_iff_inIndexSetQ1C hκ' β').mp h'
  have hmem : blockDiag1SO21 R (qPauliVec2DiagOff κ β) ∈ qPauliSpace2DiagOff κ' β' := by
    rw [← hR]; exact Submodule.mem_map_of_mem (qPauliVec2DiagOff_mem κ β)
  obtain ⟨h1, h2⟩ := (mem_qPauliSpace2DiagOff_iff κ' β' _).mp hmem
  have hc2 : (κ / κ') • soActLinearIsometryEquiv R (c2CanonVec β) = c2CanonVec β' := by
    have hmid := blockDiag1SO21_middle R (qPauliVec2DiagOff κ β)
    have hvec : WithLp.toLp 2 ![qPauliVec2DiagOff κ β 1, qPauliVec2DiagOff κ β 2] =
        κ • c2CanonVec β := by ext i; fin_cases i <;> simp [mul_comm]
    rw [hvec, map_smul] at hmid
    have hlhs : WithLp.toLp 2 ![blockDiag1SO21 R (qPauliVec2DiagOff κ β) 1,
        blockDiag1SO21 R (qPauliVec2DiagOff κ β) 2] = κ' • c2CanonVec β' := by
      ext i; fin_cases i
      · simpa using h1
      · simpa [mul_comm] using h2
    rw [hlhs] at hmid
    calc (κ / κ') • soActLinearIsometryEquiv R (c2CanonVec β)
        = (κ')⁻¹ • (κ • soActLinearIsometryEquiv R (c2CanonVec β)) := by
            rw [smul_smul, div_eq_inv_mul]
      _ = (κ')⁻¹ • (κ' • c2CanonVec β') := by rw [← hmid]
      _ = c2CanonVec β' := inv_smul_smul₀ hκ' _
  obtain ⟨hβ_eq, hcases⟩ := (smul_so2_c2CanonVec_eq_iff hβ_icc hβ'_icc (κ / κ') R).mp hc2
  subst hβ_eq
  have hc_inv : (κ' / κ) * (κ / κ') = 1 := by field_simp [hκ, hκ']
  have hstab : ((β = 1 ∨ β = -1) ∧ ‖κ' / κ‖ = 1) ∨
      (β ∈ Set.Ioo (-1 : ℝ) 1 ∧ (κ' / κ = 1 ∨ κ' / κ = -1)) := by
    rcases hcases with ⟨hβ1, x, y, hxy, hdiv, -⟩ | ⟨hioo, ε, hε, hdiv, -⟩
    · refine Or.inl ⟨hβ1, ?_⟩
      have hn : ‖κ / κ'‖ = 1 := by
        rw [hdiv, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; simpa [sq] using hxy
      have hprod := congrArg norm hc_inv
      rwa [norm_mul, hn, mul_one, norm_one] at hprod
    · refine Or.inr ⟨hioo, ?_⟩
      rcases hε with rfl | rfl
      · left; rw [hdiv, Complex.ofReal_one, mul_one] at hc_inv; exact hc_inv
      · right; rw [hdiv, Complex.ofReal_neg, Complex.ofReal_one] at hc_inv
        linear_combination -hc_inv
  have hκ_scale : κ' = (κ' / κ) * κ := (div_mul_cancel₀ κ' hκ).symm
  exact ⟨(pair_eq_of_stabilizer_scale hQ1 hQ1' hstab hκ_scale (by simp)).1, rfl⟩

/-- Orbit parameter uniqueness for `qPauliSpace2`: two canonical parameters in $J^{(q,2)}$ lie in
the same $\mathrm{diag}(1, R, 1)$ orbit ($R \in \mathrm{SO}(2)$) if and only if they are equal. -/
theorem qPauliSpace2_orbit_eq_iff {α α' : ℂ} {β β' : ℝ} {γ γ' δ δ' : ℂ}
    (h : InIndexSetQ2 α β γ δ) (h' : InIndexSetQ2 α' β' γ' δ') :
    (∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      (qPauliSpace2 α β γ δ).map (blockDiag1SO21 R).toLinearMap =
        qPauliSpace2 α' β' γ' δ') ↔
      α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ' := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨hα, hβ, hγ, hδ⟩ ↦ ⟨1, by subst hα hβ hγ hδ; simp⟩⟩
  have hQ1 : InIndexSetQ1C δ β α := (inIndexSetQ2_iff_inIndexSetQ1C α β γ δ).mp h
  have hQ1' : InIndexSetQ1C δ' β' α' := (inIndexSetQ2_iff_inIndexSetQ1C α' β' γ' δ').mp h'
  have hv_mem : blockDiag1SO21 R (qPauliVec2Fst β δ) ∈ qPauliSpace2 α' β' γ' δ' := by
    rw [← hR]
    exact Submodule.mem_map_of_mem
      (by rw [qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert _ _))
  obtain ⟨μ, c₂, hv_comb⟩ := (mem_qPauliSpace2_iff α' β' γ' δ' _).mp hv_mem
  have hc₂ : c₂ = 0 := by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hv_comb
  rw [hc₂, zero_smul, add_zero] at hv_comb
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    ((blockDiag1SO21 R).map_ne_zero_iff.mpr (qPauliVec2Fst_ne_zero β δ))
      (by simpa [h0] using hv_comb.symm)
  have hc_fst : μ⁻¹ • blockDiag1SO21 R (qPauliVec2Fst β δ) = qPauliVec2Fst β' δ' := by
    rw [← hv_comb, inv_smul_smul₀ hμ_ne]
  have hc2 : μ⁻¹ • soActLinearIsometryEquiv R (c2CanonVec β) = c2CanonVec β' := by
    have hmid : WithLp.toLp 2 ![blockDiag1SO21 R (qPauliVec2Fst β δ) 1,
        blockDiag1SO21 R (qPauliVec2Fst β δ) 2] = soActLinearIsometryEquiv R (c2CanonVec β) := by
      simpa [c2CanonVec_def] using blockDiag1SO21_middle R (qPauliVec2Fst β δ)
    ext i; rw [← hmid]; fin_cases i
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 1) hc_fst
    · simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 2) hc_fst
  obtain ⟨hβ_eq, hcases⟩ := (smul_so2_c2CanonVec_eq_iff
    ((inIndexSetQ2_def α β γ δ).mp h).1 ((inIndexSetQ2_def α' β' γ' δ').mp h').1 μ⁻¹ R).mp hc2
  subst hβ_eq
  have hδ_eq : δ' = μ⁻¹ * δ := by
    simpa using (congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 3) hc_fst).symm
  have hw_mem : blockDiag1SO21 R (qPauliVec2Snd α β γ δ) ∈ qPauliSpace2 α' β γ' δ' := by
    rw [← hR]
    exact Submodule.mem_map_of_mem
      (by rw [qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨m₁, m₂, hw_comb⟩ := (mem_qPauliSpace2_iff α' β γ' δ' _).mp hw_mem
  have hm₂ : m₂ = 1 := by simpa using congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 0) hw_comb
  rw [hm₂, one_smul] at hw_comb
  have horth_Rw : ⟪qPauliVec2Fst β δ', blockDiag1SO21 R (qPauliVec2Snd α β γ δ)⟫_ℂ = 0 := by
    rw [← hc_fst, inner_smul_left, inner_blockDiag1SO21, inner_qPauliVec2Fst_qPauliVec2Snd,
      mul_zero]
  have hm₁ : m₁ = 0 := by
    have h0 : ⟪qPauliVec2Fst β δ', m₁ • qPauliVec2Fst β δ' + qPauliVec2Snd α' β γ' δ'⟫_ℂ = 0 := by
      rwa [hw_comb]
    rw [inner_add_right, inner_smul_right, inner_qPauliVec2Fst_qPauliVec2Snd, add_zero,
      mul_eq_zero, inner_self_eq_zero] at h0
    exact h0.resolve_right (qPauliVec2Fst_ne_zero β δ')
  rw [hm₁, zero_smul, zero_add] at hw_comb
  have hγ_eq : γ = γ' := by
    simpa using (congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 3) hw_comb).symm
  subst hγ_eq
  rcases hcases with ⟨hβ1, x, y, hxy, hc_eq, hRmat⟩ | ⟨hioo, ε, hε, hc_eq, hRmat⟩
  · have hc_norm : ‖μ⁻¹‖ = 1 := by
      rw [hc_eq, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; simpa [sq] using hxy
    by_cases hδ0 : δ = 0
    · subst hδ0
      have hδ'0 : δ' = 0 := by simp [hδ_eq]
      subst hδ'0
      have hα_eq : α' = μ⁻¹ * α := by
        have h2 := congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 2) hw_comb.symm
        simp only [blockDiag1SO21_apply_two, hRmat, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, qPauliVec2Snd_one, qPauliVec2Snd_two, star_zero, mul_zero,
          sub_zero, Complex.ofReal_mul] at h2
        have hβsq : (β : ℂ) * (β : ℂ) = 1 := by rcases hβ1 with rfl | rfl <;> norm_num
        rw [hc_eq]
        calc α' = ((β : ℂ) * (y : ℂ)) * (Complex.I * α * (β : ℂ)) + (x : ℂ) * α := h2.symm
          _ = (x : ℂ) * α + Complex.I * (y : ℂ) * α * ((β : ℂ) * (β : ℂ)) := by ring
          _ = ((x : ℂ) + Complex.I * (y : ℂ)) * α := by rw [hβsq]; ring
      obtain ⟨_, hα1⟩ := pair_eq_of_stabilizer_scale hQ1 hQ1'
        (Or.inl ⟨hβ1, hc_norm⟩) (by simp) hα_eq
      exact ⟨hα1, rfl, rfl, rfl⟩
    · have hδ'0 : δ' ≠ 0 := by rw [hδ_eq]; exact mul_ne_zero (inv_ne_zero hμ_ne) hδ0
      have hc1 : μ⁻¹ = 1 := eq_one_of_norm_eq_one_of_isPosRealComplex hc_norm
        (((inIndexSetQ2_def α β γ δ).mp h).2.1 ⟨hβ1, hδ0⟩)
        (hδ_eq ▸ ((inIndexSetQ2_def α' β γ δ').mp h').2.1 ⟨hβ1, hδ'0⟩)
      have hx : x = 1 := by simpa [hc1] using (congrArg Complex.re hc_eq).symm
      have hy : y = 0 := by simpa [hc1] using (congrArg Complex.im hc_eq).symm
      have hR1 : R = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hRmat, hx, hy]
      rw [hR1, blockDiag1SO21_one] at hw_comb
      have hα_eq : α = α' := by
        simpa using (congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 2) hw_comb).symm
      rw [hc1, one_mul] at hδ_eq
      exact ⟨hα_eq, rfl, rfl, hδ_eq.symm⟩
  · have hα_eq : α' = μ⁻¹ * α := by
      have h2 := congrArg (fun u : EuclideanSpace ℂ (Fin 4) ↦ u 2) hw_comb.symm
      rw [hc_eq]; simpa [hRmat] using h2.symm
    have hεc : μ⁻¹ = 1 ∨ μ⁻¹ = -1 := by rw [hc_eq]; rcases hε with rfl | rfl <;> simp
    obtain ⟨hδ1, hα1⟩ := pair_eq_of_stabilizer_scale hQ1 hQ1' (Or.inr ⟨hioo, hεc⟩) hδ_eq hα_eq
    exact ⟨hα1, rfl, rfl, hδ1⟩

private lemma exists_ker_coordZero_of_plane {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    (hV : Module.finrank ℂ V = 2) (hnotperp : ∃ w ∈ V, ⟪qPauliVec1A, w⟫_ℂ ≠ 0) :
    ∃ v : EuclideanSpace ℂ (Fin 4),
      v ∈ V ∧ v ≠ 0 ∧ v 0 = 0 ∧ ∀ u ∈ V, u 0 = 0 → ∃ c : ℂ, c • v = u := by
  let f : V →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ u.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨w, hw_mem, hw0⟩ := hnotperp
  rw [inner_qPauliVec1A_right] at hw0
  have hrange_top : LinearMap.range f = ⊤ := eq_top_iff.mpr fun z _ ↦
    ⟨(z / w 0) • ⟨w, hw_mem⟩, div_mul_cancel₀ z hw0⟩
  have hker_dim : Module.finrank ℂ (LinearMap.ker f) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_top, finrank_top, Module.finrank_self, hV] at hsum; omega
  obtain ⟨⟨⟨v, hv_mem⟩, hv_ker⟩, hv_ne, hv_span⟩ :=
    (finrank_eq_one_iff' (K := ℂ) (V := LinearMap.ker f)).mp hker_dim
  refine ⟨v, hv_mem, fun h0 ↦ hv_ne (Subtype.ext (Subtype.ext h0)), hv_ker, fun u hu hu0 ↦ ?_⟩
  obtain ⟨c, hc⟩ := hv_span ⟨⟨u, hu⟩, hu0⟩
  exact ⟨c, congrArg (fun x : LinearMap.ker f ↦ x.1.1) hc⟩

/-- For a two-dimensional plane $V \le \mathbb{C}^4$ with $V \not\perp e_1$, the non-degeneracy
condition $e_4 \notin V$ holds if and only if $V \cap e_1^\perp$ contains a vector with a nonzero
middle coordinate. -/
theorem e4_notMem_iff_exists_orth_middle_ne_zero {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    (hV : Module.finrank ℂ V = 2) (hnotperp : ∃ w ∈ V, ⟪qPauliVec1A, w⟫_ℂ ≠ 0) :
    (WithLp.toLp 2 ![0, 0, 0, 1] : EuclideanSpace ℂ (Fin 4)) ∉ V ↔
      ∃ v ∈ V, ⟪qPauliVec1A, v⟫_ℂ = 0 ∧ (v 1 ≠ 0 ∨ v 2 ≠ 0) := by
  obtain ⟨v, hv_mem, hv_ne, hv0, hv_all⟩ := exists_ker_coordZero_of_plane hV hnotperp
  refine ⟨fun he4 ↦ ?_, fun ⟨u, hu_mem, hu0, humid⟩ he4 ↦ ?_⟩
  · refine ⟨v, hv_mem, by simpa using hv0, ?_⟩
    by_contra hmid; push Not at hmid
    have hv3 : v 3 ≠ 0 := fun h3 ↦ hv_ne (by ext i; fin_cases i <;> simp [hv0, hmid.1, hmid.2, h3])
    have he4_eq : (v 3)⁻¹ • v = WithLp.toLp 2 ![0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp [hv0, hmid.1, hmid.2, inv_mul_cancel₀ hv3]
    exact he4 (he4_eq ▸ V.smul_mem (v 3)⁻¹ hv_mem)
  · rw [inner_qPauliVec1A_right] at hu0
    obtain ⟨c_u, hcu⟩ := hv_all u hu_mem hu0
    obtain ⟨c_e, hce⟩ := hv_all (WithLp.toLp 2 ![0, 0, 0, 1]) he4 rfl
    have hce_ne : c_e ≠ 0 := by
      rintro rfl
      have h3 := congrArg (fun z : EuclideanSpace ℂ (Fin 4) ↦ z 3) hce; simp at h3
    have hv1 : v 1 = 0 := by
      have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 4) ↦ z 1) hce
      simp at h1; exact h1.resolve_left hce_ne
    have hv2 : v 2 = 0 := by
      have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 4) ↦ z 2) hce
      simp at h2; exact h2.resolve_left hce_ne
    rw [← hcu] at humid; simp [hv1, hv2] at humid

private lemma smul_blockDiag1SO21_eq_qPauliVec2Fst {v : EuclideanSpace ℂ (Fin 4)} (hv0 : v 0 = 0)
    {c : ℂ} {R : Matrix.specialOrthogonalGroup (Fin 2) ℝ} {β : ℝ}
    (hmid : c • soActLinearIsometryEquiv R (WithLp.toLp 2 ![v 1, v 2]) = c2CanonVec β) :
    c • blockDiag1SO21 R v = qPauliVec2Fst β (c * v 3) := by
  rw [← blockDiag1SO21_middle] at hmid
  ext i; fin_cases i
  · simp [hv0]
  · simpa using congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hmid
  · simpa using congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hmid
  · simp

/-- **Classification of non-degenerate planes in $\mathbb{C}^4$ up to $\mathrm{diag}(1, R, 1)$
($R \in \mathrm{SO}(2)$)**: for every two-dimensional plane $V \le \mathbb{C}^4$ with
$V \not\perp e_1$ and $e_4 = (0, 0, 0, 1)^t \notin V$, there exists a unique tuple
$(\alpha, \beta, \gamma, \delta) \in J^{(q,2)}$ such that $\mathrm{diag}(1, R, 1) V =
V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$ for some $R \in \mathrm{SO}(2)$. -/
theorem classification_of_planes_C4_so2_nondeg {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    (hV : Module.finrank ℂ V = 2) (hnotperp : ∃ w ∈ V, ⟪qPauliVec1A, w⟫_ℂ ≠ 0)
    (hnondeg : (WithLp.toLp 2 ![0, 0, 0, 1] : EuclideanSpace ℂ (Fin 4)) ∉ V) :
    ∃! p : ℂ × ℝ × ℂ × ℂ,
      InIndexSetQ2 p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          V.map (blockDiag1SO21 R).toLinearMap =
            qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨v, hv_mem, hv0_orth, hmid⟩ :=
    (e4_notMem_iff_exists_orth_middle_ne_zero hV hnotperp).mp hnondeg
  rw [inner_qPauliVec1A_right] at hv0_orth
  have hu_ne : (WithLp.toLp 2 ![v 1, v 2] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun hu0 ↦ by
    rcases hmid with h1 | h2
    · exact h1 (congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hu0)
    · exact h2 (congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hu0)
  obtain ⟨c₀, R₀, β, hβ_mem, hc₀⟩ := exists_so2_smul_eq_c2CanonVec hu_ne
  let δ₀ := c₀ * v 3
  have hv_fst : c₀ • blockDiag1SO21 R₀ v = qPauliVec2Fst β δ₀ :=
    smul_blockDiag1SO21_eq_qPauliVec2Fst hv0_orth hc₀
  obtain ⟨w_raw, hw_raw_mem, hw_raw0⟩ := hnotperp
  rw [inner_qPauliVec1A_right] at hw_raw0
  let w₁ := (w_raw 0)⁻¹ • blockDiag1SO21 R₀ w_raw
  have hu₁_inner_ne : ⟪qPauliVec2Fst β δ₀, qPauliVec2Fst β δ₀⟫_ℂ ≠ 0 :=
    inner_self_ne_zero.mpr (qPauliVec2Fst_ne_zero β δ₀)
  let w_perp := w₁ - (⟪qPauliVec2Fst β δ₀, w₁⟫_ℂ / ⟪qPauliVec2Fst β δ₀, qPauliVec2Fst β δ₀⟫_ℂ) •
    qPauliVec2Fst β δ₀
  have hw_perp0 : w_perp 0 = 1 := by simp [w_perp, w₁, inv_mul_cancel₀ hw_raw0]
  have hw_perp_orth : ⟪qPauliVec2Fst β δ₀, w_perp⟫_ℂ = 0 := by
    simp only [w_perp, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hu₁_inner_ne, sub_self]
  let α₀ := w_perp 2; let γ := w_perp 3
  have hw_perp_eq : w_perp = qPauliVec2Snd α₀ β γ δ₀ :=
    eq_qPauliVec2Snd_of_orth hw_perp0 hw_perp_orth
  have hW₀ : V.map (blockDiag1SO21 R₀).toLinearMap = qPauliSpace2 α₀ β γ δ₀ := by
    have hu₁_mem : qPauliVec2Fst β δ₀ ∈ V.map (blockDiag1SO21 R₀).toLinearMap := by
      rw [← hv_fst]
      exact (V.map (blockDiag1SO21 R₀).toLinearMap).smul_mem c₀ (Submodule.mem_map_of_mem hv_mem)
    have hw₁_mem : w₁ ∈ V.map (blockDiag1SO21 R₀).toLinearMap :=
      (V.map (blockDiag1SO21 R₀).toLinearMap).smul_mem (w_raw 0)⁻¹
        (Submodule.mem_map_of_mem hw_raw_mem)
    have hwp_mem : qPauliVec2Snd α₀ β γ δ₀ ∈ V.map (blockDiag1SO21 R₀).toLinearMap := by
      rw [← hw_perp_eq]
      exact (V.map (blockDiag1SO21 R₀).toLinearMap).sub_mem hw₁_mem
        ((V.map (blockDiag1SO21 R₀).toLinearMap).smul_mem _ hu₁_mem)
    exact span_eq_plane_of_zero_one
      (by rw [LinearEquiv.finrank_map_eq (blockDiag1SO21 R₀).toLinearEquiv, hV])
      hu₁_mem hwp_mem (qPauliVec2Fst_ne_zero β δ₀) rfl rfl
  obtain ⟨c₁, R₁, hc₁_stab, hJ1⟩ := exists_stabilizer_scale_inIndexSetQ1C hβ_mem δ₀ α₀
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ (c2CanonVec_ne_zero β) (by simpa [h0] using hc₁_stab.symm)
  let δ := c₁ * δ₀
  have hv₁_fst : c₁ • blockDiag1SO21 R₁ (qPauliVec2Fst β δ₀) = qPauliVec2Fst β δ :=
    smul_blockDiag1SO21_eq_qPauliVec2Fst rfl (by simpa [c2CanonVec_def] using hc₁_stab)
  let w' := blockDiag1SO21 R₁ (qPauliVec2Snd α₀ β γ δ₀)
  let α := w' 2
  have hw'_orth : ⟪qPauliVec2Fst β δ, w'⟫_ℂ = 0 := by
    rw [← hv₁_fst, inner_smul_left, inner_blockDiag1SO21, inner_qPauliVec2Fst_qPauliVec2Snd,
      mul_zero]
  have hw'_eq : w' = qPauliVec2Snd α β γ δ := by
    have h := eq_qPauliVec2Snd_of_orth (by simp [w']) hw'_orth
    simpa [w', α] using h
  have hα_when_δ0 : δ = 0 → α = c₁ * α₀ := fun hδ0 ↦ by
    have hδ₀_zero : δ₀ = 0 := (mul_eq_zero.mp hδ0).resolve_left hc₁_ne
    obtain ⟨_, hcases⟩ := (smul_so2_c2CanonVec_eq_iff hβ_mem hβ_mem c₁ R₁).mp hc₁_stab
    rcases hcases with ⟨hβ1, x, y, _, rfl, hR₁⟩ | ⟨_, ε, _, rfl, hR₁⟩
    · simp only [α, w', hδ₀_zero, blockDiag1SO21_apply_two, hR₁, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, qPauliVec2Snd_one, qPauliVec2Snd_two,
        star_zero, mul_zero, sub_zero, Complex.ofReal_mul]
      have hβsq : (β : ℂ) * (β : ℂ) = 1 := by rcases hβ1 with rfl | rfl <;> norm_num
      calc ((β : ℂ) * (y : ℂ)) * (Complex.I * α₀ * (β : ℂ)) + (x : ℂ) * α₀
          = (x : ℂ) * α₀ + Complex.I * (y : ℂ) * α₀ * ((β : ℂ) * (β : ℂ)) := by ring
        _ = ((x : ℂ) + Complex.I * (y : ℂ)) * α₀ := by rw [hβsq]; ring
    · simp [α, w', hR₁]
  have hJ2 : InIndexSetQ2 α β γ δ := by
    obtain ⟨_, hb1, hb2, hi1, hi2⟩ := (inIndexSetQ1C_def δ β (c₁ * α₀)).mp hJ1
    exact (inIndexSetQ2_def α β γ δ).mpr ⟨hβ_mem, hb1,
      fun ⟨hb, hδ0⟩ ↦ (hα_when_δ0 hδ0).symm ▸ hb2 ⟨hb, hδ0⟩,
      hi1, fun ⟨hi, hδ0⟩ ↦ (hα_when_δ0 hδ0).symm ▸ hi2 ⟨hi, hδ0⟩⟩
  let R := R₁ * R₀
  have hmap : V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2 α β γ δ := by
    rw [← map_blockDiag1SO21_map, hW₀]
    have hm_fst : qPauliVec2Fst β δ ∈
        (qPauliSpace2 α₀ β γ δ₀).map (blockDiag1SO21 R₁).toLinearMap := by
      rw [← hv₁_fst]
      exact ((qPauliSpace2 α₀ β γ δ₀).map (blockDiag1SO21 R₁).toLinearMap).smul_mem c₁
        (Submodule.mem_map_of_mem
          (by rw [qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert _ _)))
    have hm_snd : qPauliVec2Snd α β γ δ ∈
        (qPauliSpace2 α₀ β γ δ₀).map (blockDiag1SO21 R₁).toLinearMap := by
      rw [← hw'_eq]
      exact Submodule.mem_map_of_mem
        (by rw [qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    exact span_eq_plane_of_zero_one
      (by rw [LinearEquiv.finrank_map_eq (blockDiag1SO21 R₁).toLinearEquiv, finrank_qPauliSpace2])
      hm_fst hm_snd (qPauliVec2Fst_ne_zero β δ) rfl rfl
  refine ⟨(α, β, γ, δ), ⟨hJ2, R, hmap⟩, fun ⟨p1, p2, p3, p4⟩ ⟨hpJ, Rp, hRp⟩ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ :=
    (qPauliSpace2_orbit_eq_iff hpJ hJ2).mp (orbit_eq_of_common_source hRp hmap)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- **Complete classification of all planes $V \not\perp e_1$ in $\mathbb{C}^4$ up to
$\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$)**: every two-dimensional subspace
$V \le \mathbb{C}^4$ with $V \not\perp e_1$ satisfies exclusively one of:
(1) $V = \mathrm{qPauliSpace2Diag}$ ($\mathrm{span}\{e_1, e_4\}$),
(2) $\mathrm{diag}(1, R, 1) V = \mathrm{qPauliSpace2DiagOff}\;\kappa\;\beta$ for a unique
$(\kappa, \beta) \in \mathrm{InIndexSetQ2DiagOff}$ and some $R \in \mathrm{SO}(2)$, or
(3) $\mathrm{diag}(1, R, 1) V = V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$ for a unique
$(\alpha, \beta, \gamma, \delta) \in J^{(q,2)}$ and some $R \in \mathrm{SO}(2)$. -/
theorem classification_of_planes_C4_so2_complete {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    (hV : Module.finrank ℂ V = 2) (hnotperp : ∃ w ∈ V, ⟪qPauliVec1A, w⟫_ℂ ≠ 0) :
    (V = qPauliSpace2Diag ∧
      (¬ ∃ (p : ℂ × ℝ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        InIndexSetQ2DiagOff p.1 p.2 ∧
          V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2DiagOff p.1 p.2) ∧
      (¬ ∃ (p : ℂ × ℝ × ℂ × ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        V.map (blockDiag1SO21 R).toLinearMap =
          qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2)) ∨
    ((∃! p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2DiagOff p.1 p.2) ∧
      V ≠ qPauliSpace2Diag ∧
      (¬ ∃ (p : ℂ × ℝ × ℂ × ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        V.map (blockDiag1SO21 R).toLinearMap =
          qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2)) ∨
    ((∃! p : ℂ × ℝ × ℂ × ℂ, InIndexSetQ2 p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          V.map (blockDiag1SO21 R).toLinearMap =
            qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      V ≠ qPauliSpace2Diag ∧
      (¬ ∃ (p : ℂ × ℝ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        InIndexSetQ2DiagOff p.1 p.2 ∧
          V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2DiagOff p.1 p.2)) := by
  let e4 : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
  have he4_fix : ∀ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ, blockDiag1SO21 R e4 = e4 := by
    intro R; ext i; fin_cases i <;> simp [e4]
  by_cases he4 : e4 ∈ V
  · have hno_q2 : ¬ ∃ (p : ℂ × ℝ × ℂ × ℂ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      rintro ⟨p, R, hR⟩
      exact e4_notMem_qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2
        (by change e4 ∈ _; rw [← hR, ← he4_fix R]; exact Submodule.mem_map_of_mem he4)
    obtain ⟨w_raw, hw_raw_mem, hw_raw0⟩ := hnotperp
    rw [inner_qPauliVec1A_right] at hw_raw0
    let w₁ := (w_raw 0)⁻¹ • w_raw
    let u := w₁ - (w₁ 3) • e4
    have hu_mem : u ∈ V :=
      V.sub_mem (V.smul_mem (w_raw 0)⁻¹ hw_raw_mem) (V.smul_mem (w₁ 3) he4)
    have hu0 : u 0 = 1 := by simp [u, w₁, e4, inv_mul_cancel₀ hw_raw0]
    have hu3 : u 3 = 0 := by simp [u, e4]
    have he4_ne : e4 ≠ 0 := fun h0 ↦ by
      simpa [e4] using congrArg (fun z : EuclideanSpace ℂ (Fin 4) ↦ z 3) h0
    have hV_span : V = Submodule.span ℂ {e4, u} :=
      span_eq_plane_of_zero_one hV he4 hu_mem he4_ne rfl hu0
    by_cases humid : u 1 = 0 ∧ u 2 = 0
    · have hu_eq : u = qPauliVec1A := by ext i; fin_cases i <;> simp [hu0, humid.1, humid.2, hu3]
      have hV_diag : V = qPauliSpace2Diag := by
        rw [hV_span, hu_eq, qPauliSpace2Diag_def, Set.pair_comm]
      refine Or.inl ⟨hV_diag, ?_, hno_q2⟩
      rintro ⟨⟨κ, β⟩, R, hJ, hR⟩
      rw [hV_diag, map_blockDiag1SO21_qPauliSpace2Diag] at hR
      have hmem : qPauliVec2DiagOff κ β ∈ qPauliSpace2Diag := hR.symm ▸ qPauliVec2DiagOff_mem κ β
      exact ((inIndexSetQ2DiagOff_def κ β).mp hJ).1 (((mem_qPauliSpace2Diag_iff _).mp hmem).1)
    · let u_mid : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![u 1, u 2]
      have hu_mid_ne : u_mid ≠ 0 := fun h0 ↦ humid
        ⟨congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) h0,
          congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) h0⟩
      obtain ⟨c₀, R₀, β, hβ_mem, hc₀⟩ := exists_so2_smul_eq_c2CanonVec hu_mid_ne
      have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ (c2CanonVec_ne_zero β) (by simpa [h0] using hc₀.symm)
      let κ₀ := c₀⁻¹
      obtain ⟨μ, R₁_inv, hstab, hJ1⟩ := exists_stabilizer_scale_inIndexSetQ1C hβ_mem κ₀ 0
      have hμ_ne : μ ≠ 0 := fun h0 ↦ (c2CanonVec_ne_zero β) (by simpa [h0] using hstab.symm)
      let κ := μ * κ₀
      have hκ_ne : κ ≠ 0 := mul_ne_zero hμ_ne (inv_ne_zero hc₀_ne)
      rw [mul_zero] at hJ1
      have hJ_off : InIndexSetQ2DiagOff κ β :=
        (inIndexSetQ2DiagOff_iff_inIndexSetQ1C hκ_ne β).mpr hJ1
      let R := R₁_inv⁻¹ * R₀
      have hR₁_act : soActLinearIsometryEquiv R₁_inv⁻¹ (c2CanonVec β) = μ • c2CanonVec β := by
        rw [← soActLinearIsometryEquiv_symm, LinearIsometryEquiv.symm_apply_eq, map_smul, hstab]
      have hu_rot : blockDiag1SO21 R u = qPauliVec2DiagOff κ β := by
        have hmid_rot : WithLp.toLp 2 ![blockDiag1SO21 R u 1, blockDiag1SO21 R u 2] =
            κ • c2CanonVec β := by
          rw [blockDiag1SO21_middle]
          change soActLinearIsometryEquiv (R₁_inv⁻¹ * R₀) u_mid = κ • c2CanonVec β
          have hR₀_u : soActLinearIsometryEquiv R₀ u_mid = κ₀ • c2CanonVec β := by
            rw [← hc₀, smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
          rw [soActLinearIsometryEquiv_mul, LinearIsometryEquiv.trans_apply, hR₀_u, map_smul,
            hR₁_act, smul_smul, mul_comm κ₀ μ]
        ext i; fin_cases i
        · simp [hu0]
        · simpa using congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hmid_rot
        · simpa [mul_comm, mul_left_comm] using
            congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hmid_rot
        · simp [hu3]
      have hmap : V.map (blockDiag1SO21 R).toLinearMap = qPauliSpace2DiagOff κ β := by
        rw [hV_span, Submodule.map_span, Set.image_pair]
        change Submodule.span ℂ {blockDiag1SO21 R e4, blockDiag1SO21 R u} = _
        rw [he4_fix R, hu_rot, qPauliSpace2DiagOff_def]
      refine Or.inr (Or.inl ⟨⟨(κ, β), ⟨hJ_off, R, hmap⟩, fun ⟨p1, p2⟩ ⟨hpJ, Rp, hRp⟩ ↦ ?_⟩,
        ?_, hno_q2⟩)
      · obtain ⟨h1, h2⟩ :=
          (qPauliSpace2DiagOff_orbit_eq_iff hpJ hJ_off).mp (orbit_eq_of_common_source hRp hmap)
        exact Prod.ext h1 h2
      · intro hdiag
        rw [hdiag, map_blockDiag1SO21_qPauliSpace2Diag] at hmap
        have hmem : qPauliVec2DiagOff κ β ∈ qPauliSpace2Diag :=
          hmap.symm ▸ qPauliVec2DiagOff_mem κ β
        exact hκ_ne (((mem_qPauliSpace2Diag_iff _).mp hmem).1)
  · refine Or.inr (Or.inr ⟨classification_of_planes_C4_so2_nondeg hV hnotperp he4, ?_, ?_⟩)
    · intro hdiag; exact he4 (hdiag ▸ (mem_qPauliSpace2Diag_iff e4).mpr ⟨rfl, rfl⟩)
    · rintro ⟨⟨κ, β⟩, R, _, hR⟩
      have hmem : e4 ∈ V.map (blockDiag1SO21 R).toLinearMap :=
        hR.symm ▸ (mem_qPauliSpace2DiagOff_iff κ β e4).mpr ⟨by simp [e4], by simp [e4]⟩
      rw [mem_map_blockDiag1SO21_iff, he4_fix] at hmem
      exact he4 hmem

end TwoEdgePauliSpaces

end Papers.arxiv_2507_15534
