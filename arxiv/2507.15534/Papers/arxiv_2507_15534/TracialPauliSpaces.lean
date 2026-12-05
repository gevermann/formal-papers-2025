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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2507_15534.CanonLineStabilizers

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Classification of Tracial Pauli Spaces in $\mathbb{C}^4$

Classification of one-dimensional subspaces (lines) and two-dimensional subspaces (planes not
orthogonal to $e_1 = (1, 0, 0, 0)^t$) of `EuclideanSpace ℂ (Fin 4)` up to block-diagonal
$\mathrm{SO}(3)$ rotations $\mathrm{diag}(1, R)$ of the last three coordinates under standard Lean
axioms (`arXiv:2507.15534v2`, Sections 5 and 6).

## Main declarations
* `Papers.arxiv_2507_15534.pauliVec1A`, `Papers.arxiv_2507_15534.pauliSpace1A`,
  `Papers.arxiv_2507_15534.pauliVec1B`, `Papers.arxiv_2507_15534.pauliSpace1B`: canonical
  one-dimensional tracial Pauli spanning vectors and subspaces in $\mathbb{C}^4$.
* `Papers.arxiv_2507_15534.InIndexSet1B`, `Papers.arxiv_2507_15534.pauliSpace1B_orbit_eq_iff`,
  `Papers.arxiv_2507_15534.classification_of_lines_C4_so3`: canonical index set $J^{(1B)}$ and
  unique orbit classification of lines in $\mathbb{C}^4$ under $\mathrm{diag}(1, \mathrm{SO}(3))$.
* `Papers.arxiv_2507_15534.pauliVec2Fst`, `Papers.arxiv_2507_15534.pauliVec2Snd`,
  `Papers.arxiv_2507_15534.pauliSpace2`: canonical spanning vectors and two-dimensional tracial
  Pauli subspaces $V^{(2)}_{\beta,\gamma,\delta} \le \mathbb{C}^4$.
* `Papers.arxiv_2507_15534.InPaperLiteralIndexSet2`,
  `Papers.arxiv_2507_15534.not_inPaperLiteralIndexSet2_of_ratio_pm_I`,
  `Papers.arxiv_2507_15534.not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero_one_I`,
  `Papers.arxiv_2507_15534.not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero`: literal printed
  index predicate for $J^{(2)}$ and concrete plane counterexamples.
* `Papers.arxiv_2507_15534.InIndexSet2`, `Papers.arxiv_2507_15534.pauliSpace2_orbit_eq_iff`,
  `Papers.arxiv_2507_15534.classification_of_planes_C4_so3`: repaired canonical index set
  $J^{(2)}$ and unique orbit classification of planes $V \le \mathbb{C}^4$ with $V \not\perp e_1$
  under $\mathrm{diag}(1, \mathrm{SO}(3))$.

## Source correspondence
* `\label{t1e::lemma:classification_of_lines_V}`
  (`Chapter/5_tracial_1edge.tex`): `pauliVec1A`, `pauliSpace1A`,
  `pauliVec1B`, `pauliSpace1B`, `finrank_pauliSpace1A`, `finrank_pauliSpace1B`,
  `pauliSpace1B_orbit_eq_iff`, `classification_of_lines_C4_so3`.
* `\label{tra::eq:J^(1B)}` (`Chapter/5_tracial_1edge.tex`):
  `InIndexSet1B`.
* `\label{t2e::lemma:classification_of_planes_V}`
  (`Chapter/6_tracial_2edges.tex`): `pauliVec2Fst`, `pauliVec2Snd`,
  `pauliSpace2`, `inner_pauliVec2Fst_pauliVec2Snd`, `finrank_pauliSpace2`,
  `pauliSpace2_orbit_eq_iff`, `classification_of_planes_C4_so3`.
* `\label{tra::eq:J^(2)}` (`Chapter/6_tracial_2edges.tex`):
  `InPaperLiteralIndexSet2`, `not_inPaperLiteralIndexSet2_of_ratio_pm_I`,
  `not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero_one_I`,
  `not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero`, `InIndexSet2`.

## Formalization Notes
* In `arXiv:2507.15534v2`, `Chapter/6_tracial_2edges.tex`, line 30, $R \in \mathrm{SO}(2)$ is a
  typographical slip
  for $R \in \mathrm{SO}(3)$ (as used throughout the proof on lines 67 and 111).
* In `\label{tra::eq:J^(2)}` (`Chapter/6_tracial_2edges.tex`, lines 34–38 and line 219), the
  printed $\beta = 0$ phase relation $\arg(\delta) = \arg(\gamma) + \pi$ conflicts with the proof's
  canonical $\mathrm{O}(2)$ representative $(\gamma, \delta)^t = \kappa (1, i\eta)^t$ ($\eta \in
  [0, 1]$, lines 195–203), where $\delta = i \eta \gamma$ has phase shift $+\pi/2$ when $\eta > 0$
  and $\gamma \neq 0$, and vanishes when $\eta = 0$ or $\gamma = 0$. In particular, no triple
  $(0, \gamma, \delta)$ with $\gamma / \delta = \pm i$ satisfies the printed predicate
  (`not_inPaperLiteralIndexSet2_of_ratio_pm_I`), so the plane $V^{(2)}_{0, 1, i}$ has no
  $\mathrm{diag}(1, \mathrm{SO}(3))$-representative in `InPaperLiteralIndexSet2`
  (`not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero_one_I`), and likewise the plane
  $V^{(2)}_{0, 0, 0}$ has no representative in `InPaperLiteralIndexSet2`
  (`not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero`). Formulating the $\beta = 0$ branch
  directly via $\delta = i \eta \gamma$ with $\eta \in [0, 1]$ (`InIndexSet2`) yields exact
  existence and uniqueness (`classification_of_planes_C4_so3`).
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2507_15534

/-! ### 1. One-Dimensional Tracial Pauli Spaces in `ℂ⁴` -/

section OneEdgePauliSpaces

/-- Canonical basis vector $e_1 = (1, 0, 0, 0)^t \in \mathbb{C}^4$ spanning the identity Pauli line
$V^{(1A)}$. -/
def pauliVec1A : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![1, 0, 0, 0]

/-- Definitional formula for `pauliVec1A`. -/
theorem pauliVec1A_def : pauliVec1A = WithLp.toLp 2 ![1, 0, 0, 0] := by rfl

/-- Coordinate `0` of `pauliVec1A`. -/
@[simp, grind =] theorem pauliVec1A_zero : pauliVec1A 0 = 1 := by rfl

/-- Coordinate `1` of `pauliVec1A`. -/
@[simp, grind =] theorem pauliVec1A_one : pauliVec1A 1 = 0 := by rfl

/-- Coordinate `2` of `pauliVec1A`. -/
@[simp, grind =] theorem pauliVec1A_two : pauliVec1A 2 = 0 := by rfl

/-- Coordinate `3` of `pauliVec1A`. -/
@[simp, grind =] theorem pauliVec1A_three : pauliVec1A 3 = 0 := by rfl

/-- `pauliVec1A` coincides with `EuclideanSpace.single 0 1`. -/
theorem pauliVec1A_eq_single : pauliVec1A = EuclideanSpace.single (0 : Fin 4) (1 : ℂ) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- `pauliVec1A` is nonzero. -/
@[simp]
theorem pauliVec1A_ne_zero : pauliVec1A ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) h
  simp at h0

/-- The complex inner product with `pauliVec1A` extracts coordinate `0`. -/
@[simp, grind =]
theorem inner_pauliVec1A_apply (v : EuclideanSpace ℂ (Fin 4)) :
    ⟪pauliVec1A, v⟫_ℂ = v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp

/-- Every block-diagonal rotation `blockDiag1SO3 R` fixes `pauliVec1A`. -/
@[simp, grind =]
theorem blockDiag1SO3_pauliVec1A (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    blockDiag1SO3 R pauliVec1A = pauliVec1A := by
  ext i
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
  fin_cases j <;> simp

/-- Canonical one-dimensional Pauli subspace $V^{(1A)} = \mathrm{span}_{\mathbb{C}}\{e_1\} \le
\mathbb{C}^4$. -/
def pauliSpace1A : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {pauliVec1A}

/-- Definitional formula for `pauliSpace1A`. -/
theorem pauliSpace1A_def : pauliSpace1A = Submodule.span ℂ {pauliVec1A} := by rfl

/-- Membership characterization for `pauliSpace1A`. -/
@[simp, grind =]
theorem mem_pauliSpace1A_iff (v : EuclideanSpace ℂ (Fin 4)) :
    v ∈ pauliSpace1A ↔ ∃ c : ℂ, c • pauliVec1A = v := by
  rw [pauliSpace1A_def, Submodule.mem_span_singleton]

/-- `pauliSpace1A` has complex dimension $1$. -/
@[simp]
theorem finrank_pauliSpace1A : Module.finrank ℂ pauliSpace1A = 1 := by
  rw [pauliSpace1A_def]
  exact finrank_span_singleton pauliVec1A_ne_zero

/-- `pauliSpace1A` is invariant under `blockDiag1SO3 R` for every $R \in \mathrm{SO}(3)$. -/
@[simp, grind =]
theorem map_blockDiag1SO3_pauliSpace1A (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    pauliSpace1A.map (blockDiag1SO3 R).toLinearMap = pauliSpace1A := by
  rw [pauliSpace1A_def, Submodule.map_span, Set.image_singleton]
  simp

/-- Canonical spanning vector $(\alpha, 1, i\beta, 0)^t \in \mathbb{C}^4$ for one-dimensional
tracial Pauli subspaces of type $(1B)$. -/
def pauliVec1B (α : ℂ) (β : ℝ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![α, 1, Complex.I * β, 0]

/-- Definitional formula for `pauliVec1B`. -/
theorem pauliVec1B_def (α : ℂ) (β : ℝ) :
    pauliVec1B α β = WithLp.toLp 2 ![α, 1, Complex.I * β, 0] := by rfl

/-- Coordinate `0` of `pauliVec1B α β`. -/
@[simp, grind =] theorem pauliVec1B_zero (α : ℂ) (β : ℝ) : pauliVec1B α β 0 = α := by rfl

/-- Coordinate `1` of `pauliVec1B α β`. -/
@[simp, grind =] theorem pauliVec1B_one (α : ℂ) (β : ℝ) : pauliVec1B α β 1 = 1 := by rfl

/-- Coordinate `2` of `pauliVec1B α β`. -/
@[simp, grind =]
theorem pauliVec1B_two (α : ℂ) (β : ℝ) : pauliVec1B α β 2 = Complex.I * β := by rfl

/-- Coordinate `3` of `pauliVec1B α β`. -/
@[simp, grind =] theorem pauliVec1B_three (α : ℂ) (β : ℝ) : pauliVec1B α β 3 = 0 := by rfl

/-- `pauliVec1B α β` is nonzero for all $\alpha \in \mathbb{C}$ and $\beta \in \mathbb{R}$. -/
@[simp]
theorem pauliVec1B_ne_zero (α : ℂ) (β : ℝ) : pauliVec1B α β ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 1) h
  simp at h1

/-- Canonical one-dimensional Pauli subspace
$V^{(1B)}_{\alpha,\beta} = \mathrm{span}_{\mathbb{C}}\{(\alpha, 1, i\beta, 0)^t\} \le
\mathbb{C}^4$. -/
def pauliSpace1B (α : ℂ) (β : ℝ) : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {pauliVec1B α β}

/-- Definitional formula for `pauliSpace1B`. -/
theorem pauliSpace1B_def (α : ℂ) (β : ℝ) :
    pauliSpace1B α β = Submodule.span ℂ {pauliVec1B α β} := by rfl

/-- Membership characterization for `pauliSpace1B α β`. -/
@[simp, grind =]
theorem mem_pauliSpace1B_iff (α : ℂ) (β : ℝ) (v : EuclideanSpace ℂ (Fin 4)) :
    v ∈ pauliSpace1B α β ↔ ∃ c : ℂ, c • pauliVec1B α β = v := by
  rw [pauliSpace1B_def, Submodule.mem_span_singleton]

/-- `pauliSpace1B α β` has complex dimension $1$. -/
@[simp]
theorem finrank_pauliSpace1B (α : ℂ) (β : ℝ) : Module.finrank ℂ (pauliSpace1B α β) = 1 := by
  rw [pauliSpace1B_def]
  exact finrank_span_singleton (pauliVec1B_ne_zero α β)

/-- Canonical parameter set $J^{(1B)}$ for one-dimensional tracial Pauli spaces of type $(1B)$:
$\beta \in [0, 1]$, $\alpha \in [0, \infty)$ when $\beta = 1$, and $\arg(\alpha) \in [0, \pi)$ when
$\beta \in [0, 1)$. -/
def InIndexSet1B (α : ℂ) (β : ℝ) : Prop :=
  β ∈ Set.Icc (0 : ℝ) 1 ∧
    (β = 1 → IsNonnegRealComplex α) ∧
    (β ∈ Set.Ico (0 : ℝ) 1 → InArgHalfPlane α)

/-- Definitional characterization of `InIndexSet1B`. -/
theorem inIndexSet1B_def (α : ℂ) (β : ℝ) :
    InIndexSet1B α β ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        (β = 1 → IsNonnegRealComplex α) ∧
        (β ∈ Set.Ico (0 : ℝ) 1 → InArgHalfPlane α) := by rfl

/-- Simp and grind characterization of `InIndexSet1B`. -/
@[simp, grind =]
theorem inIndexSet1B_iff (α : ℂ) (β : ℝ) :
    InIndexSet1B α β ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        (β = 1 → IsNonnegRealComplex α) ∧
        (β ∈ Set.Ico (0 : ℝ) 1 → InArgHalfPlane α) :=
  inIndexSet1B_def α β

/-- Equivalence of `InIndexSet1B` with the literal `Complex.arg` formulation on $[0, \pi)$. -/
theorem inIndexSet1B_iff_arg (α : ℂ) (β : ℝ) :
    InIndexSet1B α β ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        (β = 1 → IsNonnegRealComplex α) ∧
        (β ∈ Set.Ico (0 : ℝ) 1 → 0 ≤ α.arg ∧ α.arg < Real.pi) := by
  rw [inIndexSet1B_def, inArgHalfPlane_def]

private def tailVec (v : EuclideanSpace ℂ (Fin 4)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ v j.succ

private lemma tailVec_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin 4)) :
    tailVec (c • v) = c • tailVec v := by
  ext j; simp [tailVec]

private lemma tailVec_pauliVec1B (α : ℂ) (β : ℝ) :
    tailVec (pauliVec1B α β) = c3CanonVec β := by
  ext j; fin_cases j <;> simp [tailVec]

private lemma tailVec_blockDiag1SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℂ (Fin 4)) :
    tailVec (blockDiag1SO3 R v) = soActLinearIsometryEquiv R (tailVec v) := by
  ext j; simp [tailVec]

private lemma eq_of_zero_and_tailVec {u w : EuclideanSpace ℂ (Fin 4)}
    (h0 : u 0 = w 0) (ht : tailVec u = tailVec w) : u = w := by
  ext i
  exact Fin.cases h0 (fun j ↦ congrArg (fun z : EuclideanSpace ℂ (Fin 3) ↦ z j) ht) i

private lemma map_blockDiag1SO3_mul_submodule
    (S R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) :
    (V.map (blockDiag1SO3 R).toLinearMap).map (blockDiag1SO3 S).toLinearMap =
      V.map (blockDiag1SO3 (S * R)).toLinearMap := by
  rw [← Submodule.map_comp]
  congr 1
  ext v
  simp [blockDiag1SO3_mul]

private def so3Rot01 (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  so2BlockSucc ⟨Matrix.of ![![x, -y], ![y, x]], by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨rfl, by simp, by simpa using hxy⟩⟩

private def so3Sign01 (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  so2BlockSucc ⟨Matrix.of ![![ε, 0], ![0, ε]], by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    rcases hε with rfl | rfl <;> simp⟩

/-- No rotation `blockDiag1SO3 R` carries `pauliSpace1A` to `pauliSpace1B α β`. -/
theorem map_blockDiag1SO3_pauliSpace1A_ne_pauliSpace1B
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (α : ℂ) (β : ℝ) :
    pauliSpace1A.map (blockDiag1SO3 R).toLinearMap ≠ pauliSpace1B α β := by
  rw [map_blockDiag1SO3_pauliSpace1A]
  intro heq
  have hmem : pauliVec1B α β ∈ pauliSpace1A := by
    rw [heq, pauliSpace1B_def]
    exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := (mem_pauliSpace1A_iff _).mp hmem
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 1) hc
  simp at h1

/-- Two canonical lines `pauliSpace1B α β` and `pauliSpace1B α' β'` with parameters in $J^{(1B)}$
lie in the same `blockDiag1SO3` orbit if and only if $(\alpha, \beta) = (\alpha', \beta')$. -/
theorem pauliSpace1B_orbit_eq_iff {α α' : ℂ} {β β' : ℝ}
    (h : InIndexSet1B α β) (h' : InIndexSet1B α' β') :
    (∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (pauliSpace1B α β).map (blockDiag1SO3 R).toLinearMap = pauliSpace1B α' β') ↔
      α = α' ∧ β = β' := by
  obtain ⟨hβ, h1, hlt⟩ := (inIndexSet1B_def α β).mp h
  obtain ⟨hβ', h1', hlt'⟩ := (inIndexSet1B_def α' β').mp h'
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨1, by simp⟩⟩
  have hmem : pauliVec1B α' β' ∈ (pauliSpace1B α β).map (blockDiag1SO3 R).toLinearMap := by
    rw [hR, pauliSpace1B_def]
    exact Submodule.subset_span rfl
  rw [pauliSpace1B_def, Submodule.map_span, Set.image_singleton,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 : c * α = α' := by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) hc
  have htail : c • soActLinearIsometryEquiv R (c3CanonVec β) = c3CanonVec β' := by
    have ht := congrArg tailVec hc
    change tailVec (c • blockDiag1SO3 R (pauliVec1B α β)) = tailVec (pauliVec1B α' β') at ht
    rwa [tailVec_smul, tailVec_blockDiag1SO3, tailVec_pauliVec1B, tailVec_pauliVec1B] at ht
  obtain ⟨rfl, hcases⟩ := (smul_so3_c3CanonVec_eq_iff hβ hβ' c R).mp htail
  refine ⟨?_, rfl⟩
  rcases hcases with ⟨rfl, x, y, hxy, hc_eq, -⟩ | ⟨hioo, ε, hε, rfl, -⟩ | ⟨rfl, ε, -, hε, rfl, -⟩
  · have hc_norm : ‖c‖ = 1 := by
      rw [hc_eq, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      simpa [sq] using hxy
    exact eq_of_isNonnegRealComplex_of_norm_eq_one_mul hc_norm (h1 rfl) (h1' rfl) h0.symm
  · have hico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hioo.1.le, hioo.2⟩
    refine eq_of_inArgHalfPlane_of_eq_or_eq_neg (hlt hico) (hlt' hico) ?_
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using h0)
    · push_cast at h0; exact Or.inr (by linear_combination -h0)
  · have hico : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, zero_lt_one⟩
    refine eq_of_inArgHalfPlane_of_eq_or_eq_neg (hlt hico) (hlt' hico) ?_
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using h0)
    · push_cast at h0; exact Or.inr (by linear_combination -h0)

private lemma exists_pauliSpace1B_of_ne_pauliSpace1A
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    (hV : Module.finrank ℂ V = 1) (hne : V ≠ pauliSpace1A) :
    ∃ α β, InIndexSet1B α β ∧
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        V.map (blockDiag1SO3 R).toLinearMap = pauliSpace1B α β := by
  have hex_v : ∃ v ∈ V, tailVec v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) (by rw [hV, finrank_pauliSpace1A])
    have ht := hall v hv
    refine (mem_pauliSpace1A_iff v).mpr ⟨v 0, eq_of_zero_and_tailVec (by simp) ?_⟩
    rw [tailVec_smul, ht]
    ext j; fin_cases j <;> simp [tailVec]
  obtain ⟨v, hv_mem, htail_ne⟩ := hex_v
  have hv_ne : v ≠ 0 := fun h0 ↦ htail_ne (by ext j; simp [tailVec, h0])
  have hspan_v : Submodule.span ℂ {v} = V :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      (by rw [finrank_span_singleton hv_ne, hV])
  obtain ⟨c₀, R₀, β, hβ, hc₀⟩ := exists_so3_smul_eq_c3CanonVec htail_ne
  have hc₀_ne : c₀ ≠ 0 := by rintro rfl; exact c3CanonVec_ne_zero β (by simpa using hc₀.symm)
  let α₀ : ℂ := c₀ * v 0
  have hvec₀ : c₀ • blockDiag1SO3 R₀ v = pauliVec1B α₀ β :=
    eq_of_zero_and_tailVec (by simp [α₀])
      (by rw [tailVec_smul, tailVec_blockDiag1SO3, hc₀, tailVec_pauliVec1B])
  have hmap₀ : V.map (blockDiag1SO3 R₀).toLinearMap = pauliSpace1B α₀ β := by
    rw [← hspan_v, Submodule.map_span, Set.image_singleton, pauliSpace1B_def, ← hvec₀]
    exact (Submodule.span_singleton_smul_eq hc₀_ne.isUnit _).symm
  by_cases hβ1 : β = 1
  · subst hβ1
    obtain ⟨u, hu_norm, hu_nonneg⟩ := exists_norm_eq_one_isNonnegRealComplex_mul α₀
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have hn : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
      simpa [Complex.normSq_apply, sq] using hn
    let S := so3Rot01 u.re u.im hu_sq
    have hS_tail : u • soActLinearIsometryEquiv S (c3CanonVec 1) = c3CanonVec 1 := by
      refine (smul_so3_c3CanonVec_eq_iff ⟨zero_le_one, le_refl 1⟩ ⟨zero_le_one, le_refl 1⟩
        u S).mpr ⟨rfl, Or.inl ⟨rfl, u.re, u.im, hu_sq, ?_, ?_⟩⟩
      · rw [mul_comm Complex.I, Complex.re_add_im]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [S, so3Rot01]
    have hS_vec : u • blockDiag1SO3 S (pauliVec1B α₀ 1) = pauliVec1B (u * α₀) 1 :=
      eq_of_zero_and_tailVec (by simp)
        (by rw [tailVec_smul, tailVec_blockDiag1SO3, tailVec_pauliVec1B, hS_tail,
          tailVec_pauliVec1B])
    refine ⟨u * α₀, 1, (inIndexSet1B_def _ _).mpr
      ⟨⟨zero_le_one, le_refl 1⟩, fun _ ↦ hu_nonneg, fun hico ↦ absurd rfl hico.2.ne⟩,
      S * R₀, ?_⟩
    rw [← map_blockDiag1SO3_mul_submodule, hmap₀, pauliSpace1B_def, Submodule.map_span,
      Set.image_singleton, pauliSpace1B_def, ← hS_vec]
    exact (Submodule.span_singleton_smul_eq hu_ne.isUnit _).symm
  · obtain ⟨ε, hε, hε_half⟩ := exists_sign_mul_inArgHalfPlane α₀
    have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    let S := so3Sign01 ε hε
    have hS_vec : (ε : ℂ) • blockDiag1SO3 S (pauliVec1B α₀ β) = pauliVec1B (↑ε * α₀) β := by
      rcases hε with rfl | rfl <;> {
        ext i
        refine Fin.cases (by simp) (fun j ↦ ?_) i
        rw [PiLp.smul_apply, smul_eq_mul, blockDiag1SO3_apply_succ,
          soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
        fin_cases j <;> (apply Complex.ext <;> simp [S, so3Sign01]) }
    refine ⟨↑ε * α₀, β, (inIndexSet1B_def _ _).mpr
      ⟨hβ, fun h1 ↦ absurd h1 hβ1, fun _ ↦ hε_half⟩, S * R₀, ?_⟩
    rw [← map_blockDiag1SO3_mul_submodule, hmap₀, pauliSpace1B_def, Submodule.map_span,
      Set.image_singleton, pauliSpace1B_def, ← hS_vec]
    exact (Submodule.span_singleton_smul_eq hε_ne.isUnit _).symm

/-- **Classification of one-dimensional subspaces of $\mathbb{C}^4$ up to
$\mathrm{diag}(1, \mathrm{SO}(3))$**: every complex line $V \le \mathbb{C}^4$ is either equal to
$V^{(1A)} = \mathrm{span}\{e_1\}$ (in which case no $\mathrm{diag}(1, \mathrm{SO}(3))$-image has
type $(1B)$) or carried by $\mathrm{diag}(1, R)$ ($R \in \mathrm{SO}(3)$) to
$V^{(1B)}_{\alpha,\beta}$ for a unique parameter pair $(\alpha, \beta) \in J^{(1B)}$. -/
theorem classification_of_lines_C4_so3
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) (hV : Module.finrank ℂ V = 1) :
    ((V = pauliSpace1A) ↔
      ¬ ∃ α β, InIndexSet1B α β ∧
        ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          V.map (blockDiag1SO3 R).toLinearMap = pauliSpace1B α β) ∧
    (V = pauliSpace1A ∨
      ∃! p : ℂ × ℝ, InIndexSet1B p.1 p.2 ∧
        ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          V.map (blockDiag1SO3 R).toLinearMap = pauliSpace1B p.1 p.2) := by
  by_cases hVA : V = pauliSpace1A
  · subst hVA
    refine ⟨⟨fun _ ⟨α, β, _, R, hR⟩ ↦
      map_blockDiag1SO3_pauliSpace1A_ne_pauliSpace1B R α β hR, fun _ ↦ rfl⟩, Or.inl rfl⟩
  · obtain ⟨α, β, hJ, R, hR⟩ := exists_pauliSpace1B_of_ne_pauliSpace1A hV hVA
    refine ⟨⟨fun h ↦ absurd h hVA, fun hnot ↦ absurd ⟨α, β, hJ, R, hR⟩ hnot⟩,
      Or.inr ⟨(α, β), ⟨hJ, R, hR⟩, fun ⟨α', β'⟩ ⟨hJ', R', hR'⟩ ↦ ?_⟩⟩
    have horb : ∃ S : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (pauliSpace1B α β).map (blockDiag1SO3 S).toLinearMap = pauliSpace1B α' β' := by
      refine ⟨R' * R⁻¹, ?_⟩
      rw [← hR, map_blockDiag1SO3_mul_submodule, mul_assoc, inv_mul_cancel, mul_one, hR']
    obtain ⟨hα_eq, hβ_eq⟩ := (pauliSpace1B_orbit_eq_iff hJ hJ').mp horb
    exact Prod.ext hα_eq.symm hβ_eq.symm

end OneEdgePauliSpaces

/-! ### 2. Two-Dimensional Tracial Pauli Spaces in `ℂ⁴` and Erratum Analysis -/

section TwoEdgePauliSpaces

/-- First canonical spanning vector $(0, 1, i\beta, 0)^t \in \mathbb{C}^4$ of the plane
$V^{(2)}_{\beta,\gamma,\delta}$. -/
def pauliVec2Fst (β : ℝ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![0, 1, Complex.I * β, 0]

/-- Definitional formula for `pauliVec2Fst`. -/
theorem pauliVec2Fst_def (β : ℝ) :
    pauliVec2Fst β = WithLp.toLp 2 ![0, 1, Complex.I * β, 0] := by rfl

/-- Coordinate `0` of `pauliVec2Fst β`. -/
@[simp, grind =] theorem pauliVec2Fst_zero (β : ℝ) : pauliVec2Fst β 0 = 0 := by rfl

/-- Coordinate `1` of `pauliVec2Fst β`. -/
@[simp, grind =] theorem pauliVec2Fst_one (β : ℝ) : pauliVec2Fst β 1 = 1 := by rfl

/-- Coordinate `2` of `pauliVec2Fst β`. -/
@[simp, grind =] theorem pauliVec2Fst_two (β : ℝ) : pauliVec2Fst β 2 = Complex.I * β := by rfl

/-- Coordinate `3` of `pauliVec2Fst β`. -/
@[simp, grind =] theorem pauliVec2Fst_three (β : ℝ) : pauliVec2Fst β 3 = 0 := by rfl

/-- `pauliVec2Fst β` is nonzero for every $\beta \in \mathbb{R}$. -/
@[simp]
theorem pauliVec2Fst_ne_zero (β : ℝ) : pauliVec2Fst β ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 1) h
  simp at h1

/-- Second canonical spanning vector $(1, i\beta\gamma, \gamma, \delta)^t \in \mathbb{C}^4$ of the
plane $V^{(2)}_{\beta,\gamma,\delta}$. -/
def pauliVec2Snd (β : ℝ) (γ δ : ℂ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![1, Complex.I * β * γ, γ, δ]

/-- Definitional formula for `pauliVec2Snd`. -/
theorem pauliVec2Snd_def (β : ℝ) (γ δ : ℂ) :
    pauliVec2Snd β γ δ = WithLp.toLp 2 ![1, Complex.I * β * γ, γ, δ] := by rfl

/-- Coordinate `0` of `pauliVec2Snd β γ δ`. -/
@[simp, grind =] theorem pauliVec2Snd_zero (β : ℝ) (γ δ : ℂ) : pauliVec2Snd β γ δ 0 = 1 := by rfl

/-- Coordinate `1` of `pauliVec2Snd β γ δ`. -/
@[simp, grind =]
theorem pauliVec2Snd_one (β : ℝ) (γ δ : ℂ) : pauliVec2Snd β γ δ 1 = Complex.I * β * γ := by rfl

/-- Coordinate `2` of `pauliVec2Snd β γ δ`. -/
@[simp, grind =] theorem pauliVec2Snd_two (β : ℝ) (γ δ : ℂ) : pauliVec2Snd β γ δ 2 = γ := by rfl

/-- Coordinate `3` of `pauliVec2Snd β γ δ`. -/
@[simp, grind =] theorem pauliVec2Snd_three (β : ℝ) (γ δ : ℂ) : pauliVec2Snd β γ δ 3 = δ := by rfl

/-- `pauliVec2Snd β γ δ` is nonzero for all $\beta \in \mathbb{R}$ and $\gamma, \delta \in
\mathbb{C}$. -/
@[simp]
theorem pauliVec2Snd_ne_zero (β : ℝ) (γ δ : ℂ) : pauliVec2Snd β γ δ ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) h
  simp at h0

/-- Canonical two-dimensional tracial Pauli subspace
$V^{(2)}_{\beta,\gamma,\delta} = \mathrm{span}_{\mathbb{C}}\{(0, 1, i\beta, 0)^t,
(1, i\beta\gamma, \gamma, \delta)^t\} \le \mathbb{C}^4$. -/
def pauliSpace2 (β : ℝ) (γ δ : ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
  Submodule.span ℂ {pauliVec2Fst β, pauliVec2Snd β γ δ}

/-- Definitional formula for `pauliSpace2`. -/
theorem pauliSpace2_def (β : ℝ) (γ δ : ℂ) :
    pauliSpace2 β γ δ = Submodule.span ℂ {pauliVec2Fst β, pauliVec2Snd β γ δ} := by rfl

/-- Membership characterization for `pauliSpace2 β γ δ`. -/
@[simp, grind =]
theorem mem_pauliSpace2_iff (β : ℝ) (γ δ : ℂ) (v : EuclideanSpace ℂ (Fin 4)) :
    v ∈ pauliSpace2 β γ δ ↔
      ∃ c₁ c₂ : ℂ, c₁ • pauliVec2Fst β + c₂ • pauliVec2Snd β γ δ = v := by
  rw [pauliSpace2_def, Submodule.mem_span_pair]

/-- The canonical generators `pauliVec2Fst β` and `pauliVec2Snd β γ δ` are mutually orthogonal in
`EuclideanSpace ℂ (Fin 4)`. -/
@[simp, grind =]
theorem inner_pauliVec2Fst_pauliVec2Snd (β : ℝ) (γ δ : ℂ) :
    ⟪pauliVec2Fst β, pauliVec2Snd β γ δ⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [pauliVec2Fst_zero, pauliVec2Fst_one, pauliVec2Fst_two, pauliVec2Fst_three,
    pauliVec2Snd_zero, pauliVec2Snd_one, pauliVec2Snd_two, pauliVec2Snd_three, RCLike.inner_apply,
    map_zero, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma inner_pauliVec2Fst_self (β : ℝ) :
    ⟪pauliVec2Fst β, pauliVec2Fst β⟫_ℂ = (1 : ℂ) + (β : ℂ) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [pauliVec2Fst_zero, pauliVec2Fst_one, pauliVec2Fst_two, pauliVec2Fst_three,
    RCLike.inner_apply, map_zero, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((β : ℂ) ^ 2) * hI2

private lemma linearIndependent_pauliVec2 (β : ℝ) (γ δ : ℂ) :
    LinearIndependent ℂ ![pauliVec2Fst β, pauliVec2Snd β γ δ] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h0 : g 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) hg
  have h1 : g 0 = 0 := by
    have hc1 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 1) hg
    simpa [h0] using hc1
  fin_cases i <;> assumption

/-- Every canonical plane `pauliSpace2 β γ δ` has complex dimension $2$. -/
@[simp]
theorem finrank_pauliSpace2 (β : ℝ) (γ δ : ℂ) :
    Module.finrank ℂ (pauliSpace2 β γ δ) = 2 := by
  have hrange : Set.range ![pauliVec2Fst β, pauliVec2Snd β γ δ] =
      {pauliVec2Fst β, pauliVec2Snd β γ δ} := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [pauliSpace2_def, ← hrange, finrank_span_eq_card (linearIndependent_pauliVec2 β γ δ),
    Fintype.card_fin]

/-- Every canonical plane `pauliSpace2 β γ δ` contains a vector non-orthogonal to `pauliVec1A`. -/
theorem exists_mem_pauliSpace2_inner_pauliVec1A_ne_zero (β : ℝ) (γ δ : ℂ) :
    ∃ w ∈ pauliSpace2 β γ δ, ⟪pauliVec1A, w⟫_ℂ ≠ 0 := by
  refine ⟨pauliVec2Snd β γ δ, ?_, by simp⟩
  rw [pauliSpace2_def]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- No canonical plane `pauliSpace2 β γ δ` is orthogonal to `pauliVec1A`. -/
theorem not_forall_inner_pauliVec1A_eq_zero_pauliSpace2 (β : ℝ) (γ δ : ℂ) :
    ¬ ∀ v ∈ pauliSpace2 β γ δ, ⟪pauliVec1A, v⟫_ℂ = 0 := by
  intro hall
  obtain ⟨w, hw, hne⟩ := exists_mem_pauliSpace2_inner_pauliVec1A_ne_zero β γ δ
  exact hne (hall w hw)

/-! #### General orbit reduction for `pauliSpace2` -/

private lemma tailVec_pauliVec2Fst (β : ℝ) :
    tailVec (pauliVec2Fst β) = c3CanonVec β := by
  ext j
  fin_cases j <;> simp [tailVec]

private lemma pauliSpace2_map_eq_imp_gens {β β' : ℝ} {γ δ γ' δ' : ℂ}
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (heq : (pauliSpace2 β γ δ).map (blockDiag1SO3 R).toLinearMap = pauliSpace2 β' γ' δ') :
    (∃ c : ℂ, c ≠ 0 ∧ c • soActLinearIsometryEquiv R (c3CanonVec β) = c3CanonVec β') ∧
      blockDiag1SO3 R (pauliVec2Snd β γ δ) = pauliVec2Snd β' γ' δ' := by
  have hmem1 : blockDiag1SO3 R (pauliVec2Fst β) ∈ pauliSpace2 β' γ' δ' := by
    rw [← heq]
    refine Submodule.mem_map_of_mem ?_
    rw [pauliSpace2_def]
    exact Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨μ₁, ν₁, h1⟩ := (mem_pauliSpace2_iff β' γ' δ' _).mp hmem1
  have hν₁ : ν₁ = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) h1
    simpa using h0
  rw [hν₁, zero_smul, add_zero] at h1
  have hμ₁_ne : μ₁ ≠ 0 := by
    rintro rfl
    exact ((blockDiag1SO3 R).map_ne_zero_iff.mpr (pauliVec2Fst_ne_zero β))
      (by simpa using h1.symm)
  have hfst_eq : pauliVec2Fst β' = μ₁⁻¹ • blockDiag1SO3 R (pauliVec2Fst β) := by
    rw [← h1, inv_smul_smul₀ hμ₁_ne]
  have htail1 : μ₁⁻¹ • soActLinearIsometryEquiv R (c3CanonVec β) = c3CanonVec β' := by
    have ht := congrArg tailVec hfst_eq.symm
    change μ₁⁻¹ • tailVec (blockDiag1SO3 R (pauliVec2Fst β)) = tailVec (pauliVec2Fst β') at ht
    rwa [tailVec_blockDiag1SO3, tailVec_pauliVec2Fst, tailVec_pauliVec2Fst] at ht
  have hmem2 : blockDiag1SO3 R (pauliVec2Snd β γ δ) ∈ pauliSpace2 β' γ' δ' := by
    rw [← heq]
    refine Submodule.mem_map_of_mem ?_
    rw [pauliSpace2_def]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨μ₂, ν₂, h2⟩ := (mem_pauliSpace2_iff β' γ' δ' _).mp hmem2
  have hν₂ : ν₂ = 1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) h2
    simpa using h0
  rw [hν₂, one_smul] at h2
  have hinner_lhs : ⟪pauliVec2Fst β', blockDiag1SO3 R (pauliVec2Snd β γ δ)⟫_ℂ = 0 := by
    rw [hfst_eq, inner_smul_left, inner_blockDiag1SO3, inner_pauliVec2Fst_pauliVec2Snd, mul_zero]
  have hinner_rhs :
      ⟪pauliVec2Fst β', μ₂ • pauliVec2Fst β' + pauliVec2Snd β' γ' δ'⟫_ℂ =
        μ₂ * ((1 : ℂ) + (β' : ℂ) ^ 2) := by
    rw [inner_add_right, inner_smul_right, inner_pauliVec2Fst_self,
      inner_pauliVec2Fst_pauliVec2Snd, add_zero]
  have h1sq_ne : ((1 : ℂ) + (β' : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + β' ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hmul0 : μ₂ * ((1 : ℂ) + (β' : ℂ) ^ 2) = 0 := by
    rw [← hinner_rhs, h2, hinner_lhs]
  have hμ₂ : μ₂ = 0 := (mul_eq_zero.mp hmul0).resolve_right h1sq_ne
  rw [hμ₂, zero_smul, zero_add] at h2
  exact ⟨⟨μ₁⁻¹, inv_ne_zero hμ₁_ne, htail1⟩, h2.symm⟩

/-! #### Erratum in the literal printed index set `J^(2)` -/

/-- Literal printed parameter predicate for $J^{(2)}$ (`Chapter/6_tracial_2edges.tex`, display
`(⋆)`), retaining the printed relation $\arg(\delta) = \arg(\gamma) + \pi$ on $\beta = 0$. -/
def InPaperLiteralIndexSet2 (β : ℝ) (γ δ : ℂ) : Prop :=
  β ∈ Set.Icc (0 : ℝ) 1 ∧
    (β = 0 ∧ γ / δ ≠ Complex.I ∧ γ / δ ≠ -Complex.I →
      0 ≤ γ.arg ∧ γ.arg < Real.pi ∧ δ.arg = γ.arg + Real.pi ∧ ‖δ‖ ≤ ‖γ‖) ∧
    (β = 0 ∧ (γ / δ = Complex.I ∨ γ / δ = -Complex.I) →
      IsNonnegRealComplex γ ∧ δ.arg = γ.arg + Real.pi ∧ ‖δ‖ ≤ ‖γ‖) ∧
    (β ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ γ.arg ∧ γ.arg < Real.pi) ∧
    (β = 1 → IsNonnegRealComplex γ)

/-- Definitional characterization of `InPaperLiteralIndexSet2`. -/
theorem inPaperLiteralIndexSet2_def (β : ℝ) (γ δ : ℂ) :
    InPaperLiteralIndexSet2 β γ δ ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        (β = 0 ∧ γ / δ ≠ Complex.I ∧ γ / δ ≠ -Complex.I →
          0 ≤ γ.arg ∧ γ.arg < Real.pi ∧ δ.arg = γ.arg + Real.pi ∧ ‖δ‖ ≤ ‖γ‖) ∧
        (β = 0 ∧ (γ / δ = Complex.I ∨ γ / δ = -Complex.I) →
          IsNonnegRealComplex γ ∧ δ.arg = γ.arg + Real.pi ∧ ‖δ‖ ≤ ‖γ‖) ∧
        (β ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ γ.arg ∧ γ.arg < Real.pi) ∧
        (β = 1 → IsNonnegRealComplex γ) := by rfl

/-- Simp and grind characterization of `InPaperLiteralIndexSet2`. -/
@[simp, grind =]
theorem inPaperLiteralIndexSet2_iff (β : ℝ) (γ δ : ℂ) :
    InPaperLiteralIndexSet2 β γ δ ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        (β = 0 ∧ γ / δ ≠ Complex.I ∧ γ / δ ≠ -Complex.I →
          0 ≤ γ.arg ∧ γ.arg < Real.pi ∧ δ.arg = γ.arg + Real.pi ∧ ‖δ‖ ≤ ‖γ‖) ∧
        (β = 0 ∧ (γ / δ = Complex.I ∨ γ / δ = -Complex.I) →
          IsNonnegRealComplex γ ∧ δ.arg = γ.arg + Real.pi ∧ ‖δ‖ ≤ ‖γ‖) ∧
        (β ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ γ.arg ∧ γ.arg < Real.pi) ∧
        (β = 1 → IsNonnegRealComplex γ) :=
  inPaperLiteralIndexSet2_def β γ δ

/-- **Source erratum witness 1a**: no triple $(0, \gamma, \delta)$ with $\gamma / \delta = \pm i$
satisfies the literal printed predicate `InPaperLiteralIndexSet2`, so the second $\beta = 0$ branch
is empty. -/
theorem not_inPaperLiteralIndexSet2_of_ratio_pm_I {γ δ : ℂ}
    (hratio : γ / δ = Complex.I ∨ γ / δ = -Complex.I) :
    ¬ InPaperLiteralIndexSet2 0 γ δ := by
  intro hlit
  obtain ⟨-, -, hbr2, -, -⟩ := (inPaperLiteralIndexSet2_def 0 γ δ).mp hlit
  obtain ⟨hγ_nonneg, hδ_arg, -⟩ := hbr2 ⟨rfl, hratio⟩
  obtain ⟨hγ_im, hγ_re⟩ := (isNonnegRealComplex_def γ).mp hγ_nonneg
  have hδ_ne : δ ≠ 0 := by
    rintro rfl
    rcases hratio with hI | hmI
    · exact Complex.I_ne_zero (by simpa using hI.symm)
    · exact neg_ne_zero.mpr Complex.I_ne_zero (by simpa using hmI.symm)
  have hγ_eq : (γ.re : ℂ) = γ :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hγ_im.symm)
  have hγ_arg : γ.arg = 0 := by
    rw [← hγ_eq]
    exact Complex.arg_ofReal_of_nonneg hγ_re
  rw [hγ_arg, zero_add, Complex.arg_eq_pi_iff] at hδ_arg
  have hγ_re_ne : γ.re ≠ 0 := by
    intro h0
    have hγ0 : γ = 0 := by rw [← hγ_eq, h0, Complex.ofReal_zero]
    rcases hratio with hI | hmI
    · exact Complex.I_ne_zero (by simpa [hγ0] using hI.symm)
    · exact neg_ne_zero.mpr Complex.I_ne_zero (by simpa [hγ0] using hmI.symm)
  rcases hratio with hI | hmI
  · have hmul : γ = Complex.I * δ := (div_eq_iff hδ_ne).mp hI
    have hre := congrArg Complex.re hmul
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      hδ_arg.2, neg_zero] at hre
    exact hγ_re_ne hre
  · have hmul : γ = -Complex.I * δ := (div_eq_iff hδ_ne).mp hmI
    have hre := congrArg Complex.re hmul
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
      Complex.I_im] at hre
    exact hγ_re_ne (by linarith [hδ_arg.2])

/-- **Source erratum witness 1b**: the two-dimensional non-orthogonal plane
$V^{(2)}_{0, 1, i} = \mathrm{pauliSpace2}\;0\;1\;i$ admits no representative
$(\beta, \gamma, \delta)$ satisfying `InPaperLiteralIndexSet2`. -/
theorem not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero_one_I :
    ¬ ∃ (β : ℝ) (γ δ : ℂ), InPaperLiteralIndexSet2 β γ δ ∧
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (pauliSpace2 0 1 Complex.I).map (blockDiag1SO3 R).toLinearMap = pauliSpace2 β γ δ := by
  rintro ⟨β, γ, δ, hlit, R, hR⟩
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ((inPaperLiteralIndexSet2_def β γ δ).mp hlit).1
  obtain ⟨⟨c, -, htail⟩, hsnd⟩ := pauliSpace2_map_eq_imp_gens hR
  obtain ⟨h0β, hcases⟩ :=
    (smul_so3_c3CanonVec_eq_iff ⟨le_refl 0, zero_le_one⟩ hβ_mem c R).mp htail
  have hβ0 : β = 0 := h0β.symm
  subst hβ0
  rcases hcases with ⟨h01, -⟩ | ⟨hioo, -⟩ | ⟨-, ε, Q, -, -, -, hRmat⟩
  · norm_num at h01
  · exact lt_irrefl (0 : ℝ) hioo.1
  · have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 2) hsnd
    have h3 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 3) hsnd
    change blockDiag1SO3 R (pauliVec2Snd 0 1 Complex.I) (1 : Fin 3).succ =
      pauliVec2Snd 0 γ δ 2 at h2
    change blockDiag1SO3 R (pauliVec2Snd 0 1 Complex.I) (2 : Fin 3).succ =
      pauliVec2Snd 0 γ δ 3 at h3
    rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three,
      hRmat] at h2 h3
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pauliVec2Snd_one, pauliVec2Snd_two,
      pauliVec2Snd_three, Complex.ofReal_zero, zero_mul, zero_add, mul_one] at h2 h3
    have hγ_eq : (Q.1 0 0 : ℂ) + (Q.1 0 1 : ℂ) * Complex.I = γ := by simpa using h2
    have hδ_eq : (Q.1 1 0 : ℂ) + (Q.1 1 1 : ℂ) * Complex.I = δ := by simpa using h3
    have hQcol := (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2
    have h00 : Q.1 0 0 * Q.1 0 0 + Q.1 1 0 * Q.1 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQcol 0) 0
    have h01 : Q.1 0 0 * Q.1 0 1 + Q.1 1 0 * Q.1 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQcol 0) 1
    have h11 : Q.1 0 1 * Q.1 0 1 + Q.1 1 1 * Q.1 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQcol 1) 1
    have hsq_sum : γ ^ 2 + δ ^ 2 = 0 := by
      rw [← hγ_eq, ← hδ_eq]
      have h00c : (Q.1 0 0 : ℂ) ^ 2 + (Q.1 1 0 : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith)
      have h01c : (Q.1 0 0 : ℂ) * (Q.1 0 1 : ℂ) + (Q.1 1 0 : ℂ) * (Q.1 1 1 : ℂ) = 0 := by
        exact_mod_cast h01
      have h11c : (Q.1 0 1 : ℂ) ^ 2 + (Q.1 1 1 : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith)
      calc ((Q.1 0 0 : ℂ) + (Q.1 0 1 : ℂ) * Complex.I) ^ 2 +
            ((Q.1 1 0 : ℂ) + (Q.1 1 1 : ℂ) * Complex.I) ^ 2
          = ((Q.1 0 0 : ℂ) ^ 2 + (Q.1 1 0 : ℂ) ^ 2) +
              (Complex.I ^ 2) * ((Q.1 0 1 : ℂ) ^ 2 + (Q.1 1 1 : ℂ) ^ 2) +
              2 * Complex.I *
                ((Q.1 0 0 : ℂ) * (Q.1 0 1 : ℂ) + (Q.1 1 0 : ℂ) * (Q.1 1 1 : ℂ)) := by ring
        _ = 1 + (-1) * 1 + 2 * Complex.I * 0 := by rw [h00c, h01c, h11c, Complex.I_sq]
        _ = 0 := by ring
    have hδ_ne : δ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, add_zero] at hsq_sum
      have hγ0 : γ = 0 := sq_eq_zero_iff.mp hsq_sum
      rw [hγ0] at hγ_eq
      rw [Complex.ext_iff] at hγ_eq
      have hre2 := hγ_eq.1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre2
      rw [Complex.ext_iff] at hδ_eq
      have hre3 := hδ_eq.1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre3
      rw [hre2, hre3] at h00
      norm_num at h00
    have hdiv : (γ / δ) ^ 2 + 1 = 0 := by
      have hδ2_ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ_ne
      rw [div_pow, div_add_one hδ2_ne, hsq_sum, zero_div]
    have hfac : (γ / δ - Complex.I) * (γ / δ + Complex.I) = 0 := by
      calc (γ / δ - Complex.I) * (γ / δ + Complex.I)
          = (γ / δ) ^ 2 - Complex.I ^ 2 := by ring
        _ = (γ / δ) ^ 2 + 1 := by rw [Complex.I_sq]; ring
        _ = 0 := hdiv
    have hratio : γ / δ = Complex.I ∨ γ / δ = -Complex.I := by
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact Or.inl (sub_eq_zero.mp hsub)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
    exact not_inPaperLiteralIndexSet2_of_ratio_pm_I hratio hlit

/-- **Source erratum witness 2**: the reflexive undirected plane
$V^{(2)}_{0, 0, 0} = \mathrm{pauliSpace2}\;0\;0\;0$ admits no representative
$(\beta, \gamma, \delta)$ satisfying `InPaperLiteralIndexSet2`. -/
theorem not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero :
    ¬ ∃ (β : ℝ) (γ δ : ℂ), InPaperLiteralIndexSet2 β γ δ ∧
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (pauliSpace2 0 0 0).map (blockDiag1SO3 R).toLinearMap = pauliSpace2 β γ δ := by
  rintro ⟨β, γ, δ, hlit, R, hR⟩
  obtain ⟨hβ_mem, hbr1, hbr2, -, -⟩ := (inPaperLiteralIndexSet2_def β γ δ).mp hlit
  obtain ⟨⟨c, -, htail⟩, hsnd⟩ := pauliSpace2_map_eq_imp_gens hR
  obtain ⟨h0β, -⟩ :=
    (smul_so3_c3CanonVec_eq_iff ⟨le_refl 0, zero_le_one⟩ hβ_mem c R).mp htail
  have hβ0 : β = 0 := h0β.symm
  subst hβ0
  have hvec1A : pauliVec2Snd 0 0 0 = pauliVec1A := by
    ext i
    fin_cases i <;> simp
  rw [hvec1A, blockDiag1SO3_pauliVec1A] at hsnd
  have hγ0 : γ = 0 := by
    simpa using (congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 2) hsnd).symm
  have hδ0 : δ = 0 := by
    simpa using (congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 3) hsnd).symm
  subst hγ0 hδ0
  have harg_eq : (0 : ℂ).arg = (0 : ℂ).arg + Real.pi := by
    by_cases hrat : (0 : ℂ) / 0 = Complex.I ∨ (0 : ℂ) / 0 = -Complex.I
    · exact (hbr2 ⟨rfl, hrat⟩).2.1
    · push Not at hrat
      exact (hbr1 ⟨rfl, hrat.1, hrat.2⟩).2.2.1
  linarith [Real.pi_pos]

/-! #### Repaired canonical index set `J^(2)` and plane classification -/

/-- Canonical parameter set $J^{(2)}$ for two-dimensional tracial Pauli spaces
$V^{(2)}_{\beta,\gamma,\delta}$: $\beta \in [0, 1]$ together with
* for $\beta = 0$, $\delta = i \eta \gamma$ for some $\eta \in [0, 1]$ with $\gamma \in (0, \infty)$
  when $\eta = 1$ and $\arg(\gamma) \in [0, \pi)$ when $\eta < 1$;
* for $\beta \in (0, 1)$, $\arg(\gamma) \in [0, \pi)$;
* for $\beta = 1$, $\gamma \in [0, \infty)$. -/
def InIndexSet2 (β : ℝ) (γ δ : ℂ) : Prop :=
  β ∈ Set.Icc (0 : ℝ) 1 ∧
    (β = 0 → ∃ η ∈ Set.Icc (0 : ℝ) 1, δ = Complex.I * ↑η * γ ∧
      (η = 1 → IsPosRealComplex γ) ∧ (η < 1 → InArgHalfPlane γ)) ∧
    (β ∈ Set.Ioo (0 : ℝ) 1 → InArgHalfPlane γ) ∧
    (β = 1 → IsNonnegRealComplex γ)

/-- Definitional characterization of `InIndexSet2`. -/
theorem inIndexSet2_def (β : ℝ) (γ δ : ℂ) :
    InIndexSet2 β γ δ ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        (β = 0 → ∃ η ∈ Set.Icc (0 : ℝ) 1, δ = Complex.I * ↑η * γ ∧
          (η = 1 → IsPosRealComplex γ) ∧ (η < 1 → InArgHalfPlane γ)) ∧
        (β ∈ Set.Ioo (0 : ℝ) 1 → InArgHalfPlane γ) ∧
        (β = 1 → IsNonnegRealComplex γ) := by rfl

/-- Simp and grind characterization of `InIndexSet2`. -/
@[simp, grind =]
theorem inIndexSet2_iff (β : ℝ) (γ δ : ℂ) :
    InIndexSet2 β γ δ ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        (β = 0 → ∃ η ∈ Set.Icc (0 : ℝ) 1, δ = Complex.I * ↑η * γ ∧
          (η = 1 → IsPosRealComplex γ) ∧ (η < 1 → InArgHalfPlane γ)) ∧
        (β ∈ Set.Ioo (0 : ℝ) 1 → InArgHalfPlane γ) ∧
        (β = 1 → IsNonnegRealComplex γ) :=
  inIndexSet2_def β γ δ

/-- Reflexive parameter triples $(\beta, 0, 0)$ belong to `InIndexSet2` for every $\beta \in
[0, 1]$. -/
theorem inIndexSet2_zero_right (β : ℝ) :
    InIndexSet2 β 0 0 ↔ β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [inIndexSet2_def]
  refine ⟨fun h ↦ h.1, fun hβ ↦ ⟨hβ, fun _ ↦ ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp, ?_, ?_⟩,
    fun _ ↦ inArgHalfPlane_zero, fun _ ↦ isNonnegRealComplex_zero⟩⟩
  · intro h01
    norm_num at h01
  · intro _
    exact inArgHalfPlane_zero

/-- The triple $(0, 1, i)$ belongs to `InIndexSet2`. -/
theorem inIndexSet2_zero_one_I : InIndexSet2 0 1 Complex.I := by
  rw [inIndexSet2_def]
  refine ⟨⟨le_refl 0, zero_le_one⟩, fun _ ↦ ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp, ?_, ?_⟩,
    fun hioo ↦ absurd rfl hioo.1.ne, fun h01 ↦ by norm_num at h01⟩
  · intro _
    exact (isPosRealComplex_def 1).mpr ⟨Complex.one_im, zero_lt_one⟩
  · intro hlt
    exact absurd hlt (lt_irrefl 1)

private def so3BlockDetO2 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![Q.1.det, 0, 0], ![0, Q.1 0 0, Q.1 0 1], ![0, Q.1 1 0, Q.1 1 1]], by
    have hQ := (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
    have hdet_sq : Q.1.det ^ 2 = 1 := by
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup Q.2 with hd | hd <;> simp [hd]
    have h00 : Q.1 0 0 * Q.1 0 0 + Q.1 0 1 * Q.1 0 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 0
    have h01 : Q.1 0 0 * Q.1 1 0 + Q.1 0 1 * Q.1 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 1
    have h11 : Q.1 1 0 * Q.1 1 0 + Q.1 1 1 * Q.1 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 1) 1
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h11]
      · nlinarith [hdet_sq]
      · linarith
    · have hdet2 := Matrix.det_fin_two Q.1
      have hd3 : (Matrix.of ![![Q.1.det, 0, 0], ![0, Q.1 0 0, Q.1 0 1],
          ![0, Q.1 1 0, Q.1 1 1]]).det = Q.1.det * (Q.1 0 0 * Q.1 1 1 - Q.1 0 1 * Q.1 1 0) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hd3, ← hdet2]
      simpa [sq] using hdet_sq⟩

private lemma span_pair_smul_fst {c : ℂ} (hc : c ≠ 0) (u w : EuclideanSpace ℂ (Fin 4)) :
    Submodule.span ℂ {c • u, w} = Submodule.span ℂ {u, w} := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with hvu | hvw
    · rw [hvu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · rw [Set.mem_singleton_iff.mp hvw]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with hvu | hvw
    · rw [hvu]
      have hmem : c • u ∈ Submodule.span ℂ {c • u, w} :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hsmul := Submodule.smul_mem _ c⁻¹ hmem
      rwa [inv_smul_smul₀ hc] at hsmul
    · rw [Set.mem_singleton_iff.mp hvw]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

private lemma map_so3BlockDetO2_pauliSpace2_zero (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
    (γ δ : ℂ) :
    (pauliSpace2 0 γ δ).map (blockDiag1SO3 (so3BlockDetO2 Q)).toLinearMap =
      pauliSpace2 0 (orthActLinearIsometryEquiv Q (WithLp.toLp 2 ![γ, δ]) 0)
        (orthActLinearIsometryEquiv Q (WithLp.toLp 2 ![γ, δ]) 1) := by
  have hdet_cases := TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup Q.2
  have hdet_ne : (Q.1.det : ℂ) ≠ 0 := by rcases hdet_cases with hd | hd <;> simp [hd]
  have hfst : blockDiag1SO3 (so3BlockDetO2 Q) (pauliVec2Fst 0) =
      (Q.1.det : ℂ) • pauliVec2Fst 0 := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
    fin_cases j <;> simp [so3BlockDetO2]
  have hsnd : blockDiag1SO3 (so3BlockDetO2 Q) (pauliVec2Snd 0 γ δ) =
      pauliVec2Snd 0 (orthActLinearIsometryEquiv Q (WithLp.toLp 2 ![γ, δ]) 0)
        (orthActLinearIsometryEquiv Q (WithLp.toLp 2 ![γ, δ]) 1) := by
    rw [orthActLinearIsometryEquiv_apply_coord Q _ 0,
      orthActLinearIsometryEquiv_apply_coord Q _ 1, Fin.sum_univ_two, Fin.sum_univ_two]
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
    fin_cases j <;> simp [so3BlockDetO2]
  rw [pauliSpace2_def, Submodule.map_span, Set.image_pair, pauliSpace2_def]
  change Submodule.span ℂ {blockDiag1SO3 (so3BlockDetO2 Q) (pauliVec2Fst 0),
    blockDiag1SO3 (so3BlockDetO2 Q) (pauliVec2Snd 0 γ δ)} = _
  rw [hfst, hsnd]
  exact span_pair_smul_fst hdet_ne _ _

private lemma c2_zero_branch_orbit_unique {γ δ γ' δ' : ℂ} {η η' : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hδ : δ = Complex.I * ↑η * γ)
    (h1 : η = 1 → IsPosRealComplex γ) (hlt : η < 1 → InArgHalfPlane γ)
    (hη' : η' ∈ Set.Icc (0 : ℝ) 1) (hδ' : δ' = Complex.I * ↑η' * γ')
    (h1' : η' = 1 → IsPosRealComplex γ') (hlt' : η' < 1 → InArgHalfPlane γ')
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hQ : orthActLinearIsometryEquiv Q (WithLp.toLp 2 ![γ, δ]) = WithLp.toLp 2 ![γ', δ']) :
    γ = γ' ∧ δ = δ' := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![γ, δ]
  let v' : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![γ', δ']
  have hv_eq : v = γ • c2CanonVec η := by ext i; fin_cases i <;> simp [v, hδ, mul_comm]
  have hv'_eq : v' = γ' • c2CanonVec η' := by ext i; fin_cases i <;> simp [v', hδ', mul_comm]
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hv0 : v = 0 := by simp [hv_eq]
    have hv'0 : v' = 0 := by
      change orthActLinearIsometryEquiv Q v = v' at hQ
      rw [hv0, map_zero] at hQ; exact hQ.symm
    have hγ'0 : γ' = 0 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) hv'0
    simp [hγ'0, hδ, hδ']
  · have hv_ne : v ≠ 0 := by rw [hv_eq]; exact smul_ne_zero hγ0 (c2CanonVec_ne_zero η)
    have hv'_ne : v' ≠ 0 := by
      change orthActLinearIsometryEquiv Q v = v' at hQ
      rw [← hQ]; exact (orthActLinearIsometryEquiv Q).map_ne_zero_iff.mpr hv_ne
    have hγ'_ne : γ' ≠ 0 := by rintro rfl; exact hv'_ne (by simp [hv'_eq])
    obtain ⟨_, _, huniq⟩ := existsUnique_o2_mem_span_c2CanonVec hv_ne
    have hmem_η : orthActLinearIsometryEquiv 1 v ∈ Submodule.span ℂ {c2CanonVec η} := by
      rw [orthActLinearIsometryEquiv_one]
      change v ∈ Submodule.span ℂ {c2CanonVec η}
      rw [hv_eq]; exact Submodule.mem_span_singleton.mpr ⟨γ, rfl⟩
    have hmem_η' : orthActLinearIsometryEquiv Q v ∈ Submodule.span ℂ {c2CanonVec η'} := by
      change orthActLinearIsometryEquiv Q v = v' at hQ
      rw [hQ, hv'_eq]; exact Submodule.mem_span_singleton.mpr ⟨γ', rfl⟩
    have hη_eq : η = η' := (huniq η ⟨hη, 1, hmem_η⟩).trans (huniq η' ⟨hη', Q, hmem_η'⟩).symm
    subst hη_eq
    have hQ_canon : (γ'⁻¹ * γ) • orthActLinearIsometryEquiv Q (c2CanonVec η) = c2CanonVec η := by
      change orthActLinearIsometryEquiv Q v = v' at hQ
      rw [hv_eq, hv'_eq, map_smul] at hQ
      rw [mul_smul, hQ, inv_smul_smul₀ hγ'_ne]
    have hmul : γ = (γ'⁻¹ * γ) * γ' := by rw [mul_comm (γ'⁻¹ * γ) γ', mul_inv_cancel_left₀ hγ'_ne]
    have hη_icc : η ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hη.1], hη.2⟩
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup Q.2 with hdet1 | hdetm1
    · let Rso : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
        ⟨Q.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Q.2, hdet1⟩⟩
      have hso_eq : (γ'⁻¹ * γ) • soActLinearIsometryEquiv Rso (c2CanonVec η) = c2CanonVec η := by
        simpa [Rso, soActLinearIsometryEquiv_def] using hQ_canon
      obtain ⟨-, hso_cases⟩ := (smul_so2_c2CanonVec_eq_iff hη_icc hη_icc _ Rso).mp hso_eq
      rcases hso_cases with ⟨hη1_or, x, y, hxy, hc_eq, -⟩ | ⟨hη_ioo, ε, hε, hc_eq, -⟩
      · have hη1 : η = 1 := hη1_or.resolve_right (by linarith [hη.1])
        have hc_norm : ‖γ'⁻¹ * γ‖ = 1 := by
          rw [hc_eq, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
          simpa [sq] using hxy
        have hγ_eq : γ' = γ :=
          eq_of_isNonnegRealComplex_of_norm_eq_one_mul hc_norm (h1' hη1).isNonnegRealComplex
            (h1 hη1).isNonnegRealComplex hmul
        exact ⟨hγ_eq.symm, by rw [hδ, hδ', hγ_eq]⟩
      · have hγ_eq : γ = γ' := by
          refine eq_of_inArgHalfPlane_of_eq_or_eq_neg (hlt hη_ioo.2) (hlt' hη_ioo.2) ?_
          rcases hε with rfl | rfl
          · exact Or.inl (by simpa [hc_eq] using hmul)
          · exact Or.inr (by rw [hmul, hc_eq]; simp)
        exact ⟨hγ_eq, by rw [hδ, hδ', hγ_eq]⟩
    · let J : Matrix.orthogonalGroup (Fin 2) ℝ := TauCeti.orthogonalDiagonalReflection ℝ 1
      have hJ_det : J.1.det = -1 := TauCeti.det_orthogonalDiagonalReflection ℝ 1
      have hJ_vec : orthActLinearIsometryEquiv J (c2CanonVec (-η)) = c2CanonVec η := by
        ext i; rw [orthActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two]
        fin_cases i <;> simp [J]
      let Rso : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
        ⟨(Q * J).1, Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨(Q * J).2, by rw [Submonoid.coe_mul, Matrix.det_mul, hdetm1, hJ_det]; ring⟩⟩
      have hneg_icc : -η ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
      have hso_eq : (γ'⁻¹ * γ) • soActLinearIsometryEquiv Rso (c2CanonVec (-η)) =
          c2CanonVec η := by
        have hact : soActLinearIsometryEquiv Rso (c2CanonVec (-η)) =
            orthActLinearIsometryEquiv Q (orthActLinearIsometryEquiv J (c2CanonVec (-η))) := by
          rw [soActLinearIsometryEquiv_def]
          change orthActLinearIsometryEquiv (Q * J) (c2CanonVec (-η)) = _
          rw [orthActLinearIsometryEquiv_mul]; rfl
        rw [hact, hJ_vec, hQ_canon]
      obtain ⟨hneg_eq, hso_cases⟩ := (smul_so2_c2CanonVec_eq_iff hneg_icc hη_icc _ Rso).mp hso_eq
      have hη0 : η = 0 := by linarith
      subst hη0
      rcases hso_cases with ⟨h01, -⟩ | ⟨-, ε, hε, hc_eq, -⟩
      · rcases h01 with h1 | hm1
        · norm_num at h1
        · norm_num at hm1
      · have hγ_eq : γ = γ' := by
          refine eq_of_inArgHalfPlane_of_eq_or_eq_neg (hlt zero_lt_one) (hlt' zero_lt_one) ?_
          rcases hε with rfl | rfl
          · exact Or.inl (by simpa [hc_eq] using hmul)
          · exact Or.inr (by rw [hmul, hc_eq]; simp)
        exact ⟨hγ_eq, by simp [hδ, hδ']⟩

/-- Two canonical planes `pauliSpace2 β γ δ` and `pauliSpace2 β' γ' δ'` with parameters in
$J^{(2)}$ lie in the same `blockDiag1SO3` orbit if and only if
$(\beta, \gamma, \delta) = (\beta', \gamma', \delta')$. -/
theorem pauliSpace2_orbit_eq_iff {β β' : ℝ} {γ δ γ' δ' : ℂ}
    (h : InIndexSet2 β γ δ) (h' : InIndexSet2 β' γ' δ') :
    (∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (pauliSpace2 β γ δ).map (blockDiag1SO3 R).toLinearMap = pauliSpace2 β' γ' δ') ↔
      β = β' ∧ γ = γ' ∧ δ = δ' := by
  obtain ⟨hβ, h0, hioo, h1⟩ := (inIndexSet2_def β γ δ).mp h
  obtain ⟨hβ', h0', hioo', h1'⟩ := (inIndexSet2_def β' γ' δ').mp h'
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ ⟨1, by simp⟩⟩
  obtain ⟨⟨c, -, htail⟩, hsnd⟩ := pauliSpace2_map_eq_imp_gens hR
  obtain ⟨rfl, hcases⟩ := (smul_so3_c3CanonVec_eq_iff hβ hβ' c R).mp htail
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 2) hsnd
  have h3 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 3) hsnd
  change blockDiag1SO3 R (pauliVec2Snd β γ δ) (1 : Fin 3).succ = pauliVec2Snd β γ' δ' 2 at h2
  change blockDiag1SO3 R (pauliVec2Snd β γ δ) (2 : Fin 3).succ = pauliVec2Snd β γ' δ' 3 at h3
  rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three] at h2 h3
  rcases hcases with ⟨rfl, x, y, hxy, hc_eq, hRmat⟩ |
      ⟨hβ_ioo, ε, hε, rfl, hRmat⟩ | ⟨rfl, ε, Q, -, -, -, hRmat⟩
  · rw [hRmat] at h2 h3
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pauliVec2Snd_one, pauliVec2Snd_two,
      pauliVec2Snd_three, Complex.ofReal_one, mul_one, Complex.ofReal_zero, zero_mul, add_zero,
      zero_add, one_mul] at h2 h3
    have hγ'_eq : γ' = c * γ := by rw [← h2, hc_eq]; ring
    have hc_norm : ‖c‖ = 1 := by
      rw [hc_eq, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      simpa [sq] using hxy
    exact ⟨rfl, eq_of_isNonnegRealComplex_of_norm_eq_one_mul hc_norm (h1 rfl) (h1' rfl) hγ'_eq, h3⟩
  · rw [hRmat] at h2 h3
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pauliVec2Snd_one, pauliVec2Snd_two,
      pauliVec2Snd_three, Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_one,
      one_mul] at h2 h3
    refine ⟨rfl, eq_of_inArgHalfPlane_of_eq_or_eq_neg (hioo hβ_ioo) (hioo' hβ_ioo) ?_, h3⟩
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using h2)
    · push_cast at h2; exact Or.inr (by linear_combination -h2)
  · obtain ⟨η, hη, hδ_eq, hη1, hηlt⟩ := h0 rfl
    obtain ⟨η', hη', hδ'_eq, hη'1, hη'lt⟩ := h0' rfl
    rw [hRmat] at h2 h3
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pauliVec2Snd_one, pauliVec2Snd_two,
      pauliVec2Snd_three, Complex.ofReal_zero, zero_mul, zero_add] at h2 h3
    have hQ_eq : orthActLinearIsometryEquiv Q (WithLp.toLp 2 ![γ, δ]) =
        WithLp.toLp 2 ![γ', δ'] := by
      ext k; rw [orthActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two]
      fin_cases k <;> [simpa using h2; simpa using h3]
    obtain ⟨hγ_eq, hδ_eq'⟩ :=
      c2_zero_branch_orbit_unique hη hδ_eq hη1 hηlt hη' hδ'_eq hη'1 hη'lt Q hQ_eq
    exact ⟨rfl, hγ_eq, hδ_eq'⟩

private lemma exists_raw_pauliSpace2
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin 4))}
    (hdim : Module.finrank ℂ V = 2)
    (hnotperp : ∃ w ∈ V, ⟪pauliVec1A, w⟫_ℂ ≠ 0) :
    ∃ (β : ℝ) (γ₀ δ₀ : ℂ) (R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        V.map (blockDiag1SO3 R₀).toLinearMap = pauliSpace2 β γ₀ δ₀ := by
  obtain ⟨w₀, hw₀_mem, hw₀_0⟩ := hnotperp
  rw [inner_pauliVec1A_apply] at hw₀_0
  let coord0 : V →ₗ[ℂ] ℂ := (EuclideanSpace.proj (0 : Fin 4)).toLinearMap.comp V.subtype
  have hsurj : Function.Surjective coord0 := fun z ↦
    ⟨⟨(z / w₀ 0) • w₀, V.smul_mem _ hw₀_mem⟩, by
      change ((z / w₀ 0) • w₀) 0 = z; simp [div_mul_cancel₀ z hw₀_0]⟩
  have hker_dim : Module.finrank ℂ (LinearMap.ker coord0) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker coord0
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim] at hrn
    omega
  have : Nontrivial (LinearMap.ker coord0) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ (LinearMap.ker coord0))
  obtain ⟨v_sub, hv_sub_ne⟩ := exists_ne (0 : LinearMap.ker coord0)
  let v : EuclideanSpace ℂ (Fin 4) := v_sub.1.1
  have hv_mem : v ∈ V := v_sub.1.2
  have hv_0 : v 0 = 0 := v_sub.2
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_sub_ne (Subtype.ext (Subtype.ext h0))
  have htail_ne : tailVec v ≠ 0 := fun ht0 ↦ hv_ne <|
    eq_of_zero_and_tailVec hv_0 (ht0.trans (by ext j; rfl))
  obtain ⟨c₀, R₀, β, hβ, hc₀⟩ := exists_so3_smul_eq_c3CanonVec htail_ne
  let V₀ := V.map (blockDiag1SO3 R₀).toLinearMap
  have hV₀_dim : Module.finrank ℂ V₀ = 2 := by
    rw [← hdim]; exact LinearEquiv.finrank_map_eq (blockDiag1SO3 R₀).toLinearEquiv V
  have hfst_eq : c₀ • blockDiag1SO3 R₀ v = pauliVec2Fst β :=
    eq_of_zero_and_tailVec (by simp [hv_0])
      (by rw [tailVec_smul, tailVec_blockDiag1SO3, hc₀, tailVec_pauliVec2Fst])
  have hfst_mem : pauliVec2Fst β ∈ V₀ := by
    rw [← hfst_eq]; exact V₀.smul_mem c₀ (Submodule.mem_map_of_mem hv_mem)
  let w₁ : EuclideanSpace ℂ (Fin 4) := (w₀ 0)⁻¹ • blockDiag1SO3 R₀ w₀
  have hw₁_mem : w₁ ∈ V₀ := V₀.smul_mem _ (Submodule.mem_map_of_mem hw₀_mem)
  have hw₁_0 : w₁ 0 = 1 := by simp [w₁, inv_mul_cancel₀ hw₀_0]
  have hnorm_ne : ((1 : ℂ) + (β : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + β ^ 2 by positivity).ne'
  let w₂ : EuclideanSpace ℂ (Fin 4) :=
    w₁ - (⟪pauliVec2Fst β, w₁⟫_ℂ / ((1 : ℂ) + (β : ℂ) ^ 2)) • pauliVec2Fst β
  have hw₂_mem : w₂ ∈ V₀ := V₀.sub_mem hw₁_mem (V₀.smul_mem _ hfst_mem)
  have hw₂_0 : w₂ 0 = 1 := by simp [w₂, hw₁_0]
  have hw₂_orth : ⟪pauliVec2Fst β, w₂⟫_ℂ = 0 := by
    simp only [w₂, inner_sub_right, inner_smul_right, inner_pauliVec2Fst_self]
    rw [div_mul_cancel₀ _ hnorm_ne, sub_self]
  have hw₂_1 : w₂ 1 = Complex.I * ↑β * w₂ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four] at hw₂_orth
    simp only [pauliVec2Fst_zero, pauliVec2Fst_one, pauliVec2Fst_two, pauliVec2Fst_three,
      RCLike.inner_apply, map_zero, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal] at hw₂_orth
    linear_combination hw₂_orth
  have hw₂_eq : w₂ = pauliVec2Snd β (w₂ 2) (w₂ 3) := by ext i; fin_cases i <;> simp [hw₂_0, hw₂_1]
  refine ⟨β, w₂ 2, w₂ 3, R₀, hβ, ?_⟩
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_pauliSpace2, hV₀_dim])).symm
  rw [pauliSpace2_def, Submodule.span_le]
  rintro u (rfl | rfl)
  · exact hfst_mem
  · rwa [← hw₂_eq]

private lemma normalize_pauliSpace2_zero (γ₀ δ₀ : ℂ) :
    ∃ (γ δ : ℂ) (S : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      InIndexSet2 0 γ δ ∧
        (pauliSpace2 0 γ₀ δ₀).map (blockDiag1SO3 S).toLinearMap = pauliSpace2 0 γ δ := by
  let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![γ₀, δ₀]
  by_cases hu₀ : u₀ = 0
  · have hγ₀ : γ₀ = 0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hu₀
    have hδ₀ : δ₀ = 0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hu₀
    subst hγ₀ hδ₀
    exact ⟨0, 0, 1, (inIndexSet2_zero_right 0).mpr ⟨le_refl 0, zero_le_one⟩, by simp⟩
  · obtain ⟨η, ⟨hη, Q₁, hQ₁⟩, -⟩ := existsUnique_o2_mem_span_c2CanonVec hu₀
    obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.mp hQ₁
    have hκ_ne : κ ≠ 0 := by
      rintro rfl
      exact ((orthActLinearIsometryEquiv Q₁).map_ne_zero_iff.mpr hu₀) (by simpa using hκ.symm)
    by_cases hη1 : η = 1
    · subst hη1
      obtain ⟨c, hc_norm, hc_nonneg⟩ := exists_norm_eq_one_isNonnegRealComplex_mul κ
      have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
      have hc_pos : IsPosRealComplex (c * κ) :=
        (isPosRealComplex_iff_isNonnegRealComplex_and_ne_zero _).mpr
          ⟨hc_nonneg, mul_ne_zero hc_ne hκ_ne⟩
      have hc_sq : c.re ^ 2 + c.im ^ 2 = 1 := by
        have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc_norm, one_pow]
        simpa [Complex.normSq_apply, sq] using hn
      let R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
        ⟨Matrix.of ![![c.re, c.im], ![-c.im, c.re]], by
          rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
          exact ⟨rfl, by simp, hc_sq⟩⟩
      let Q₂ : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨R₂.1, R₂.2.1⟩
      have hQ₂_canon : orthActLinearIsometryEquiv Q₂ (c2CanonVec 1) = c • c2CanonVec 1 := by
        ext i
        rw [orthActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
        fin_cases i <;> (apply Complex.ext <;> simp [Q₂, R₂])
      have hQ₂₁ : orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ = (c * κ) • c2CanonVec 1 := by
        rw [orthActLinearIsometryEquiv_mul, LinearIsometryEquiv.trans_apply, ← hκ, map_smul,
          hQ₂_canon, smul_smul, mul_comm]
      have h0 : orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 0 = c * κ := by
        simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hQ₂₁
      have h1 : orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 1 = Complex.I * ↑(1 : ℝ) * (c * κ) := by
        simpa [mul_comm] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hQ₂₁
      refine ⟨c * κ, Complex.I * ↑(1 : ℝ) * (c * κ), so3BlockDetO2 (Q₂ * Q₁),
        (inIndexSet2_def _ _ _).mpr ⟨⟨le_refl 0, zero_le_one⟩,
          fun _ ↦ ⟨1, ⟨zero_le_one, le_refl 1⟩, rfl, fun _ ↦ hc_pos,
            fun hlt ↦ absurd hlt (lt_irrefl 1)⟩,
          fun hioo ↦ absurd rfl hioo.1.ne, fun h01 ↦ by norm_num at h01⟩, ?_⟩
      have hmap := map_so3BlockDetO2_pauliSpace2_zero (Q₂ * Q₁) γ₀ δ₀
      change _ = pauliSpace2 0 (orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 0)
        (orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 1) at hmap
      rwa [h0, h1] at hmap
    · obtain ⟨ε, hε, hε_half⟩ := exists_sign_mul_inArgHalfPlane κ
      let R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
        ⟨Matrix.of ![![ε, 0], ![0, ε]], by
          rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
          rcases hε with rfl | rfl <;> simp⟩
      let Q₂ : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨R₂.1, R₂.2.1⟩
      have hQ₂_canon : orthActLinearIsometryEquiv Q₂ (c2CanonVec η) = (ε : ℂ) • c2CanonVec η := by
        ext i
        rw [orthActLinearIsometryEquiv_apply_coord, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
        fin_cases i <;> simp [Q₂, R₂]
      have hQ₂₁ : orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ = (↑ε * κ) • c2CanonVec η := by
        rw [orthActLinearIsometryEquiv_mul, LinearIsometryEquiv.trans_apply, ← hκ, map_smul,
          hQ₂_canon, smul_smul, mul_comm]
      have h0 : orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 0 = ↑ε * κ := by
        simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hQ₂₁
      have h1 : orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 1 = Complex.I * ↑η * (↑ε * κ) := by
        simpa [mul_comm, mul_left_comm] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hQ₂₁
      refine ⟨↑ε * κ, Complex.I * ↑η * (↑ε * κ), so3BlockDetO2 (Q₂ * Q₁),
        (inIndexSet2_def _ _ _).mpr ⟨⟨le_refl 0, zero_le_one⟩,
          fun _ ↦ ⟨η, hη, rfl, fun h1' ↦ absurd h1' hη1, fun _ ↦ hε_half⟩,
          fun hioo ↦ absurd rfl hioo.1.ne, fun h01 ↦ by norm_num at h01⟩, ?_⟩
      have hmap := map_so3BlockDetO2_pauliSpace2_zero (Q₂ * Q₁) γ₀ δ₀
      change _ = pauliSpace2 0 (orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 0)
        (orthActLinearIsometryEquiv (Q₂ * Q₁) u₀ 1) at hmap
      rwa [h0, h1] at hmap

private lemma normalize_pauliSpace2_pos {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβ0 : β ≠ 0)
    (γ₀ δ₀ : ℂ) :
    ∃ (γ δ : ℂ) (S : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      InIndexSet2 β γ δ ∧
        (pauliSpace2 β γ₀ δ₀).map (blockDiag1SO3 S).toLinearMap = pauliSpace2 β γ δ := by
  by_cases hβ1 : β = 1
  · subst hβ1
    obtain ⟨c, hc_norm, hc_nonneg⟩ := exists_norm_eq_one_isNonnegRealComplex_mul γ₀
    have hc_ne : conj c ≠ 0 :=
      (map_ne_zero _).mpr (norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero))
    have hc_sq : c.re ^ 2 + c.im ^ 2 = 1 := by
      have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc_norm, one_pow]
      simpa [Complex.normSq_apply, sq] using hn
    let S := so3Rot01 c.re c.im hc_sq
    have hfst : blockDiag1SO3 S (pauliVec2Fst 1) = conj c • pauliVec2Fst 1 := by
      ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
      rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
      fin_cases j <;> (apply Complex.ext <;> simp [S, so3Rot01])
    have hsnd : blockDiag1SO3 S (pauliVec2Snd 1 γ₀ δ₀) = pauliVec2Snd 1 (c * γ₀) δ₀ := by
      ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
      rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
      fin_cases j <;> (apply Complex.ext <;> simp [S, so3Rot01] <;> ring)
    refine ⟨c * γ₀, δ₀, S, (inIndexSet2_def 1 _ _).mpr
      ⟨⟨zero_le_one, le_refl 1⟩, fun h10 ↦ by norm_num at h10,
        fun hioo ↦ absurd rfl hioo.2.ne, fun _ ↦ hc_nonneg⟩, ?_⟩
    rw [pauliSpace2_def, Submodule.map_span, Set.image_pair, pauliSpace2_def]
    change Submodule.span ℂ {blockDiag1SO3 S (pauliVec2Fst 1),
      blockDiag1SO3 S (pauliVec2Snd 1 γ₀ δ₀)} = _
    rw [hfst, hsnd]
    exact span_pair_smul_fst hc_ne _ _
  · obtain ⟨ε, hε, hε_half⟩ := exists_sign_mul_inArgHalfPlane γ₀
    have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    let S := so3Sign01 ε hε
    have hfst : blockDiag1SO3 S (pauliVec2Fst β) = (ε : ℂ) • pauliVec2Fst β := by
      ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
      rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
      fin_cases j <;> simp [S, so3Sign01]
    have hsnd : blockDiag1SO3 S (pauliVec2Snd β γ₀ δ₀) = pauliVec2Snd β (↑ε * γ₀) δ₀ := by
      ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
      rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
      fin_cases j <;> simp [S, so3Sign01, mul_comm, mul_left_comm]
    refine ⟨↑ε * γ₀, δ₀, S, (inIndexSet2_def β _ _).mpr
      ⟨hβ, fun h0 ↦ absurd h0 hβ0, fun _ ↦ hε_half, fun h1 ↦ absurd h1 hβ1⟩, ?_⟩
    rw [pauliSpace2_def, Submodule.map_span, Set.image_pair, pauliSpace2_def]
    change Submodule.span ℂ {blockDiag1SO3 S (pauliVec2Fst β),
      blockDiag1SO3 S (pauliVec2Snd β γ₀ δ₀)} = _
    rw [hfst, hsnd]
    exact span_pair_smul_fst hε_ne _ _

/-- **Classification of two-dimensional subspaces of $\mathbb{C}^4$ non-orthogonal to $e_1$ up to
$\mathrm{diag}(1, \mathrm{SO}(3))$**: for every complex plane $V \le \mathbb{C}^4$ with
$V \not\perp e_1$, there exists a unique parameter triple $(\beta, \gamma, \delta) \in J^{(2)}$
(`InIndexSet2`) such that $\mathrm{diag}(1, R) V = V^{(2)}_{\beta,\gamma,\delta}$ for some
$R \in \mathrm{SO}(3)$. -/
theorem classification_of_planes_C4_so3
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin 4)))
    (hdim : Module.finrank ℂ V = 2)
    (hnotperp : ∃ w ∈ V, ⟪pauliVec1A, w⟫_ℂ ≠ 0) :
    ∃! p : ℝ × ℂ × ℂ, InIndexSet2 p.1 p.2.1 p.2.2 ∧
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        V.map (blockDiag1SO3 R).toLinearMap = pauliSpace2 p.1 p.2.1 p.2.2 := by
  obtain ⟨β, γ₀, δ₀, R₀, hβ, hmap₀⟩ := exists_raw_pauliSpace2 hdim hnotperp
  have hex : ∃ (γ δ : ℂ) (S : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      InIndexSet2 β γ δ ∧
        (pauliSpace2 β γ₀ δ₀).map (blockDiag1SO3 S).toLinearMap = pauliSpace2 β γ δ := by
    by_cases hβ0 : β = 0
    · subst hβ0; exact normalize_pauliSpace2_zero γ₀ δ₀
    · exact normalize_pauliSpace2_pos hβ hβ0 γ₀ δ₀
  obtain ⟨γ, δ, S, hJ, hmapS⟩ := hex
  have hSR₀ : V.map (blockDiag1SO3 (S * R₀)).toLinearMap = pauliSpace2 β γ δ := by
    rw [← map_blockDiag1SO3_mul_submodule, hmap₀, hmapS]
  refine ⟨(β, γ, δ), ⟨hJ, S * R₀, hSR₀⟩, fun ⟨β', γ', δ'⟩ ⟨hJ', R', hR'⟩ ↦ ?_⟩
  have horb : ∃ T : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (pauliSpace2 β γ δ).map (blockDiag1SO3 T).toLinearMap = pauliSpace2 β' γ' δ' := by
    refine ⟨R' * (S * R₀)⁻¹, ?_⟩
    rw [← hSR₀, map_blockDiag1SO3_mul_submodule, mul_assoc, inv_mul_cancel, mul_one, hR']
  obtain ⟨hβ_eq, hγ_eq, hδ_eq⟩ := (pauliSpace2_orbit_eq_iff hJ hJ').mp horb
  exact Prod.ext hβ_eq.symm (Prod.ext hγ_eq.symm hδ_eq.symm)

end TwoEdgePauliSpaces

end Papers.arxiv_2507_15534
