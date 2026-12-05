module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Domains $\Gamma_{E(2;2;1,1)}$, $\Gamma_{E(3;3;1,1,1)}$, and $\Gamma_{E(3;2;1,2)}$

This module formalizes under standard Lean axioms the unit disc and polydisc, the structured
singular value $\mu_E(A)$ and its classical boundary values (`opNorm` and `spectralRadius`), the
block-diagonal subspaces `diagSubspace2`, `diagSubspace3`, and `blockDiagSubspace12`, the
quotient domains `closedTetrablock`, `closedGamma33`, `closedGamma32`, and `closedGamma32Intro`
(together with the Section 1 / Section 5 coordinate permutation `gamma32PermCLE`), and the
determinant expansions and surjectivity of `tetrablockMap`, `gamma33Map`, and `gamma32Map`.

## Main declarations

- **Discs and polydiscs**: `unitDisc`, `closedUnitDisc`, `unitPolydisc`.
- **Structured singular value**: `structuredSingularValue`, `structuredSingularValue_nonneg`,
  `structuredSingularValue_zero`, `structuredSingularValue_eq_zero_of_forall_det_ne_zero`,
  `structuredSingularValue_le_one_iff`, `structuredSingularValue_lt_one_iff`,
  `structuredSingularValue_le_opNorm`, `structuredSingularValue_top_eq_opNorm`,
  `structuredSingularValue_scalar_eq_spectralRadius`.
- **Block-diagonal subspaces and quotient domains**: `diagSubspace2`, `diagSubspace3`,
  `blockDiagSubspace12`, `tetrablockMap`, `closedTetrablock`, `openTetrablock`, `gamma33Map`,
  `closedGamma33`, `openGamma33`, `gamma32Map`, `closedGamma32`, `openGamma32`, `gamma32IntroMap`,
  `closedGamma32Intro`, `gamma32Perm`, `gamma32PermCLE`, `closedGamma32Intro_eq_image`.
- **Determinants and surjectivity**: `det_one_sub_mul_diag2`, `det_one_sub_mul_diag3`,
  `det_one_sub_mul_blockDiag12`, `tetrablockMap_surjective`, `gamma33Map_surjective`,
  `gamma32Map_surjective`.

## Source correspondence

- `Rich_Structure-2.tex`, Section 1 (`\label{mu}`, `\label{ls}`) and
  Section 2 (`\label{mathcalGG}`, `\label{gaa}`, `\label{ett}`). Note that in Section 1 the
  coordinates of $\Gamma_{E(3;2;1,2)}$ are written in the order $(x_1, x_2, x_3, y_1, y_2)$,
  whereas Section 5 orders the same five invariants by polynomial degree; both maps
  `gamma32IntroMap` and `gamma32Map` and their explicit coordinate permutation `gamma32PermCLE`
  are provided.
-/

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal NNReal
  InnerProductSpace

namespace Papers.arxiv_2511_01648

/-! ### 1. Unit Disc and Unit Polydisc -/

/-- The open unit disc $\mathbb{D} = \{z \in \mathbb{C} : \|z\| < 1\}$. -/
def unitDisc : Set ℂ := Metric.ball 0 1

theorem unitDisc_def : unitDisc = Metric.ball 0 1 := rfl

@[simp, grind =]
theorem mem_unitDisc_iff {z : ℂ} : z ∈ unitDisc ↔ ‖z‖ < 1 := by
  simp [unitDisc]

/-- Zero belongs to the open unit disc. -/
theorem zero_mem_unitDisc : (0 : ℂ) ∈ unitDisc := by
  simp

/-- The open unit disc is an open subset of $\mathbb{C}$. -/
theorem isOpen_unitDisc : IsOpen unitDisc := Metric.isOpen_ball

/-- The closed unit disc $\overline{\mathbb{D}} = \{z \in \mathbb{C} : \|z\| \le 1\}$. -/
def closedUnitDisc : Set ℂ := Metric.closedBall 0 1

theorem closedUnitDisc_def : closedUnitDisc = Metric.closedBall 0 1 := rfl

@[simp, grind =]
theorem mem_closedUnitDisc_iff {z : ℂ} : z ∈ closedUnitDisc ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitDisc]

/-- The open unit disc is contained in the closed unit disc. -/
theorem unitDisc_subset_closedUnitDisc : unitDisc ⊆ closedUnitDisc :=
  Metric.ball_subset_closedBall

/-- The open unit polydisc $\mathbb{D}^d = \{z \in \mathbb{C}^d : \forall i, \|z_i\| < 1\}$. -/
def unitPolydisc (d : ℕ) : Set (Fin d → ℂ) := {z | ∀ i, ‖z i‖ < 1}

theorem unitPolydisc_def (d : ℕ) : unitPolydisc d = {z | ∀ i, ‖z i‖ < 1} := rfl

@[simp, grind =]
theorem mem_unitPolydisc_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ unitPolydisc d ↔ ∀ i, ‖z i‖ < 1 := Iff.rfl

/-- The open unit polydisc coincides with the open unit `ℓ^∞` ball on `Fin d → ℂ`. -/
theorem unitPolydisc_eq_ball (d : ℕ) :
    unitPolydisc d = Metric.ball (0 : Fin d → ℂ) 1 := by
  ext z
  simp [unitPolydisc, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff zero_lt_one]

/-- The open unit polydisc is an open subset of `Fin d → ℂ`. -/
theorem isOpen_unitPolydisc (d : ℕ) : IsOpen (unitPolydisc d) := by
  rw [unitPolydisc_eq_ball]
  exact Metric.isOpen_ball

/-- The origin belongs to the open unit polydisc in every dimension. -/
theorem zero_mem_unitPolydisc (d : ℕ) : (0 : Fin d → ℂ) ∈ unitPolydisc d := by
  simp

/-! ### 2. Structured Singular Value $\mu_E$ and Block-Diagonal Subspaces -/

private def singularPerturbSet {n : ℕ} (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | X ∈ E ∧ (1 - A * X).det = 0}

private lemma bddBelow_norm_image_singularPerturbSet {n : ℕ}
    (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (A : Matrix (Fin n) (Fin n) ℂ) :
    BddBelow ((fun X ↦ ‖X‖) '' singularPerturbSet E A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, -, rfl⟩
  exact norm_nonneg X

private lemma det_one_sub_mul_ne_zero_of_norm_lt_one {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : ‖M‖ < 1) : (1 - M).det ≠ 0 := by
  have hu : IsUnit (1 - M) := isUnit_one_sub_of_norm_lt_one hM
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

private lemma one_le_opNorm_mul_of_det_one_sub_eq_zero {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) ℂ} (hdet : (1 - A * X).det = 0) :
    1 ≤ ‖A‖ * ‖X‖ := by
  have hge : 1 ≤ ‖A * X‖ := by
    by_contra hlt
    push Not at hlt
    exact det_one_sub_mul_ne_zero_of_norm_lt_one hlt hdet
  exact hge.trans (Matrix.l2_opNorm_mul A X)

private lemma opNorm_pos_and_inv_le_of_det_one_sub_eq_zero {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) ℂ} (hdet : (1 - A * X).det = 0) :
    0 < ‖A‖ ∧ ‖A‖⁻¹ ≤ ‖X‖ := by
  have hprod : 1 ≤ ‖A‖ * ‖X‖ := one_le_opNorm_mul_of_det_one_sub_eq_zero hdet
  have hApos : 0 < ‖A‖ := by
    by_contra hle
    push Not at hle
    have hA0 : ‖A‖ = 0 := le_antisymm hle (norm_nonneg A)
    rw [hA0, zero_mul] at hprod
    linarith
  exact ⟨hApos, (inv_le_iff_one_le_mul₀' hApos).mpr hprod⟩

/-- Doyle's structured singular value $\mu_E(A)$ of a complex $n \times n$ matrix $A$ with respect
to a $\mathbb{C}$-linear subspace $E \subseteq M_n(\mathbb{C})$, defined as
$(\inf\{\|X\| : X \in E,\ \det(I - A X) = 0\})^{-1}$ when the singular perturbation set is
nonempty, and $0$ when $\det(I - A X) \neq 0$ for all $X \in E$. -/
def structuredSingularValue {n : ℕ} (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  @ite ℝ ({X : Matrix (Fin n) (Fin n) ℂ | X ∈ E ∧ (1 - A * X).det = 0}).Nonempty (Classical.dec _)
    (sInf ((fun X ↦ ‖X‖) '' {X : Matrix (Fin n) (Fin n) ℂ | X ∈ E ∧ (1 - A * X).det = 0}))⁻¹ 0

theorem structuredSingularValue_def {n : ℕ} (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    structuredSingularValue E A =
      @ite ℝ ({X : Matrix (Fin n) (Fin n) ℂ | X ∈ E ∧ (1 - A * X).det = 0}).Nonempty
        (Classical.dec _)
        (sInf ((fun X ↦ ‖X‖) '' {X : Matrix (Fin n) (Fin n) ℂ | X ∈ E ∧ (1 - A * X).det = 0}))⁻¹
        0 := rfl

/-- The structured singular value $\mu_E(A)$ is always nonnegative. -/
theorem structuredSingularValue_nonneg {n : ℕ} (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ structuredSingularValue E A := by
  classical
  unfold structuredSingularValue
  split_ifs with hne
  · refine inv_nonneg.mpr (le_csInf (Set.Nonempty.image _ hne) ?_)
    rintro _ ⟨X, -, rfl⟩
    exact norm_nonneg X
  · exact le_rfl

/-- If $I - A X$ is nonsingular for every $X \in E$, then $\mu_E(A) = 0$. -/
theorem structuredSingularValue_eq_zero_of_forall_det_ne_zero {n : ℕ}
    {E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ X ∈ E, (1 - A * X).det ≠ 0) : structuredSingularValue E A = 0 := by
  classical
  unfold structuredSingularValue
  split_ifs with hne
  · rcases hne with ⟨X, hXE, hdet⟩
    exact absurd hdet (h X hXE)
  · rfl

/-- The structured singular value of the zero matrix vanishes. -/
@[simp, grind =]
theorem structuredSingularValue_zero {n : ℕ} (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    structuredSingularValue E 0 = 0 := by
  apply structuredSingularValue_eq_zero_of_forall_det_ne_zero
  intro X _
  simp

private lemma inv_opNorm_le_sInf_singularPerturbSet {n : ℕ}
    {E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {A : Matrix (Fin n) (Fin n) ℂ}
    (hne : (singularPerturbSet E A).Nonempty) :
    0 < ‖A‖ ∧ ‖A‖⁻¹ ≤ sInf ((fun X ↦ ‖X‖) '' singularPerturbSet E A) := by
  rcases hne with ⟨X₀, hX₀⟩
  obtain ⟨hApos, -⟩ := opNorm_pos_and_inv_le_of_det_one_sub_eq_zero hX₀.2
  refine ⟨hApos, le_csInf ⟨‖X₀‖, X₀, hX₀, rfl⟩ ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (opNorm_pos_and_inv_le_of_det_one_sub_eq_zero hX.2).2

private lemma sInf_singularPerturbSet_pos {n : ℕ}
    {E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {A : Matrix (Fin n) (Fin n) ℂ}
    (hne : (singularPerturbSet E A).Nonempty) :
    0 < sInf ((fun X ↦ ‖X‖) '' singularPerturbSet E A) := by
  obtain ⟨hApos, hlb⟩ := inv_opNorm_le_sInf_singularPerturbSet hne
  exact lt_of_lt_of_le (inv_pos.mpr hApos) hlb

/-- Fundamental characterization of the unit structured-singular-value ball:
$\mu_E(A) \le 1$ if and only if $\det(I - A X) \neq 0$ for every $X \in E$ with $\|X\| < 1$. -/
theorem structuredSingularValue_le_one_iff {n : ℕ}
    {E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {A : Matrix (Fin n) (Fin n) ℂ} :
    structuredSingularValue E A ≤ 1 ↔ ∀ X ∈ E, ‖X‖ < 1 → (1 - A * X).det ≠ 0 := by
  classical
  change (if (singularPerturbSet E A).Nonempty then
    (sInf ((fun X ↦ ‖X‖) '' singularPerturbSet E A))⁻¹ else 0) ≤ 1 ↔ _
  split_ifs with hne
  · constructor
    · intro hle X hXE hXlt hdet
      have hmem : X ∈ singularPerturbSet E A := ⟨hXE, hdet⟩
      have hpos : 0 < sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet E A) :=
        sInf_singularPerturbSet_pos hne
      have hsInf_le : sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet E A) ≤ ‖X‖ :=
        csInf_le (bddBelow_norm_image_singularPerturbSet E A) ⟨X, hmem, rfl⟩
      have hgt1 : 1 < (sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet E A))⁻¹ :=
        one_lt_inv₀ hpos |>.mpr (hsInf_le.trans_lt hXlt)
      linarith
    · intro hforall
      refine inv_le_one_of_one_le₀ (le_csInf (Set.Nonempty.image _ hne) ?_)
      rintro _ ⟨X, ⟨hXE, hdet⟩, rfl⟩
      by_contra hlt
      push Not at hlt
      exact hforall X hXE hlt hdet
  · constructor
    · intro _ X hXE _ hdet
      exact hne ⟨X, hXE, hdet⟩
    · intro _
      exact zero_le_one

/-- Strict open-domain characterization: $\mu_E(A) < 1$ if and only if $\det(I - A X) \neq 0$ for
every $X \in E$ with $\|X\| \le 1$. -/
theorem structuredSingularValue_lt_one_iff {n : ℕ}
    {E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {A : Matrix (Fin n) (Fin n) ℂ} :
    structuredSingularValue E A < 1 ↔ ∀ X ∈ E, ‖X‖ ≤ 1 → (1 - A * X).det ≠ 0 := by
  classical
  change (if (singularPerturbSet E A).Nonempty then
    (sInf ((fun X ↦ ‖X‖) '' singularPerturbSet E A))⁻¹ else 0) < 1 ↔ _
  split_ifs with hne
  · constructor
    · intro hlt X hXE hXle hdet
      have hmem : X ∈ singularPerturbSet E A := ⟨hXE, hdet⟩
      have hpos : 0 < sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet E A) :=
        sInf_singularPerturbSet_pos hne
      have hsInf_le : sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet E A) ≤ ‖X‖ :=
        csInf_le (bddBelow_norm_image_singularPerturbSet E A) ⟨X, hmem, rfl⟩
      have hge1 : 1 ≤ (sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet E A))⁻¹ :=
        one_le_inv₀ hpos |>.mpr (hsInf_le.trans hXle)
      linarith
    · intro hforall
      have hgt1 : 1 < sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet E A) := by
        by_contra hle1
        push Not at hle1
        have hclosedE : IsClosed (E : Set (Matrix (Fin n) (Fin n) ℂ)) :=
          E.isClosed_of_finiteDimensional
        have hclosedDet : IsClosed {X : Matrix (Fin n) (Fin n) ℂ | (1 - A * X).det = 0} :=
          isClosed_eq (by fun_prop) continuous_const
        have hclosedS : IsClosed (singularPerturbSet E A) := hclosedE.inter hclosedDet
        rcases hne with ⟨X₀, hX₀⟩
        have hcomp : IsCompact (Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖X₀‖ ∩
            singularPerturbSet E A) :=
          (isCompact_closedBall 0 ‖X₀‖).inter_right hclosedS
        obtain ⟨Y, ⟨_, hYS⟩, hYmin⟩ := hcomp.exists_isMinOn
          ⟨X₀, mem_closedBall_zero_iff.mpr le_rfl, hX₀⟩ continuous_norm.continuousOn
        have hYeq : ‖Y‖ = sInf ((fun Z ↦ ‖Z‖) '' singularPerturbSet E A) := by
          refine le_antisymm ?_
            (csInf_le (bddBelow_norm_image_singularPerturbSet E A) ⟨Y, hYS, rfl⟩)
          refine le_csInf ⟨‖X₀‖, X₀, hX₀, rfl⟩ ?_
          rintro _ ⟨Z, hZS, rfl⟩
          by_cases hZ : ‖Z‖ ≤ ‖X₀‖
          · exact hYmin ⟨mem_closedBall_zero_iff.mpr hZ, hZS⟩
          · push Not at hZ
            exact (hYmin ⟨mem_closedBall_zero_iff.mpr le_rfl, hX₀⟩).out.trans hZ.le
        exact hforall Y hYS.1 (hYeq.trans_le hle1) hYS.2
      exact inv_lt_one_of_one_lt₀ hgt1
  · constructor
    · intro _ X hXE _ hdet
      exact hne ⟨X, hXE, hdet⟩
    · intro _
      exact zero_lt_one

/-- The structured singular value is bounded above by the Euclidean operator norm:
$\mu_E(A) \le \|A\|$. -/
theorem structuredSingularValue_le_opNorm {n : ℕ}
    (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (A : Matrix (Fin n) (Fin n) ℂ) :
    structuredSingularValue E A ≤ ‖A‖ := by
  classical
  change (if (singularPerturbSet E A).Nonempty then
    (sInf ((fun X ↦ ‖X‖) '' singularPerturbSet E A))⁻¹ else 0) ≤ ‖A‖
  split_ifs with hne
  · obtain ⟨hApos, hlb⟩ := inv_opNorm_le_sInf_singularPerturbSet hne
    exact (inv_le_comm₀ (sInf_singularPerturbSet_pos hne) hApos).mpr hlb
  · exact norm_nonneg A

/-- For the full matrix algebra $E = \top$, the structured singular value equals the Euclidean
operator norm $\|A\|$. -/
theorem structuredSingularValue_top_eq_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    structuredSingularValue ⊤ A = ‖A‖ := by
  refine le_antisymm (structuredSingularValue_le_opNorm ⊤ A) ?_
  by_cases hA : ‖A‖ = 0
  · rw [hA]
    exact structuredSingularValue_nonneg ⊤ A
  have hApos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
  have hne_fin : Nonempty (Fin n) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : Subsingleton (Matrix (Fin n) (Fin n) ℂ) := inferInstance
    exact hA (by simp [Subsingleton.elim A 0])
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := isCompact_sphere 0 1
  have hsp_ne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty := by
    obtain ⟨i₀⟩ := hne_fin
    exact ⟨EuclideanSpace.single i₀ 1, by simp⟩
  obtain ⟨u, hu_sp, hu_max⟩ :=
    hcomp.exists_isMaxOn hsp_ne (continuous_norm.comp T.continuous).continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa using hu_sp
  have hTu : ‖T u‖ = ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine le_antisymm (by simpa [hu_norm] using T.le_opNorm u) ?_
    refine T.opNorm_le_bound (norm_nonneg _) fun w ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_sp : (‖w‖ : ℂ)⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']
    have hle : ‖T ((‖w‖ : ℂ)⁻¹ • w)‖ ≤ ‖T u‖ := hu_max hw_sp
    simp only [map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hw_pos.le] at hle
    exact ((inv_mul_le_iff₀ hw_pos).mp hle).trans_eq (mul_comm _ _)
  let v : EuclideanSpace ℂ (Fin n) := T u
  have hv_norm : ‖v‖ = ‖A‖ := hTu
  let X : Matrix (Fin n) (Fin n) ℂ :=
    ((‖A‖ ^ 2 : ℝ) : ℂ)⁻¹ • Matrix.vecMulVec u.ofLp (star v.ofLp)
  have hX_norm : ‖X‖ ≤ ‖A‖⁻¹ := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hApos.le) fun w ↦ ?_
    have hmul : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X) w =
        (((‖A‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪v, w⟫_ℂ) • u := by
      ext i
      simp only [X, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Matrix.smul_apply,
        Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, RCLike.star_def, PiLp.smul_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, norm_smul, hu_norm, mul_one, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖A‖)]
    calc (‖A‖ ^ 2)⁻¹ * ‖⟪v, w⟫_ℂ‖
        ≤ (‖A‖ ^ 2)⁻¹ * (‖v‖ * ‖w‖) := by
          gcongr
          exact norm_inner_le_norm v w
      _ = ‖A‖⁻¹ * ‖w‖ := by
          rw [hv_norm]
          field_simp [hApos.ne']
  have hdet : (1 - A * X).det = 0 := by
    have hv_ne : v.ofLp ≠ 0 := by
      intro hv0
      have hv_zero : v = 0 := by ext i; exact congr_fun hv0 i
      rw [hv_zero, norm_zero] at hv_norm
      exact hApos.ne' hv_norm.symm
    have hfix : (1 - A * X) *ᵥ v.ofLp = 0 := by
      have hXv : X *ᵥ v.ofLp = u.ofLp := by
        have hvv : star v.ofLp ⬝ᵥ v.ofLp = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
          have hin : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
          rw [PiLp.inner_apply] at hin
          simp only [RCLike.inner_apply, hv_norm, ← Complex.ofReal_pow] at hin
          simpa [dotProduct, mul_comm] using hin
        have hvm : Matrix.vecMulVec u.ofLp (star v.ofLp) *ᵥ v.ofLp =
            (star v.ofLp ⬝ᵥ v.ofLp) • u.ofLp := by
          ext j
          simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
            RCLike.star_def, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        have hstep : X *ᵥ v.ofLp =
            (((‖A‖ ^ 2 : ℝ) : ℂ)⁻¹ * (star v.ofLp ⬝ᵥ v.ofLp)) • u.ofLp := by
          simp [X, Matrix.smul_mulVec, hvm, smul_smul]
        rw [hstep, hvv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hApos.ne')),
          one_smul]
      have hAu : A *ᵥ u.ofLp = v.ofLp := rfl
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hXv, hAu, sub_self]
    by_contra hdet_ne
    exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hfix)
  classical
  change ‖A‖ ≤ if (singularPerturbSet ⊤ A).Nonempty then
    (sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet ⊤ A))⁻¹ else 0
  have hmem : X ∈ singularPerturbSet ⊤ A := ⟨trivial, hdet⟩
  have hne : (singularPerturbSet ⊤ A).Nonempty := ⟨X, hmem⟩
  split_ifs
  have hsInf_le : sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet ⊤ A) ≤ ‖X‖ :=
    csInf_le (bddBelow_norm_image_singularPerturbSet ⊤ A) ⟨X, hmem, rfl⟩
  have hle_inv : sInf ((fun Y ↦ ‖Y‖) '' singularPerturbSet ⊤ A) ≤ ‖A‖⁻¹ :=
    hsInf_le.trans hX_norm
  exact (le_inv_comm₀ hApos (sInf_singularPerturbSet_pos hne)).mpr hle_inv

/-- For the scalar-multiple subspace $E = \{c I_n : c \in \mathbb{C}\} = \mathbb{C} \cdot 1$ with
$n \ge 1$, the structured singular value $\mu_E(A)$ equals the spectral radius $r(A)$. -/
theorem structuredSingularValue_scalar_eq_spectralRadius {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℂ) :
    structuredSingularValue (Submodule.span ℂ {(1 : Matrix (Fin n) (Fin n) ℂ)}) A =
      (spectralRadius ℂ A).toReal := by
  have hne_fin : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hI_norm : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    obtain ⟨i₀⟩ := hne_fin
    calc (1 : ℝ) = ‖(1 : Matrix (Fin n) (Fin n) ℂ) i₀ i₀‖ := by simp
      _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := Matrix.norm_apply_le_l2_opNorm 1 i₀ i₀
  have hmem_iff (X : Matrix (Fin n) (Fin n) ℂ) :
      X ∈ singularPerturbSet (Submodule.span ℂ {(1 : Matrix (Fin n) (Fin n) ℂ)}) A ↔
        ∃ μ ∈ spectrum ℂ A, μ ≠ 0 ∧ X = μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [singularPerturbSet, Set.mem_ofPred_eq, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨c, rfl⟩, hdet⟩
      have hc : c ≠ 0 := by
        rintro rfl
        simp at hdet
      refine ⟨c⁻¹, ?_, inv_ne_zero hc, by simp⟩
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet'
      apply hdet'
      have heq : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c⁻¹ - A =
          c⁻¹ • (1 - A * (c • (1 : Matrix (Fin n) (Fin n) ℂ))) := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_sub, smul_smul,
          inv_mul_cancel₀ hc, one_smul]
      rw [heq, Matrix.det_smul, hdet, mul_zero]
    · rintro ⟨μ, hμ, hμ0, rfl⟩
      refine ⟨⟨μ⁻¹, rfl⟩, ?_⟩
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
      have heq : 1 - A * (μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) =
          μ⁻¹ • (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - A) := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_sub, smul_smul,
          inv_mul_cancel₀ hμ0, one_smul]
      rw [heq, Matrix.det_smul, hμ, mul_zero]
  classical
  let E := Submodule.span ℂ {(1 : Matrix (Fin n) (Fin n) ℂ)}
  change (if (singularPerturbSet E A).Nonempty then
    (sInf ((fun X ↦ ‖X‖) '' singularPerturbSet E A))⁻¹ else 0) = (spectralRadius ℂ A).toReal
  split_ifs with hne
  · rcases hne with ⟨X₀, hX₀⟩
    obtain ⟨μ₀, hμ₀, hμ₀_ne, -⟩ := (hmem_iff X₀).mp hX₀
    obtain ⟨μ_max, hμ_max_mem, hμ_max_eq⟩ :=
      spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty ⟨μ₀, hμ₀⟩
    have hsr_pos : 0 < spectralRadius ℂ A := by
      have hle : (‖μ₀‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ A) ↦ (‖k‖₊ : ℝ≥0∞)) μ₀ hμ₀
      exact lt_of_lt_of_le (by simpa using hμ₀_ne) hle
    have hsr_real_eq : (spectralRadius ℂ A).toReal = ‖μ_max‖ := by
      rw [← hμ_max_eq]
      simp
    have hμ_max_ne : μ_max ≠ 0 := by
      intro h0
      rw [h0, nnNorm_zero, ENNReal.coe_zero] at hμ_max_eq
      exact hsr_pos.ne' hμ_max_eq.symm
    rw [hsr_real_eq]
    have hsInf_eq : sInf ((fun X ↦ ‖X‖) '' singularPerturbSet E A) = ‖μ_max‖⁻¹ := by
      refine le_antisymm ?_ ?_
      · let Xm := μ_max⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
        have hXm_mem : Xm ∈ singularPerturbSet E A :=
          (hmem_iff Xm).mpr ⟨μ_max, hμ_max_mem, hμ_max_ne, rfl⟩
        have hXm_norm : ‖Xm‖ = ‖μ_max‖⁻¹ := by
          simp [Xm, norm_smul, hI_norm]
        exact (csInf_le (bddBelow_norm_image_singularPerturbSet E A) ⟨Xm, hXm_mem, rfl⟩).trans_eq
          hXm_norm
      · refine le_csInf ⟨‖X₀‖, X₀, hX₀, rfl⟩ ?_
        rintro _ ⟨X, hXS, rfl⟩
        obtain ⟨μ, hμ, hμ_ne, rfl⟩ := (hmem_iff X).mp hXS
        change ‖μ_max‖⁻¹ ≤ ‖μ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)‖
        rw [norm_smul, hI_norm, mul_one, norm_inv]
        have hμ_le : ‖μ‖ ≤ ‖μ_max‖ := by
          have h1 : (‖μ‖₊ : ℝ≥0∞) ≤ (‖μ_max‖₊ : ℝ≥0∞) := by
            rw [hμ_max_eq, spectralRadius_eq_of_unital]
            exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ A) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
          exact_mod_cast h1
        exact inv_anti₀ (norm_pos_iff.mpr hμ_ne) hμ_le
    rw [hsInf_eq, inv_inv]
  · rw [spectralRadius_eq_of_unital]
    have hall0 : ∀ μ ∈ spectrum ℂ A, μ = 0 := by
      intro μ hμ
      by_contra hμ0
      exact hne ⟨μ⁻¹ • 1, (hmem_iff _).mpr ⟨μ, hμ, hμ0, rfl⟩⟩
    have hsup0 : (⨆ k ∈ spectrum ℂ A, (‖k‖₊ : ℝ≥0∞)) = 0 := by
      refine nonpos_iff_eq_zero.mp <| iSup₂_le fun k hk ↦ ?_
      rw [hall0 k hk]
      simp
    rw [hsup0]
    simp

/-! ### 3. Block-Diagonal Subspaces and Quotient Domains -/

/-- The diagonal matrix subspace
$E(2;2;1,1) = \{\mathrm{diag}(z_1, z_2) : z_1, z_2 \in \mathbb{C}\}$ inside $M_2(\mathbb{C})$. -/
def diagSubspace2 : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.range (Matrix.diagonalLinearMap (n := Fin 2) (R := ℂ) (α := ℂ))

theorem diagSubspace2_def :
    diagSubspace2 = LinearMap.range (Matrix.diagonalLinearMap (n := Fin 2) (R := ℂ) (α := ℂ)) :=
  rfl

@[simp, grind =]
theorem mem_diagSubspace2_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ diagSubspace2 ↔ ∃ z : Fin 2 → ℂ, Matrix.diagonal z = X :=
  LinearMap.mem_range

/-- Operator norm formula on $E(2;2;1,1)$:
$\|\mathrm{diag}(z_1, z_2)\| = \max(\|z_1\|, \|z_2\|)$. -/
theorem opNorm_diagonal_fin2 (z₁ z₂ : ℂ) :
    ‖(Matrix.diagonal ![z₁, z₂] : Matrix (Fin 2) (Fin 2) ℂ)‖ = max ‖z₁‖ ‖z₂‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i <;> simp
  · exact max_le (norm_le_pi_norm ![z₁, z₂] 0) (norm_le_pi_norm ![z₁, z₂] 1)

/-- The diagonal matrix subspace
$E(3;3;1,1,1) = \{\mathrm{diag}(z_1, z_2, z_3) : z_1, z_2, z_3 \in \mathbb{C}\}$
inside $M_3(\mathbb{C})$. -/
def diagSubspace3 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  LinearMap.range (Matrix.diagonalLinearMap (n := Fin 3) (R := ℂ) (α := ℂ))

theorem diagSubspace3_def :
    diagSubspace3 = LinearMap.range (Matrix.diagonalLinearMap (n := Fin 3) (R := ℂ) (α := ℂ)) :=
  rfl

@[simp, grind =]
theorem mem_diagSubspace3_iff {X : Matrix (Fin 3) (Fin 3) ℂ} :
    X ∈ diagSubspace3 ↔ ∃ z : Fin 3 → ℂ, Matrix.diagonal z = X :=
  LinearMap.mem_range

/-- The block-diagonal subspace
$E(3;2;1,2) = \{\mathrm{diag}(z_1, z_2, z_2) : z_1, z_2 \in \mathbb{C}\}$
inside $M_3(\mathbb{C})$. -/
def blockDiagSubspace12 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {X | ∃ z₁ z₂ : ℂ, Matrix.diagonal ![z₁, z₂, z₂] = X}
  add_mem' := by
    rintro _ _ ⟨a₁, a₂, rfl⟩ ⟨b₁, b₂, rfl⟩
    refine ⟨a₁ + b₁, a₂ + b₂, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  zero_mem' := ⟨0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  smul_mem' := by
    rintro c _ ⟨z₁, z₂, rfl⟩
    refine ⟨c * z₁, c * z₂, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem blockDiagSubspace12_def :
    (blockDiagSubspace12 : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      {X | ∃ z₁ z₂ : ℂ, Matrix.diagonal ![z₁, z₂, z₂] = X} := rfl

@[simp, grind =]
theorem mem_blockDiagSubspace12_iff {X : Matrix (Fin 3) (Fin 3) ℂ} :
    X ∈ blockDiagSubspace12 ↔ ∃ z₁ z₂ : ℂ, Matrix.diagonal ![z₁, z₂, z₂] = X := Iff.rfl

/-- Operator norm formula on $E(3;2;1,2)$:
$\|\mathrm{diag}(z_1, z_2, z_2)\| = \max(\|z_1\|, \|z_2\|)$. -/
theorem opNorm_diagonal_block12 (z₁ z₂ : ℂ) :
    ‖(Matrix.diagonal ![z₁, z₂, z₂] : Matrix (Fin 3) (Fin 3) ℂ)‖ = max ‖z₁‖ ‖z₂‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i <;> simp
  · exact max_le (norm_le_pi_norm ![z₁, z₂, z₂] 0) (norm_le_pi_norm ![z₁, z₂, z₂] 1)

/-- The tetrablock invariant map $\pi_{2,2}(A) = (a_{00}, a_{11}, \det A) \in \mathbb{C}^3$. -/
def tetrablockMap (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![A 0 0, A 1 1, A.det]

theorem tetrablockMap_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tetrablockMap A = ![A 0 0, A 1 1, A.det] := rfl

@[simp, grind =]
theorem tetrablockMap_zero (A : Matrix (Fin 2) (Fin 2) ℂ) : tetrablockMap A 0 = A 0 0 := rfl

@[simp, grind =]
theorem tetrablockMap_one (A : Matrix (Fin 2) (Fin 2) ℂ) : tetrablockMap A 1 = A 1 1 := rfl

@[simp, grind =]
theorem tetrablockMap_two (A : Matrix (Fin 2) (Fin 2) ℂ) : tetrablockMap A 2 = A.det := rfl

/-- The closed tetrablock $\Gamma_{E(2;2;1,1)} \subseteq \mathbb{C}^3$, the image under
`tetrablockMap` of all $2 \times 2$ complex matrices $A$ with $\mu_{E(2;2;1,1)}(A) \le 1$. -/
def closedTetrablock : Set (Fin 3 → ℂ) :=
  {x | ∃ A : Matrix (Fin 2) (Fin 2) ℂ, structuredSingularValue diagSubspace2 A ≤ 1 ∧
    x = tetrablockMap A}

theorem closedTetrablock_def :
    closedTetrablock = {x | ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      structuredSingularValue diagSubspace2 A ≤ 1 ∧ x = tetrablockMap A} := rfl

/-- The open tetrablock $G_{E(2;2;1,1)} \subseteq \mathbb{C}^3$, defined by
$\mu_{E(2;2;1,1)}(A) < 1$. -/
def openTetrablock : Set (Fin 3 → ℂ) :=
  {x | ∃ A : Matrix (Fin 2) (Fin 2) ℂ, structuredSingularValue diagSubspace2 A < 1 ∧
    x = tetrablockMap A}

theorem openTetrablock_def :
    openTetrablock = {x | ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      structuredSingularValue diagSubspace2 A < 1 ∧ x = tetrablockMap A} := rfl

/-- The open tetrablock is contained in the closed tetrablock. -/
theorem openTetrablock_subset_closedTetrablock : openTetrablock ⊆ closedTetrablock := by
  rintro x ⟨A, hA, rfl⟩
  exact ⟨A, hA.le, rfl⟩

/-- The invariant map $\pi_{3,3} : M_3(\mathbb{C}) \to \mathbb{C}^7$ for $\Gamma_{E(3;3;1,1,1)}$,
sending $A$ to $(a_{00}, a_{11}, a_{00}a_{11} - a_{01}a_{10}, a_{22},
a_{00}a_{22} - a_{02}a_{20}, a_{11}a_{22} - a_{12}a_{21}, \det A)$. -/
def gamma33Map (A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 7 → ℂ :=
  ![A 0 0, A 1 1, A 0 0 * A 1 1 - A 0 1 * A 1 0, A 2 2,
    A 0 0 * A 2 2 - A 0 2 * A 2 0, A 1 1 * A 2 2 - A 1 2 * A 2 1, A.det]

theorem gamma33Map_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gamma33Map A = ![A 0 0, A 1 1, A 0 0 * A 1 1 - A 0 1 * A 1 0, A 2 2,
      A 0 0 * A 2 2 - A 0 2 * A 2 0, A 1 1 * A 2 2 - A 1 2 * A 2 1, A.det] := rfl

/-- The closed generalized tetrablock $\Gamma_{E(3;3;1,1,1)} \subseteq \mathbb{C}^7$, defined by
$\mu_{E(3;3;1,1,1)}(A) \le 1$. -/
def closedGamma33 : Set (Fin 7 → ℂ) :=
  {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ, structuredSingularValue diagSubspace3 A ≤ 1 ∧
    x = gamma33Map A}

theorem closedGamma33_def :
    closedGamma33 = {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      structuredSingularValue diagSubspace3 A ≤ 1 ∧ x = gamma33Map A} := rfl

/-- The open generalized tetrablock $G_{E(3;3;1,1,1)} \subseteq \mathbb{C}^7$, defined by
$\mu_{E(3;3;1,1,1)}(A) < 1$. -/
def openGamma33 : Set (Fin 7 → ℂ) :=
  {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ, structuredSingularValue diagSubspace3 A < 1 ∧
    x = gamma33Map A}

theorem openGamma33_def :
    openGamma33 = {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      structuredSingularValue diagSubspace3 A < 1 ∧ x = gamma33Map A} := rfl

/-- The open domain $G_{E(3;3;1,1,1)}$ is contained in $\Gamma_{E(3;3;1,1,1)}$. -/
theorem openGamma33_subset_closedGamma33 : openGamma33 ⊆ closedGamma33 := by
  rintro x ⟨A, hA, rfl⟩
  exact ⟨A, hA.le, rfl⟩

/-- The canonical polynomial-degree invariant map $\pi_{3,2} : M_3(\mathbb{C}) \to \mathbb{C}^5$
for $\Gamma_{E(3;2;1,2)}$ used in Section 5, sending $A$ to
$(a_{00}, a_{11} + a_{22}, (a_{00}a_{11} - a_{01}a_{10}) + (a_{00}a_{22} - a_{02}a_{20}),
a_{11}a_{22} - a_{12}a_{21}, \det A)$. -/
def gamma32Map (A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 5 → ℂ :=
  ![A 0 0, A 1 1 + A 2 2,
    (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0),
    A 1 1 * A 2 2 - A 1 2 * A 2 1, A.det]

theorem gamma32Map_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gamma32Map A = ![A 0 0, A 1 1 + A 2 2,
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0),
      A 1 1 * A 2 2 - A 1 2 * A 2 1, A.det] := rfl

/-- The closed $\mu_{1,3}$-quotient domain $\Gamma_{E(3;2;1,2)} \subseteq \mathbb{C}^5$ in the
degree-ordered coordinates of Section 5. -/
def closedGamma32 : Set (Fin 5 → ℂ) :=
  {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ, structuredSingularValue blockDiagSubspace12 A ≤ 1 ∧
    x = gamma32Map A}

theorem closedGamma32_def :
    closedGamma32 = {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      structuredSingularValue blockDiagSubspace12 A ≤ 1 ∧ x = gamma32Map A} := rfl

/-- The open $\mu_{1,3}$-quotient domain $G_{E(3;2;1,2)} \subseteq \mathbb{C}^5$, defined by
$\mu_{E(3;2;1,2)}(A) < 1$. -/
def openGamma32 : Set (Fin 5 → ℂ) :=
  {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ, structuredSingularValue blockDiagSubspace12 A < 1 ∧
    x = gamma32Map A}

theorem openGamma32_def :
    openGamma32 = {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      structuredSingularValue blockDiagSubspace12 A < 1 ∧ x = gamma32Map A} := rfl

/-- The open domain $G_{E(3;2;1,2)}$ is contained in $\Gamma_{E(3;2;1,2)}$. -/
theorem openGamma32_subset_closedGamma32 : openGamma32 ⊆ closedGamma32 := by
  rintro x ⟨A, hA, rfl⟩
  exact ⟨A, hA.le, rfl⟩

/-- The coordinate map $(x_1, x_2, x_3, y_1, y_2)$ for $\Gamma_{E(3;2;1,2)}$ as ordered in the
introduction (Section 1). -/
def gamma32IntroMap (A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 5 → ℂ :=
  ![A 0 0, (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0),
    A.det, A 1 1 + A 2 2, A 1 1 * A 2 2 - A 1 2 * A 2 1]

theorem gamma32IntroMap_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gamma32IntroMap A =
      ![A 0 0, (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0),
        A.det, A 1 1 + A 2 2, A 1 1 * A 2 2 - A 1 2 * A 2 1] := rfl

/-- The domain $\Gamma_{E(3;2;1,2)}$ in the $(x_1, x_2, x_3, y_1, y_2)$ coordinate ordering of
Section 1. -/
def closedGamma32Intro : Set (Fin 5 → ℂ) :=
  {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ, structuredSingularValue blockDiagSubspace12 A ≤ 1 ∧
    x = gamma32IntroMap A}

theorem closedGamma32Intro_def :
    closedGamma32Intro = {x | ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      structuredSingularValue blockDiagSubspace12 A ≤ 1 ∧ x = gamma32IntroMap A} := rfl

/-- Explicit coordinate permutation relating the Section 5 degree-ordered coordinates
$(s_1, s_2, s_3, s_4, s_5)$ and the Section 1 coordinates $(x_1, x_2, x_3, y_1, y_2) =
(s_1, s_3, s_5, s_2, s_4)$. -/
def gamma32Perm : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Continuous linear equivalence on $\mathbb{C}^5$ induced by `gamma32Perm`, mapping
`gamma32Map A` to `gamma32IntroMap A`. -/
def gamma32PermCLE : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ) :=
  ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin 5 ↦ ℂ) gamma32Perm.symm

@[simp, grind =]
theorem gamma32PermCLE_apply_gamma32Map (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gamma32PermCLE (gamma32Map A) = gamma32IntroMap A := by
  ext i
  fin_cases i <;> rfl

/-- Exact equivalence between `closedGamma32Intro` (Section 1 ordering) and `closedGamma32`
(Section 5 ordering) under the coordinate permutation `gamma32PermCLE`. -/
theorem closedGamma32Intro_eq_image :
    closedGamma32Intro = gamma32PermCLE '' closedGamma32 := by
  ext y
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨gamma32Map A, ⟨A, hA, rfl⟩, gamma32PermCLE_apply_gamma32Map A⟩
  · rintro ⟨x, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, gamma32PermCLE_apply_gamma32Map A⟩

/-! ### 4. Determinant Expansions and Surjectivity of Invariant Maps -/

/-- Determinant expansion for $2 \times 2$ diagonal perturbations:
$\det(I_2 - A\,\mathrm{diag}(z_1, z_2)) = 1 - x_0 z_1 - x_1 z_2 + x_2 z_1 z_2$,
where $x = \pi_{2,2}(A)$. -/
theorem det_one_sub_mul_diag2 (A : Matrix (Fin 2) (Fin 2) ℂ) (z₁ z₂ : ℂ) :
    (1 - A * Matrix.diagonal ![z₁, z₂]).det =
      1 - tetrablockMap A 0 * z₁ - tetrablockMap A 1 * z₂ + tetrablockMap A 2 * z₁ * z₂ := by
  simp [Matrix.det_fin_two, tetrablockMap]
  ring

/-- Determinant expansion for $3 \times 3$ diagonal perturbations:
$\det(I_3 - A\,\mathrm{diag}(z_1, z_2, z_3)) =
1 - x_0 z_1 - x_1 z_2 - x_3 z_3 + x_2 z_1 z_2 + x_4 z_1 z_3 + x_5 z_2 z_3 - x_6 z_1 z_2 z_3$,
where $x = \pi_{3,3}(A)$. -/
theorem det_one_sub_mul_diag3 (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z₂ z₃ : ℂ) :
    (1 - A * Matrix.diagonal ![z₁, z₂, z₃]).det =
      1 - gamma33Map A 0 * z₁ - gamma33Map A 1 * z₂ - gamma33Map A 3 * z₃ +
        gamma33Map A 2 * z₁ * z₂ + gamma33Map A 4 * z₁ * z₃ + gamma33Map A 5 * z₂ * z₃ -
        gamma33Map A 6 * z₁ * z₂ * z₃ := by
  simp [Matrix.det_fin_three, gamma33Map]
  ring

/-- Determinant expansion for $3 \times 3$ block-diagonal perturbations in $E(3;2;1,2)$:
$\det(I_3 - A\,\mathrm{diag}(z_1, z, z)) =
(1 - s_1 z + s_3 z^2) - z_1 (s_0 - s_2 z + s_4 z^2)$,
where $s = \pi_{3,2}(A)$. -/
theorem det_one_sub_mul_blockDiag12 (A : Matrix (Fin 3) (Fin 3) ℂ) (z₁ z : ℂ) :
    (1 - A * Matrix.diagonal ![z₁, z, z]).det =
      (1 - gamma32Map A 1 * z + gamma32Map A 3 * z ^ 2) -
        z₁ * (gamma32Map A 0 - gamma32Map A 2 * z + gamma32Map A 4 * z ^ 2) := by
  simp [Matrix.det_fin_three, gamma32Map]
  ring

/-- Every triple $x \in \mathbb{C}^3$ lies in the image of `tetrablockMap`. -/
theorem tetrablockMap_surjective : Function.Surjective tetrablockMap := by
  intro x
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => x 0
    | 0, 1 => x 0 * x 1 - x 2
    | 1, 0 => 1
    | 1, 1 => x 1
  refine ⟨A, ?_⟩
  ext k
  fin_cases k <;> simp [tetrablockMap, A, Matrix.det_fin_two]

private lemma exists_add_and_mul_eq (Δ P : ℂ) : ∃ u v : ℂ, u + v = Δ ∧ u * v = P := by
  let q : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (Δ ^ 2 - 4 * P)
  have hdeg : q.degree ≠ 0 := by
    have hd : q.degree = 2 := Polynomial.degree_X_pow_sub_C (by decide) _
    rw [hd]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
  have hr2 : r ^ 2 = Δ ^ 2 - 4 * P := by
    have h0 : r ^ 2 - (Δ ^ 2 - 4 * P) = 0 := by
      simpa [q, Polynomial.IsRoot] using hr
    exact sub_eq_zero.mp h0
  refine ⟨(Δ + r) / 2, (Δ - r) / 2, by ring, ?_⟩
  calc (Δ + r) / 2 * ((Δ - r) / 2) = (Δ ^ 2 - r ^ 2) / 4 := by ring
    _ = (Δ ^ 2 - (Δ ^ 2 - 4 * P)) / 4 := by rw [hr2]
    _ = P := by ring

/-- Every $7$-tuple $x \in \mathbb{C}^7$ lies in the image of `gamma33Map`. -/
theorem gamma33Map_surjective : Function.Surjective gamma33Map := by
  intro x
  let p₁₂ : ℂ := x 0 * x 1 - x 2
  let p₁₃ : ℂ := x 0 * x 3 - x 4
  let p₂₃ : ℂ := x 1 * x 3 - x 5
  let Δ : ℂ := x 6 - (x 0 * x 1 * x 3 - x 0 * p₂₃ - x 1 * p₁₃ - x 3 * p₁₂)
  by_cases hp₁₃ : p₁₃ = 0
  · let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => x 0
      | 0, 1 => 1
      | 0, 2 => 0
      | 1, 0 => p₁₂
      | 1, 1 => x 1
      | 1, 2 => 1
      | 2, 0 => Δ
      | 2, 1 => p₂₃
      | 2, 2 => x 3
    refine ⟨A, ?_⟩
    ext k
    fin_cases k
    · simp [gamma33Map, A]
    · simp [gamma33Map, A]
    · simp [gamma33Map, A, p₁₂]
    · simp [gamma33Map, A]
    · simp [gamma33Map, A]; linear_combination hp₁₃
    · simp [gamma33Map, A, p₂₃]
    · simp [gamma33Map, A, Matrix.det_fin_three, Δ, p₁₂, p₁₃, p₂₃]
      linear_combination x 1 * hp₁₃
  · by_cases hp₁₂ : p₁₂ = 0
    · let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => x 0
        | 0, 1 => Δ
        | 0, 2 => p₁₃
        | 1, 0 => 0
        | 1, 1 => x 1
        | 1, 2 => 1
        | 2, 0 => 1
        | 2, 1 => p₂₃
        | 2, 2 => x 3
      refine ⟨A, ?_⟩
      ext k
      fin_cases k
      · simp [gamma33Map, A]
      · simp [gamma33Map, A]
      · simp [gamma33Map, A]; linear_combination hp₁₂
      · simp [gamma33Map, A]
      · simp [gamma33Map, A, p₁₃]
      · simp [gamma33Map, A, p₂₃]
      · simp [gamma33Map, A, Matrix.det_fin_three, Δ, p₁₃, p₂₃]
        linear_combination x 3 * hp₁₂
    · by_cases hp₂₃ : p₂₃ = 0
      · let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => x 0
          | 0, 1 => 1
          | 0, 2 => p₁₃
          | 1, 0 => p₁₂
          | 1, 1 => x 1
          | 1, 2 => Δ
          | 2, 0 => 1
          | 2, 1 => 0
          | 2, 2 => x 3
        refine ⟨A, ?_⟩
        ext k
        fin_cases k
        · simp [gamma33Map, A]
        · simp [gamma33Map, A]
        · simp [gamma33Map, A, p₁₂]
        · simp [gamma33Map, A]
        · simp [gamma33Map, A, p₁₃]
        · simp [gamma33Map, A]; linear_combination hp₂₃
        · simp [gamma33Map, A, Matrix.det_fin_three, Δ, p₁₂, p₁₃]
          linear_combination x 0 * hp₂₃
      · obtain ⟨u, v, huv_sum, huv_mul⟩ := exists_add_and_mul_eq Δ (p₁₂ * p₁₃ * p₂₃)
        have hu_ne : u ≠ 0 := by
          intro hu0
          rw [hu0, zero_mul] at huv_mul
          exact mul_ne_zero (mul_ne_zero hp₁₂ hp₁₃) hp₂₃ huv_mul.symm
        let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => x 0
          | 0, 1 => 1
          | 0, 2 => p₁₃ / u
          | 1, 0 => p₁₂
          | 1, 1 => x 1
          | 1, 2 => 1
          | 2, 0 => u
          | 2, 1 => p₂₃
          | 2, 2 => x 3
        refine ⟨A, ?_⟩
        ext k
        fin_cases k
        · simp [gamma33Map, A]
        · simp [gamma33Map, A]
        · simp [gamma33Map, A, p₁₂]
        · simp [gamma33Map, A]
        · change A 0 0 * A 2 2 - A 0 2 * A 2 0 = x 4
          simp only [A, Matrix.of_apply]
          rw [div_mul_cancel₀ p₁₃ hu_ne]
          simp [p₁₃]
        · simp [gamma33Map, A, p₂₃]
        · change A.det = x 6
          have hv_eq : p₁₃ / u * p₂₃ * p₁₂ = v := by
            field_simp [hu_ne]
            linear_combination -huv_mul
          have h1 : (p₁₃ / u) * u = p₁₃ := div_mul_cancel₀ p₁₃ hu_ne
          rw [Matrix.det_fin_three]
          simp only [A, Matrix.of_apply]
          calc x 0 * x 1 * x 3 - x 0 * 1 * p₂₃ - 1 * p₁₂ * x 3 + 1 * 1 * u +
                p₁₃ / u * p₁₂ * p₂₃ - p₁₃ / u * x 1 * u
              = x 0 * x 1 * x 3 - x 0 * p₂₃ - x 3 * p₁₂ - x 1 * ((p₁₃ / u) * u) +
                (u + p₁₃ / u * p₂₃ * p₁₂) := by ring
            _ = x 0 * x 1 * x 3 - x 0 * p₂₃ - x 3 * p₁₂ - x 1 * p₁₃ + (u + v) := by
                rw [h1, hv_eq]
            _ = x 6 := by
                rw [huv_sum]
                dsimp [Δ]
                ring

/-- Every $5$-tuple $s \in \mathbb{C}^5$ lies in the image of `gamma32Map`. -/
theorem gamma32Map_surjective : Function.Surjective gamma32Map := by
  intro s
  by_cases hd : s 0 * s 1 - s 2 = 0
  · let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => s 0
      | 0, 1 => 1
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => s 1
      | 1, 2 => 1
      | 2, 0 => s 4 - s 0 * s 3
      | 2, 1 => -s 3
      | 2, 2 => 0
    refine ⟨A, ?_⟩
    ext k
    fin_cases k
    · simp [gamma32Map, A]
    · simp [gamma32Map, A]
    · simp [gamma32Map, A]; linear_combination hd
    · simp [gamma32Map, A]
    · simp [gamma32Map, A, Matrix.det_fin_three]
  · let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => s 0
      | 0, 1 => s 0 * s 1 - s 2
      | 0, 2 => 0
      | 1, 0 => 1
      | 1, 1 => s 1
      | 1, 2 => 1
      | 2, 0 => (s 4 - s 0 * s 3) / (s 0 * s 1 - s 2)
      | 2, 1 => -s 3
      | 2, 2 => 0
    refine ⟨A, ?_⟩
    ext k
    fin_cases k
    · simp [gamma32Map, A]
    · simp [gamma32Map, A]
    · simp [gamma32Map, A]
    · simp [gamma32Map, A]
    · change A.det = s 4
      rw [Matrix.det_fin_three]
      simp only [A, Matrix.of_apply]
      field_simp [hd]
      ring


end Papers.arxiv_2511_01648
