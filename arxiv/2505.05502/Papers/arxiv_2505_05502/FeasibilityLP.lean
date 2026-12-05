module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Haejoon Lee, Dimos V.
   Dimarogonas, Dimitra Panagou, "Feasibility Analysis and Constraint Selection in
   Optimization-Based Controllers", arXiv:2505.05502v2, https://arxiv.org/abs/2505.05502v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05502.Defs
public import Mathlib.Order.Filter.Extr

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Farkas and Polar-Cone Feasibility Criteria for Affine Constraints (`arXiv:2505.05502`)

This file formalizes Section 3.1a (`main.tex`, lines 267–438) of
Panagiotis Rousseas, Haejoon Lee, Dimos V. Dimarogonas, and Dimitra Panagou, *Feasibility Analysis
and Constraint Selection in Optimization-Based Controllers*, `arXiv:2505.05502`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2505.05502».farkas_lemma`,
  `Papers.«arxiv-2505.05502».admissibleSet_nonempty_iff_not_exists_dual`: Farkas alternative for
  the affine system $A^\top u \le B$ and its dual certificate set `lp1Set A`.
- `Papers.«arxiv-2505.05502».lp1Obj_zero`,
  `Papers.«arxiv-2505.05502».lp1Obj_le_zero_of_isBoundedLP1`,
  `Papers.«arxiv-2505.05502».isBoundedLP1_iff_forall_nonpos`,
  `Papers.«arxiv-2505.05502».isMaxOn_lp1_zero_of_isBoundedLP1`,
  `Papers.«arxiv-2505.05502».lp1Obj_eq_zero_of_isMaxOn`,
  `Papers.«arxiv-2505.05502».exists_ne_zero_isMaxOn_lp1_zero`: characterization of boundedness and
  maximum value $0$ for the feasibility LP, together with a nonzero-maximizer witness showing that
  the maximizer $0$ is not unique in general.
- `Papers.«arxiv-2505.05502».admissibleSet_nonempty_iff_isBoundedLP1`,
  `Papers.«arxiv-2505.05502».admissibleSet_eq_empty_of_not_isBoundedLP1`,
  `Papers.«arxiv-2505.05502».configAdmissibleSet_eq_admissibleSet_mulDiagonal`,
  `Papers.«arxiv-2505.05502».isFeasibleConfig_iff_isBoundedLP2`: equivalence between primal
  feasibility and LP boundedness for full and configuration-masked constraint sets.
- `Papers.«arxiv-2505.05502».polarConeN`,
  `Papers.«arxiv-2505.05502».isBoundedLP1_iff_isBoundedLPNull`,
  `Papers.«arxiv-2505.05502».isBoundedLPNull_iff_neg_reducedB_mem_polarConeN`,
  `Papers.«arxiv-2505.05502».isBoundedLPNull_iff_lp3Feasible`,
  `Papers.«arxiv-2505.05502».molnar_compatibility_iff_isBoundedLPNull`,
  `Papers.«arxiv-2505.05502».reducedB_eq_sum_rows_of_mem_lp3Set`,
  `Papers.«arxiv-2505.05502».reducedB_eq_sum_rows_of_zero_entries`: nullspace reduction,
  polar-cone characterization, homogeneous Farkas feasibility criterion, compatibility equivalence
  for constraints $c_i + d_i^\top u \ge 0$, and row-decomposition of $B_A = N_A^\top B$.

## Source correspondence

- `\label{thm:farkas}`: `farkas_lemma`, `admissibleSet_nonempty_iff_not_exists_dual`.
- `\label{prop:lambda_zero}`: `lp1Obj_zero`, `lp1Obj_le_zero_of_isBoundedLP1`,
  `isBoundedLP1_iff_forall_nonpos`, `isMaxOn_lp1_zero_of_isBoundedLP1`, `lp1Obj_eq_zero_of_isMaxOn`,
  `exists_ne_zero_isMaxOn_lp1_zero`.
- `\label{thm:feas_lp_farkas}`, `\label{rem:feas_lp:contra}`:
  `admissibleSet_nonempty_iff_isBoundedLP1`, `admissibleSet_eq_empty_of_not_isBoundedLP1`.
- `\label{eq:feas_lp:2}`: `configAdmissibleSet_eq_admissibleSet_mulDiagonal`,
  `isFeasibleConfig_iff_isBoundedLP2`.
- `\label{eq:polar_cone}`, `\label{prop:cone}`, `\label{prop:lp_cone_feas}`,
  `\label{eq:molner_condition_feas}`, `\label{rem:B_cone_components}`: `polarConeN`,
  `isBoundedLP1_iff_isBoundedLPNull`, `isBoundedLPNull_iff_neg_reducedB_mem_polarConeN`,
  `isBoundedLPNull_iff_lp3Feasible`, `molnar_compatibility_iff_isBoundedLPNull`,
  `reducedB_eq_sum_rows_of_mem_lp3Set`, `reducedB_eq_sum_rows_of_zero_entries`.
-/

public section

namespace Papers.arxiv_2505_05502

open scoped Matrix

/-! ### Farkas alternative and boundedness of the feasibility LP -/

section FarkasAndLP1

variable {m c : ℕ}

/-- Farkas alternative for the affine inequality system $A^\top u \le B$: either there exists a
primal input $u \in \mathbb{R}^m$ with $A^\top u \le B$, or there exists a nonnegative multiplier
$\lambda \in \ker(A)$ with $B \cdot \lambda < 0$, and never both. -/
theorem farkas_lemma {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ} :
    Xor (∃ u : Fin m → ℝ, Aᵀ *ᵥ u ≤ B)
      (∃ lam : Fin c → ℝ, A *ᵥ lam = 0 ∧ (∀ i, 0 ≤ lam i) ∧ B ⬝ᵥ lam < 0) := by
  rcases Matrix.xor_exists_mulVec_le Aᵀ B with ⟨hprimal, hno⟩ | ⟨hdual, hno⟩
  · refine Or.inl ⟨hprimal, ?_⟩
    rintro ⟨lam, hAlam, hnonneg, hBlam⟩
    apply hno
    refine ⟨lam, hnonneg, ?_, ?_⟩
    · simpa [Matrix.transpose_transpose] using hAlam
    · simpa [dotProduct_comm] using hBlam
  · rcases hdual with ⟨lam, hnonneg, hAlam, hBlam⟩
    refine Or.inr ⟨⟨lam, ?_, hnonneg, ?_⟩, hno⟩
    · simpa [Matrix.transpose_transpose] using hAlam
    · simpa [dotProduct_comm] using hBlam

/-- The full admissible input set is nonempty if and only if no feasible multiplier
$\lambda \in \Lambda$ satisfies $B \cdot \lambda < 0$. -/
theorem admissibleSet_nonempty_iff_not_exists_dual
    {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ} :
    (admissibleSet A B).Nonempty ↔ ¬ ∃ lam ∈ lp1Set A, B ⬝ᵥ lam < 0 := by
  have h := xor_iff_iff_not.mp (farkas_lemma (A := A) (B := B))
  simpa [Set.Nonempty, mem_admissibleSet_iff, mem_lp1Set_iff, and_assoc] using h

/-- Evaluating the feasibility LP objective at the zero vector yields $0$. -/
@[simp]
theorem lp1Obj_zero (B : Fin c → ℝ) : lp1Obj B 0 = 0 := by
  rw [lp1Obj_def, dotProduct_zero, neg_zero]

private lemma lp1Obj_smul (B lam : Fin c → ℝ) (s : ℝ) :
    lp1Obj B (s • lam) = s * lp1Obj B lam := by
  rw [lp1Obj_def, lp1Obj_def, dotProduct_smul, smul_eq_mul, mul_neg]

/-- If the feasibility LP is bounded above, then its objective $-B \cdot \lambda$ is nonpositive
at every feasible multiplier $\lambda \in \Lambda$. -/
theorem lp1Obj_le_zero_of_isBoundedLP1 {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ}
    (h : IsBoundedLP1 A B) {lam : Fin c → ℝ} (hlam : lam ∈ lp1Set A) :
    lp1Obj B lam ≤ 0 := by
  rw [isBoundedLP1_def] at h
  rcases h with ⟨M, hM⟩
  by_contra! hpos
  let s : ℝ := (max M 0 + 1) / lp1Obj B lam
  have hs : 0 ≤ s := div_nonneg (by positivity) hpos.le
  have hs_mem : s • lam ∈ lp1Set A := smul_mem_lp1Set hlam hs
  have hs_le : lp1Obj B (s • lam) ≤ M := hM ⟨s • lam, hs_mem, rfl⟩
  have hs_val : lp1Obj B (s • lam) = max M 0 + 1 := by
    rw [lp1Obj_smul]
    dsimp [s]
    exact div_mul_cancel₀ _ hpos.ne'
  linarith [le_max_left M 0]

/-- The feasibility LP is bounded above if and only if $-B \cdot \lambda \le 0$ for every
$\lambda \in \Lambda$. -/
theorem isBoundedLP1_iff_forall_nonpos {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ} :
    IsBoundedLP1 A B ↔ ∀ lam ∈ lp1Set A, lp1Obj B lam ≤ 0 := by
  constructor
  · intro h lam hlam
    exact lp1Obj_le_zero_of_isBoundedLP1 h hlam
  · intro h
    rw [isBoundedLP1_def]
    refine ⟨0, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact h lam hlam

/-- Whenever the feasibility LP is bounded above, $0$ is a maximizer on $\Lambda$. -/
theorem isMaxOn_lp1_zero_of_isBoundedLP1 {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ}
    (h : IsBoundedLP1 A B) :
    IsMaxOn (lp1Obj B) (lp1Set A) 0 := by
  rw [isMaxOn_iff]
  intro lam hlam
  rw [lp1Obj_zero]
  exact lp1Obj_le_zero_of_isBoundedLP1 h hlam

/-- Whenever the feasibility LP is bounded above, every maximizer $\lambda \in \Lambda$ achieves
objective value $0$. -/
theorem lp1Obj_eq_zero_of_isMaxOn {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ}
    (h : IsBoundedLP1 A B) {lam : Fin c → ℝ} (hlam : lam ∈ lp1Set A)
    (hmax : IsMaxOn (lp1Obj B) (lp1Set A) lam) :
    lp1Obj B lam = 0 := by
  refine le_antisymm (lp1Obj_le_zero_of_isBoundedLP1 h hlam) ?_
  have h0 : lp1Obj B 0 ≤ lp1Obj B lam := (isMaxOn_iff.mp hmax) 0 (zero_mem_lp1Set A)
  simpa [lp1Obj_zero] using h0

/-- The maximizer $0$ of a bounded feasibility LP need not be unique when $B \cdot \lambda = 0$
for some nonzero $\lambda \in \Lambda$: for $A = 0$ and $B = 0$ in dimension $1$, $\lambda = 1$ is
a nonzero maximizer. -/
theorem exists_ne_zero_isMaxOn_lp1_zero :
    ∃ lam ∈ lp1Set (0 : Matrix (Fin 1) (Fin 1) ℝ),
      lam ≠ 0 ∧ IsMaxOn (lp1Obj (0 : Fin 1 → ℝ)) (lp1Set (0 : Matrix (Fin 1) (Fin 1) ℝ)) lam := by
  refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
  · rw [mem_lp1Set_iff]
    exact ⟨Matrix.zero_mulVec _, fun _ ↦ zero_le_one⟩
  · intro hzero
    have h1 : (1 : ℝ) = 0 := congrFun hzero 0
    norm_num at h1
  · rw [isMaxOn_iff]
    intro mu _
    simp only [lp1Obj_def, zero_dotProduct, neg_zero, le_rfl]

/-- The affine admissible set $\mathcal{U}$ is nonempty if and only if the feasibility LP is
bounded above. -/
theorem admissibleSet_nonempty_iff_isBoundedLP1
    {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ} :
    (admissibleSet A B).Nonempty ↔ IsBoundedLP1 A B := by
  rw [admissibleSet_nonempty_iff_not_exists_dual, isBoundedLP1_iff_forall_nonpos]
  push Not
  refine forall₂_congr fun lam _ ↦ ?_
  rw [lp1Obj_def, neg_nonpos]

/-- By contraposition, if the feasibility LP is unbounded above, then the admissible set
$\mathcal{U}$ is empty. -/
theorem admissibleSet_eq_empty_of_not_isBoundedLP1
    {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ} (h : ¬ IsBoundedLP1 A B) :
    admissibleSet A B = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (fun hne ↦ h (admissibleSet_nonempty_iff_isBoundedLP1.mp hne))

/-- Rewriting the configuration-masked admissible input set $\mathcal{U}'(P)$ as the full
admissible set of the column-scaled matrix $A\,\mathrm{diag}(P)$ and vector
$\mathrm{diag}(P)\,B$. -/
theorem configAdmissibleSet_eq_admissibleSet_mulDiagonal
    (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) :
    configAdmissibleSet A B P = admissibleSet (A * Matrix.diagonal P) (Matrix.diagonal P *ᵥ B) := by
  ext u
  rw [mem_configAdmissibleSet_iff, mem_admissibleSet_iff]
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mulVec_mulVec]

private lemma lp2Set_eq_lp1Set_mulDiagonal (A : Matrix (Fin m) (Fin c) ℝ) (P : Fin c → ℝ) :
    lp2Set A P = lp1Set (A * Matrix.diagonal P) := by
  ext lam
  rw [mem_lp2Set_iff, mem_lp1Set_iff]

private lemma lp2Obj_eq_lp1Obj_mulDiagonal (B P lam : Fin c → ℝ) :
    lp2Obj B P lam = lp1Obj (Matrix.diagonal P *ᵥ B) lam := by
  rw [lp2Obj_def, lp1Obj_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.diagonal_transpose]

private lemma isBoundedLP2_iff_isBoundedLP1_mulDiagonal
    (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) :
    IsBoundedLP2 A B P ↔ IsBoundedLP1 (A * Matrix.diagonal P) (Matrix.diagonal P *ᵥ B) := by
  rw [isBoundedLP2_def, isBoundedLP1_def, lp2Set_eq_lp1Set_mulDiagonal]
  have himg : lp2Obj B P '' lp1Set (A * Matrix.diagonal P) =
      lp1Obj (Matrix.diagonal P *ᵥ B) '' lp1Set (A * Matrix.diagonal P) := by
    ext r
    simp only [Set.mem_image, lp2Obj_eq_lp1Obj_mulDiagonal]
  rw [himg]

/-- A binary configuration $P \in \{0, 1\}^c$ is feasible if and only if the configuration-masked
feasibility LP is bounded above. -/
theorem isFeasibleConfig_iff_isBoundedLP2 {A : Matrix (Fin m) (Fin c) ℝ} {B P : Fin c → ℝ}
    (hP : IsConfig P) :
    IsFeasibleConfig A B P ↔ IsBoundedLP2 A B P := by
  rw [isFeasibleConfig_iff, and_iff_right hP, configAdmissibleSet_eq_admissibleSet_mulDiagonal,
    admissibleSet_nonempty_iff_isBoundedLP1, isBoundedLP2_iff_isBoundedLP1_mulDiagonal]

end FarkasAndLP1

/-! ### Nullspace reduction, polar cone, and compatibility criteria -/

section PolarCone

variable {m c k : ℕ}

/-- The polar cone $\mathcal{N}_C = \{\nu \in \mathbb{R}^k \mid \forall \mu \in \mathcal{N},\;
\nu \cdot \mu \le 0\}$ of the nullspace nonnegative cone
$\mathcal{N} = \{\mu \in \mathbb{R}^k \mid N_A \mu \ge 0\}$. -/
def polarConeN (N_A : Matrix (Fin c) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  {nu | ∀ mu ∈ lpNullSet N_A, nu ⬝ᵥ mu ≤ 0}

/-- Definitional unfolding of `polarConeN`. -/
lemma polarConeN_def (N_A : Matrix (Fin c) (Fin k) ℝ) :
    polarConeN N_A = {nu | ∀ mu ∈ lpNullSet N_A, nu ⬝ᵥ mu ≤ 0} := by
  rfl

/-- Membership characterization for `polarConeN`. -/
@[simp, grind =]
lemma mem_polarConeN_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {nu : Fin k → ℝ} :
    nu ∈ polarConeN N_A ↔ ∀ mu ∈ lpNullSet N_A, nu ⬝ᵥ mu ≤ 0 := by
  rw [polarConeN_def]
  rfl

private lemma smul_mem_lpNullSet {N_A : Matrix (Fin c) (Fin k) ℝ} {mu : Fin k → ℝ}
    (hmu : mu ∈ lpNullSet N_A) {s : ℝ} (hs : 0 ≤ s) :
    s • mu ∈ lpNullSet N_A := by
  rw [mem_lpNullSet_iff] at hmu ⊢
  intro i
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hs (hmu i)

private lemma lpNullObj_smul (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ)
    (mu : Fin k → ℝ) (s : ℝ) :
    lpNullObj N_A B (s • mu) = s * lpNullObj N_A B mu := by
  rw [lpNullObj_def, lpNullObj_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_neg]

private lemma lpNullObj_eq_neg_reducedB_dotProduct (N_A : Matrix (Fin c) (Fin k) ℝ)
    (B : Fin c → ℝ) (mu : Fin k → ℝ) :
    lpNullObj N_A B mu = (-reducedB N_A B) ⬝ᵥ mu := by
  rw [lpNullObj_def, reducedB_def, neg_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

private lemma isBoundedLPNull_iff_forall_nonpos (N_A : Matrix (Fin c) (Fin k) ℝ)
    (B : Fin c → ℝ) :
    IsBoundedLPNull N_A B ↔ ∀ mu ∈ lpNullSet N_A, lpNullObj N_A B mu ≤ 0 := by
  constructor
  · intro h mu hmu
    rw [isBoundedLPNull_def] at h
    rcases h with ⟨M, hM⟩
    by_contra! hpos
    let s : ℝ := (max M 0 + 1) / lpNullObj N_A B mu
    have hs : 0 ≤ s := div_nonneg (by positivity) hpos.le
    have hs_mem : s • mu ∈ lpNullSet N_A := smul_mem_lpNullSet hmu hs
    have hs_le : lpNullObj N_A B (s • mu) ≤ M := hM ⟨s • mu, hs_mem, rfl⟩
    have hs_val : lpNullObj N_A B (s • mu) = max M 0 + 1 := by
      rw [lpNullObj_smul]
      dsimp [s]
      exact div_mul_cancel₀ _ hpos.ne'
    linarith [le_max_left M 0]
  · intro h
    rw [isBoundedLPNull_def]
    refine ⟨0, ?_⟩
    rintro _ ⟨mu, hmu, rfl⟩
    exact h mu hmu

/-- Expressing $\lambda \in \ker(A)$ via a nullspace basis $N_A$ preserves boundedness of the
feasibility LP. -/
theorem isBoundedLP1_iff_isBoundedLPNull {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B : Fin c → ℝ} (hN : IsNullspaceBasis A N_A) :
    IsBoundedLP1 A B ↔ IsBoundedLPNull N_A B := by
  have himg : lp1Obj B '' lp1Set A = lpNullObj N_A B '' lpNullSet N_A := by
    ext r
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      rw [mem_lp1Set_iff] at hlam
      obtain ⟨mu, rfl⟩ := hN.mulVec_eq_zero_iff.mp hlam.1
      refine ⟨mu, ?_, ?_⟩
      · rw [mem_lpNullSet_iff]
        exact hlam.2
      · rw [lpNullObj_def, lp1Obj_def]
    · rintro ⟨mu, hmu, rfl⟩
      rw [mem_lpNullSet_iff] at hmu
      refine ⟨N_A *ᵥ mu, ?_, ?_⟩
      · rw [mem_lp1Set_iff]
        exact ⟨hN.mulVec_mulVec_eq_zero mu, hmu⟩
      · rw [lp1Obj_def, lpNullObj_def]
  rw [isBoundedLP1_def, isBoundedLPNull_def, himg]

/-- The nullspace feasibility LP is bounded above if and only if $-B_A = -N_A^\top B$ lies in
the polar cone $\mathcal{N}_C$. -/
theorem isBoundedLPNull_iff_neg_reducedB_mem_polarConeN
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B : Fin c → ℝ} :
    IsBoundedLPNull N_A B ↔ -reducedB N_A B ∈ polarConeN N_A := by
  rw [isBoundedLPNull_iff_forall_nonpos, mem_polarConeN_iff]
  refine forall₂_congr fun mu _ ↦ ?_
  rw [lpNullObj_eq_neg_reducedB_dotProduct]

/-- The nullspace feasibility LP is bounded above if and only if the polar-cone criterion LP
$\{ \nu \ge 0 \mid N_A^\top \nu = B_A \}$ is feasible. -/
theorem isBoundedLPNull_iff_lp3Feasible
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B : Fin c → ℝ} :
    IsBoundedLPNull N_A B ↔ lp3Feasible N_A (reducedB N_A B) := by
  rw [isBoundedLPNull_iff_neg_reducedB_mem_polarConeN, mem_polarConeN_iff, lp3Feasible_iff]
  have hhom := (Matrix.farkas_homogeneous (-N_A) (-reducedB N_A B)).symm
  have hhom_lhs : (∀ mu : Fin k → ℝ, (-N_A) *ᵥ mu ≤ 0 → (-reducedB N_A B) ⬝ᵥ mu ≤ 0) ↔
      ∀ mu ∈ lpNullSet N_A, (-reducedB N_A B) ⬝ᵥ mu ≤ 0 := by
    refine forall_congr' fun mu ↦ ?_
    rw [mem_lpNullSet_iff]
    refine imp_congr_left ?_
    rw [Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
  have hhom_rhs : (∃ nu : Fin c → ℝ, 0 ≤ nu ∧ (-N_A)ᵀ *ᵥ nu = -reducedB N_A B) ↔
      ∃ nu : Fin c → ℝ, N_Aᵀ *ᵥ nu = reducedB N_A B ∧ ∀ i, 0 ≤ nu i := by
    refine exists_congr fun nu ↦ ?_
    rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_inj, Pi.le_def, and_comm]
    simp only [Pi.zero_apply]
  rw [← hhom_lhs, ← hhom_rhs]
  exact hhom

/-- Equivalence between Molnar–Ames compatibility for affine constraints $c_i + d_i^\top u \ge 0$
(with $A = -d$) and boundedness of the nullspace feasibility LP with right-hand side
$c_{\mathrm{vec}}$. -/
theorem molnar_compatibility_iff_isBoundedLPNull {d : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} {c_vec : Fin c → ℝ} (hN : IsNullspaceBasis (-d) N_A) :
    (∀ lam : Fin c → ℝ, (∀ i, 0 ≤ lam i) → d *ᵥ lam = 0 → 0 ≤ c_vec ⬝ᵥ lam) ↔
      IsBoundedLPNull N_A c_vec := by
  rw [← isBoundedLP1_iff_isBoundedLPNull hN, isBoundedLP1_iff_forall_nonpos]
  constructor
  · intro h lam hlam
    rw [mem_lp1Set_iff, Matrix.neg_mulVec, neg_eq_zero] at hlam
    rw [lp1Obj_def, neg_nonpos]
    exact h lam hlam.2 hlam.1
  · intro h lam hnonneg hd
    rw [← neg_nonpos, ← lp1Obj_def]
    refine h lam ?_
    rw [mem_lp1Set_iff, Matrix.neg_mulVec, neg_eq_zero]
    exact ⟨hd, hnonneg⟩

/-- For any $\nu$ feasible for the polar-cone criterion LP, $B_A = N_A^\top \nu$ decomposes as
the nonnegative combination $\sum_{i=1}^c \nu_i (N_A)_i$ of the rows of $N_A$. -/
theorem reducedB_eq_sum_rows_of_mem_lp3Set {N_A : Matrix (Fin c) (Fin k) ℝ} {B : Fin c → ℝ}
    {nu : Fin c → ℝ} (hnu : nu ∈ lp3Set N_A (reducedB N_A B)) :
    reducedB N_A B = ∑ i : Fin c, nu i • N_A i := by
  rw [mem_lp3Set_iff] at hnu
  rw [← hnu.1]
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- If the entries of a feasible vector $\nu$ outside a subset $S$ vanish, then $B_A$ is a
nonnegative linear combination solely of the rows of $N_A$ indexed by $S$. -/
theorem reducedB_eq_sum_rows_of_zero_entries {N_A : Matrix (Fin c) (Fin k) ℝ} {B : Fin c → ℝ}
    {nu : Fin c → ℝ} (hnu : nu ∈ lp3Set N_A (reducedB N_A B)) {S : Finset (Fin c)}
    (hzero : ∀ i, i ∉ S → nu i = 0) :
    reducedB N_A B = ∑ i ∈ S, nu i • N_A i := by
  rw [reducedB_eq_sum_rows_of_mem_lp3Set hnu]
  exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hzero i hi]).symm

end PolarCone

end Papers.arxiv_2505_05502
