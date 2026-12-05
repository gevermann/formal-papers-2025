module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.QutritBloch

/-!
# Qutrit Bloch Eigenvalues, Positivity Criterion, and the Reduction Map

Formalizes the second half of the $d = 3$ positivity case study in Section 4.2 (lines 1073–1118 of
`arXiv:2506.05097v1`), publicly re-exporting `Papers.arxiv_2506_05097.QutritBloch`:
* **Eq. `\label{eigenvalues}` and Eq. `\label{63}`** (lines 1075–1090): diagonalization of the
  Bloch core matrix $\Delta$ for unital $\tilde{\Lambda}$ with repeated eigenvalues
  $\lambda^{(1)}, \dots, \lambda^{(4)}$, and positivity under $2 \|\Delta\| \le 1$.
* **Theorem 4.2** (lines 1081–1108): if $\lambda^{(1)}, \dots, \lambda^{(4)}$ have the same sign
  and $2 \|\Delta\| \le 1$, then at least two of $p_1, p_3, p_4, p_5$ are strictly positive,
  together with a sharpness witness achieving equality (`card = 2`).
* **Remark 4.3** (lines 1111–1117): realization of the $d = 3$ reduction map
  $\mathcal{R}(X) = \frac{1}{2}(\mathrm{Tr}(X) I_3 - X)$ as a unital, positive, non-completely
  positive Heisenberg-Weyl linear map.

## Main declarations

* `Papers.arxiv_2506_05097.qutritEigenvalue`, `Papers.arxiv_2506_05097.qutritCoreDiag`,
  `Papers.arxiv_2506_05097.blochCore_qutritHWMap_eq_diagonal`,
  `Papers.arxiv_2506_05097.isPositiveMap_qutritHWMap_of_two_mul_norm_blochCore_le_one`:
  Eq. `\label{eigenvalues}` and Eq. `\label{63}`.
* `Papers.arxiv_2506_05097.abs_qutritEigenvalue_le_norm_blochCore`,
  `Papers.arxiv_2506_05097.qutritHWMap_two_pos_of_same_sign`,
  `Papers.arxiv_2506_05097.exists_qutritHWMap_same_sign_card_eq_two`: Theorem 4.2 and sharpness.
* `Papers.arxiv_2506_05097.qutritReductionMap`,
  `Papers.arxiv_2506_05097.qutritReductionWeights`,
  `Papers.arxiv_2506_05097.qutritHWMap_reduction_eq`,
  `Papers.arxiv_2506_05097.qutritReductionMap_properties`: Remark 4.3 reduction map and
  positive-but-not-CP witness.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 4.2
  (lines 1073–1118): Eq. `\label{eigenvalues}`, Eq. `\label{63}`, Theorem 4.2, and Remark 4.3.
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

/-! ### Eq. `\label{eigenvalues}` and Theorem 4.2 -/

/-- The four distinct eigenvalues $\lambda^{(1)}, \lambda^{(2)}, \lambda^{(3)}, \lambda^{(4)}$ of
the Bloch core matrix $\Delta$ for a unital qutrit Heisenberg-Weyl map (Eq. `\label{eigenvalues}`,
line 1077). -/
def qutritEigenvalue (p : Fin 9 → ℝ) : Fin 4 → ℝ :=
  ![1 - 3 * (p 3 + p 4 + p 5),
    1 - 3 * (p 1 + p 4 + p 5),
    1 - 3 * (p 1 + p 3 + p 5),
    1 - 3 * (p 1 + p 3 + p 4)]

@[simp]
theorem qutritEigenvalue_zero (p : Fin 9 → ℝ) :
    qutritEigenvalue p 0 = 1 - 3 * (p 3 + p 4 + p 5) := by rfl

@[simp]
theorem qutritEigenvalue_one (p : Fin 9 → ℝ) :
    qutritEigenvalue p 1 = 1 - 3 * (p 1 + p 4 + p 5) := by rfl

@[simp]
theorem qutritEigenvalue_two (p : Fin 9 → ℝ) :
    qutritEigenvalue p 2 = 1 - 3 * (p 1 + p 3 + p 5) := by rfl

@[simp]
theorem qutritEigenvalue_three (p : Fin 9 → ℝ) :
    qutritEigenvalue p 3 = 1 - 3 * (p 1 + p 3 + p 4) := by rfl

/-- The 8 diagonal entries of $\Delta$ for a unital qutrit Heisenberg-Weyl map, where each of
$\lambda^{(1)}, \dots, \lambda^{(4)}$ occurs with multiplicity two (lines 1075–1077). -/
def qutritCoreDiag (p : Fin 9 → ℝ) (α : TracelessIdx 3) : ℝ :=
  match α.1.val with
  | 1 | 2 => qutritEigenvalue p 0
  | 3 | 6 => qutritEigenvalue p 1
  | 4 | 8 => qutritEigenvalue p 2
  | _ => qutritEigenvalue p 3

private lemma cos_two_pi_int_div_three (z : ℤ) :
    Real.cos (2 * Real.pi * (z : ℝ) / 3) = if (3 : ℤ) ∣ z then 1 else -1 / 2 := by
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  by_cases hdvd : (3 : ℤ) ∣ z
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    have harg : 2 * Real.pi * (((3 : ℤ) * q : ℤ) : ℝ) / 3 = (q : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_int_mul_two_pi]
  · simp only [hdvd, ↓reduceIte]
    have hmod : z % 3 = 1 ∨ z % 3 = 2 := by omega
    set q : ℤ := z / 3
    rcases hmod with h1 | h2
    · have hz : (z : ℝ) = 3 * (q : ℝ) + 1 := by exact_mod_cast (by omega : z = 3 * q + 1)
      have harg : 2 * Real.pi * (z : ℝ) / 3 = 2 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by
        rw [hz]; ring
      rw [harg, Real.cos_add_int_mul_two_pi, hcos23]
    · have hz : (z : ℝ) = 3 * (q : ℝ) + 2 := by exact_mod_cast (by omega : z = 3 * q + 2)
      have harg :
          2 * Real.pi * (z : ℝ) / 3 = -(2 * Real.pi / 3) + ((q + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hz]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg, hcos23]

private lemma hwIndexEquiv_three_symm_eq (k l : Fin 3) :
    (hwIndexEquiv 3).symm (k, l) =
      ⟨k.val * 3 + l.val, by have := k.isLt; have := l.isLt; omega⟩ := by
  ext
  exact hwIndexEquiv_symm_apply 3 (k, l)

/-- Diagonalization of $\Delta$ for unital $\tilde{\Lambda}$ with diagonal entries
$\lambda^{(1)}, \lambda^{(2)}, \lambda^{(3)}, \lambda^{(4)}$ each repeated twice
(lines 1075–1078). -/
theorem blochCore_qutritHWMap_eq_diagonal {χ : ℂ} (hχ : IsHWPhase χ) {p : Fin 9 → ℝ}
    (hunital : IsUnitalMap (qutritHWMap χ p)) :
    blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p) =
      Matrix.diagonal (qutritCoreDiag p) := by
  rcases (isUnitalMap_qutritHWMap_iff hχ p).mp hunital with ⟨hp12, hp36, hp48, hp57, hp0⟩
  let P : Fin 3 → Fin 3 → ℝ := fun k l ↦ p ((hwIndexEquiv 3).symm (k, l))
  have hP : ∀ k l : Fin 3,
      P k l = p ⟨k.val * 3 + l.val, by have := k.isLt; have := l.isLt; omega⟩ := fun k l ↦ by
    dsimp only [P]; rw [hwIndexEquiv_three_symm_eq]
  have hP_symm : ∀ k₁ l₁ k₂ l₂ : Fin 3,
      (k₁.val + k₂.val) % 3 = 0 → (l₁.val + l₂.val) % 3 = 0 → P k₁ l₁ = P k₂ l₂ := by
    rintro ⟨k₁, hk₁⟩ ⟨l₁, hl₁⟩ ⟨k₂, hk₂⟩ ⟨l₂, hl₂⟩ hk hl
    rw [hP, hP]
    dsimp only at hk hl ⊢
    interval_cases k₁ <;> interval_cases l₁ <;> interval_cases k₂ <;> interval_cases l₂
    all_goals
      first
      | omega
      | (norm_num; done)
      | (norm_num; linarith)
  rw [qutritHWMap_eq_hwMap, blochCore_hwMap_eq_diagonal 3 hχ hP_symm]
  congr 1
  ext ⟨⟨a, ha⟩, ha0⟩
  simp_rw [hP, show ((3 : ℕ) : ℝ) = 3 by norm_num, cos_two_pi_int_div_three]
  interval_cases a
  · exact absurd rfl ha0
  all_goals
    simp only [Fin.sum_univ_three, qutritCoreDiag, qutritEigenvalue_zero, qutritEigenvalue_one,
      qutritEigenvalue_two, qutritEigenvalue_three, hwIndexEquiv_apply]
    norm_num
    linarith

/-- Positivity criterion Eq. `\label{63}` (proof of Theorem 4.2, lines 1088–1090): any unital
qutrit Heisenberg-Weyl map satisfying $2 \|\Delta\| \le 1$ is a positive map. -/
theorem isPositiveMap_qutritHWMap_of_two_mul_norm_blochCore_le_one {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin 9 → ℝ} (hunital : IsUnitalMap (qutritHWMap χ p))
    (hnorm :
      2 * ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)‖ ≤ 1) :
    Matrix.IsPositiveMap (qutritHWMap χ p) := by
  let B := hwHermitianONB 3 hχ
  have hstar := isStarPreservingMap_qutritHWMap χ p
  rcases (isUnitalMap_iff_bloch B B hstar).mp hunital with ⟨hcol, hsc⟩
  have hrow : blochRowVec B B (qutritHWMap χ p) = 0 := by
    rw [blochRowVec_qutritHWMap_eq_blochColVec, hcol]
  have hsq1 : Real.sqrt ((3 : ℕ) / (3 : ℕ)) = 1 := by norm_num
  rw [hsq1] at hsc
  apply isPositiveMap_of_bloch_bound_same_dim B B hstar
  rw [hrow, hcol, hsc, norm_zero]
  have hsq : Real.sqrt (((3 : ℕ) - 1 : ℝ) * ((3 : ℕ) - 1 : ℝ)) = 2 := by
    rw [show (((3 : ℕ) - 1 : ℝ) * ((3 : ℕ) - 1 : ℝ)) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hsq]
  linarith

/-- Every eigenvalue $\lambda^{(j)}$ ($j \in \{1, 2, 3, 4\}$) of a unital qutrit Heisenberg-Weyl
map satisfies $|\lambda^{(j)}| \le \|\Delta\|$. -/
theorem abs_qutritEigenvalue_le_norm_blochCore {χ : ℂ} (hχ : IsHWPhase χ) {p : Fin 9 → ℝ}
    (hunital : IsUnitalMap (qutritHWMap χ p)) (j : Fin 4) :
    |qutritEigenvalue p j| ≤
      ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)‖ := by
  rw [blochCore_qutritHWMap_eq_diagonal hχ hunital]
  fin_cases j
  · simpa [qutritCoreDiag] using
      Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal (qutritCoreDiag p))
        (⟨1, by decide⟩ : TracelessIdx 3) ⟨1, by decide⟩
  · simpa [qutritCoreDiag] using
      Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal (qutritCoreDiag p))
        (⟨3, by decide⟩ : TracelessIdx 3) ⟨3, by decide⟩
  · simpa [qutritCoreDiag] using
      Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal (qutritCoreDiag p))
        (⟨4, by decide⟩ : TracelessIdx 3) ⟨4, by decide⟩
  · simpa [qutritCoreDiag] using
      Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal (qutritCoreDiag p))
        (⟨5, by decide⟩ : TracelessIdx 3) ⟨5, by decide⟩

/-- **Theorem 4.2** (Section 4.2, lines 1081–1108 of `arXiv:2506.05097v1`): for any unital qutrit
Heisenberg-Weyl linear map $\tilde{\Lambda}$ with $2 \|\Delta\| \le 1$, if the eigenvalues
$\lambda^{(1)}, \lambda^{(2)}, \lambda^{(3)}, \lambda^{(4)}$ have the same sign, then at least two
of the four independent parameters $p_1, p_3, p_4, p_5$ are strictly positive. -/
theorem qutritHWMap_two_pos_of_same_sign {χ : ℂ} (hχ : IsHWPhase χ) {p : Fin 9 → ℝ}
    (hunital : IsUnitalMap (qutritHWMap χ p))
    (hnorm :
      2 * ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)‖ ≤ 1)
    (hsign : (∀ j : Fin 4, 0 ≤ qutritEigenvalue p j) ∨
      (∀ j : Fin 4, qutritEigenvalue p j ≤ 0)) :
    2 ≤ (({1, 3, 4, 5} : Finset (Fin 9)).filter fun i ↦ 0 < p i).card := by
  have hsums :
      1 / 6 ≤ p 3 + p 4 + p 5 ∧
        1 / 6 ≤ p 1 + p 4 + p 5 ∧
        1 / 6 ≤ p 1 + p 3 + p 5 ∧
        1 / 6 ≤ p 1 + p 3 + p 4 := by
    rcases hsign with hpos | hneg
    · have hb0 := abs_qutritEigenvalue_le_norm_blochCore hχ hunital 0
      have hb1 := abs_qutritEigenvalue_le_norm_blochCore hχ hunital 1
      have hb2 := abs_qutritEigenvalue_le_norm_blochCore hχ hunital 2
      have hb3 := abs_qutritEigenvalue_le_norm_blochCore hχ hunital 3
      rw [abs_of_nonneg (hpos 0), qutritEigenvalue_zero] at hb0
      rw [abs_of_nonneg (hpos 1), qutritEigenvalue_one] at hb1
      rw [abs_of_nonneg (hpos 2), qutritEigenvalue_two] at hb2
      rw [abs_of_nonneg (hpos 3), qutritEigenvalue_three] at hb3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hn0 := hneg 0; rw [qutritEigenvalue_zero] at hn0
      have hn1 := hneg 1; rw [qutritEigenvalue_one] at hn1
      have hn2 := hneg 2; rw [qutritEigenvalue_two] at hn2
      have hn3 := hneg 3; rw [qutritEigenvalue_three] at hn3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases hsums with ⟨hs0, hs1, hs2, hs3⟩
  by_cases h1 : 0 < p 1 <;> by_cases h3 : 0 < p 3 <;>
    by_cases h4 : 0 < p 4 <;> by_cases h5 : 0 < p 5
  all_goals
    first
    | linarith
    | (simp [Finset.filter_insert, Finset.filter_singleton, h1, h3, h4, h5])

/-- Sharpness of Theorem 4.2: there exists a unital, positive qutrit Heisenberg-Weyl map satisfying
$2 \|\Delta\| \le 1$ and $\lambda^{(j)} \ge 0$ for all $j$ for which **exactly two** of
$p_1, p_3, p_4, p_5$ are strictly positive. -/
theorem exists_qutritHWMap_same_sign_card_eq_two {χ : ℂ} (hχ : IsHWPhase χ) :
    ∃ p : Fin 9 → ℝ,
      IsUnitalMap (qutritHWMap χ p) ∧
        2 * ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)‖ ≤ 1 ∧
        (∀ j : Fin 4, 0 ≤ qutritEigenvalue p j) ∧
        Matrix.IsPositiveMap (qutritHWMap χ p) ∧
        (({1, 3, 4, 5} : Finset (Fin 9)).filter fun i ↦ 0 < p i).card = 2 := by
  let p : Fin 9 → ℝ := ![1 / 3, 1 / 6, 1 / 6, 1 / 6, 0, 0, 1 / 6, 0, 0]
  have hunital : IsUnitalMap (qutritHWMap χ p) := by
    rw [isUnitalMap_qutritHWMap_iff hχ p]
    simp [p]; norm_num
  have hnorm_le :
      ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)‖ ≤ 1 / 2 := by
    rw [blochCore_qutritHWMap_eq_diagonal hχ hunital, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun ⟨⟨a, ha⟩, ha0⟩ ↦ ?_
    interval_cases a
    · exact absurd rfl ha0
    all_goals simp [qutritCoreDiag, qutritEigenvalue, p]; norm_num
  have h2norm :
      2 * ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ) (qutritHWMap χ p)‖ ≤ 1 := by
    linarith
  have heig : ∀ j : Fin 4, 0 ≤ qutritEigenvalue p j := by
    intro j; fin_cases j <;> (simp [qutritEigenvalue, p]; norm_num)
  have hcard : (({1, 3, 4, 5} : Finset (Fin 9)).filter fun i ↦ 0 < p i).card = 2 := by
    simp [Finset.filter_insert, Finset.filter_singleton, p]
  exact ⟨p, hunital, h2norm, heig,
    isPositiveMap_qutritHWMap_of_two_mul_norm_blochCore_le_one hχ hunital h2norm, hcard⟩

/-! ### Remark 4.3: The $d = 3$ reduction map -/

/-- The qutrit reduction map $\mathcal{R}(X) = \frac{1}{2}(\mathrm{Tr}(X) I_3 - X)$ on
$M_3(\mathbb{C})$ (Remark 4.3, line 1114). -/
noncomputable def qutritReductionMap :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun X := (1 / 2 : ℂ) • (X.trace • 1 - X)
  map_add' X Y := by
    rw [Matrix.trace_add, add_smul]
    ext i j; simp; ring
  map_smul' c X := by
    rw [Matrix.trace_smul, RingHom.id_apply]
    ext i j; simp [smul_eq_mul]; ring

theorem qutritReductionMap_def (X : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritReductionMap X = (1 / 2 : ℂ) • (X.trace • 1 - X) := by rfl

@[simp]
theorem qutritReductionMap_apply (X : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritReductionMap X = (1 / 2 : ℂ) • (X.trace • 1 - X) := by rfl

/-- Parameter vector $p_0 = -1 / 3$ and $p_1 = \dots = p_8 = 1 / 6$ realizing the qutrit reduction
map (Remark 4.3, line 1112). -/
noncomputable def qutritReductionWeights : Fin 9 → ℝ :=
  ![-1 / 3, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]

/-- **Remark 4.3** (Section 4.2, lines 1111–1117 of `arXiv:2506.05097v1`): with $p_0 = -1 / 3$
and $p_1 = p_3 = p_4 = p_5 = 1 / 6$ (under the unitality pairing), `qutritHWMap` equals the
reduction map $\mathcal{R}(X) = \frac{1}{2}(\mathrm{Tr}(X) I_3 - X)$. -/
theorem qutritHWMap_reduction_eq {χ : ℂ} (hχ : IsHWPhase χ) :
    qutritHWMap χ qutritReductionWeights = qutritReductionMap := by
  let B := hwHermitianONB 3 hχ
  have hunital : IsUnitalMap (qutritHWMap χ qutritReductionWeights) := by
    rw [isUnitalMap_qutritHWMap_iff hχ]
    simp [qutritReductionWeights]; norm_num
  have hstar := isStarPreservingMap_qutritHWMap χ qutritReductionWeights
  rcases (isUnitalMap_iff_bloch B B hstar).mp hunital with ⟨hcol, _⟩
  have hrow : blochRowVec B B (qutritHWMap χ qutritReductionWeights) = 0 := by
    rw [blochRowVec_qutritHWMap_eq_blochColVec, hcol]
  have hbasis : ∀ α : Fin 9,
      qutritHWMap χ qutritReductionWeights (B.elem α) = qutritReductionMap (B.elem α) := by
    intro α
    by_cases hα0 : α.val = 0
    · have h0 : α = ⟨0, by decide⟩ := Fin.ext hα0
      subst h0
      rw [B.zero_eq, map_smul, map_smul, isUnitalMap_iff.mp hunital, qutritReductionMap_apply]
      congr 1
      ext i j
      simp [Matrix.trace_one]; ring
    · let α' : TracelessIdx 3 := ⟨α, hα0⟩
      rw [apply_elem_eq_sum_blochMatrix B B hstar α, fin_sq_split_sum]
      have h0 : blochMatrix B B (qutritHWMap χ qutritReductionWeights) ⟨0, by decide⟩ α = 0 := by
        simpa [blochRowVec_apply] using congrArg (fun v ↦ v.ofLp α') hrow
      rw [h0, Complex.ofReal_zero, zero_smul, zero_add]
      have hsum :
          ∑ β : TracelessIdx 3,
              (blochMatrix B B (qutritHWMap χ qutritReductionWeights) β.1 α : ℂ) • B.elem β.1 =
            (-1 / 2 : ℂ) • B.elem α := by
        rw [Finset.sum_eq_single α']
        · have hdiag :
              blochMatrix B B (qutritHWMap χ qutritReductionWeights) α'.1 α = -1 / 2 := by
            rw [← blochCore_apply B B _ α' α', blochCore_qutritHWMap_eq_diagonal hχ hunital,
              Matrix.diagonal_apply_eq]
            rcases α with ⟨a, ha⟩
            interval_cases a
            · exact absurd rfl hα0
            all_goals simp [α', qutritCoreDiag, qutritEigenvalue, qutritReductionWeights]; norm_num
          rw [hdiag]; push_cast; rfl
        · intro β _ hβ
          have hzero :
              blochMatrix B B (qutritHWMap χ qutritReductionWeights) β.1 α = 0 := by
            rw [← blochCore_apply B B _ β α', blochCore_qutritHWMap_eq_diagonal hχ hunital]
            exact Matrix.diagonal_apply_ne _ hβ
          rw [hzero, Complex.ofReal_zero, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ α') hm
      rw [hsum, qutritReductionMap_apply, B.trace_of_ne_zero hα0, zero_smul, zero_sub, smul_neg]
      ext i j; simp; ring
  ext1 X
  conv_lhs => rw [B.sum_trace_smul_elem X]
  conv_rhs => rw [B.sum_trace_smul_elem X]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_smul, hbasis α]

/-- Joint non-vacuity and positive-but-not-CP witness on $M_3(\mathbb{C})$: the qutrit reduction
map `qutritReductionMap` (realized by `qutritReductionWeights`) is unital, trace-preserving,
satisfies $2 \|\Delta\| = 1$ with same-sign eigenvalues $\lambda^{(j)} = -1 / 2$, is a positive
map, and is **not** completely positive. -/
theorem qutritReductionMap_properties {χ : ℂ} (hχ : IsHWPhase χ) :
    IsUnitalMap qutritReductionMap ∧
      Matrix.IsTracePreservingMap qutritReductionMap ∧
      2 * ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ)
          (qutritHWMap χ qutritReductionWeights)‖ = 1 ∧
      (∀ j : Fin 4, qutritEigenvalue qutritReductionWeights j = -1 / 2) ∧
      Matrix.IsPositiveMap qutritReductionMap ∧
      ¬ Matrix.IsCompletelyPositiveMap qutritReductionMap := by
  have heq := qutritHWMap_reduction_eq hχ
  have hunital : IsUnitalMap (qutritHWMap χ qutritReductionWeights) := by
    rw [isUnitalMap_qutritHWMap_iff hχ]
    simp [qutritReductionWeights]; norm_num
  have htp : Matrix.IsTracePreservingMap (qutritHWMap χ qutritReductionWeights) :=
    (isTracePreservingMap_qutritHWMap_iff_isUnitalMap χ qutritReductionWeights).mpr hunital
  have heig : ∀ j : Fin 4, qutritEigenvalue qutritReductionWeights j = -1 / 2 := by
    intro j; fin_cases j <;> (simp [qutritEigenvalue, qutritReductionWeights]; norm_num)
  have hnorm_le :
      ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ)
          (qutritHWMap χ qutritReductionWeights)‖ ≤ 1 / 2 := by
    rw [blochCore_qutritHWMap_eq_diagonal hχ hunital, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun ⟨⟨a, ha⟩, ha0⟩ ↦ ?_
    interval_cases a
    · exact absurd rfl ha0
    all_goals simp [qutritCoreDiag, qutritEigenvalue, qutritReductionWeights]; norm_num
  have hnorm_ge :
      1 / 2 ≤ ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ)
          (qutritHWMap χ qutritReductionWeights)‖ := by
    have h := abs_qutritEigenvalue_le_norm_blochCore hχ hunital 0
    rw [heig 0] at h
    norm_num at h
    exact h
  have h2norm :
      2 * ‖blochCore (hwHermitianONB 3 hχ) (hwHermitianONB 3 hχ)
          (qutritHWMap χ qutritReductionWeights)‖ = 1 := by linarith
  have hpos : Matrix.IsPositiveMap (qutritHWMap χ qutritReductionWeights) :=
    isPositiveMap_qutritHWMap_of_two_mul_norm_blochCore_le_one hχ hunital (by linarith)
  have hnot_cp : ¬ Matrix.IsCompletelyPositiveMap (qutritHWMap χ qutritReductionWeights) := by
    rw [isCompletelyPositiveMap_qutritHWMap_iff hχ]
    intro hall
    have h0 := hall 0
    simp [qutritReductionWeights] at h0
    linarith
  rw [← heq]
  exact ⟨hunital, htp, h2norm, heig, hpos, hnot_cp⟩

end Papers.arxiv_2506_05097
