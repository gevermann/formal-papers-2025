module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11735.Control

/-!
# Validity of the Recurrent Decomposition Form and Parity Criterion

This module formalizes Sections 3.1 and 3.2 of M. M. Fedin and A. A. Morozov, *"Mathematical
aspects of the decomposition of diagonal U(N) operators"*, `arXiv:2510.11735v1`:
- Necessary diagonal and unitary structure of $U_{\mathrm{tail}}$ in
  $D_n = (D_{n-1} \otimes I) \cdot U_{\mathrm{tail}}$, the general diagonal parametrization, the
  block-diagonal $\mathbf{SU}(2)$ specialization, and the linear half-sum/half-difference
  equivalence between $(\bar{\alpha}, \gamma)$ and $\alpha$ (Section 3.1).
- Single-step projector decomposition of $U_{\mathrm{tail}}$, the alternating-sign reduction of
  ordered products $\prod_i D_1(\beta_i) X^{c_i}$, and the parity criterion showing that
  $U_{\mathrm{tail}}$ is non-diagonal whenever any control index occurs an odd number of times
  (Section 3.2).

Section 3.3 (`IsRootedPBT`, `pbtSeq`, `uTail_succ_eq_blockDiagSU2`) lives in
`Papers.«arxiv-2510.11735».PerfectBinaryTree`.

## Main declarations

- `Papers.«arxiv-2510.11735».tail_eq_diag_of_decomp`,
  `Papers.«arxiv-2510.11735».tail_isDiag_of_decomp`: diagonal unitary structure of
  $U_{\mathrm{tail}}$.
- `Papers.«arxiv-2510.11735».generalTailDiag`, `Papers.«arxiv-2510.11735».blockDiagSU2`:
  general diagonal and $\mathbf{SU}(2)$-block-diagonal tail matrices.
- `Papers.«arxiv-2510.11735».halfSumDiffEquiv`: linear equivalence
  $(\bar{\alpha}, \gamma) \mapsto \bar{\alpha} \otimes [1, 1] + \gamma \otimes [1, -1]$.
- `Papers.«arxiv-2510.11735».chiSeq`: control-bit indicator sequence $\chi(A_n, \rho)$.
- `Papers.«arxiv-2510.11735».prod_diagSU2_mul_pow_isXMatrix`: alternating-sign reduction of
  $\prod_i D_1(\beta_i) X^{c_i}$.
- `Papers.«arxiv-2510.11735».not_isDiag_uTail_of_odd_count`,
  `Papers.«arxiv-2510.11735».witness_not_isDiag_uTail_of_odd_count`: non-diagonality of
  $U_{\mathrm{tail}}$ under odd control multiplicity and its concrete $3$-qubit witness.

## Source correspondence

- `prop:U_tail_is_diag` (`parts/Chapter5.tex:10-22`): `tail_eq_diag_of_decomp`,
  `tail_isDiag_of_decomp`.
- `eq:U_tail_general` and parameter splitting (`parts/Chapter5.tex:27-78`): `generalTailDiag`,
  `exists_generalTailDiag`, `exists_generalTailDiag_of_isDiag_unitary`,
  `qubitKronecker_diagUnitary_mul_generalTailDiag`, `blockDiagSU2`,
  `generalTailDiag_eq_blockDiagSU2_mul`, `halfSumDiffEquiv`,
  `qubitKronecker_diagUnitary_mul_blockDiagSU2`, `diagUnitary_add_int_two_pi`.
- `eq:U_tail` and `prop:pairityX` (`parts/Chapter5.tex:104-160`): `uTailStep_succ_eq_add`,
  `uTail_succ_eq_prod_add`, `not_isDiag_uTailStep_proj1_term`, `chiSeq`,
  `uTailStep_succ_apply_split`, `uTail_succ_apply_split`, `prod_diagSU2_mul_pow_isXMatrix`,
  `not_isDiag_uTail_of_odd_count`, `witness_not_isDiag_uTail_of_odd_count`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix Complex
open scoped Kronecker BigOperators

/-! ### Necessary conditions on $U_{\mathrm{tail}}$ and parameter splitting -/

/-- Explicit diagonal formula for $U$ in $D_{m+1}(\alpha) = (D_m(\bar{\alpha}) \otimes I_2) U$
(`prop:U_tail_is_diag`). -/
theorem tail_eq_diag_of_decomp {m : ℕ} {α : Fin (2 ^ (m + 1)) → ℝ} {αBar : Fin (2 ^ m) → ℝ}
    {U : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ}
    (h : diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m αBar) (1 : Matrix (Fin 2) (Fin 2) ℂ) * U) :
    U = diagUnitary (m + 1) (fun p ↦ α p - αBar ((qubitSplitEquiv m).symm p).1) := by
  let φ : Fin (2 ^ (m + 1)) → ℝ := fun p ↦ αBar ((qubitSplitEquiv m).symm p).1
  rw [diagUnitary_qubitKronecker_one] at h
  have hinv : diagUnitary (m + 1) (fun p ↦ -φ p) * diagUnitary (m + 1) φ = 1 := by
    rw [diagUnitary_mul]
    simp
  calc
    U = (diagUnitary (m + 1) (fun p ↦ -φ p) * diagUnitary (m + 1) φ) * U := by
      rw [hinv, one_mul]
    _ = diagUnitary (m + 1) (fun p ↦ -φ p) * (diagUnitary (m + 1) φ * U) := by
      rw [mul_assoc]
    _ = diagUnitary (m + 1) (fun p ↦ -φ p) * diagUnitary (m + 1) α := by
      rw [← h]
    _ = diagUnitary (m + 1) (fun p ↦ α p - φ p) := by
      rw [diagUnitary_mul]
      congr 1
      ext p
      ring

/-- Any factor $U$ satisfying $D_{m+1}(\alpha) = (D_m(\bar{\alpha}) \otimes I_2) U$ is diagonal and
unitary (`prop:U_tail_is_diag`). -/
theorem tail_isDiag_of_decomp {m : ℕ} {α : Fin (2 ^ (m + 1)) → ℝ} {αBar : Fin (2 ^ m) → ℝ}
    {U : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ}
    (h : diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m αBar) (1 : Matrix (Fin 2) (Fin 2) ℂ) * U) :
    U.IsDiag ∧ U ∈ Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ := by
  rw [tail_eq_diag_of_decomp h]
  exact ⟨diagUnitary_isDiag _ _, diagUnitary_mem_unitaryGroup _ _⟩

/-- General diagonal unitary parametrization
$\mathrm{diag}(e^{i\gamma_1}, e^{-i\gamma_1 + i\gamma'_1}, \dots, e^{i\gamma_{2^m}},
e^{-i\gamma_{2^m} + i\gamma'_{2^m}})$ on $m + 1$ qubits (`eq:U_tail_general`). -/
noncomputable def generalTailDiag (m : ℕ) (γ γ' : Fin (2 ^ m) → ℝ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
  diagUnitary (m + 1) (fun p ↦
    if ((qubitSplitEquiv m).symm p).2 = 0 then γ ((qubitSplitEquiv m).symm p).1
    else -γ ((qubitSplitEquiv m).symm p).1 + γ' ((qubitSplitEquiv m).symm p).1)

theorem generalTailDiag_def (m : ℕ) (γ γ' : Fin (2 ^ m) → ℝ) :
    generalTailDiag m γ γ' =
      diagUnitary (m + 1) (fun p ↦
        if ((qubitSplitEquiv m).symm p).2 = 0 then γ ((qubitSplitEquiv m).symm p).1
        else -γ ((qubitSplitEquiv m).symm p).1 + γ' ((qubitSplitEquiv m).symm p).1) := by
  rfl

@[simp]
theorem generalTailDiag_apply_split (m : ℕ) (γ γ' : Fin (2 ^ m) → ℝ) (j₁ j₂ : Fin (2 ^ m))
    (b₁ b₂ : Fin 2) :
    generalTailDiag m γ γ' (qubitSplitEquiv m (j₁, b₁)) (qubitSplitEquiv m (j₂, b₂)) =
      if j₁ = j₂ ∧ b₁ = b₂ then
        Complex.exp (Complex.I *
          ((if b₁ = 0 then γ j₁ else -γ j₁ + γ' j₁ : ℝ) : ℂ))
      else 0 := by
  by_cases h : j₁ = j₂ ∧ b₁ = b₂
  · rcases h with ⟨rfl, rfl⟩
    simp [generalTailDiag]
  · have hne : qubitSplitEquiv m (j₁, b₁) ≠ qubitSplitEquiv m (j₂, b₂) := by
      intro heq
      have hp := (qubitSplitEquiv m).injective heq
      exact h ⟨Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2⟩
    simp only [generalTailDiag, diagUnitary_apply_ne _ _ hne, h, ↓reduceIte]

/-- Every diagonal unitary matrix $D_{m+1}(\theta)$ admits parameters $\gamma, \gamma'$ in
`generalTailDiag` (`eq:U_tail_general`). -/
theorem exists_generalTailDiag (m : ℕ) (θ : Fin (2 ^ (m + 1)) → ℝ) :
    ∃ γ γ' : Fin (2 ^ m) → ℝ, generalTailDiag m γ γ' = diagUnitary (m + 1) θ := by
  refine ⟨fun j ↦ θ (qubitSplitEquiv m (j, 0)),
    fun j ↦ θ (qubitSplitEquiv m (j, 0)) + θ (qubitSplitEquiv m (j, 1)), ?_⟩
  rw [generalTailDiag]
  congr 1
  ext p
  obtain ⟨⟨j, b⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
  simp only [Equiv.symm_apply_apply]
  fin_cases b <;> simp

/-- Every diagonal unitary matrix in $\mathbf{U}(2^n)$ is of the form `diagUnitary n θ` for some
real phase vector $\theta$. -/
theorem exists_diagUnitary_of_isDiag_unitary {n : ℕ}
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hD : U.IsDiag)
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ∃ θ : Fin (2 ^ n) → ℝ, diagUnitary n θ = U := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  have hunit : ∀ j : Fin (2 ^ n), U j j ∈ Submonoid.unitSphere ℂ := by
    intro j
    refine mem_sphere_zero_iff_norm.mpr ?_
    have hjj := congr_fun (congr_fun hU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at hjj
    · rw [conjTranspose_apply] at hjj
      have hn2 : ‖U j j‖ * ‖U j j‖ = 1 := by
        simpa [norm_mul, norm_star] using congr_arg norm hjj
      nlinarith [norm_nonneg (U j j)]
    · intro k _ hkj
      rw [hD (Ne.symm hkj), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  choose θ hθ using fun j ↦ Circle.exp_surjective ⟨U j j, hunit j⟩
  refine ⟨θ, ?_⟩
  ext j k
  by_cases hjk : j = k
  · subst hjk
    rw [diagUnitary_apply_self]
    have hval := congr_arg Subtype.val (hθ j)
    simpa [Circle.coe_exp, mul_comm] using hval
  · rw [diagUnitary_apply_ne _ _ hjk, hD hjk]

/-- Every diagonal unitary matrix in $\mathbf{U}(2^{m+1})$ can be written in the form
`generalTailDiag m γ γ'` (`eq:U_tail_general`). -/
theorem exists_generalTailDiag_of_isDiag_unitary {m : ℕ}
    {U : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ} (hD : U.IsDiag)
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ) :
    ∃ γ γ' : Fin (2 ^ m) → ℝ, generalTailDiag m γ γ' = U := by
  obtain ⟨θ, rfl⟩ := exists_diagUnitary_of_isDiag_unitary hD hU
  exact exists_generalTailDiag m θ

/-- Product law $(D_m(\bar{\alpha}) \otimes I_2) \cdot U_{\mathrm{tail}}(\gamma, \gamma')$ in phase
parametrization (`parts/Chapter5.tex:54-57`). -/
theorem qubitKronecker_diagUnitary_mul_generalTailDiag (m : ℕ) (αBar γ γ' : Fin (2 ^ m) → ℝ) :
    qubitKronecker (diagUnitary m αBar) (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      generalTailDiag m γ γ' =
    diagUnitary (m + 1) (fun p ↦
      αBar ((qubitSplitEquiv m).symm p).1 +
        if ((qubitSplitEquiv m).symm p).2 = 0 then γ ((qubitSplitEquiv m).symm p).1
        else -γ ((qubitSplitEquiv m).symm p).1 + γ' ((qubitSplitEquiv m).symm p).1) := by
  rw [diagUnitary_qubitKronecker_one, generalTailDiag, diagUnitary_mul]

/-- Block-diagonal special unitary matrix $\mathrm{diag}(D_1(\gamma_1), \dots, D_1(\gamma_{2^m}))$
obtained from `generalTailDiag` at $\gamma' = 0$ (`eq:U_tail_block_diagonal`). -/
noncomputable def blockDiagSU2 (m : ℕ) (γ : Fin (2 ^ m) → ℝ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
  generalTailDiag m γ 0

theorem blockDiagSU2_def (m : ℕ) (γ : Fin (2 ^ m) → ℝ) :
    blockDiagSU2 m γ = generalTailDiag m γ 0 := by
  rfl

/-- Factorization of `generalTailDiag m γ γ'` into its $\mathbf{SU}(2)$-block factor
$(\gamma \otimes (1, -1))$ and residual phase factor $(\gamma' \otimes (0, 1))$
(`parts/Chapter5.tex:54-57`). -/
theorem generalTailDiag_eq_blockDiagSU2_mul (m : ℕ) (γ γ' : Fin (2 ^ m) → ℝ) :
    generalTailDiag m γ γ' =
      blockDiagSU2 m γ *
        diagUnitary (m + 1) (fun p ↦
          if ((qubitSplitEquiv m).symm p).2 = 0 then 0
          else γ' ((qubitSplitEquiv m).symm p).1) := by
  rw [blockDiagSU2, generalTailDiag, generalTailDiag, diagUnitary_mul]
  congr 1
  ext p
  by_cases hb : ((qubitSplitEquiv m).symm p).2 = 0 <;> simp [hb]

@[simp]
theorem blockDiagSU2_apply_split (m : ℕ) (γ : Fin (2 ^ m) → ℝ) (j₁ j₂ : Fin (2 ^ m))
    (b₁ b₂ : Fin 2) :
    blockDiagSU2 m γ (qubitSplitEquiv m (j₁, b₁)) (qubitSplitEquiv m (j₂, b₂)) =
      (if j₁ = j₂ then 1 else 0) * diagSU2 (γ j₁) b₁ b₂ := by
  rw [blockDiagSU2, generalTailDiag_apply_split]
  by_cases hj : j₁ = j₂
  · subst hj
    fin_cases b₁ <;> fin_cases b₂ <;> simp [neg_mul]
  · simp [hj]

/-- Base-level specialization `blockDiagSU2 0 γ = I_1 ⊗ D_1(γ_0)`. -/
theorem blockDiagSU2_zero_eq_qubitKronecker (γ : Fin (2 ^ 0) → ℝ) :
    blockDiagSU2 0 γ =
      qubitKronecker (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) (diagSU2 (γ 0)) := by
  ext p q
  obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv 0).surjective p
  obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv 0).surjective q
  have hj₁ : j₁ = 0 := Fin.ext (by omega)
  have hj₂ : j₂ = 0 := Fin.ext (by omega)
  subst hj₁ hj₂
  rw [blockDiagSU2_apply_split, qubitKronecker_apply_split]
  simp

/-- Every `blockDiagSU2 m γ` is a diagonal matrix. -/
theorem blockDiagSU2_isDiag (m : ℕ) (γ : Fin (2 ^ m) → ℝ) : (blockDiagSU2 m γ).IsDiag := by
  rw [blockDiagSU2, generalTailDiag]
  exact diagUnitary_isDiag _ _

/-- Every `blockDiagSU2 m γ` has unit determinant and lies in $\mathbf{SU}(2^{m+1})$. -/
theorem blockDiagSU2_mem_specialUnitaryGroup (m : ℕ) (γ : Fin (2 ^ m) → ℝ) :
    blockDiagSU2 m γ ∈ Matrix.specialUnitaryGroup (Fin (2 ^ (m + 1))) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [blockDiagSU2, generalTailDiag]
    exact diagUnitary_mem_unitaryGroup _ _
  · rw [blockDiagSU2, generalTailDiag, diagUnitary_def, Matrix.det_diagonal]
    rw [← (qubitSplitEquiv m).prod_comp]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Equiv.symm_apply_apply, ↓reduceIte, one_ne_zero, Pi.zero_apply,
      add_zero, ← Complex.exp_add]
    have hexp : Complex.I * (γ j : ℂ) + Complex.I * ((-γ j : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hexp, Complex.exp_zero]

/-- Non-degenerate linear equivalence $(\bar{\alpha}, \gamma) \mapsto
\bar{\alpha} \otimes [1, 1] + \gamma \otimes [1, -1]$ solving the diagonal phase system on $m + 1$
qubits (`parts/Chapter5.tex:63-78`). -/
noncomputable def halfSumDiffEquiv (m : ℕ) :
    ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) ≃ₗ[ℝ] (Fin (2 ^ (m + 1)) → ℝ) where
  toFun fg p :=
    fg.1 ((qubitSplitEquiv m).symm p).1 +
      if ((qubitSplitEquiv m).symm p).2 = 0 then fg.2 ((qubitSplitEquiv m).symm p).1
      else -fg.2 ((qubitSplitEquiv m).symm p).1
  map_add' fg₁ fg₂ := by
    ext p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c fg := by
    ext p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun α :=
    (fun j ↦ (α (qubitSplitEquiv m (j, 0)) + α (qubitSplitEquiv m (j, 1))) / 2,
     fun j ↦ (α (qubitSplitEquiv m (j, 0)) - α (qubitSplitEquiv m (j, 1))) / 2)
  left_inv := by
    rintro ⟨αBar, γ⟩
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      · simp only [Equiv.symm_apply_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
  right_inv α := by
    ext p
    obtain ⟨⟨j, b⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
    simp only [Equiv.symm_apply_apply]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte]
      ring
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst hb1
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      ring

theorem halfSumDiffEquiv_apply (m : ℕ) (αBar γ : Fin (2 ^ m) → ℝ) (p : Fin (2 ^ (m + 1))) :
    halfSumDiffEquiv m (αBar, γ) p =
      αBar ((qubitSplitEquiv m).symm p).1 +
        if ((qubitSplitEquiv m).symm p).2 = 0 then γ ((qubitSplitEquiv m).symm p).1
        else -γ ((qubitSplitEquiv m).symm p).1 := by
  rfl

@[simp]
theorem halfSumDiffEquiv_apply_split (m : ℕ) (αBar γ : Fin (2 ^ m) → ℝ) (j : Fin (2 ^ m))
    (b : Fin 2) :
    halfSumDiffEquiv m (αBar, γ) (qubitSplitEquiv m (j, b)) =
      αBar j + if b = 0 then γ j else -γ j := by
  simp [halfSumDiffEquiv]

@[simp]
theorem halfSumDiffEquiv_symm_fst_apply (m : ℕ) (α : Fin (2 ^ (m + 1)) → ℝ) (j : Fin (2 ^ m)) :
    ((halfSumDiffEquiv m).symm α).1 j =
      (α (qubitSplitEquiv m (j, 0)) + α (qubitSplitEquiv m (j, 1))) / 2 := by
  rfl

@[simp]
theorem halfSumDiffEquiv_symm_snd_apply (m : ℕ) (α : Fin (2 ^ (m + 1)) → ℝ) (j : Fin (2 ^ m)) :
    ((halfSumDiffEquiv m).symm α).2 j =
      (α (qubitSplitEquiv m (j, 0)) - α (qubitSplitEquiv m (j, 1))) / 2 := by
  rfl

/-- Matrix factorization $(D_m(\bar{\alpha}) \otimes I_2) \cdot \mathrm{blockDiagSU2}_m(\gamma) =
D_{m+1}(\mathrm{halfSumDiffEquiv}_m(\bar{\alpha}, \gamma))$ (`parts/Chapter5.tex:60-78`). -/
theorem qubitKronecker_diagUnitary_mul_blockDiagSU2 (m : ℕ) (αBar γ : Fin (2 ^ m) → ℝ) :
    qubitKronecker (diagUnitary m αBar) (1 : Matrix (Fin 2) (Fin 2) ℂ) * blockDiagSU2 m γ =
      diagUnitary (m + 1) (halfSumDiffEquiv m (αBar, γ)) := by
  rw [blockDiagSU2, qubitKronecker_diagUnitary_mul_generalTailDiag]
  congr 1
  ext p
  simp only [halfSumDiffEquiv_apply, Pi.zero_apply, add_zero]

/-- Periodicity of $D_n(\alpha)$ under shifting each phase $\alpha_j$ by an integer multiple
$g_j \cdot 2\pi$ (`parts/Chapter5.tex:72`). -/
theorem diagUnitary_add_int_two_pi (n : ℕ) (α : Fin (2 ^ n) → ℝ) (g : Fin (2 ^ n) → ℤ) :
    diagUnitary n (fun j ↦ α j + (g j : ℝ) * (2 * Real.pi)) = diagUnitary n α := by
  rw [diagUnitary_def, diagUnitary_def]
  congr 1
  ext j
  have hexp : Complex.I * ((α j + (g j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (α j : ℂ) + (g j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Necessary conditions on $A_n$ and parity of $X$ operators -/

/-- Explicit entry formula of a single tail factor $(I_{2^m} \otimes D_1(\beta)) \cdot L(k)$ on
split qubit coordinates. -/
theorem uTailStep_succ_apply_split {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin m)
    (β : ℝ) (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    uTailStep (m + 1) X k β
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) * (diagSU2 β * X ^ (ρ k).1) b₁ b₂ := by
  rw [uTailStep_succ, Matrix.mul_apply, ← (qubitSplitEquiv m).sum_comp, Fintype.sum_prod_type]
  simp only [qubitKronecker_apply_split]
  rw [Finset.sum_eq_single (bitsEquiv m ρ)]
  · simp only [Matrix.one_apply_eq, one_mul, controlMatrix_succ_apply_split, Matrix.mul_apply]
    by_cases hρσ : ρ = σ <;> simp [hρσ]
  · intro j _ hj
    simp [Matrix.one_apply_ne (Ne.symm hj)]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Single-step tensor decomposition (`eq:U_tail`):
$(I_{2^m} \otimes D_1(\beta)) L(k) = (I^{\otimes k} \otimes \pi_0 \otimes I^{\otimes (m-1-k)}
\otimes D_1(\beta)) + (I^{\otimes k} \otimes \pi_1 \otimes I^{\otimes (m-1-k)} \otimes
D_1(\beta) X)$. -/
theorem uTailStep_succ_eq_add {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin m) (β : ℝ) :
    uTailStep (m + 1) X k β =
      qubitKronecker (qubitTensor m (fun q ↦ if q = k then proj0 else 1)) (diagSU2 β) +
        qubitKronecker (qubitTensor m (fun q ↦ if q = k then proj1 else 1))
          (diagSU2 β * X) := by
  ext p q
  obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
  obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
  obtain ⟨ρ, rfl⟩ := (bitsEquiv m).surjective j₁
  obtain ⟨σ, rfl⟩ := (bitsEquiv m).surjective j₂
  rw [uTailStep_succ_apply_split, Matrix.add_apply, qubitKronecker_apply_split,
    qubitKronecker_apply_split, qubitTensor_bitsEquiv_apply, qubitTensor_bitsEquiv_apply]
  by_cases hρσ : ρ = σ
  · subst hρσ
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    have hrest0 : ∏ x ∈ Finset.univ.erase k,
        (if x = k then proj0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ x) (ρ x) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    have hrest1 : ∏ x ∈ Finset.univ.erase k,
        (if x = k then proj1 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ x) (ρ x) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    rw [hrest0, hrest1, one_mul, one_mul]
    simp only [↓reduceIte, one_mul]
    generalize ρ k = bk
    fin_cases bk <;> simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hρσ
    have hp0 : ∀ a b : Fin 2, a ≠ b → proj0 a b = 0 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have hp1 : ∀ a b : Fin 2, a ≠ b → proj1 a b = 0 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have hz0 : (∏ q' : Fin m,
        (if q' = k then proj0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ q') (σ q')) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]; exact hp0 _ _ hi
      · simp [hik, Matrix.one_apply_ne hi]
    have hz1 : (∏ q' : Fin m,
        (if q' = k then proj1 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ q') (σ q')) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]; exact hp1 _ _ hi
      · simp [hik, Matrix.one_apply_ne hi]
    simp [hρσ, hz0, hz1]

/-- Full tail product written in terms of the $\pi_0$ and $\pi_1$ tensor summands (`eq:U_tail`). -/
theorem uTail_succ_eq_prod_add {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (A : ControlSeq (m + 1)) (β : Fin (2 ^ m) → ℝ) :
    uTail (m + 1) X A β =
      (List.ofFn fun i : Fin (2 ^ m) ↦
        qubitKronecker (qubitTensor m (fun q ↦ if q = A i then proj0 else 1)) (diagSU2 (β i)) +
          qubitKronecker (qubitTensor m (fun q ↦ if q = A i then proj1 else 1))
            (diagSU2 (β i) * X)).prod := by
  rw [uTail_def]
  exact congr_arg List.prod
    (congr_arg List.ofFn (funext fun i ↦ uTailStep_succ_eq_add X (A i) (β i)))

/-- For every gate $X$ satisfying `IsXMatrix X`, the $\pi_1$ tensor summand
$(I^{\otimes k} \otimes \pi_1 \otimes I^{\otimes (m-1-k)}) \otimes (D_1(\beta) X)$ is non-diagonal
(`parts/Chapter5.tex:110`). -/
theorem not_isDiag_uTailStep_proj1_term {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) (k : Fin m) (β : ℝ) :
    ¬ (qubitKronecker (qubitTensor m (fun q ↦ if q = k then proj1 else 1))
      (diagSU2 β * X)).IsDiag := by
  intro hdiag
  let ρ : Fin m → Fin 2 := fun _ ↦ 1
  let p := qubitSplitEquiv m (bitsEquiv m ρ, 0)
  let q := qubitSplitEquiv m (bitsEquiv m ρ, 1)
  have hpq : p ≠ q := by
    intro heq
    have h01 : (0 : Fin 2) = 1 := (Prod.mk.inj ((qubitSplitEquiv m).injective heq)).2
    exact absurd h01 (by decide)
  have hentry := hdiag hpq
  simp only [p, q, qubitKronecker_apply_split, qubitTensor_bitsEquiv_apply, ρ] at hentry
  have hprod : (∏ q' : Fin m,
      (if q' = k then proj1 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1) = 1 := by
    refine Finset.prod_eq_one fun q' _ ↦ ?_
    by_cases hqk : q' = k <;> simp [hqk]
  have h01 : (diagSU2 β * X) 0 1 = Complex.exp (Complex.I * (β : ℂ)) * X 0 1 := by
    simp [Matrix.mul_apply]
  rw [hprod, one_mul, h01] at hentry
  exact mul_ne_zero (Complex.exp_ne_zero _) (isXMatrix_entries hX).2.2.2.1 hentry

/-- Control-bit indicator sequence $\chi(A_n, \rho)_i = \rho_{A_n(i)} \in \{0, 1\}$ determining the
exponent of $X$ at step $i$ on control state $\rho$ (`eq:sumprodprod`). -/
def chiSeq {n : ℕ} (A : ControlSeq n) (ρ : Fin (n - 1) → Fin 2) (i : Fin (2 ^ (n - 1))) : ℕ :=
  (ρ (A i)).1

theorem chiSeq_def {n : ℕ} (A : ControlSeq n) (ρ : Fin (n - 1) → Fin 2) :
    chiSeq A ρ = fun i ↦ (ρ (A i)).1 := by
  rfl

@[simp]
theorem chiSeq_apply {n : ℕ} (A : ControlSeq n) (ρ : Fin (n - 1) → Fin 2)
    (i : Fin (2 ^ (n - 1))) :
    chiSeq A ρ i = (ρ (A i)).1 := by
  rfl

private theorem controlProjTensor_apply {m : ℕ} (ρ ρ₁ ρ₂ : Fin m → Fin 2) :
    qubitTensor m (fun j ↦ qubitProj (ρ j)) (bitsEquiv m ρ₁) (bitsEquiv m ρ₂) =
      if ρ₁ = ρ ∧ ρ₂ = ρ then 1 else 0 := by
  rw [qubitTensor_bitsEquiv_apply]
  by_cases h : ρ₁ = ρ ∧ ρ₂ = ρ
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ↓reduceIte]
    by_cases h1 : ρ₁ = ρ
    · subst h1
      have hne : ρ₂ ≠ ρ₁ := fun h2 ↦ h ⟨rfl, h2⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Block-projector homomorphism sending a family of $2 \times 2$ gates $B(\rho)$ indexed by control
bitstrings $\rho \in \{0, 1\}^m$ to $\sum_\rho (\bigotimes_j \pi_{\rho_j}) \otimes B(\rho)$. -/
private noncomputable def projBlockHom (m : ℕ) :
    ((Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) →*
      Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ where
  toFun B := ∑ ρ : Fin m → Fin 2,
    qubitKronecker (qubitTensor m (fun j ↦ qubitProj (ρ j))) (B ρ)
  map_one' := by
    ext p q
    obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
    obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
    obtain ⟨ρ₁, rfl⟩ := (bitsEquiv m).surjective j₁
    obtain ⟨ρ₂, rfl⟩ := (bitsEquiv m).surjective j₂
    simp only [Matrix.sum_apply, qubitKronecker_apply_split, Pi.one_apply, controlProjTensor_apply]
    rw [Finset.sum_eq_single ρ₁]
    · by_cases hρ : ρ₁ = ρ₂
      · subst hρ
        by_cases hb : b₁ = b₂
        · subst hb; simp
        · have hne : qubitSplitEquiv m (bitsEquiv m ρ₁, b₁) ≠
              qubitSplitEquiv m (bitsEquiv m ρ₁, b₂) :=
            fun heq ↦ hb (Prod.mk.inj ((qubitSplitEquiv m).injective heq)).2
          simp [Matrix.one_apply_ne hb, Matrix.one_apply_ne hne]
      · have hne : qubitSplitEquiv m (bitsEquiv m ρ₁, b₁) ≠
            qubitSplitEquiv m (bitsEquiv m ρ₂, b₂) :=
          fun heq ↦ hρ ((bitsEquiv m).injective
            (Prod.mk.inj ((qubitSplitEquiv m).injective heq)).1)
        simp [Ne.symm hρ, Matrix.one_apply_ne hne]
    · intro ρ _ hρ
      simp [Ne.symm hρ]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  map_mul' B₁ B₂ := by
    ext p q
    obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
    obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
    obtain ⟨ρ₁, rfl⟩ := (bitsEquiv m).surjective j₁
    obtain ⟨ρ₂, rfl⟩ := (bitsEquiv m).surjective j₂
    have happly : ∀ (B : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (τ₁ τ₂ : Fin m → Fin 2)
        (c₁ c₂ : Fin 2),
        (∑ ρ : Fin m → Fin 2, qubitKronecker (qubitTensor m (fun j ↦ qubitProj (ρ j))) (B ρ))
          (qubitSplitEquiv m (bitsEquiv m τ₁, c₁))
          (qubitSplitEquiv m (bitsEquiv m τ₂, c₂)) =
          (if τ₁ = τ₂ then 1 else 0) * B τ₁ c₁ c₂ := by
      intro B τ₁ τ₂ c₁ c₂
      simp only [Matrix.sum_apply, qubitKronecker_apply_split, controlProjTensor_apply]
      rw [Finset.sum_eq_single τ₁]
      · by_cases hτ : τ₁ = τ₂ <;> simp [hτ, eq_comm]
      · intro ρ _ hρ; simp [Ne.symm hρ]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [happly (B₁ * B₂) ρ₁ ρ₂ b₁ b₂, Matrix.mul_apply, ← (qubitSplitEquiv m).sum_comp,
      Fintype.sum_prod_type]
    have hinner : ∀ j : Fin (2 ^ m),
        (∑ c : Fin 2,
          (∑ ρ, qubitKronecker (qubitTensor m fun q ↦ qubitProj (ρ q)) (B₁ ρ))
            (qubitSplitEquiv m (bitsEquiv m ρ₁, b₁)) (qubitSplitEquiv m (j, c)) *
          (∑ ρ, qubitKronecker (qubitTensor m fun q ↦ qubitProj (ρ q)) (B₂ ρ))
            (qubitSplitEquiv m (j, c)) (qubitSplitEquiv m (bitsEquiv m ρ₂, b₂))) =
        if j = bitsEquiv m ρ₁ then
          (if ρ₁ = ρ₂ then 1 else 0) * (B₁ ρ₁ * B₂ ρ₁) b₁ b₂
        else 0 := by
      intro j
      obtain ⟨τ, rfl⟩ := (bitsEquiv m).surjective j
      simp only [happly, (bitsEquiv m).injective.eq_iff]
      by_cases hτ : ρ₁ = τ
      · subst hτ
        by_cases hρ : ρ₁ = ρ₂ <;> simp [hρ, Matrix.mul_apply]
      · simp [hτ, eq_comm]
    simp_rw [hinner]
    simp [Pi.mul_apply]

private theorem projBlockHom_apply_split {m : ℕ}
    (B : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    projBlockHom m B
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) * B ρ b₁ b₂ := by
  simp only [projBlockHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sum_apply,
    qubitKronecker_apply_split, controlProjTensor_apply]
  rw [Finset.sum_eq_single ρ]
  · by_cases hρσ : ρ = σ <;> simp [hρσ, eq_comm]
  · intro τ _ hτ; simp [Ne.symm hτ]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem pi_list_prod_apply {α M : Type*} [Monoid M] (L : List (α → M)) (a : α) :
    L.prod a = (L.map (· a)).prod := by
  induction L with
  | nil => rfl
  | cons f fs ih => simp [List.prod_cons, ih]

/-- Projector expansion of $U_{\mathrm{tail}}$ across all $2^m$ computational control-qubit basis
projectors (`eq:sumprodprod`). -/
theorem uTail_succ_eq_sum_proj {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (A : ControlSeq (m + 1)) (β : Fin (2 ^ m) → ℝ) :
    uTail (m + 1) X A β =
      ∑ ρ : Fin m → Fin 2,
        qubitKronecker (qubitTensor m (fun j ↦ qubitProj (ρ j)))
          ((List.ofFn fun i : Fin (2 ^ m) ↦ diagSU2 (β i) * X ^ chiSeq A ρ i).prod) := by
  have hstep : ∀ i : Fin (2 ^ m),
      uTailStep (m + 1) X (A i) (β i) =
        projBlockHom m (fun ρ ↦ diagSU2 (β i) * X ^ chiSeq A ρ i) := by
    intro i
    ext p q
    obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
    obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
    obtain ⟨ρ, rfl⟩ := (bitsEquiv m).surjective j₁
    obtain ⟨σ, rfl⟩ := (bitsEquiv m).surjective j₂
    rw [uTailStep_succ_apply_split, projBlockHom_apply_split, chiSeq_apply]
  have hfn : (fun i : Fin (2 ^ m) ↦ uTailStep (m + 1) X (A i) (β i)) =
      (projBlockHom m) ∘ (fun i ρ ↦ diagSU2 (β i) * X ^ chiSeq A ρ i) :=
    funext hstep
  rw [uTail_def]
  change (List.ofFn fun i : Fin (2 ^ m) ↦ uTailStep (m + 1) X (A i) (β i)).prod = _
  rw [hfn, ← List.map_ofFn, ← map_list_prod]
  simp only [projBlockHom, MonoidHom.coe_mk, OneHom.coe_mk]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [pi_list_prod_apply, List.map_ofFn]
  rfl

/-- Explicit entry formula of $U_{\mathrm{tail}}$ on split control-and-target qubit coordinates. -/
theorem uTail_succ_apply_split {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (A : ControlSeq (m + 1)) (β : Fin (2 ^ m) → ℝ)
    (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    uTail (m + 1) X A β
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) *
        ((List.ofFn fun i : Fin (2 ^ m) ↦ diagSU2 (β i) * X ^ chiSeq A ρ i).prod) b₁ b₂ := by
  rw [uTail_succ_eq_sum_proj]
  exact projBlockHom_apply_split
    (fun τ ↦ (List.ofFn fun i : Fin (2 ^ m) ↦ diagSU2 (β i) * X ^ chiSeq A τ i).prod) ρ σ b₁ b₂

private theorem pow_mul_diagSU2_comm {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X)
    (s : ℕ) (φ : ℝ) :
    X ^ s * diagSU2 φ = diagSU2 ((-1 : ℝ) ^ s * φ) * X ^ s := by
  induction s generalizing φ with
  | zero => simp
  | succ s ih =>
    calc
      X ^ (s + 1) * diagSU2 φ = X ^ s * (X * diagSU2 φ) := by rw [pow_succ, mul_assoc]
      _ = X ^ s * (diagSU2 (-φ) * X) := by rw [mul_diagSU2_comm_of_isXMatrix hX φ]
      _ = (X ^ s * diagSU2 (-φ)) * X := by rw [mul_assoc]
      _ = diagSU2 ((-1 : ℝ) ^ s * (-φ)) * X ^ s * X := by rw [ih (-φ)]
      _ = diagSU2 ((-1 : ℝ) ^ (s + 1) * φ) * X ^ (s + 1) := by
        rw [mul_assoc, ← pow_succ]
        congr 2
        rw [pow_succ]
        ring

private theorem pow_eq_pow_mod_two_of_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) (s : ℕ) :
    X ^ s = X ^ (s % 2) := by
  conv_lhs => rw [← Nat.div_add_mod s 2]
  rw [pow_add, pow_mul, hX.sq_eq_one, one_pow, one_mul]

private theorem ofFn_succ_snoc {α : Type*} {M : ℕ} (f : Fin (M + 1) → α) :
    List.ofFn f = List.ofFn (f ∘ Fin.castSucc) ++ [f (Fin.last M)] := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  simp only [List.getElem_ofFn]
  by_cases hk : k < M
  · rw [List.getElem_append_left (by simpa using hk)]
    simp only [List.getElem_ofFn, Function.comp_apply]
    congr 1
  · have hkeq : k = M := by simp at hk1; omega
    subst hkeq
    rw [List.getElem_append_right (by simp)]
    simp [Fin.last]

/-- Alternating-sign reduction of an ordered product $\prod_{i=0}^{N-1} D_1(\beta_i) X^{c_i}$ using
$X D_1(\varphi) = D_1(-\varphi) X$ and $X^2 = I_2$. -/
theorem prod_diagSU2_mul_pow_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X)
    {N : ℕ} (β : Fin N → ℝ) (c : Fin N → ℕ) :
    (List.ofFn fun i : Fin N ↦ diagSU2 (β i) * X ^ (c i)).prod =
      diagSU2 (∑ i : Fin N, (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), c k) * β i) *
        X ^ ((∑ i : Fin N, c i) % 2) := by
  suffices hraw : (List.ofFn fun i : Fin N ↦ diagSU2 (β i) * X ^ (c i)).prod =
      diagSU2 (∑ i : Fin N, (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), c k) * β i) *
        X ^ (∑ i : Fin N, c i) by
    rw [hraw, pow_eq_pow_mod_two_of_isXMatrix hX]
  induction N with
  | zero => simp
  | succ M ih =>
    rw [ofFn_succ_snoc, List.prod_append, List.prod_singleton]
    have hih := ih (β ∘ Fin.castSucc) (c ∘ Fin.castSucc)
    simp only [Function.comp_apply] at hih
    change (List.ofFn fun i : Fin M ↦ diagSU2 (β i.castSucc) * X ^ (c i.castSucc)).prod *
        (diagSU2 (β (Fin.last M)) * X ^ c (Fin.last M)) = _
    rw [hih]
    let S : ℕ := ∑ i : Fin M, c i.castSucc
    let θ : ℝ := ∑ i : Fin M, (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), c k.castSucc) *
      β i.castSucc
    change (diagSU2 θ * X ^ S) * (diagSU2 (β (Fin.last M)) * X ^ c (Fin.last M)) = _
    have hmul : (diagSU2 θ * X ^ S) * (diagSU2 (β (Fin.last M)) * X ^ c (Fin.last M)) =
        diagSU2 (θ + (-1 : ℝ) ^ S * β (Fin.last M)) * X ^ (S + c (Fin.last M)) := by
      calc
        (diagSU2 θ * X ^ S) * (diagSU2 (β (Fin.last M)) * X ^ c (Fin.last M))
            = diagSU2 θ * (X ^ S * diagSU2 (β (Fin.last M))) * X ^ c (Fin.last M) := by
              simp only [mul_assoc]
        _ = diagSU2 θ * (diagSU2 ((-1 : ℝ) ^ S * β (Fin.last M)) * X ^ S) *
              X ^ c (Fin.last M) := by
              rw [pow_mul_diagSU2_comm hX]
        _ = (diagSU2 θ * diagSU2 ((-1 : ℝ) ^ S * β (Fin.last M))) *
              (X ^ S * X ^ c (Fin.last M)) := by
              simp only [mul_assoc]
        _ = diagSU2 (θ + (-1 : ℝ) ^ S * β (Fin.last M)) * X ^ (S + c (Fin.last M)) := by
              rw [diagSU2_mul, ← pow_add]
    rw [hmul, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    congr 2
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        have hmap : Finset.map Fin.castSuccEmb (Finset.univ.filter (· < i)) =
            Finset.univ.filter (· < i.castSucc) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact Fin.castSucc_lt_castSucc_iff.mpr hy
          · intro hx
            have hxM : x.1 < M := lt_trans hx i.isLt
            refine ⟨⟨x.1, hxM⟩, hx, Fin.ext rfl⟩
        rw [← hmap, Finset.sum_map]
        rfl
      · congr 2
        have hlast : Finset.map Fin.castSuccEmb (Finset.univ : Finset (Fin M)) =
            Finset.univ.filter (· < Fin.last M) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply,
            Finset.mem_filter]
          constructor
          · rintro ⟨y, rfl⟩
            exact Fin.castSucc_lt_last y
          · intro hx
            exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
        rw [← hlast, Finset.sum_map]
        rfl

/-- Parity condition on $X$ operators (`prop:pairityX`): if some control qubit index $q$ appears an
odd number of times in $A_n$, then $U_{\mathrm{tail}}$ is not diagonal for any choice of $\beta$. -/
theorem not_isDiag_uTail_of_odd_count {n : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X)
    (A : ControlSeq n) (β : Fin (2 ^ (n - 1)) → ℝ)
    (hodd : ∃ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if A i = q then 1 else 0) % 2 = 1) :
    ¬ (uTail n X A β).IsDiag := by
  obtain ⟨q, hq⟩ := hodd
  rcases n with _ | m
  · exact q.elim0
  · intro hdiag
    let ρ : Fin m → Fin 2 := fun r ↦ if r = q then 1 else 0
    let p := qubitSplitEquiv m (bitsEquiv m ρ, 0)
    let r := qubitSplitEquiv m (bitsEquiv m ρ, 1)
    have hpr : p ≠ r := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := (Prod.mk.inj ((qubitSplitEquiv m).injective heq)).2
      exact absurd h01 (by decide)
    have hentry := hdiag hpr
    have hsum : (∑ i : Fin (2 ^ m), chiSeq A ρ i) % 2 = 1 := by
      have heq : (∑ i : Fin (2 ^ m), chiSeq A ρ i) =
          ∑ i : Fin (2 ^ m), if A i = q then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [chiSeq_apply, ρ]
        split_ifs <;> rfl
      rw [heq]
      exact hq
    have hprod : (List.ofFn fun i : Fin (2 ^ m) ↦ diagSU2 (β i) * X ^ chiSeq A ρ i).prod =
        diagSU2 (∑ i : Fin (2 ^ m),
          (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), chiSeq A ρ k) * β i) * X := by
      rw [prod_diagSU2_mul_pow_isXMatrix hX (N := 2 ^ m) β (chiSeq A ρ), hsum, pow_one]
    dsimp only [p, r] at hentry
    rw [uTail_succ_apply_split, hprod] at hentry
    simp only [↓reduceIte, one_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      diagSU2_apply_zero_zero, diagSU2_apply_zero_one, zero_mul, add_zero] at hentry
    exact mul_ne_zero (Complex.exp_ne_zero _) (isXMatrix_entries hX).2.2.2.1 hentry

/-- Non-vacuity witness for `not_isDiag_uTail_of_odd_count`: on $n = 3$ qubits with Pauli-$X$ and
control sequence `A = ![0, 1, 1, 1]`, wire `0` occurs once (odd multiplicity) and `uTail` is
non-diagonal. -/
theorem witness_not_isDiag_uTail_of_odd_count :
    let A : ControlSeq 3 := ![0, 1, 1, 1]
    let β : Fin (2 ^ 2) → ℝ := ![1, 0, 0, 0]
    ¬ (uTail 3 pauliX A β).IsDiag := by
  intro A β
  refine not_isDiag_uTail_of_odd_count pauliX_isXMatrix A β ⟨0, ?_⟩
  decide

end Papers.arxiv_2510_11735
