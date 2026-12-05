module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasin Manurangsi, Raghu Meka, "Tight Lower
   Bound for Multicolor Discrepancy", arXiv:2504.18489, https://arxiv.org/abs/2504.18489, DOI:
   https://doi.org/10.46298/theoretics.26.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.LinearDiscrepancy

import PaperLib.Combinatorics.Discrepancy.Hadamard

/-!
# Multicolor, Asymmetric, and $p$-Weighted Discrepancy Bounds

Formalization of $k$-color discrepancy, asymmetric $k$-color discrepancy, the $O(\sqrt{n_1})$
upper bound via Lovász–Spencer–Vesztergombi rounding, the reduction from $p$-weighted
discrepancy, and the tight $\Omega(\sqrt{n})$ lower bounds from Sections 1–3 and Section 5.1 of
Pasin Manurangsi and Raghu Meka, *Tight Lower Bound for Multicolor Discrepancy*
(`arXiv:2504.18489`).

## Main declarations

- `Discrepancy.colorIndicator`, `Discrepancy.multicolorDiscrepancy`,
  `Discrepancy.maxMulticolorDiscrepancy`, `Discrepancy.asymDiscrepancy`,
  `Discrepancy.maxAsymDiscrepancy`.
- `Discrepancy.asymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt`,
  `Discrepancy.maxAsymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt`,
  `Discrepancy.exists_pos_maxAsymDiscrepancy_le`.
- `Discrepancy.weightedMatrixDiscrepancy_le_multicolorDiscrepancy`,
  `Discrepancy.maxWeightedDiscrepancy_le_maxMulticolorDiscrepancy`.
- `Discrepancy.sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy`,
  `Discrepancy.sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy`.

## Source correspondence

- `content.tex`:
  - Section 1 (`\label{def:k-disc}`, `\exdisc`): `Discrepancy.multicolorDiscrepancy`,
    `Discrepancy.maxMulticolorDiscrepancy`.
  - Section 2:
    `Discrepancy.maxWeightedDiscrepancy_le_maxMulticolorDiscrepancy`.
  - Section 3:
    `Discrepancy.sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy`,
    `Discrepancy.sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy`,
    `Discrepancy.exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_weightedMatrixDiscrepancy`,
    `Discrepancy.exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_multicolorDiscrepancy`.
  - Section 5 (`\label{def:k-odisc}`; note
    minor `.tex` display typo on line 288 writing $n_1 \le \dots \le n_{k'}$ for
    $n_1 \ge \dots \ge n_{k'}$): `Discrepancy.asymDiscrepancy`, `Discrepancy.maxAsymDiscrepancy`,
    `Discrepancy.maxAsymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt`,
    `Discrepancy.exists_pos_maxAsymDiscrepancy_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Discrepancy

open scoped Matrix

private lemma pi_norm_eq_sup' {k : ℕ} (hk : 1 ≤ k) {E : Fin k → Type*}
    [∀ s, SeminormedAddCommGroup (E s)] (v : ∀ s : Fin k, E s) :
    ‖v‖ = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun s ↦ ‖v s‖) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun s _ ↦ norm_le_pi_norm v s)
  have h0 : 0 ≤ Finset.univ.sup' hne (fun s ↦ ‖v s‖) :=
    (norm_nonneg (v ⟨0, hk⟩)).trans (Finset.le_sup' (fun s ↦ ‖v s‖) (Finset.mem_univ ⟨0, hk⟩))
  exact (pi_norm_le_iff_of_nonneg h0).mpr fun s ↦ Finset.le_sup' (fun t ↦ ‖v t‖) (Finset.mem_univ s)

private lemma pi_fin_one_norm {E : Fin 1 → Type*} [∀ s, SeminormedAddCommGroup (E s)]
    (v : ∀ s : Fin 1, E s) : ‖v‖ = ‖v 0‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg (v 0))).mpr fun i ↦ ?_)
    (norm_le_pi_norm v 0)
  fin_cases i; exact le_rfl

private lemma fin_two_eq_zero_of_ne_one {b : Fin 2} (hb : b ≠ 1) : b = 0 := by
  fin_cases b
  · rfl
  · exact (hb rfl).elim

private lemma fin_two_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma exists_pi_fin_min_eq {m k : ℕ} (hk : 1 ≤ k) (f : (Fin m → Fin k) → ℝ) :
    ∃ χ₀ : Fin m → Fin k, f χ₀ = sInf (Set.range f) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨χ₀, _, hχ₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hlb : ∀ y ∈ Set.range f, f χ₀ ≤ y := by rintro _ ⟨χ, rfl⟩; exact hχ₀ χ (Finset.mem_univ χ)
  exact ⟨χ₀, le_antisymm (le_csInf (Set.range_nonempty f) hlb) (csInf_le ⟨f χ₀, hlb⟩ ⟨χ₀, rfl⟩)⟩

/-! ### Section 1: Color Indicator Vectors -/

section ColorIndicator

/-- Indicator vector of color class $s$ under $\chi : \mathrm{Fin}\,m \to \mathrm{Fin}\,k$. -/
def colorIndicator {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k) : Fin m → ℝ :=
  fun j ↦ if χ j = s then 1 else 0

/-- Definitional formula for `Discrepancy.colorIndicator`. -/
theorem colorIndicator_def {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k) :
    colorIndicator χ s = fun j ↦ if χ j = s then 1 else 0 := rfl

/-- Pointwise evaluation of `Discrepancy.colorIndicator`. -/
@[simp, grind =] theorem colorIndicator_apply {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k)
    (j : Fin m) : colorIndicator χ s j = if χ j = s then 1 else 0 := rfl

/-- Every entry of `colorIndicator χ s` equals $0$ or $1$. -/
theorem colorIndicator_eq_zero_or_one {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k) (j : Fin m) :
    colorIndicator χ s j = 0 ∨ colorIndicator χ s j = 1 := by by_cases h : χ j = s <;> simp [h]

/-- Every entry of `colorIndicator χ s` is nonnegative. -/
theorem colorIndicator_nonneg {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k) (j : Fin m) :
    0 ≤ colorIndicator χ s j := by by_cases h : χ j = s <;> simp [h]

/-- Every entry of `colorIndicator χ s` is at most $1$. -/
theorem colorIndicator_le_one {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k) (j : Fin m) :
    colorIndicator χ s j ≤ 1 := by by_cases h : χ j = s <;> simp [h]

/-- Every entry of `colorIndicator χ s` lies in $[0, 1]$. -/
theorem colorIndicator_mem_Icc {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k) (j : Fin m) :
    colorIndicator χ s j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨colorIndicator_nonneg χ s j, colorIndicator_le_one χ s j⟩

/-- Partition of unity: $\sum_s \mathbf{1}(\chi^{-1}(s))_j = 1$ for every column $j$. -/
theorem sum_colorIndicator_eq_one {m k : ℕ} (χ : Fin m → Fin k) (j : Fin m) :
    ∑ s : Fin k, colorIndicator χ s j = 1 := by
  rw [Finset.sum_eq_single_of_mem (χ j) (Finset.mem_univ _)]
  · simp
  · intro s _ hs; simp [hs.symm]

/-- Bridge between `Discrepancy.bitToReal` and `Discrepancy.colorIndicator`. -/
theorem bitToReal_ite_eq_colorIndicator {m k : ℕ} (χ : Fin m → Fin k) (s : Fin k) (j : Fin m) :
    bitToReal (if χ j = s then (1 : Fin 2) else 0) = colorIndicator χ s j := by
  by_cases h : χ j = s <;> simp [h]

end ColorIndicator

/-! ### Section 2: $k$-Color, Asymmetric, and Extremal Discrepancy Definitions -/

section MatrixDiscrepancy

/-- The **$k$-color discrepancy** $\mathrm{disc}(A, k) = \min_{\chi : [m] \to [k]} \max_{s \in
[k]} \bigl\lVert A\bigl(\tfrac{1}{k}\mathbf{1} - \mathbf{1}(\chi^{-1}(s))\bigr)\bigr\rVert_\infty$.
-/
noncomputable def multicolorDiscrepancy {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : ℝ :=
  sInf (Set.range fun χ : Fin m → Fin k ↦
    ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖)

/-- Definitional formula for `Discrepancy.multicolorDiscrepancy`. -/
theorem multicolorDiscrepancy_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    multicolorDiscrepancy A k = sInf (Set.range fun χ : Fin m → Fin k ↦
      ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖) := rfl

/-- Explicit $\max_{s \in \mathrm{Fin}\,k} \lVert \cdot \rVert_\infty$ bridge for
`Discrepancy.multicolorDiscrepancy` when $1 \le k$. -/
theorem norm_multicolorDiscrepancy_eq_sup' {n m k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin m) ℝ) (χ : Fin m → Fin k) :
    ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun s : Fin k ↦ ‖A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ := pi_norm_eq_sup' hk _

/-- Every $k$-coloring $\chi$ upper-bounds `multicolorDiscrepancy A k`. -/
theorem multicolorDiscrepancy_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) {k : ℕ}
    (χ : Fin m → Fin k) : multicolorDiscrepancy A k ≤
      ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨χ, rfl⟩

/-- Finite-domain infimum attainment for `multicolorDiscrepancy` when $1 \le k$. -/
theorem exists_multicolorDiscrepancy_eq {n m k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ χ : Fin m → Fin k, ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ =
      multicolorDiscrepancy A k := exists_pi_fin_min_eq hk _

/-- `multicolorDiscrepancy A k` is always nonnegative. -/
theorem multicolorDiscrepancy_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    0 ≤ multicolorDiscrepancy A k := Real.sInf_nonneg <| by rintro _ ⟨_, rfl⟩; exact norm_nonneg _

/-- Upper-bound characterization of `multicolorDiscrepancy A k` when $1 \le k$. -/
theorem multicolorDiscrepancy_le_iff {n m k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ} : multicolorDiscrepancy A k ≤ C ↔ ∃ χ : Fin m → Fin k,
      ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ ≤ C :=
  ⟨fun h ↦ let ⟨χ, hχ⟩ := exists_multicolorDiscrepancy_eq hk A; ⟨χ, hχ.le.trans h⟩,
    fun ⟨χ, hχ⟩ ↦ (multicolorDiscrepancy_le A χ).trans hχ⟩

/-- Lower-bound characterization of `multicolorDiscrepancy A k` when $1 \le k$. -/
theorem le_multicolorDiscrepancy_iff {n m k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ} : C ≤ multicolorDiscrepancy A k ↔ ∀ χ : Fin m → Fin k,
      C ≤ ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ :=
  ⟨fun h χ ↦ h.trans (multicolorDiscrepancy_le A χ),
    fun h ↦ let ⟨χ, hχ⟩ := exists_multicolorDiscrepancy_eq hk A; hχ ▸ h χ⟩

/-- For $k = 1$ color, every matrix has $1$-color discrepancy $0$. -/
@[simp] theorem multicolorDiscrepancy_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    multicolorDiscrepancy A 1 = 0 :=
  le_antisymm ((multicolorDiscrepancy_le A (fun _ ↦ 0)).trans_eq (by
    rw [norm_eq_zero]; ext s i; fin_cases s; simp [Matrix.mulVec, dotProduct]))
    (multicolorDiscrepancy_nonneg A 1)

/-- Any matrix with $0$ rows has $k$-color discrepancy $0$. -/
@[simp] theorem multicolorDiscrepancy_zero_rows {m : ℕ} (A : Matrix (Fin 0) (Fin m) ℝ) (k : ℕ) :
    multicolorDiscrepancy A k = 0 := by
  refine le_antisymm ?_ (multicolorDiscrepancy_nonneg A k)
  by_cases hk : k = 0
  · subst hk; by_cases hm : m = 0
    · subst hm; exact (multicolorDiscrepancy_le A Fin.elim0).trans
        (by rw [Subsingleton.elim (fun s : Fin 0 ↦ A *ᵥ fun j ↦ _) 0, norm_zero])
    · have hempty : (Set.range fun χ : Fin m → Fin 0 ↦ ‖fun s : Fin 0 ↦ A *ᵥ fun j ↦
          (1 / ((0 : ℕ) : ℝ)) - colorIndicator χ s j‖) = ∅ := by
        ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun χ ↦ (χ ⟨0, Nat.pos_of_ne_zero hm⟩).elim0
      rw [multicolorDiscrepancy_def, hempty, Real.sInf_empty]
  · exact (multicolorDiscrepancy_le A (fun _ ↦ ⟨0, Nat.pos_of_ne_zero hk⟩)).trans
      (by rw [Subsingleton.elim (fun s : Fin k ↦ A *ᵥ fun j ↦ _) 0, norm_zero])

/-- Any matrix with $0$ columns has $k$-color discrepancy $0$ when $1 \le k$. -/
@[simp] theorem multicolorDiscrepancy_zero_cols {n k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin 0) ℝ) : multicolorDiscrepancy A k = 0 :=
  le_antisymm ((multicolorDiscrepancy_le A (fun _ ↦ ⟨0, hk⟩)).trans_eq
    (by rw [norm_eq_zero]; ext s i; simp [Matrix.mulVec, dotProduct]))
    (multicolorDiscrepancy_nonneg A k)

/-- The zero matrix has $k$-color discrepancy $0$ when $1 \le k$. -/
@[simp] theorem multicolorDiscrepancy_zero_matrix {n m k : ℕ} (hk : 1 ≤ k) :
    multicolorDiscrepancy (0 : Matrix (Fin n) (Fin m) ℝ) k = 0 :=
  le_antisymm ((multicolorDiscrepancy_le (0 : Matrix (Fin n) (Fin m) ℝ)
    (fun _ ↦ ⟨0, hk⟩)).trans_eq (by rw [norm_eq_zero]; ext s i; simp))
    (multicolorDiscrepancy_nonneg 0 k)

/-- The **asymmetric $k$-color discrepancy** $\mathrm{odisc}(A^1, \dots, A^k) = \min_{\chi :
[m] \to [k]} \max_{s \in [k]} \bigl\lVert A^s\bigl(\tfrac{1}{k}\mathbf{1} -
\mathbf{1}(\chi^{-1}(s))\bigr)\bigr\rVert_\infty$. -/
noncomputable def asymDiscrepancy {k m : ℕ} {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) : ℝ :=
  sInf (Set.range fun χ : Fin m → Fin k ↦
    ‖fun s : Fin k ↦ A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖)

/-- Definitional formula for `Discrepancy.asymDiscrepancy`. -/
theorem asymDiscrepancy_def {k m : ℕ} {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) : asymDiscrepancy A =
      sInf (Set.range fun χ : Fin m → Fin k ↦
        ‖fun s : Fin k ↦ A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖) := rfl

/-- Explicit $\max_{s \in \mathrm{Fin}\,k} \lVert \cdot \rVert_\infty$ bridge for
`Discrepancy.asymDiscrepancy` when $1 \le k$. -/
theorem norm_asymDiscrepancy_eq_sup' {k m : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) (χ : Fin m → Fin k) :
    ‖fun s : Fin k ↦ A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun s : Fin k ↦ ‖A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ :=
  pi_norm_eq_sup' hk _

/-- Every $k$-coloring $\chi$ upper-bounds `asymDiscrepancy A`. -/
theorem asymDiscrepancy_le {k m : ℕ} {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) (χ : Fin m → Fin k) :
    asymDiscrepancy A ≤ ‖fun s : Fin k ↦ A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨χ, rfl⟩

/-- Finite-domain infimum attainment for `asymDiscrepancy` when $1 \le k$. -/
theorem exists_asymDiscrepancy_eq {k m : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) : ∃ χ : Fin m → Fin k,
      ‖fun s : Fin k ↦ A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ =
        asymDiscrepancy A := exists_pi_fin_min_eq hk _

/-- `asymDiscrepancy A` is always nonnegative. -/
theorem asymDiscrepancy_nonneg {k m : ℕ} {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) : 0 ≤ asymDiscrepancy A :=
  Real.sInf_nonneg <| by rintro _ ⟨_, rfl⟩; exact norm_nonneg _

/-- Upper-bound characterization of `asymDiscrepancy A` when $1 \le k$. -/
theorem asymDiscrepancy_le_iff {k m : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    {A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ} {C : ℝ} : asymDiscrepancy A ≤ C ↔
      ∃ χ : Fin m → Fin k,
        ‖fun s : Fin k ↦ A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ ≤ C :=
  ⟨fun h ↦ let ⟨χ, hχ⟩ := exists_asymDiscrepancy_eq hk A; ⟨χ, hχ.le.trans h⟩,
    fun ⟨χ, hχ⟩ ↦ (asymDiscrepancy_le A χ).trans hχ⟩

/-- Lower-bound characterization of `asymDiscrepancy A` when $1 \le k$. -/
theorem le_asymDiscrepancy_iff {k m : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    {A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ} {C : ℝ} : C ≤ asymDiscrepancy A ↔
      ∀ χ : Fin m → Fin k,
        C ≤ ‖fun s : Fin k ↦ A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ :=
  ⟨fun h χ ↦ h.trans (asymDiscrepancy_le A χ),
    fun h ↦ let ⟨χ, hχ⟩ := exists_asymDiscrepancy_eq hk A; hχ ▸ h χ⟩

/-- Repeating a single matrix $B$ reduces `asymDiscrepancy` to `multicolorDiscrepancy B k`. -/
@[simp] theorem asymDiscrepancy_const {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    asymDiscrepancy (fun _ : Fin k ↦ B) = multicolorDiscrepancy B k := rfl

/-- For $k = 1$ color, every $1$-tuple of matrices has asymmetric discrepancy $0$. -/
@[simp] theorem asymDiscrepancy_one {m : ℕ} {sizes : Fin 1 → ℕ}
    (A : ∀ s : Fin 1, Matrix (Fin (sizes s)) (Fin m) ℝ) : asymDiscrepancy A = 0 :=
  le_antisymm ((asymDiscrepancy_le A (fun _ ↦ 0)).trans_eq
    (by rw [pi_fin_one_norm, norm_eq_zero]; ext i; simp [Matrix.mulVec, dotProduct]))
    (asymDiscrepancy_nonneg A)

/-- Any $k$-tuple of $0$-column matrices has asymmetric discrepancy $0$ when $1 \le k$. -/
@[simp] theorem asymDiscrepancy_zero_cols {k : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin 0) ℝ) : asymDiscrepancy A = 0 :=
  le_antisymm ((asymDiscrepancy_le A (fun _ ↦ ⟨0, hk⟩)).trans_eq
    (by rw [norm_eq_zero]; ext s i; simp [Matrix.mulVec, dotProduct]))
    (asymDiscrepancy_nonneg A)

private lemma norm_matrix_mulVec_congr {k m : ℕ} {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) {s t : Fin k} (hst : s = t)
    (v₁ v₂ : Fin m → ℝ) (hv : v₁ = v₂) : ‖A s *ᵥ v₁‖ = ‖A t *ᵥ v₂‖ := by subst hst; subst hv; rfl

/-- Permutation invariance of `asymDiscrepancy` under $\sigma : \mathrm{Equiv.Perm}\,
(\mathrm{Fin}\,k)$. -/
theorem asymDiscrepancy_comp_perm {k m : ℕ} {sizes : Fin k → ℕ}
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ) (σ : Equiv.Perm (Fin k)) :
    asymDiscrepancy (fun s ↦ A (σ s)) = asymDiscrepancy A := by
  have hperm_norm : ∀ χ : Fin m → Fin k,
      ‖fun s : Fin k ↦ A (σ s) *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator (σ.symm ∘ χ) s j‖ =
        ‖fun t : Fin k ↦ A t *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ t j‖ := fun χ ↦ by
    have hci : ∀ s, colorIndicator (σ.symm ∘ χ) s = colorIndicator χ (σ s) := fun s ↦ by
      ext j; simp [colorIndicator_apply, σ.symm_apply_eq]
    simp_rw [hci]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ norm_le_pi_norm
        (fun t : Fin k ↦ A t *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ t j) (σ s))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun t ↦
        (norm_matrix_mulVec_congr A (σ.apply_symm_apply t).symm
          (fun j ↦ (1 / (k : ℝ)) - colorIndicator χ t j)
          (fun j ↦ (1 / (k : ℝ)) - colorIndicator χ (σ (σ.symm t)) j)
          (by ext j; simp only [Equiv.apply_symm_apply])).trans_le (norm_le_pi_norm
            (fun s : Fin k ↦ A (σ s) *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ (σ s) j)
            (σ.symm t)))
  have hrange :
      (Set.range fun χ : Fin m → Fin k ↦
        ‖fun s : Fin k ↦ A (σ s) *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖) =
      (Set.range fun χ : Fin m → Fin k ↦
        ‖fun t : Fin k ↦ A t *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ t j‖) := by
    ext r; constructor
    · rintro ⟨χ, rfl⟩; exact ⟨σ ∘ χ, by
        simpa [show σ.symm ∘ (σ ∘ χ) = χ by ext j; simp] using (hperm_norm (σ ∘ χ)).symm⟩
    · rintro ⟨χ, rfl⟩; exact ⟨σ.symm ∘ χ, hperm_norm χ⟩
  rw [asymDiscrepancy_def, asymDiscrepancy_def, hrange]

/-- Extremal $n$-row $k$-color discrepancy $\mathrm{exdisc}(n, k)$. -/
noncomputable def maxMulticolorDiscrepancy (n k : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
    (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = multicolorDiscrepancy A k}

/-- Definitional formula for `Discrepancy.maxMulticolorDiscrepancy`. -/
theorem maxMulticolorDiscrepancy_def (n k : ℕ) :
    maxMulticolorDiscrepancy n k = sSup {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = multicolorDiscrepancy A k} := rfl

/-- Extremal asymmetric $k$-color discrepancy $\mathrm{exodisc}(n_1, \dots, n_k)$. -/
noncomputable def maxAsymDiscrepancy {k : ℕ} (sizes : Fin k → ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (m : ℕ) (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ),
    (∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = asymDiscrepancy A}

/-- Definitional formula for `Discrepancy.maxAsymDiscrepancy`. -/
theorem maxAsymDiscrepancy_def {k : ℕ} (sizes : Fin k → ℕ) : maxAsymDiscrepancy sizes =
    sSup {d : ℝ | ∃ (m : ℕ) (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ),
      (∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = asymDiscrepancy A} := rfl

/-- Nonemptiness of the defining set for `maxMulticolorDiscrepancy n k` when $1 \le k$. -/
theorem nonempty_multicolorDiscrepancy_set (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = multicolorDiscrepancy A k}.Nonempty :=
  ⟨0, 0, 0, fun _ j ↦ j.elim0, (multicolorDiscrepancy_zero_cols hk 0).symm⟩

/-- Nonemptiness of the defining set for `maxAsymDiscrepancy sizes` when $1 \le k$. -/
theorem nonempty_asymDiscrepancy_set {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    {d : ℝ | ∃ (m : ℕ) (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ),
      (∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = asymDiscrepancy A}.Nonempty :=
  ⟨0, 0, fun _ ↦ 0, fun _ _ j ↦ j.elim0, (asymDiscrepancy_zero_cols hk (fun _ ↦ 0)).symm⟩

end MatrixDiscrepancy

/-! ### Section 3: Asymmetric Discrepancy Upper Bound (`16100 * (1 - 1 / √k) * √n₁`) -/

section AsymUpperBound

private lemma one_sub_inv_sqrt_add_le {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hle1 : k ≤ 100 * a) (hle2 : 100 * a ≤ 81 * k) :
    1 - 1 / √(a : ℝ) + √(k : ℝ) / (100 * (a : ℝ)) ≤ 1 - 1 / √(k : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqa_pos : 0 < √(a : ℝ) := Real.sqrt_pos.mpr ha_pos
  have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqk_le : √(k : ℝ) ≤ 10 * √(a : ℝ) := (Real.sqrt_le_sqrt
    (show (k : ℝ) ≤ (10 * √(a : ℝ)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt ha_pos.le]; exact_mod_cast (by omega : k ≤ 10 ^ 2 * a))).trans_eq
    (Real.sqrt_sq (by positivity))
  have hterm : √(k : ℝ) / (100 * (a : ℝ)) ≤ (1 / 10 : ℝ) * (1 / √(a : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    calc √(k : ℝ) ≤ 10 * √(a : ℝ) := hsqk_le
      _ = (1 / 10 : ℝ) * (1 / √(a : ℝ)) * (100 * (√(a : ℝ) * √(a : ℝ))) := by
          field_simp [hsqa_pos.ne']; ring
      _ = (1 / 10 : ℝ) * (1 / √(a : ℝ)) * (100 * (a : ℝ)) := by rw [Real.mul_self_sqrt ha_pos.le]
  have h10a_le_9k : 10 * √(a : ℝ) ≤ 9 * √(k : ℝ) := by
    have hsq : (10 * √(a : ℝ)) ^ 2 ≤ (9 * √(k : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hk_pos.le]
      exact_mod_cast (by omega : 10 ^ 2 * a ≤ 9 ^ 2 * k)
    nlinarith
  have hinv_le : 1 / √(k : ℝ) ≤ (9 / 10 : ℝ) * (1 / √(a : ℝ)) := by
    rw [div_le_iff₀ hsqk_pos]; field_simp [hsqa_pos.ne']; linarith
  linarith

private lemma bitToReal_eq_ite_eq_one (b : Fin 2) :
    bitToReal b = if b = 1 then 1 else 0 := by fin_cases b <;> simp

private lemma one_sub_bitToReal_eq_ite_eq_zero (b : Fin 2) :
    1 - bitToReal b = if b = 0 then 1 else 0 := by fin_cases b <;> simp

private lemma asym_slice_norm_le {k m N k' : ℕ} {sizes : Fin k → ℕ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hle1 : k ≤ 100 * k') (hle2 : 100 * k' ≤ 81 * k)
    (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ)
    (idx : Fin k' → Fin k) (hidx : Function.Injective idx)
    (S : Finset (Fin m)) (indS : Fin m → ℝ) (hind : ∀ j, indS j = if j ∈ S then 1 else 0)
    (χ : Fin m → Fin k) (χ' : Fin S.card → Fin k')
    (hχ_in : ∀ j (hj : j ∈ S), χ j = idx (χ' (S.equivFin ⟨j, hj⟩)))
    (hχ_out : ∀ j ∉ S, ∀ s' : Fin k', χ j ≠ idx s')
    {s : Fin k} {s' : Fin k'} (hs : s = idx s') (outer : Fin m → ℝ)
    (hsplit : (fun j : Fin m ↦ (1 / (k : ℝ)) - colorIndicator χ (idx s') j) =
      (fun j : Fin m ↦ (1 / (k' : ℝ)) * indS j - colorIndicator χ (idx s') j) + outer)
    (hinner_ub : ‖(Matrix.of fun i (c : Fin S.card) ↦ A (idx s') i (S.equivFin.symm c).1) *ᵥ
        fun c ↦ (1 / (k' : ℝ)) - colorIndicator χ' s' c‖ ≤ 16100 * (1 - 1 / √(k' : ℝ)) * √(N : ℝ))
    (houter_ub : ‖A (idx s') *ᵥ outer‖ ≤ (1 / (k' : ℝ)) * (161 * √((k : ℝ) * (N : ℝ)))) :
    ‖A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ ≤
      16100 * (1 - 1 / √(k : ℝ)) * √(N : ℝ) := by
  have hsub_eq :
      ‖A (idx s') *ᵥ fun j ↦ (1 / (k' : ℝ)) * indS j - colorIndicator χ (idx s') j‖ =
        ‖(Matrix.of fun i (c : Fin S.card) ↦ A (idx s') i (S.equivFin.symm c).1) *ᵥ
          fun c ↦ (1 / (k' : ℝ)) - colorIndicator χ' s' c‖ := by
    congr 1; ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsub : (∑ j : Fin m, A (idx s') i j *
        ((1 / (k' : ℝ)) * indS j - colorIndicator χ (idx s') j)) =
        ∑ j ∈ S, A (idx s') i j * ((1 / (k' : ℝ)) * indS j - colorIndicator χ (idx s') j) := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).symm
      simp only [hind j, hjS, ↓reduceIte, colorIndicator_apply, hχ_out j hjS s']; ring
    rw [hsub, ← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv S.equivFin.symm _ _ fun c ↦ ?_).symm
    have hcS : (S.equivFin.symm c).1 ∈ S := (S.equivFin.symm c).2
    have hci_eq : colorIndicator χ (idx s') (S.equivFin.symm c).1 = colorIndicator χ' s' c := by
      simp only [colorIndicator_apply, hχ_in _ hcS, hidx.eq_iff, S.equivFin.apply_symm_apply]
    simp only [hind _, hcS, ↓reduceIte, hci_eq]; ring
  have harith := one_sub_inv_sqrt_add_le hk' hk hle1 hle2
  have htri : ‖A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ ≤
      16100 * (1 - 1 / √(k' : ℝ)) * √(N : ℝ) +
        (1 / (k' : ℝ)) * (161 * √((k : ℝ) * (N : ℝ))) := by
    rw [norm_matrix_mulVec_congr A hs _ _ (by rw [hs]), hsplit, Matrix.mulVec_add]
    exact (norm_add_le _ _).trans (add_le_add (hsub_eq ▸ hinner_ub) houter_ub)
  calc ‖A s *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖
      ≤ 16100 * (1 - 1 / √(k' : ℝ)) * √(N : ℝ) +
          (1 / (k' : ℝ)) * (161 * √((k : ℝ) * (N : ℝ))) := htri
    _ = 16100 * (1 - 1 / √(k' : ℝ) + √(k : ℝ) / (100 * (k' : ℝ))) * √(N : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k) (N : ℝ)]; ring
    _ ≤ 16100 * (1 - 1 / √(k : ℝ)) * √(N : ℝ) := by gcongr

/-- Matrix-tuple asymmetric discrepancy upper bound: for $1 \le k$, uniform row cap
$\forall s, \mathrm{sizes}\,s \le N$, and $[0, 1]$-valued $A^s$,
$\mathrm{odisc}(A^1, \dots, A^k) \le 16100 (1 - 1 / \sqrt{k}) \sqrt{N}$. -/
theorem asymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt {k m : ℕ} (hk : 1 ≤ k)
    {sizes : Fin k → ℕ} {N : ℕ} (hsizes : ∀ s : Fin k, sizes s ≤ N)
    {A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ}
    (hA : ∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) :
    asymDiscrepancy A ≤ 16100 * (1 - 1 / √(k : ℝ)) * √(N : ℝ) := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; rw [asymDiscrepancy_one]; simp
    · have hk2 : 2 ≤ k := by omega
      let k₁ : ℕ := k / 2; let k₂ : ℕ := k - k₁
      have hk₁_ge : 1 ≤ k₁ := by dsimp [k₁]; omega
      have hk₁_lt : k₁ < k := by dsimp [k₁]; omega
      have hk₂_ge : 1 ≤ k₂ := by dsimp [k₂, k₁]; omega
      have hk₂_lt : k₂ < k := by dsimp [k₂, k₁]; omega
      let M : ℕ := ∑ s : Fin k, sizes s
      let eRow : (Σ s : Fin k, Fin (sizes s)) ≃ Fin M := Fintype.equivOfCardEq (by simp [M])
      let Acat : Matrix (Fin M) (Fin m) ℝ :=
        Matrix.of fun r j ↦ A (eRow.symm r).1 (eRow.symm r).2 j
      have hAcat_abs : ∀ r j, |Acat r j| ≤ 1 := fun r j ↦ by
        have hm := hA (eRow.symm r).1 (eRow.symm r).2 j
        exact abs_le.mpr ⟨by dsimp [Acat]; linarith [hm.1], hm.2⟩
      let p : ℝ := (k₁ : ℝ) / (k : ℝ)
      have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
        (div_le_one (by positivity : (0 : ℝ) < k)).mpr (by exact_mod_cast hk₁_lt.le)⟩
      obtain ⟨x, hx_eq⟩ := exists_weightedMatrixDiscrepancy_eq p Acat
      have hx_cat : ‖Acat *ᵥ fun j ↦ p - bitToReal (x j)‖ ≤ 161 * √((k : ℝ) * (N : ℝ)) :=
        hx_eq.trans_le ((weightedMatrixDiscrepancy_le_of_abs_le_one hp_mem hAcat_abs).trans
          (by gcongr; exact_mod_cast
            ((Finset.sum_le_sum fun s _ ↦ hsizes s).trans_eq (by simp) : M ≤ k * N)))
      have hx_block : ∀ s : Fin k,
          ‖A s *ᵥ fun j ↦ p - bitToReal (x j)‖ ≤ 161 * √((k : ℝ) * (N : ℝ)) := fun s ↦
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
          have hrow : (A s *ᵥ fun j ↦ p - bitToReal (x j)) i =
              (Acat *ᵥ fun j ↦ p - bitToReal (x j)) (eRow ⟨s, i⟩) := by
            simp only [Matrix.mulVec, dotProduct, Acat, Matrix.of_apply]
            exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun q : Σ u : Fin k, Fin (sizes u) ↦
              A q.1 q.2 j * (p - bitToReal (x j))) (eRow.symm_apply_apply ⟨s, i⟩).symm
          exact hrow ▸ (norm_le_pi_norm (Acat *ᵥ fun j ↦ p - bitToReal (x j)) _).trans hx_cat
      let S₁ : Finset (Fin m) := Finset.univ.filter fun j ↦ x j = 1
      let S₂ : Finset (Fin m) := Finset.univ.filter fun j ↦ x j = 0
      let idx₁ : Fin k₁ → Fin k := fun s₁ ↦ ⟨s₁.1, s₁.2.trans hk₁_lt⟩
      let idx₂ : Fin k₂ → Fin k := fun s₂ ↦ ⟨k₁ + s₂.1, by omega⟩
      have hidx₁_inj : Function.Injective idx₁ :=
        fun a b h ↦ by cases a; cases b; simpa [idx₁] using h
      have hidx₂_inj : Function.Injective idx₂ :=
        fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [idx₂] at this; omega)
      let A₁ : ∀ s₁ : Fin k₁, Matrix (Fin (sizes (idx₁ s₁))) (Fin S₁.card) ℝ :=
        fun s₁ ↦ Matrix.of fun i c ↦ A (idx₁ s₁) i (S₁.equivFin.symm c).1
      let A₂ : ∀ s₂ : Fin k₂, Matrix (Fin (sizes (idx₂ s₂))) (Fin S₂.card) ℝ :=
        fun s₂ ↦ Matrix.of fun i c ↦ A (idx₂ s₂) i (S₂.equivFin.symm c).1
      have hA₁_bound := ih k₁ hk₁_lt hk₁_ge (fun s₁ ↦ hsizes (idx₁ s₁))
        (fun s₁ i c ↦ hA (idx₁ s₁) i (S₁.equivFin.symm c).1) (A := A₁)
      have hA₂_bound := ih k₂ hk₂_lt hk₂_ge (fun s₂ ↦ hsizes (idx₂ s₂))
        (fun s₂ i c ↦ hA (idx₂ s₂) i (S₂.equivFin.symm c).1) (A := A₂)
      obtain ⟨χ₁, hχ₁_eq⟩ := exists_asymDiscrepancy_eq hk₁_ge A₁
      obtain ⟨χ₂, hχ₂_eq⟩ := exists_asymDiscrepancy_eq hk₂_ge A₂
      let χ : Fin m → Fin k := fun j ↦
        if hj : x j = 1 then
          idx₁ (χ₁ (S₁.equivFin ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩))
        else idx₂ (χ₂ (S₂.equivFin ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, fin_two_eq_zero_of_ne_one hj⟩⟩))
      refine (asymDiscrepancy_le A χ).trans ?_
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk₁_pos : (0 : ℝ) < k₁ := by positivity
      have hk₂_pos : (0 : ℝ) < k₂ := by positivity
      have hRHS_nonneg : 0 ≤ 16100 * (1 - 1 / √(k : ℝ)) * √(N : ℝ) := by
        have : 0 ≤ 1 - 1 / √(k : ℝ) := by
          linarith [div_le_one_of_le₀ (Real.sqrt_one.symm.trans_le
            (Real.sqrt_le_sqrt (by exact_mod_cast hk))) (Real.sqrt_nonneg (k : ℝ))]
        positivity
      refine (pi_norm_le_iff_of_nonneg hRHS_nonneg).mpr fun s ↦ ?_
      by_cases hs : s.1 < k₁
      · let s₁ : Fin k₁ := ⟨s.1, hs⟩
        refine asym_slice_norm_le hk hk₁_ge (by dsimp [k₁]; omega) (by dsimp [k₁]; omega)
          A idx₁ hidx₁_inj S₁ (fun j ↦ bitToReal (x j))
          (fun j ↦ by rw [bitToReal_eq_ite_eq_one]; simp [S₁]) χ χ₁
          (fun j hj ↦ by simp [χ, (Finset.mem_filter.mp hj).2])
          (fun j hj s' hEq ↦ by
            have hj1 : x j ≠ 1 := fun h1 ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
            have hval := congrArg Fin.val hEq; dsimp [χ] at hval; split_ifs at hval with hj1'
            · exact (hj1 hj1').elim
            · have hs'_lt : s'.1 < k₁ := s'.2; dsimp [idx₁, idx₂] at hval; omega)
          (Fin.ext rfl : s = idx₁ s₁) ((1 / (k₁ : ℝ)) • fun j ↦ p - bitToReal (x j))
          (by ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p]
              field_simp [hk₁_pos.ne', hk_pos.ne']; ring)
          ((norm_le_pi_norm (fun s' : Fin k₁ ↦ A₁ s' *ᵥ fun c ↦
            (1 / (k₁ : ℝ)) - colorIndicator χ₁ s' c) s₁).trans (hχ₁_eq.le.trans hA₁_bound))
          (by rw [Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hx_block (idx₁ s₁)) (by positivity))
      · let s₂ : Fin k₂ := ⟨s.1 - k₁, by omega⟩
        have hk_p : (k₂ : ℝ) / (k : ℝ) = 1 - p := by
          have hcast : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by
            exact_mod_cast (by dsimp [k₂, k₁]; omega : k₁ + k₂ = k)
          dsimp [p]; field_simp [hk_pos.ne']; linarith
        refine asym_slice_norm_le hk hk₂_ge (by dsimp [k₂, k₁]; omega) (by dsimp [k₂, k₁]; omega)
          A idx₂ hidx₂_inj S₂ (fun j ↦ 1 - bitToReal (x j))
          (fun j ↦ by rw [one_sub_bitToReal_eq_ite_eq_zero]; simp [S₂]) χ χ₂
          (fun j hj ↦ by
            have hj_ne1 : x j ≠ 1 := by rw [(Finset.mem_filter.mp hj).2]; decide
            simp [χ, hj_ne1])
          (fun j hj s' hEq ↦ by
            have hj0 : x j ≠ 0 := fun h0 ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
            have hval := congrArg Fin.val hEq; dsimp [χ] at hval; split_ifs at hval with hj1'
            · have hlt : (χ₁ (S₁.equivFin ⟨j, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ j, hj1'⟩⟩)).1 < k₁ := Fin.isLt _
              dsimp [idx₁, idx₂] at hval; omega
            · exact hj0 (fin_two_eq_zero_of_ne_one hj1'))
          (Fin.ext (by dsimp [idx₂, s₂]; omega) : s = idx₂ s₂)
          ((-(1 / (k₂ : ℝ))) • fun j ↦ p - bitToReal (x j))
          (by ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hp_eq : 1 / (k : ℝ) = (1 / (k₂ : ℝ)) * (1 - p) := by
                rw [← hk_p]; field_simp [hk₂_pos.ne', hk_pos.ne']
              rw [hp_eq]; ring)
          ((norm_le_pi_norm (fun s' : Fin k₂ ↦ A₂ s' *ᵥ fun c ↦
            (1 / (k₂ : ℝ)) - colorIndicator χ₂ s' c) s₂).trans (hχ₂_eq.le.trans hA₂_bound))
          (by rw [Matrix.mulVec_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hx_block (idx₂ s₂)) (by positivity))

/-- Boundedness above of the defining set for `maxAsymDiscrepancy sizes` when $1 \le k$. -/
theorem bddAbove_asymDiscrepancy_set {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    BddAbove {d : ℝ | ∃ (m : ℕ) (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ),
      (∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = asymDiscrepancy A} := by
  let N : ℕ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ sizes
  exact ⟨16100 * (1 - 1 / √(k : ℝ)) * √(N : ℝ), fun _ ⟨m, A, hA, hd⟩ ↦
    hd ▸ asymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt hk
      (fun s ↦ Finset.le_sup' sizes (Finset.mem_univ s)) hA⟩

/-- Boundedness above of the defining set for `maxMulticolorDiscrepancy n k` when $1 \le k$. -/
theorem bddAbove_multicolorDiscrepancy_set (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    BddAbove {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = multicolorDiscrepancy A k} := by
  refine ⟨16100 * (1 - 1 / √(k : ℝ)) * √(n : ℝ), fun _ ⟨m, A, hA, hd⟩ ↦ ?_⟩
  rw [hd, ← asymDiscrepancy_const A k]
  exact asymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt hk (fun _ ↦ le_rfl) (fun _ ↦ hA)

/-- Every $[0, 1]$-matrix tuple has asymmetric discrepancy at most `maxAsymDiscrepancy sizes`. -/
theorem asymDiscrepancy_le_maxAsymDiscrepancy {k m : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    {A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ}
    (hA : ∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) : asymDiscrepancy A ≤ maxAsymDiscrepancy sizes :=
  le_csSup (bddAbove_asymDiscrepancy_set hk sizes) ⟨m, A, hA, rfl⟩

/-- Supremum characterization of upper bounds on `maxAsymDiscrepancy sizes` when $1 \le k$. -/
theorem maxAsymDiscrepancy_le_iff {k : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ} {C : ℝ} :
    maxAsymDiscrepancy sizes ≤ C ↔ ∀ (m : ℕ) (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ),
      (∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) → asymDiscrepancy A ≤ C := by
  rw [maxAsymDiscrepancy_def,
    csSup_le_iff (bddAbove_asymDiscrepancy_set hk sizes) (nonempty_asymDiscrepancy_set hk sizes)]
  exact ⟨fun h m A hA ↦ h (asymDiscrepancy A) ⟨m, A, hA, rfl⟩,
    fun h _ ⟨m, A, hA, hd⟩ ↦ hd ▸ h m A hA⟩

/-- `maxAsymDiscrepancy sizes` is always nonnegative. -/
theorem maxAsymDiscrepancy_nonneg {k : ℕ} (sizes : Fin k → ℕ) : 0 ≤ maxAsymDiscrepancy sizes :=
  Real.sSup_nonneg <| by rintro _ ⟨m, A, _, rfl⟩; exact asymDiscrepancy_nonneg A

/-- For $k = 1$ color, `maxAsymDiscrepancy sizes` vanishes. -/
@[simp] theorem maxAsymDiscrepancy_one (sizes : Fin 1 → ℕ) : maxAsymDiscrepancy sizes = 0 :=
  le_antisymm ((maxAsymDiscrepancy_le_iff le_rfl).mpr fun _ A _ ↦ (asymDiscrepancy_one A).le)
    (maxAsymDiscrepancy_nonneg sizes)

private lemma matrix_dep_cast_eq {k m : ℕ} {sizes : Fin k → ℕ} (σ : Equiv.Perm (Fin k))
    (A : ∀ s : Fin k, Matrix (Fin (sizes (σ s))) (Fin m) ℝ)
    {u s : Fin k} (hus : u = s) (hsz : sizes (σ u) = sizes (σ s))
    (i : Fin (sizes (σ s))) (j : Fin m) :
    A u (Fin.cast hsz.symm i) j = A s i j := by subst hus; rfl

/-- Permutation invariance of `maxAsymDiscrepancy` under `σ : Equiv.Perm (Fin k)`. -/
theorem maxAsymDiscrepancy_comp_perm {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    maxAsymDiscrepancy (sizes ∘ σ) = maxAsymDiscrepancy sizes := by
  have hset :
      {d : ℝ | ∃ (m : ℕ) (A : ∀ s : Fin k, Matrix (Fin (sizes (σ s))) (Fin m) ℝ),
        (∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = asymDiscrepancy A} =
      {d : ℝ | ∃ (m : ℕ) (A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m) ℝ),
        (∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = asymDiscrepancy A} := by
    ext d; constructor
    · rintro ⟨m, A, hA, rfl⟩
      let B : ∀ t : Fin k, Matrix (Fin (sizes t)) (Fin m) ℝ :=
        fun t ↦ (A (σ.symm t)).submatrix (Fin.cast (by simp)) id
      have hBA : (fun s ↦ B (σ s)) = A := by
        funext s; ext i j; exact matrix_dep_cast_eq σ A (σ.symm_apply_apply s) (by simp) i j
      exact ⟨m, B, fun t i j ↦ hA (σ.symm t) (Fin.cast (by simp) i) j, by
        rw [← asymDiscrepancy_comp_perm B σ, hBA]⟩
    · rintro ⟨m, A, hA, rfl⟩
      exact ⟨m, fun s ↦ A (σ s), fun s i j ↦ hA (σ s) i j, (asymDiscrepancy_comp_perm A σ).symm⟩
  simp only [maxAsymDiscrepancy_def, Function.comp_apply]; rw [hset]

/-- Every matrix $A \in [0, 1]^{n \times m}$ satisfies $\mathrm{disc}(A, k) \le
\mathrm{exdisc}(n, k)$. -/
theorem multicolorDiscrepancy_le_maxMulticolorDiscrepancy {n m k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    multicolorDiscrepancy A k ≤ maxMulticolorDiscrepancy n k :=
  le_csSup (bddAbove_multicolorDiscrepancy_set n hk) ⟨m, A, hA, rfl⟩

/-- Supremum characterization of upper bounds on `maxMulticolorDiscrepancy n k` when $1 \le k$. -/
theorem maxMulticolorDiscrepancy_le_iff {n k : ℕ} (hk : 1 ≤ k) {C : ℝ} :
    maxMulticolorDiscrepancy n k ≤ C ↔ ∀ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) → multicolorDiscrepancy A k ≤ C := by
  rw [maxMulticolorDiscrepancy_def,
    csSup_le_iff (bddAbove_multicolorDiscrepancy_set n hk)
      (nonempty_multicolorDiscrepancy_set n hk)]
  exact ⟨fun h m A hA ↦ h (multicolorDiscrepancy A k) ⟨m, A, hA, rfl⟩,
    fun h _ ⟨m, A, hA, hd⟩ ↦ hd ▸ h m A hA⟩

/-- `maxMulticolorDiscrepancy n k` is always nonnegative. -/
theorem maxMulticolorDiscrepancy_nonneg (n k : ℕ) : 0 ≤ maxMulticolorDiscrepancy n k :=
  Real.sSup_nonneg <| by rintro _ ⟨m, A, _, rfl⟩; exact multicolorDiscrepancy_nonneg A k

/-- For $k = 1$ color, `maxMulticolorDiscrepancy n 1` vanishes. -/
@[simp] theorem maxMulticolorDiscrepancy_one (n : ℕ) : maxMulticolorDiscrepancy n 1 = 0 :=
  le_antisymm ((maxMulticolorDiscrepancy_le_iff le_rfl).mpr fun _ A _ ↦
    (multicolorDiscrepancy_one A).le) (maxMulticolorDiscrepancy_nonneg n 1)

/-- At $n = 0$ rows, `maxMulticolorDiscrepancy 0 k` vanishes. -/
@[simp] theorem maxMulticolorDiscrepancy_zero (k : ℕ) : maxMulticolorDiscrepancy 0 k = 0 := by
  refine le_antisymm ?_ (maxMulticolorDiscrepancy_nonneg 0 k)
  refine csSup_le (by
    by_cases hk : k = 0
    · subst hk; exact ⟨0, 0, 0, fun i _ ↦ i.elim0, (multicolorDiscrepancy_zero_rows _ 0).symm⟩
    · exact nonempty_multicolorDiscrepancy_set 0 (Nat.pos_of_ne_zero hk)) ?_
  rintro _ ⟨m, A, _, rfl⟩; rw [multicolorDiscrepancy_zero_rows]

/-- Row-count monotonicity: $\mathrm{exdisc}(n_1, k) \le \mathrm{exdisc}(n_2, k)$ whenever
$n_1 \le n_2$ and $1 \le k$. -/
theorem maxMulticolorDiscrepancy_mono {n₁ n₂ k : ℕ} (hn : n₁ ≤ n₂) (hk : 1 ≤ k) :
    maxMulticolorDiscrepancy n₁ k ≤ maxMulticolorDiscrepancy n₂ k := by
  rw [maxMulticolorDiscrepancy_le_iff hk]; intro m A hA
  let A' : Matrix (Fin n₂) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if hi : i.1 < n₁ then A ⟨i.1, hi⟩ j else 0
  have hA' : ∀ i j, A' i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
    dsimp [A']; split_ifs with hi
    · exact hA ⟨i.1, hi⟩ j
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨χ, hχ⟩ := exists_multicolorDiscrepancy_eq hk A'
  refine (multicolorDiscrepancy_le A χ).trans (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun s ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_).trans
    (hχ.le.trans (multicolorDiscrepancy_le_maxMulticolorDiscrepancy hk hA')))
  have hrow : (A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j) i =
      (A' *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j) ⟨i.1, i.2.trans_le hn⟩ := by
    simp [Matrix.mulVec, dotProduct, A', i.2]
  rw [hrow]
  exact (norm_le_pi_norm (A' *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j) _).trans
    (norm_le_pi_norm (fun t : Fin k ↦ A' *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ t j) s)

/-- Embedding a single matrix $A$ as a constant $k$-tuple shows
$\mathrm{exdisc}(n, k) \le \mathrm{exodisc}(n, \dots, n)$ when $1 \le k$. -/
theorem maxMulticolorDiscrepancy_le_maxAsymDiscrepancy_const (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    maxMulticolorDiscrepancy n k ≤ maxAsymDiscrepancy (fun _ : Fin k ↦ n) := by
  rw [maxMulticolorDiscrepancy_le_iff hk]; intro m A hA
  rw [← asymDiscrepancy_const A k]; exact asymDiscrepancy_le_maxAsymDiscrepancy hk fun _ ↦ hA

/-- Recursive extremal asymmetric discrepancy bound: for $1 \le k$ and nonincreasing `sizes`,
$\mathrm{exodisc}(n_1, \dots, n_k) \le 16100(1 - 1/\sqrt{k})\sqrt{n_1}$. -/
theorem maxAsymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt {k : ℕ} (hk : 1 ≤ k)
    {sizes : Fin k → ℕ} (hanti : Antitone sizes) :
    maxAsymDiscrepancy sizes ≤ 16100 * (1 - 1 / √(k : ℝ)) * √(sizes ⟨0, hk⟩ : ℝ) := by
  rw [maxAsymDiscrepancy_le_iff hk]; intro m A hA
  exact asymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt hk
    (fun s ↦ hanti (Fin.mk_le_mk.mpr (Nat.zero_le s.1))) hA

/-- Dropping $(1 - 1/\sqrt{k}) \le 1$ yields $\mathrm{exodisc}(n_1, \dots, n_k) \le
16100\sqrt{n_1}$. -/
theorem maxAsymDiscrepancy_le_const_mul_sqrt {k : ℕ} (hk : 1 ≤ k)
    {sizes : Fin k → ℕ} (hanti : Antitone sizes) :
    maxAsymDiscrepancy sizes ≤ 16100 * √(sizes ⟨0, hk⟩ : ℝ) := by
  have hk_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have h1 : 1 - 1 / √(k : ℝ) ≤ 1 := by linarith [div_pos one_pos hk_pos]
  exact (maxAsymDiscrepancy_le_zeta_mul_one_sub_inv_sqrt hk hanti).trans
    (by have := Real.sqrt_nonneg (sizes ⟨0, hk⟩ : ℝ); nlinarith)

/-- Explicit $O(\sqrt{n})$ upper bound $\mathrm{exdisc}(n, k) \le 16100\sqrt{n}$ for $1 \le k$. -/
theorem maxMulticolorDiscrepancy_le_const_mul_sqrt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    maxMulticolorDiscrepancy n k ≤ 16100 * √(n : ℝ) :=
  (maxMulticolorDiscrepancy_le_maxAsymDiscrepancy_const n hk).trans
    (maxAsymDiscrepancy_le_const_mul_sqrt hk (fun _ _ _ ↦ le_rfl))

/-- **Asymmetric discrepancy upper bound**: there exists $C > 0$ such that for $k \ge 1$ and
$n_1 \ge \dots \ge n_k \ge 1$, $\mathrm{exodisc}(n_1, \dots, n_k) \le C\sqrt{n_1}$. -/
theorem exists_pos_maxAsymDiscrepancy_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (hk : 1 ≤ k) (sizes : Fin k → ℕ),
      (∀ i : Fin k, 1 ≤ sizes i) → Antitone sizes →
        maxAsymDiscrepancy sizes ≤ C * √(sizes ⟨0, hk⟩ : ℝ) :=
  ⟨16100, by norm_num, fun _ hk _ _ hanti ↦ maxAsymDiscrepancy_le_const_mul_sqrt hk hanti⟩

end AsymUpperBound

/-! ### Section 4: Comparison with $p$-Weighted Discrepancy and $k = 2$ Coincidence -/

section WeightedComparison

/-- For every matrix $A$ and $1 \le k$, $\mathrm{wdisc}_{1/k}(A) \le \mathrm{disc}(A, k)$. -/
theorem weightedMatrixDiscrepancy_le_multicolorDiscrepancy {n m k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    weightedMatrixDiscrepancy (1 / (k : ℝ)) A ≤ multicolorDiscrepancy A k := by
  obtain ⟨χ, hχ⟩ := exists_multicolorDiscrepancy_eq hk A
  let s₀ : Fin k := ⟨0, hk⟩; let x : Fin m → Fin 2 := fun j ↦ if χ j = s₀ then 1 else 0
  have hx : (fun j : Fin m ↦ (1 / (k : ℝ)) - bitToReal (x j)) =
      fun j : Fin m ↦ (1 / (k : ℝ)) - colorIndicator χ s₀ j := by
    ext j; rw [bitToReal_ite_eq_colorIndicator]
  calc weightedMatrixDiscrepancy (1 / (k : ℝ)) A
      ≤ ‖A *ᵥ fun j ↦ (1 / (k : ℝ)) - bitToReal (x j)‖ :=
        weightedMatrixDiscrepancy_le (1 / (k : ℝ)) A x
    _ = ‖(fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j) s₀‖ := by rw [hx]
    _ ≤ ‖fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j‖ :=
        norm_le_pi_norm (fun s : Fin k ↦ A *ᵥ fun j ↦ (1 / (k : ℝ)) - colorIndicator χ s j) s₀
    _ = multicolorDiscrepancy A k := hχ

/-- Extremal reduction: $\mathrm{exwdisc}_{1/k}(n) \le \mathrm{exdisc}(n, k)$ for $1 \le k$. -/
theorem maxWeightedDiscrepancy_le_maxMulticolorDiscrepancy {n k : ℕ} (hk : 1 ≤ k) :
    maxWeightedDiscrepancy (1 / (k : ℝ)) n ≤ maxMulticolorDiscrepancy n k := by
  have hp : (1 / (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩
  rw [maxWeightedDiscrepancy_le_iff hp]; intro m A hA
  exact (weightedMatrixDiscrepancy_le_multicolorDiscrepancy hk A).trans
    (multicolorDiscrepancy_le_maxMulticolorDiscrepancy hk hA)

/-- At $k = 2$ colors, $\mathrm{disc}(A, 2) = \mathrm{wdisc}_{1/2}(A)$. -/
theorem multicolorDiscrepancy_two {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    multicolorDiscrepancy A 2 = weightedMatrixDiscrepancy (1 / 2) A := by
  refine le_antisymm ?_ (by simpa using
    weightedMatrixDiscrepancy_le_multicolorDiscrepancy (n := n) (m := m) (k := 2) (by decide) A)
  obtain ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq (1 / 2) A
  refine (multicolorDiscrepancy_le A x).trans (hx ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun s ↦ ?_)
  fin_cases s
  · have hv : (fun j : Fin m ↦ (1 / ((2 : ℕ) : ℝ)) - colorIndicator x 0 j) =
        -(fun j : Fin m ↦ (1 / 2 : ℝ) - bitToReal (x j)) := by
      ext j; rcases fin_two_eq_zero_or_one (x j) with hj | hj
      · simp [colorIndicator_apply, hj]; norm_num
      · simp [colorIndicator_apply, hj]; norm_num
    change ‖A *ᵥ fun j ↦ (1 / ((2 : ℕ) : ℝ)) - colorIndicator x 0 j‖ ≤ _
    rw [hv, Matrix.mulVec_neg, norm_neg]
  · have hv : (fun j : Fin m ↦ (1 / ((2 : ℕ) : ℝ)) - colorIndicator x 1 j) =
        fun j : Fin m ↦ (1 / 2 : ℝ) - bitToReal (x j) := by
      ext j; rcases fin_two_eq_zero_or_one (x j) with hj | hj <;> simp [colorIndicator_apply, hj]
    change ‖A *ᵥ fun j ↦ (1 / ((2 : ℕ) : ℝ)) - colorIndicator x 1 j‖ ≤ _
    rw [hv]

/-- At $k = 2$ colors, $\mathrm{exdisc}(n, 2) = \mathrm{exwdisc}_{1/2}(n)$. -/
theorem maxMulticolorDiscrepancy_two (n : ℕ) :
    maxMulticolorDiscrepancy n 2 = maxWeightedDiscrepancy (1 / 2) n := by
  simp only [maxMulticolorDiscrepancy_def, maxWeightedDiscrepancy_def, multicolorDiscrepancy_two]

end WeightedComparison

/-! ### Section 5: Tight $\Omega(\sqrt{n})$ Lower Bounds via Sylvester Hadamard Replication -/

section HadamardLowerBounds

private lemma sum_sq_le_card_mul_norm_sq {N : ℕ} (v : Fin N → ℝ) :
    ∑ i : Fin N, (v i) ^ 2 ≤ (N : ℝ) * ‖v‖ ^ 2 := by
  calc ∑ i : Fin N, (v i) ^ 2
      = ∑ i : Fin N, |v i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).symm
    _ ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        exact sq_le_sq' (by linarith [abs_nonneg (v i)]) hi
    _ = (N : ℝ) * ‖v‖ ^ 2 := by simp

private lemma exists_zeroOne_pow_two_lower {j : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    ∃ (m : ℕ) (A : Matrix (Fin (2 ^ j)) (Fin m) ℝ),
      (∀ i col, A i col = 0 ∨ A i col = 1) ∧
      √((2 ^ j : ℝ) - 1) / 8 ≤ weightedMatrixDiscrepancy p A := by
  let t : ℕ := ⌊1 / (2 * p)⌋₊
  have h1le : (1 : ℝ) ≤ 1 / (2 * p) := (one_le_div (by positivity : 0 < 2 * p)).mpr (by linarith)
  have ht_ge1 : 1 ≤ t := Nat.le_floor (by simpa using h1le)
  have hpt_le : p * (t : ℝ) ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * p)).mp
      (Nat.floor_le (by positivity : 0 ≤ 1 / (2 * p)))
    linarith
  have hpt_ge : 1 / 4 ≤ p * (t : ℝ) := by
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * p)).mp (Nat.lt_floor_add_one (1 / (2 * p)))
    have hle2t : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
      linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht_ge1]
    nlinarith
  let W := Matrix.sylvesterZeroOne j
  let eCol : Fin (2 ^ j) × Fin t ≃ Fin (2 ^ j * t) := finProdFinEquiv
  let A : Matrix (Fin (2 ^ j)) (Fin (2 ^ j * t)) ℝ := Matrix.of fun i col ↦ W i (eCol.symm col).1
  refine ⟨2 ^ j * t, A, fun i col ↦ Matrix.sylvesterZeroOne_entry_eq_zero_or_one j i _, ?_⟩
  rw [le_weightedMatrixDiscrepancy_iff]; intro x
  let z : Fin (2 ^ j) → ℝ := fun k ↦ ∑ r : Fin t, bitToReal (x (eCol (k, r)))
  have hz_abs : ∀ k : Fin (2 ^ j), 1 / 4 ≤ |p * (t : ℝ) - z k| := fun k ↦ by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, z k = (m : ℝ) :=
      ⟨∑ r : Fin t, if x (eCol (k, r)) = 0 then 0 else 1, by
        simp only [z, Nat.cast_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [bitToReal_def]; split_ifs <;> simp⟩
    rw [hm]; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa only [Nat.cast_zero, sub_zero] using hpt_ge.trans (le_abs_self _)
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      exact (by linarith : (1 / 4 : ℝ) ≤ -((p * (t : ℝ)) - (m : ℝ))).trans (neg_le_abs _)
  have hmul : (A *ᵥ fun col ↦ p - bitToReal (x col)) = W *ᵥ fun k ↦ p * (t : ℝ) - z k := by
    ext i; simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    rw [← Fintype.sum_equiv eCol (fun kr ↦ W i kr.1 * (p - bitToReal (x (eCol kr))))
      (fun col ↦ W i (eCol.symm col).1 * (p - bitToReal (x col)))
      fun kr ↦ by rw [eCol.symm_apply_apply], Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only; rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have henergy := Matrix.mul_pred_mul_sq_le_sum_sq_sylvesterZeroOne_mulVec j
    (fun k ↦ p * (t : ℝ) - z k) (by norm_num) fun k _ ↦ hz_abs k
  have hsum_ub := sum_sq_le_card_mul_norm_sq (A *ᵥ fun col ↦ p - bitToReal (x col))
  rw [← hmul] at henergy
  have hsq_le : ((2 ^ j : ℝ) - 1) / 64 ≤ ‖A *ᵥ fun col ↦ p - bitToReal (x col)‖ ^ 2 :=
    le_of_mul_le_mul_left (calc (2 ^ j : ℝ) * (((2 ^ j : ℝ) - 1) / 64)
        = ((2 ^ j : ℝ) / 4) * (((2 ^ j : ℝ) - 1) * (1 / 4 : ℝ) ^ 2) := by ring
      _ ≤ ∑ i : Fin (2 ^ j), (A *ᵥ fun col ↦ p - bitToReal (x col)) i ^ 2 := henergy
      _ ≤ ((2 ^ j : ℕ) : ℝ) * ‖A *ᵥ fun col ↦ p - bitToReal (x col)‖ ^ 2 := hsum_ub
      _ = (2 ^ j : ℝ) * ‖A *ᵥ fun col ↦ p - bitToReal (x col)‖ ^ 2 := by push_cast; rfl)
      (by positivity)
  have hsqrt_le := (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have h2j_nn : (0 : ℝ) ≤ (2 ^ j : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ (2 ^ j : ℝ) by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ j)]
  rw [Real.sqrt_div h2j_nn 64,
    show √(64 : ℝ) = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hsqrt_le
  exact hsqrt_le

/-- Explicit $\{0, 1\}$-matrix refinement of the $p$-weighted discrepancy lower bound: for
$n \ge 1$ and $p \in (0, 1)$, there exists $A \in \{0, 1\}^{n \times m}$ with
$\sqrt{n - 1}/16 \le \mathrm{wdisc}_p(A)$. -/
theorem exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_weightedMatrixDiscrepancy
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ √((n : ℝ) - 1) / 16 ≤ weightedMatrixDiscrepancy p A := by
  let j : ℕ := Nat.log 2 n
  have h2j_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * 2 ^ j := by
    simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  obtain ⟨m, A₀, h01, hle⟩ : ∃ (m : ℕ) (A₀ : Matrix (Fin (2 ^ j)) (Fin m) ℝ),
      (∀ i col, A₀ i col = 0 ∨ A₀ i col = 1) ∧
      √((2 ^ j : ℝ) - 1) / 8 ≤ weightedMatrixDiscrepancy p A₀ := by
    by_cases hp_half : p ≤ 1 / 2
    · exact exists_zeroOne_pow_two_lower hp.1 hp_half
    · obtain ⟨m, A₀, h01, hle⟩ :=
        exists_zeroOne_pow_two_lower (j := j) (p := 1 - p) (by linarith [hp.2]) (by linarith)
      exact ⟨m, A₀, h01, by rwa [weightedMatrixDiscrepancy_one_sub] at hle⟩
  let A : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i col ↦ if hi : i.1 < 2 ^ j then A₀ ⟨i.1, hi⟩ col else 0
  have hmono : weightedMatrixDiscrepancy p A₀ ≤ weightedMatrixDiscrepancy p A := by
    obtain ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq p A
    refine (weightedMatrixDiscrepancy_le p A₀ x).trans (((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).mpr fun i ↦ ?_).trans_eq hx)
    have hrow : (A₀ *ᵥ fun col ↦ p - bitToReal (x col)) i =
        (A *ᵥ fun col ↦ p - bitToReal (x col)) ⟨i.1, i.2.trans_le h2j_le⟩ := by
      simp [Matrix.mulVec, dotProduct, A, i.2]
    rw [hrow]; exact norm_le_pi_norm (A *ᵥ fun col ↦ p - bitToReal (x col)) _
  have hnat : ((n + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hn_lt
  push_cast at hnat
  have hsqrt_le : √((n : ℝ) - 1) / 16 ≤ √((2 ^ j : ℝ) - 1) / 8 := by
    have hn_nn : 0 ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have h2j_nn : 0 ≤ (2 ^ j : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ (2 ^ j : ℝ) by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ j)]
    have hs := Real.sqrt_le_sqrt (by linarith : ((n : ℝ) - 1) / 256 ≤ ((2 ^ j : ℝ) - 1) / 64)
    rw [Real.sqrt_div hn_nn 256, Real.sqrt_div h2j_nn 64,
      show √(256 : ℝ) = 16 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show √(64 : ℝ) = 8 by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
    exact hs
  refine ⟨m, A, fun i col ↦ ?_, hsqrt_le.trans (hle.trans hmono)⟩
  dsimp [A]; split_ifs with hi
  · exact h01 ⟨i.1, hi⟩ col
  · exact Or.inl rfl

/-- **Main weighted discrepancy lower bound**: for every $n \ge 1$ and $p \in (0, 1)$,
$\sqrt{n - 1}/16 \le \mathrm{exwdisc}_p(n)$. -/
theorem sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : √((n : ℝ) - 1) / 16 ≤ maxWeightedDiscrepancy p n := by
  obtain ⟨m, A, h01, hle⟩ :=
    exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_weightedMatrixDiscrepancy hn hp
  exact hle.trans (weightedMatrixDiscrepancy_le_maxWeightedDiscrepancy ⟨hp.1.le, hp.2.le⟩
    fun i j ↦ by rcases h01 i j with h | h <;> simp [h])

/-- Explicit $\{0, 1\}$-hypergraph refinement of the multicolor discrepancy lower bound: for every
$n \ge 1$ and $k \ge 2$, there exists $A \in \{0, 1\}^{n \times m}$ with
$\sqrt{n - 1}/16 \le \mathrm{disc}(A, k)$. -/
theorem exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_multicolorDiscrepancy
    {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) : ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ √((n : ℝ) - 1) / 16 ≤ multicolorDiscrepancy A k := by
  have hp : (1 / (k : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < k)).mpr (by exact_mod_cast hk)⟩
  obtain ⟨m, A, h01, hle⟩ :=
    exists_zeroOne_matrix_sqrt_sub_one_div_sixteen_le_weightedMatrixDiscrepancy hn hp
  exact ⟨m, A, h01, hle.trans (weightedMatrixDiscrepancy_le_multicolorDiscrepancy (by omega) A)⟩

/-- **Main multicolor discrepancy lower bound**: for every $n \ge 1$ and $k \ge 2$,
$\sqrt{n - 1}/16 \le \mathrm{exdisc}(n, k)$. -/
theorem sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy {n k : ℕ} (hn : 1 ≤ n)
    (hk : 2 ≤ k) : √((n : ℝ) - 1) / 16 ≤ maxMulticolorDiscrepancy n k := by
  have hp : (1 / (k : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < k)).mpr (by exact_mod_cast hk)⟩
  exact (sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy hn hp).trans
    (maxWeightedDiscrepancy_le_maxMulticolorDiscrepancy (by omega))

end HadamardLowerBounds

/-! ### Section 6: Intended-Domain Non-Vacuity and Benchmark Witnesses -/

section Witnesses

/-- Non-triviality lower bound at $n = 5$ rows and $k = 3$ colors:
$1 / 8 \le \mathrm{exdisc}(5, 3)$. -/
theorem one_eighth_le_maxMulticolorDiscrepancy_five_three :
    (1 / 8 : ℝ) ≤ maxMulticolorDiscrepancy 5 3 := by
  have h := sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy (n := 5) (k := 3) (by decide)
    (by decide)
  rwa [show √(((5 : ℕ) : ℝ) - 1) / 16 = 1 / 8 by
    rw [show (((5 : ℕ) : ℝ) - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num] at h

/-- Exact evaluation on the $1 \times 1$ unit matrix at $k = 3$ colors:
$\mathrm{disc}([1], 3) = 2 / 3$. -/
theorem multicolorDiscrepancy_three_ones_one_by_one :
    multicolorDiscrepancy (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 3 = 2 / 3 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have heval : ∀ χ : Fin 1 → Fin 3,
      ‖fun s : Fin 3 ↦ A *ᵥ fun j ↦ (1 / (3 : ℝ)) - colorIndicator χ s j‖ = 2 / 3 := fun χ ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun s ↦ ?_)
      ((show (2 / 3 : ℝ) = ‖(fun s : Fin 3 ↦ A *ᵥ fun j ↦
          (1 / (3 : ℝ)) - colorIndicator χ s j) (χ 0)‖ by
        rw [pi_fin_one_norm, Real.norm_eq_abs]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, A, Matrix.of_apply, one_mul,
          colorIndicator_apply, ↓reduceIte]; norm_num).trans_le
        (norm_le_pi_norm (fun s : Fin 3 ↦ A *ᵥ fun j ↦ (1 / (3 : ℝ)) - colorIndicator χ s j) _))
    rw [pi_fin_one_norm, Real.norm_eq_abs]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, A, Matrix.of_apply, one_mul,
      colorIndicator_apply]; split_ifs <;> norm_num
  exact le_antisymm ((multicolorDiscrepancy_le A (fun _ ↦ 0)).trans_eq (heval _))
    ((le_multicolorDiscrepancy_iff (by decide)).mpr fun χ ↦ (heval χ).ge)

/-- Joint non-vacuity and non-degeneracy witness for `exists_pos_maxAsymDiscrepancy_le` at
$k = 3$ and strictly decreasing sizes `![4, 2, 1]`. -/
theorem witness_asymDiscrepancy_four_two_one :
    let sizes : Fin 3 → ℕ := ![4, 2, 1]
    (1 ≤ 3) ∧ (∀ i : Fin 3, 1 ≤ sizes i) ∧ Antitone sizes ∧
      (2 / 3 : ℝ) ≤ maxAsymDiscrepancy sizes ∧ maxAsymDiscrepancy sizes ≤ 32200 := by
  intro sizes
  have hpos : ∀ i : Fin 3, 1 ≤ sizes i := fun i ↦ by fin_cases i <;> decide
  have hanti : Antitone sizes := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sizes]
  let A : ∀ s : Fin 3, Matrix (Fin (sizes s)) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  have hA : ∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1 := fun s i j ↦ by dsimp [A]; split_ifs <;> norm_num
  have hA_lb : (2 / 3 : ℝ) ≤ asymDiscrepancy A := by
    rw [le_asymDiscrepancy_iff (by decide)]; intro χ
    exact (show (2 / 3 : ℝ) =
        ‖(A (χ 0) *ᵥ fun j ↦ (1 / (3 : ℝ)) - colorIndicator χ (χ 0) j) ⟨0, hpos (χ 0)⟩‖ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, A, Matrix.of_apply, ↓reduceIte,
        one_mul, colorIndicator_apply, Real.norm_eq_abs]; norm_num).trans_le
      ((norm_le_pi_norm _ ⟨0, hpos (χ 0)⟩).trans
        (norm_le_pi_norm (fun s : Fin 3 ↦ A s *ᵥ fun j ↦ (1 / (3 : ℝ)) - colorIndicator χ s j) _))
  have h_ub : maxAsymDiscrepancy sizes ≤ 32200 := by
    have h := maxAsymDiscrepancy_le_const_mul_sqrt (k := 3) (by decide) hanti
    rw [show (sizes ⟨0, by decide⟩ : ℝ) = 4 from rfl, show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h; linarith
  exact ⟨by decide, hpos, hanti,
    hA_lb.trans (asymDiscrepancy_le_maxAsymDiscrepancy (by decide) hA), h_ub⟩

end Witnesses

end Discrepancy
