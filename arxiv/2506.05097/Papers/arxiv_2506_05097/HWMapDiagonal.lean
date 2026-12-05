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

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2506_05097.BlochPositivity

/-!
# Bloch Diagonalization and Complete Positivity of Heisenberg-Weyl Maps

Establishes general Bloch-matrix symmetry ($t = s$), top-left scalar $R_{00} = \sum_{k,l} p_{k,l}$,
Bloch diagonalization under negation-symmetric weights (Corollary 4.1, lines 988–1004 of
`arXiv:2506.05097v1`), and the exact Choi characterization of complete positivity
(`p k l ≥ 0` for all `k, l`) for real-weighted Heisenberg-Weyl linear maps `hwMap d χ p` in
arbitrary dimension $d \ge 1$.

## Main declarations

* `Papers.arxiv_2506_05097.isStarPreservingMap_hwMap`,
  `Papers.arxiv_2506_05097.blochMatrix_hwMap_symm`,
  `Papers.arxiv_2506_05097.blochRowVec_hwMap_eq_blochColVec`,
  `Papers.arxiv_2506_05097.isTracePreservingMap_hwMap_iff_isUnitalMap`,
  `Papers.arxiv_2506_05097.blochScalar_hwMap`: star preservation, Bloch matrix symmetry ($t = s$),
  equivalence of trace preservation and unitality, and $R_{00} = \sum_{k,l} p_{k,l}$.
* `Papers.arxiv_2506_05097.hwMap_hwObservable_of_symm`,
  `Papers.arxiv_2506_05097.blochMatrix_hwMap_eq_diagonal`,
  `Papers.arxiv_2506_05097.isDiag_blochMatrix_hwMap`,
  `Papers.arxiv_2506_05097.blochCore_hwMap_eq_diagonal`: Corollary 4.1 diagonalization of $R$ and
  $\Delta$ under negation-symmetric weights $p_{k,l} = p_{-k,-l} \pmod d$.
* `Papers.arxiv_2506_05097.isCompletelyPositiveMap_hwMap_iff`: complete positivity of
  `hwMap d χ p` is equivalent to non-negativity of all weights $p_{k,l}$.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 4.2
  (lines 988–1004 and 1044–1070): Corollary 4.1 and general $d \ge 1$ complete-positivity /
  Bloch foundations for Section 4.2.
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

/-! ### Bloch symmetry and Corollary 4.1 diagonalization -/

/-- Every Heisenberg-Weyl linear map with real weights is star-preserving. -/
theorem isStarPreservingMap_hwMap (d : ℕ) [NeZero d] (χ : ℂ) (p : Fin d → Fin d → ℝ) :
    Matrix.IsStarPreservingMap (hwMap d χ p) := by
  intro Y
  rw [hwMap_apply, hwMap_apply, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul, conjTranspose_hwObservable, mul_assoc]

/-- The Bloch matrix of any real-weighted Heisenberg-Weyl linear map is symmetric with respect to
any trace-adapted orthonormal Hermitian basis `B : HermitianONB d`. -/
theorem blochMatrix_hwMap_symm {d : ℕ} [NeZero d] (B : HermitianONB d) (χ : ℂ)
    (p : Fin d → Fin d → ℝ) (β α : Fin (d ^ 2)) :
    blochMatrix B B (hwMap d χ p) β α = blochMatrix B B (hwMap d χ p) α β := by
  simp only [blochMatrix_apply, hwMap_apply, Finset.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  set Q := hwObservable d χ k.val l.val
  calc
    (B.elem β * (Q * B.elem α * Q)).trace = ((B.elem β * Q * B.elem α) * Q).trace := by
      simp only [mul_assoc]
    _ = (Q * (B.elem β * Q * B.elem α)).trace := Matrix.trace_mul_comm _ _
    _ = ((Q * B.elem β * Q) * B.elem α).trace := by simp only [mul_assoc]
    _ = (B.elem α * (Q * B.elem β * Q)).trace := Matrix.trace_mul_comm _ _

/-- For any real-weighted Heisenberg-Weyl linear map, the top Bloch row vector $t$ and left Bloch
column vector $s$ coincide (`t = s`). -/
theorem blochRowVec_hwMap_eq_blochColVec {d : ℕ} [NeZero d] (B : HermitianONB d) (χ : ℂ)
    (p : Fin d → Fin d → ℝ) :
    blochRowVec B B (hwMap d χ p) = blochColVec B B (hwMap d χ p) := by
  ext α
  rw [blochRowVec_apply, blochColVec_apply]
  exact blochMatrix_hwMap_symm B χ p _ _

/-- A real-weighted Heisenberg-Weyl linear map is trace-preserving if and only if it is unital. -/
theorem isTracePreservingMap_hwMap_iff_isUnitalMap (d : ℕ) [NeZero d] (χ : ℂ)
    (p : Fin d → Fin d → ℝ) :
    Matrix.IsTracePreservingMap (hwMap d χ p) ↔ IsUnitalMap (hwMap d χ p) := by
  let B := hwHermitianONB d isHWPhase_hwPhasePlus
  have hstar := isStarPreservingMap_hwMap d χ p
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [isTracePreservingMap_iff_bloch B B hstar,
    isUnitalMap_iff_bloch_of_row_eq_col B B hstar (blochRowVec_hwMap_eq_blochColVec B χ p),
    div_self hd, Real.sqrt_one]

/-- Top-left Bloch scalar $R_{00} = \sum_{k,l=0}^{d-1} p_{k,l}$ of `hwMap d χ p` in the canonical
Heisenberg-Weyl orthonormal Hermitian basis. -/
theorem blochScalar_hwMap (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (p : Fin d → Fin d → ℝ) :
    blochScalar (hwHermitianONB d hχ) (hwHermitianONB d hχ) (hwMap d χ p) =
      ∑ k : Fin d, ∑ l : Fin d, p k l := by
  let B := hwHermitianONB d hχ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsq_tr : ∀ k l : Fin d,
      (hwObservable d χ k.val l.val * hwObservable d χ k.val l.val).trace = (d : ℂ) := by
    intro k l
    have h := trace_conjTranspose_hwObservable_mul d hχ k l k l
    simpa [conjTranspose_hwObservable] using h
  rw [blochScalar_def, blochMatrix_apply, B.zero_eq, map_smul, hwMap_apply]
  have h1 :
      (((1 / Real.sqrt d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) *
          (((1 / Real.sqrt d : ℝ) : ℂ) •
            ∑ k : Fin d, ∑ l : Fin d,
              (p k l : ℂ) •
                (hwObservable d χ k.val l.val * 1 * hwObservable d χ k.val l.val))).trace =
        ((∑ k : Fin d, ∑ l : Fin d, p k l : ℝ) : ℂ) := by
    simp only [mul_one, smul_mul_smul, one_mul, Matrix.trace_smul, Matrix.trace_sum, hsq_tr,
      smul_eq_mul]
    have hsc : ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) = 1 / (d : ℂ) := by
      have hr : (1 / Real.sqrt d : ℝ) * (1 / Real.sqrt d : ℝ) = 1 / (d : ℝ) := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hd_pos.le]
      simpa using congrArg Complex.ofReal hr
    rw [hsc, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_ne
    field_simp [hdC]
  rw [h1, Complex.ofReal_re]

private def modNegIdx {d : ℕ} [NeZero d] (a : Fin d) : Fin d :=
  ⟨(d - a.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩

private lemma modNegIdx_involutive {d : ℕ} [NeZero d] (a : Fin d) :
    modNegIdx (modNegIdx a) = a := by
  apply Fin.ext; simp only [modNegIdx]
  by_cases ha : a.val = 0
  · simp [ha]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos d) (Nat.pos_of_ne_zero ha)),
      Nat.sub_sub_self a.isLt.le, Nat.mod_eq_of_lt a.isLt]

private def modNegIdxEquiv (d : ℕ) [NeZero d] : Fin d ≃ Fin d :=
  ⟨modNegIdx, modNegIdx, modNegIdx_involutive, modNegIdx_involutive⟩

private lemma add_modNegIdx_mod {d : ℕ} [NeZero d] (a : Fin d) :
    (a.val + (modNegIdx a).val) % d = 0 := by
  simp only [modNegIdx]
  by_cases ha : a.val = 0
  · simp [ha]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos d) (Nat.pos_of_ne_zero ha)),
      Nat.add_sub_of_le a.isLt.le, Nat.mod_self]

private lemma dvd_modNegIdx_sub_neg {d : ℕ} [NeZero d] (a : Fin d) :
    (d : ℤ) ∣ ((modNegIdx a).val : ℤ) - -(a.val : ℤ) := by
  rcases Nat.dvd_of_mod_eq_zero (add_modNegIdx_mod a) with ⟨q, hq⟩
  have hcast : ((a.val : ℤ) + (modNegIdx a).val) = (d : ℤ) * q := by exact_mod_cast hq
  exact ⟨q, by linarith⟩

/-- Eigenvalue action of a negation-symmetric Heisenberg-Weyl linear map on every Heisenberg-Weyl
observable $Q_{m,n}$ (proof of Corollary 4.1, lines 996–1003 of `arXiv:2506.05097v1`, generalized
to arbitrary dimension $d \ge 1$). -/
theorem hwMap_hwObservable_of_symm (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin d → Fin d → ℝ}
    (hp_symm : ∀ k₁ l₁ k₂ l₂ : Fin d,
      (k₁.val + k₂.val) % d = 0 → (l₁.val + l₂.val) % d = 0 → p k₁ l₁ = p k₂ l₂)
    (m n : ℤ) :
    hwMap d χ p (hwObservable d χ m n) =
      ((∑ k : Fin d, ∑ l : Fin d,
          p k l *
            Real.cos (2 * Real.pi * ((k.val : ℤ) * n - (l.val : ℤ) * m : ℤ) / d) : ℝ) : ℂ) •
        hwObservable d χ m n := by
  set Q := hwObservable d χ m n
  have hrev : hwMap d χ p Q =
      ∑ k : Fin d, ∑ l : Fin d,
        (p k l : ℂ) •
          (hwObservable d χ (modNegIdx k).val (modNegIdx l).val * Q *
            hwObservable d χ (modNegIdx k).val (modNegIdx l).val) := by
    rw [hwMap_apply]
    conv_lhs =>
      rw [← (modNegIdxEquiv d).sum_comp]
      arg 2; ext k; rw [← (modNegIdxEquiv d).sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [modNegIdxEquiv, Equiv.coe_fn_mk]
    rw [← hp_symm k l (modNegIdx k) (modNegIdx l) (add_modNegIdx_mod k) (add_modNegIdx_mod l)]
  have hdouble :
      (2 : ℂ) • hwMap d χ p Q =
        (2 : ℂ) •
          (((∑ k : Fin d, ∑ l : Fin d,
              p k l *
                Real.cos (2 * Real.pi * ((k.val : ℤ) * n - (l.val : ℤ) * m : ℤ) / d) : ℝ) : ℂ) •
            Q) := by
    rw [two_smul]
    conv_lhs => arg 1; rw [hwMap_apply]
    conv_lhs => arg 2; rw [hrev]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ k : Fin d,
        (∑ l : Fin d, (p k l : ℂ) •
            (hwObservable d χ k.val l.val * Q * hwObservable d χ k.val l.val)) +
          (∑ l : Fin d, (p k l : ℂ) •
            (hwObservable d χ (modNegIdx k).val (modNegIdx l).val * Q *
              hwObservable d χ (modNegIdx k).val (modNegIdx l).val)) =
          ∑ l : Fin d,
            ((2 * (p k l *
              Real.cos (2 * Real.pi * ((k.val : ℤ) * n - (l.val : ℤ) * m : ℤ) / d)) : ℝ) : ℂ) •
              Q := by
      intro k
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← smul_add,
        hwObservable_sandwich_congr d χ (dvd_modNegIdx_sub_neg k) (dvd_modNegIdx_sub_neg l) Q,
        ← pairedHWMap_apply, pairedHWMap_hwObservable d hχ k.val l.val m n, smul_smul]
      congr 1
      push_cast
      ring
    simp_rw [hinner, ← Finset.sum_smul]
    rw [smul_smul]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  exact smul_right_injective (Matrix (Fin d) (Fin d) ℂ) two_ne_zero hdouble

/-- Explicit diagonal Bloch matrix formula for a negation-symmetric Heisenberg-Weyl linear map
in the canonical Heisenberg-Weyl orthonormal Hermitian basis. -/
theorem blochMatrix_hwMap_eq_diagonal (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin d → Fin d → ℝ}
    (hp_symm : ∀ k₁ l₁ k₂ l₂ : Fin d,
      (k₁.val + k₂.val) % d = 0 → (l₁.val + l₂.val) % d = 0 → p k₁ l₁ = p k₂ l₂) :
    blochMatrix (hwHermitianONB d hχ) (hwHermitianONB d hχ) (hwMap d χ p) =
      Matrix.diagonal fun α : Fin (d ^ 2) ↦
        ∑ k : Fin d, ∑ l : Fin d,
          p k l *
            Real.cos
              (2 * Real.pi *
                ((k.val : ℤ) * ((hwIndexEquiv d α).2.val : ℤ) -
                  (l.val : ℤ) * ((hwIndexEquiv d α).1.val : ℤ) : ℤ) / d) := by
  let B := hwHermitianONB d hχ
  ext β α
  rw [blochMatrix_apply, Matrix.diagonal_apply]
  set μ : ℝ := ∑ k : Fin d, ∑ l : Fin d,
    p k l * Real.cos (2 * Real.pi *
      ((k.val : ℤ) * ((hwIndexEquiv d α).2.val : ℤ) -
        (l.val : ℤ) * ((hwIndexEquiv d α).1.val : ℤ) : ℤ) / d)
  have heig : hwMap d χ p (B.elem α) = (μ : ℂ) • B.elem α := by
    dsimp only [B]
    rw [hwHermitianONB_elem, map_smul, hwMap_hwObservable_of_symm d hχ hp_symm, smul_comm]
  rw [heig, mul_smul_comm, Matrix.trace_smul, B.trace_mul]
  by_cases hβα : β = α
  · subst hβα
    simp only [↓reduceIte, smul_eq_mul, mul_one, Complex.ofReal_re]
    rfl
  · simp [hβα]

/-- **Corollary 4.1** (lines 988–1004 of `arXiv:2506.05097v1`, generalized from odd $d$ to all
$d \ge 1$): if $p_{k,l} = p_{-k,-l} \pmod d$, the Bloch matrix $R$ of `hwMap d χ p` with respect
to `hwHermitianONB d hχ` is diagonal. -/
theorem isDiag_blochMatrix_hwMap (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin d → Fin d → ℝ}
    (hp_symm : ∀ k₁ l₁ k₂ l₂ : Fin d,
      (k₁.val + k₂.val) % d = 0 → (l₁.val + l₂.val) % d = 0 → p k₁ l₁ = p k₂ l₂) :
    (blochMatrix (hwHermitianONB d hχ) (hwHermitianONB d hχ) (hwMap d χ p)).IsDiag := by
  rw [blochMatrix_hwMap_eq_diagonal d hχ hp_symm]
  exact Matrix.isDiag_diagonal _

/-- Explicit diagonal formula for the traceless Bloch core block $\Delta$ of a negation-symmetric
Heisenberg-Weyl linear map. -/
theorem blochCore_hwMap_eq_diagonal (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    {p : Fin d → Fin d → ℝ}
    (hp_symm : ∀ k₁ l₁ k₂ l₂ : Fin d,
      (k₁.val + k₂.val) % d = 0 → (l₁.val + l₂.val) % d = 0 → p k₁ l₁ = p k₂ l₂) :
    blochCore (hwHermitianONB d hχ) (hwHermitianONB d hχ) (hwMap d χ p) =
      Matrix.diagonal fun α : TracelessIdx d ↦
        ∑ k : Fin d, ∑ l : Fin d,
          p k l *
            Real.cos
              (2 * Real.pi *
                ((k.val : ℤ) * ((hwIndexEquiv d α.1).2.val : ℤ) -
                  (l.val : ℤ) * ((hwIndexEquiv d α.1).1.val : ℤ) : ℤ) / d) := by
  ext β α
  rw [blochCore_apply, blochMatrix_hwMap_eq_diagonal d hχ hp_symm, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  by_cases h : β = α
  · subst h; simp
  · have hval : β.1 ≠ α.1 := fun hv ↦ h (Subtype.ext hv)
    simp [h, hval]

/-! ### Complete positivity characterization of `hwMap` -/

private lemma isCompletelyPositiveMap_krausChannel_local {ι : Type*} [Fintype ι] {d : ℕ}
    (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    Matrix.IsCompletelyPositiveMap (Matrix.krausChannel K) := by
  rw [Matrix.isCompletelyPositiveMap_iff]
  intro m X hX
  let L : ι → Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ := fun r ↦
    Matrix.of fun ai bs ↦ if ai.1 = bs.1 then K r ai.2 bs.2 else 0
  have heq : Matrix.idTensorMap (Fin m) (Matrix.krausChannel K) X =
      ∑ r : ι, L r * X * (L r)ᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.idTensorMap_apply, Matrix.krausChannel_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hleft : ∀ (c : Fin m) (s : Fin d),
        (L r * X) (a, i) (c, s) = ∑ p : Fin d, K r i p * X (a, p) (c, s) := by
      intro c s
      simp only [L, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha'.symm]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hleft, L, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single b]
    · simp [Finset.sum_mul, mul_assoc]
    · intro c _ hc; simp [hc.symm]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  rw [heq]
  exact Matrix.posSemidef_sum _ fun r _ ↦ hX.mul_mul_conjTranspose_same (L r)

private lemma mul_maxEntangledSubmatrix_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (a b i j : Fin d) :
    let W : Matrix (Fin d × Fin d) Unit ℂ :=
      Matrix.of fun pq _ ↦ if pq.1 = pq.2 then 1 else 0
    (A * (W * Wᴴ).submatrix (a, ·) (b, ·) * A) i j = A i a * A b j := by
  intro W
  have hsub : ∀ r s : Fin d,
      (W * Wᴴ).submatrix (a, ·) (b, ·) r s =
        (if a = r then (1 : ℂ) else 0) * (if b = s then 1 else 0) := by
    intro r s
    simp [W, Matrix.mul_apply]
  have hleft : ∀ s : Fin d,
      (A * (W * Wᴴ).submatrix (a, ·) (b, ·)) i s = A i a * (if b = s then 1 else 0) := by
    intro s
    simp only [Matrix.mul_apply, hsub]
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  simp only [Matrix.mul_apply, hleft]
  rw [Finset.sum_eq_single b]
  · simp
  · intro s _ hs; simp [hs.symm]
  · intro hm; exact absurd (Finset.mem_univ b) hm

/-- Exact complete-positivity characterization of Heisenberg-Weyl linear maps: for any $d \ge 1$,
$\chi = (1 \pm i)/2$, and real weights $p : \mathrm{Fin}\,d \to \mathrm{Fin}\,d \to \mathbb{R}$,
`hwMap d χ p` is completely positive if and only if $p_{k,l} \ge 0$ for all $k, l$. -/
theorem isCompletelyPositiveMap_hwMap_iff (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (p : Fin d → Fin d → ℝ) :
    Matrix.IsCompletelyPositiveMap (hwMap d χ p) ↔ ∀ k l : Fin d, 0 ≤ p k l := by
  constructor
  · intro hcp k₀ l₀
    let W : Matrix (Fin d × Fin d) Unit ℂ :=
      Matrix.of fun pq _ ↦ if pq.1 = pq.2 then 1 else 0
    let Ω : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := W * Wᴴ
    have hΩ_psd : Ω.PosSemidef := by
      have h1 : W * (1 : Matrix Unit Unit ℂ) * Wᴴ = Ω := by rw [Matrix.mul_one]
      rw [← h1]
      exact (Matrix.PosSemidef.one : (1 : Matrix Unit Unit ℂ).PosSemidef).mul_mul_conjTranspose_same
        W
    have hC_psd : (Matrix.idTensorMap (Fin d) (hwMap d χ p) Ω).PosSemidef :=
      hcp.isPositiveMap_idTensorMap (Fin d) hΩ_psd
    let Q₀ := hwObservable d χ k₀.val l₀.val
    let v : Fin d × Fin d → ℂ := fun ai ↦ Q₀ ai.2 ai.1
    have hquad_nonneg := hC_psd.re_dotProduct_nonneg v
    have hquad_eq :
        star v ⬝ᵥ (Matrix.idTensorMap (Fin d) (hwMap d χ p) Ω).mulVec v =
          ((p k₀ l₀ * (d : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hentry : ∀ ai bj : Fin d × Fin d,
          Matrix.idTensorMap (Fin d) (hwMap d χ p) Ω ai bj =
            ∑ k : Fin d, ∑ l : Fin d,
              (p k l : ℂ) *
                (hwObservable d χ k.val l.val ai.2 ai.1 *
                  hwObservable d χ k.val l.val bj.1 bj.2) := by
        rintro ⟨a, i⟩ ⟨b, j⟩
        rw [Matrix.idTensorMap_apply, hwMap_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        congr 1
        exact mul_maxEntangledSubmatrix_mul (hwObservable d χ k.val l.val) a b i j
      have hmv : ∀ ai : Fin d × Fin d,
          (Matrix.idTensorMap (Fin d) (hwMap d χ p) Ω).mulVec v ai =
            ∑ k : Fin d, ∑ l : Fin d,
              (p k l : ℂ) * hwObservable d χ k.val l.val ai.2 ai.1 *
                ((hwObservable d χ k.val l.val)ᴴ * Q₀).trace := by
        intro ai
        simp only [Matrix.mulVec, dotProduct, hentry, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have htrR :
            ∑ bj : Fin d × Fin d,
                hwObservable d χ k.val l.val bj.1 bj.2 * v bj =
              ((hwObservable d χ k.val l.val)ᴴ * Q₀).trace := by
          rw [conjTranspose_hwObservable, Fintype.sum_prod_type, Matrix.trace]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [Matrix.mul_apply, v]
        rw [← htrR, Finset.mul_sum]
        exact Finset.sum_congr rfl fun bj _ ↦ by ring
      simp only [dotProduct, hmv, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum_k :
          (∑ k : Fin d, ∑ ai : Fin d × Fin d, ∑ l : Fin d,
              star (v ai) *
                ((p k l : ℂ) * hwObservable d χ k.val l.val ai.2 ai.1 *
                  ((hwObservable d χ k.val l.val)ᴴ * Q₀).trace)) =
            ∑ k : Fin d, ∑ l : Fin d,
              (p k l : ℂ) *
                (Q₀ᴴ * hwObservable d χ k.val l.val).trace *
                ((hwObservable d χ k.val l.val)ᴴ * Q₀).trace := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have htrL :
            ∑ ai : Fin d × Fin d,
                star (v ai) * hwObservable d χ k.val l.val ai.2 ai.1 =
              (Q₀ᴴ * hwObservable d χ k.val l.val).trace := by
          rw [Fintype.sum_prod_type, Matrix.trace]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, v]
        calc
          ∑ ai : Fin d × Fin d,
              star (v ai) *
                ((p k l : ℂ) * hwObservable d χ k.val l.val ai.2 ai.1 *
                  ((hwObservable d χ k.val l.val)ᴴ * Q₀).trace) =
              (p k l : ℂ) *
                (∑ ai : Fin d × Fin d, star (v ai) * hwObservable d χ k.val l.val ai.2 ai.1) *
                ((hwObservable d χ k.val l.val)ᴴ * Q₀).trace := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun ai _ ↦ by ring
          _ = _ := by rw [htrL]
      rw [hsum_k]
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single l₀]
        · dsimp only [Q₀]
          rw [trace_conjTranspose_hwObservable_mul d hχ k₀ l₀ k₀ l₀]
          simp only [and_self, ↓reduceIte]
          push_cast
          ring
        · intro l _ hl
          dsimp only [Q₀]
          rw [trace_conjTranspose_hwObservable_mul d hχ k₀ l₀ k₀ l]
          simp [hl.symm]
        · intro hm; exact absurd (Finset.mem_univ l₀) hm
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        dsimp only [Q₀]
        rw [trace_conjTranspose_hwObservable_mul d hχ k₀ l₀ k l]
        simp [hk.symm]
      · intro hm; exact absurd (Finset.mem_univ k₀) hm
    rw [hquad_eq] at hquad_nonneg
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hquad_nonneg
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      positivity
    nlinarith
  · intro hp
    let K : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ := fun kl ↦
      (Real.sqrt (p kl.1 kl.2) : ℂ) • hwObservable d χ kl.1.val kl.2.val
    have heq : hwMap d χ p = Matrix.krausChannel K := by
      ext1 Y
      rw [hwMap_apply, Matrix.krausChannel_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        conjTranspose_hwObservable, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hp k l)]
    rw [heq]
    exact isCompletelyPositiveMap_krausChannel_local K

end Papers.arxiv_2506_05097
