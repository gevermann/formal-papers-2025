module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.Applications
public import Papers.arxiv_2506_07952.DiscreteConvexity
public import Papers.arxiv_2506_07952.NonDCDomains
public import Papers.arxiv_2506_07952.Reductions

import Mathlib.Tactic.FinCases

/-!
# Discrete DC Representability and Quadratic $L^\natural - L^\natural$ Split (`arXiv:2506.07952`)

Maehara–Murota discrete DC representability (`corr:DiscreteDCDSEquiv`), quadratic
$L^\natural - L^\natural$ decompositions (`ex:quadraticL-LDecomposition`) over `ℝ` and `ℤ` reusing
`QNeg`/`QPos`, witness for the printed outer-minus sign discrepancy, and non-$L^\natural$- and
non-$M^\natural$-convexity of `‖x‖_q^q` (`0 ≤ q < 1`) from George Orfanides, Tim Hoheisel, and Marwa
El Halabi, *Discrete and Continuous Difference of Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **Maehara–Murota representability**: `Papers.arxiv_2506_07952.corr_discreteDCDSEquiv`.
- **Quadratic $L^\natural - L^\natural$ decomposition**: `Papers.arxiv_2506_07952.quadDiag`,
  `Papers.arxiv_2506_07952.quadDiag_def`, `Papers.arxiv_2506_07952.quadNegInt`,
  `Papers.arxiv_2506_07952.quadNegInt_def`, `Papers.arxiv_2506_07952.quadPosInt`,
  `Papers.arxiv_2506_07952.quadPosInt_def`, `Papers.arxiv_2506_07952.quadDiagInt`,
  `Papers.arxiv_2506_07952.quadDiagInt_def`,
  `Papers.arxiv_2506_07952.ex_quadraticLNaturalDecomp`,
  `Papers.arxiv_2506_07952.ex_quadraticLNaturalDecomp_int`,
  `Papers.arxiv_2506_07952.ex_quadraticLNaturalDecomp_broken_counterexample`.
- **Non-discrete-convexity of `‖x‖_q^q`**:
  `Papers.arxiv_2506_07952.not_isLNaturalConvex_lqNormPow`,
  `Papers.arxiv_2506_07952.not_isMNaturalConvex_lqNormPow`.

## Source correspondence

- `appendix-classesRelations.tex` (lines 73–158): all declarations.

## Formalization Notes

- `appendix-classesRelations.tex:99-101`: prints
  `H(x) = -xᵀ(-Q⁺ + D)x` with an extra outer minus sign relative to `F = G - H` and
  `L^\natural`-convexity of `H` (used without the outer minus sign in the proof at line 122);
  see `ex_quadraticLNaturalDecomp` and `ex_quadraticLNaturalDecomp_broken_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

open scoped Matrix

section MaeharaMurotaAndQuadratic

private lemma scalar_sq_mid_gap (a b : ℤ) :
    0 ≤ a ^ 2 + b ^ 2 - ((a + b) / 2) ^ 2 - ((a + b + 1) / 2) ^ 2 ∧
    (2 ≤ |a - b| → 2 ≤ a ^ 2 + b ^ 2 - ((a + b) / 2) ^ 2 - ((a + b + 1) / 2) ^ 2) := by
  let u : ℤ := (a + b) / 2; let v : ℤ := (a + b + 1) / 2
  have huv : u + v = a + b := by dsimp only [u, v]; omega
  rcases (by dsimp only [u, v]; omega : v = u ∨ v = u + 1) with hv | hv
  · have ha : a = 2 * u - b := by linarith
    rw [show a ^ 2 + b ^ 2 - u ^ 2 - v ^ 2 = 2 * (u - b) ^ 2 by rw [ha, hv]; ring]
    refine ⟨by positivity, fun h2 ↦ ?_⟩
    have hdiff : a - b = 2 * (u - b) := by rw [ha]; ring
    have hne : u - b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hdiff; rw [hdiff] at h2; norm_num at h2
    have hsq1 : 1 ≤ (u - b) ^ 2 := by rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    linarith
  · have ha : a = 2 * u + 1 - b := by linarith
    rw [show a ^ 2 + b ^ 2 - u ^ 2 - v ^ 2 = 2 * (u - b) * (u - b + 1) by rw [ha, hv]; ring]
    have hnn : 0 ≤ (u - b) * (u - b + 1) := by rcases le_or_gt 0 (u - b) with h | h <;> nlinarith
    refine ⟨by linarith, fun h2 ↦ ?_⟩
    have hdiff : a - b = 2 * (u - b) + 1 := by rw [ha]; ring
    have hne0 : u - b ≠ 0 := fun h ↦ by rw [h] at hdiff; rw [hdiff] at h2; norm_num at h2
    have hne1 : u - b ≠ -1 := fun h ↦ by rw [h] at hdiff; rw [hdiff] at h2; norm_num at h2
    have hge1 : 1 ≤ (u - b) * (u - b + 1) := by
      rcases lt_or_gt_of_ne hne0 with h | h
      · have : u - b ≤ -2 := by omega
        nlinarith
      · nlinarith
    linarith

private lemma pair_diff_sq_mid_gap (x₁ x₂ y₁ y₂ : ℤ) :
    0 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - ((x₁ + y₁) / 2 - (x₂ + y₂) / 2) ^ 2 -
      ((x₁ + y₁ + 1) / 2 - (x₂ + y₂ + 1) / 2) ^ 2 ∧
    (((x₁ - y₁ = 1 ∧ x₂ - y₂ = -1) ∨ (x₁ - y₁ = -1 ∧ x₂ - y₂ = 1)) →
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - ((x₁ + y₁) / 2 - (x₂ + y₂) / 2) ^ 2 -
        ((x₁ + y₁ + 1) / 2 - (x₂ + y₂ + 1) / 2) ^ 2 = 2) := by
  let u₁ := (x₁ + y₁) / 2; let v₁ := (x₁ + y₁ + 1) / 2
  let u₂ := (x₂ + y₂) / 2; let v₂ := (x₂ + y₂ + 1) / 2
  have hr1 : v₁ = u₁ ∨ v₁ = u₁ + 1 := by dsimp only [u₁, v₁]; omega
  have hr2 : v₂ = u₂ ∨ v₂ = u₂ + 1 := by dsimp only [u₂, v₂]; omega
  have hx1 : x₁ = u₁ + v₁ - y₁ := by dsimp only [u₁, v₁]; omega
  have hx2 : x₂ = u₂ + v₂ - y₂ := by dsimp only [u₂, v₂]; omega
  let k : ℤ := (u₁ - y₁) - (u₂ - y₂)
  constructor
  · rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
    · rw [show (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - (u₁ - u₂) ^ 2 - (v₁ - v₂) ^ 2 = 2 * k ^ 2 by
        rw [hx1, hx2, h1, h2]; dsimp only [k]; ring]; positivity
    · rw [show (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - (u₁ - u₂) ^ 2 - (v₁ - v₂) ^ 2 =
        2 * k * (k - 1) by rw [hx1, hx2, h1, h2]; dsimp only [k]; ring]
      rcases le_or_gt k 0 with hk | hk <;> nlinarith
    · rw [show (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - (u₁ - u₂) ^ 2 - (v₁ - v₂) ^ 2 =
        2 * k * (k + 1) by rw [hx1, hx2, h1, h2]; dsimp only [k]; ring]
      rcases le_or_gt 0 k with hk | hk <;> nlinarith
    · rw [show (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 - (u₁ - u₂) ^ 2 - (v₁ - v₂) ^ 2 = 2 * k ^ 2 by
        rw [hx1, hx2, h1, h2]; dsimp only [k]; ring]; positivity
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hu1 : u₁ = y₁ := by dsimp only [u₁]; omega
      have hv1 : v₁ = y₁ + 1 := by dsimp only [v₁]; omega
      have hu2 : u₂ = y₂ - 1 := by dsimp only [u₂]; omega
      have hv2 : v₂ = y₂ := by dsimp only [v₂]; omega
      dsimp only [u₁, v₁, u₂, v₂] at hu1 hv1 hu2 hv2 ⊢
      rw [hu1, hv1, hu2, hv2, show x₁ = y₁ + 1 by omega, show x₂ = y₂ - 1 by omega]; ring
    · have hu1 : u₁ = y₁ - 1 := by dsimp only [u₁]; omega
      have hv1 : v₁ = y₁ := by dsimp only [v₁]; omega
      have hu2 : u₂ = y₂ := by dsimp only [u₂]; omega
      have hv2 : v₂ = y₂ + 1 := by dsimp only [v₂]; omega
      dsimp only [u₁, v₁, u₂, v₂] at hu1 hv1 hu2 hv2 ⊢
      rw [hu1, hv1, hu2, hv2, show x₁ = y₁ - 1 by omega, show x₂ = y₂ + 1 by omega]; ring

private noncomputable def maeharaPenalty {n : ℕ} (z : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, z i ^ 2 + ∑ i : Fin n, ∑ j : Fin n, (z i - z j) ^ 2

private lemma maeharaPenalty_gap {n : ℕ} (x y : Fin n → ℤ) :
    let u := intMidFloor x y
    let v := intMidCeil x y
    0 ≤ maeharaPenalty x + maeharaPenalty y - maeharaPenalty u - maeharaPenalty v ∧
    ((¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)) →
      2 ≤ maeharaPenalty x + maeharaPenalty y - maeharaPenalty u - maeharaPenalty v) := by
  intro u v
  let diagGap : Fin n → ℤ := fun i ↦ x i ^ 2 + y i ^ 2 - u i ^ 2 - v i ^ 2
  let offGap : Fin n → Fin n → ℤ := fun i j ↦
    (x i - x j) ^ 2 + (y i - y j) ^ 2 - (u i - u j) ^ 2 - (v i - v j) ^ 2
  have hdiag_nn (i : Fin n) : 0 ≤ diagGap i := (scalar_sq_mid_gap (x i) (y i)).1
  have hoff_nn (i j : Fin n) : 0 ≤ offGap i j := (pair_diff_sq_mid_gap (x i) (x j) (y i) (y j)).1
  have hgap_eq : maeharaPenalty x + maeharaPenalty y - maeharaPenalty u - maeharaPenalty v =
      ∑ i : Fin n, diagGap i + ∑ i : Fin n, ∑ j : Fin n, offGap i j := by
    simp only [maeharaPenalty, diagGap, offGap, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hnn : 0 ≤ ∑ i : Fin n, diagGap i + ∑ i : Fin n, ∑ j : Fin n, offGap i j :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hdiag_nn i)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hoff_nn i j)
  refine ⟨hgap_eq ▸ hnn, fun hne ↦ ?_⟩; rw [hgap_eq]
  by_cases hbig : ∃ i : Fin n, 2 ≤ |x i - y i|
  · obtain ⟨i₀, hi₀⟩ := hbig
    have hsum1 : 2 ≤ ∑ i : Fin n, diagGap i := le_trans ((scalar_sq_mid_gap (x i₀) (y i₀)).2 hi₀)
      (Finset.single_le_sum (fun i _ ↦ hdiag_nn i) (Finset.mem_univ i₀))
    have hsum2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, offGap i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hoff_nn i j
    linarith
  · push Not at hbig
    have hsmall (i : Fin n) : -1 ≤ x i - y i ∧ x i - y i ≤ 1 :=
      (abs_lt.1 (hbig i)).imp (fun h ↦ by omega) (fun h ↦ by omega)
    have hex1 : ∃ i : Fin n, x i - y i = 1 := by
      by_contra hno; push Not at hno
      refine hne.1 ⟨by ext i; have := hsmall i; have := hno i; simp [u]; omega,
        by ext i; have := hsmall i; have := hno i; simp [v]; omega⟩
    have hexm1 : ∃ j : Fin n, x j - y j = -1 := by
      by_contra hno; push Not at hno
      refine hne.2 ⟨by ext i; have := hsmall i; have := hno i; simp [u]; omega,
        by ext i; have := hsmall i; have := hno i; simp [v]; omega⟩
    obtain ⟨i₀, hi₀⟩ := hex1; obtain ⟨j₀, hj₀⟩ := hexm1
    have hpair : offGap i₀ j₀ = 2 :=
      (pair_diff_sq_mid_gap (x i₀) (x j₀) (y i₀) (y j₀)).2 (Or.inl ⟨hi₀, hj₀⟩)
    have hsum1 : 0 ≤ ∑ i : Fin n, diagGap i := Finset.sum_nonneg fun i _ ↦ hdiag_nn i
    have hin : offGap i₀ j₀ ≤ ∑ j : Fin n, offGap i₀ j :=
      Finset.single_le_sum (fun j _ ↦ hoff_nn i₀ j) (Finset.mem_univ j₀)
    have hout : ∑ j : Fin n, offGap i₀ j ≤ ∑ i : Fin n, ∑ j : Fin n, offGap i j :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hoff_nn i j)
        (Finset.mem_univ i₀)
    linarith

/-- **Maehara–Murota discrete DC representation (`corr:DiscreteDCDSEquiv`)**: for any finite
nonempty subsets `X i ⊂ ℝ` and integer-valued function `F : (Fin n → ℝ) → ℤ`, letting
`m = (canonicalBoxOrderIso X _).toEquiv`, there exist `L^\natural`-convex integer functions
`G', H' : (Fin n → ℤ) → ℤ` whose difference `F' z = G' z - H' z` equals `F (m z)` on the box
`∏ i, [0, |X i|)` and `0` outside. -/
theorem corr_discreteDCDSEquiv {n : ℕ} (X : Fin n → Set ℝ)
    (hX : ∀ i, (X i).Finite ∧ (X i).Nonempty) (F : (Fin n → ℝ) → ℤ) :
    let m : (∀ i, Fin (X i).ncard) ≃ Set.univ.pi X :=
      (canonicalBoxOrderIso X (fun i ↦ (hX i).1)).toEquiv
    ∃ G' H' : (Fin n → ℤ) → ℤ,
      IsLNaturalConvex (fun z ↦ ((G' z : ℝ) : EReal)) ∧
      IsLNaturalConvex (fun z ↦ ((H' z : ℝ) : EReal)) ∧
      (∀ (z : Fin n → ℤ) (hz : ∀ i, 0 ≤ z i ∧ z i < ((X i).ncard : ℤ)),
        G' z - H' z = F (m (fun i ↦ ⟨(z i).toNat, by have := hz i; omega⟩))) ∧
      (∀ z : Fin n → ℤ, (¬ ∀ i, 0 ≤ z i ∧ z i < ((X i).ncard : ℤ)) → G' z - H' z = 0) := by
  classical
  intro m
  let F' : (Fin n → ℤ) → ℤ := fun z ↦
    if hz : ∀ i, 0 ≤ z i ∧ z i < ((X i).ncard : ℤ) then
      F (m fun i ↦ ⟨(z i).toNat, by have := hz i; omega⟩)
    else 0
  let M : ℤ := ∑ a : (∀ i, Fin (X i).ncard), |F (m a)|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hF'_bd (z : Fin n → ℤ) : |F' z| ≤ M := by
    dsimp only [F']; split_ifs with hz
    · exact Finset.single_le_sum (s := Finset.univ)
        (f := fun a : (∀ i, Fin (X i).ncard) ↦ |F (m a)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    · simpa only [abs_zero] using hM_nn
  let G' : (Fin n → ℤ) → ℤ := fun z ↦ F' z + (2 * M) * maeharaPenalty z
  let H' : (Fin n → ℤ) → ℤ := fun z ↦ (2 * M) * maeharaPenalty z
  refine ⟨G', H', ?_, ?_, fun z hz ↦ by simp [G', H', F', hz],
    fun z hz ↦ by simp [G', H', F', hz]⟩
  · rw [isLNaturalConvex_iff]; intro x y; let u := intMidFloor x y; let v := intMidCeil x y
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_cast
    change G' u + G' v ≤ G' x + G' y
    obtain ⟨_, hgap2⟩ := maeharaPenalty_gap x y
    by_cases heq1 : u = x ∧ v = y
    · rw [heq1.1, heq1.2]
    by_cases heq2 : u = y ∧ v = x
    · rw [heq2.1, heq2.2, add_comm]
    have h2 := hgap2 ⟨heq1, heq2⟩
    have hx := abs_le.1 (hF'_bd x); have hy := abs_le.1 (hF'_bd y)
    have hu := abs_le.1 (hF'_bd u); have hv := abs_le.1 (hF'_bd v)
    have hP_bd : 4 * M ≤ (2 * M) *
        (maeharaPenalty x + maeharaPenalty y - maeharaPenalty u - maeharaPenalty v) := by nlinarith
    dsimp only [G']; linarith
  · rw [isLNaturalConvex_iff]; intro x y
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_cast
    have hgap0 := (maeharaPenalty_gap x y).1; dsimp only [H']; nlinarith

/-- Diagonal shift vector `D` dominating row and column sums of `-Q⁻` and `Q⁺`. -/
def quadDiag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ max (max (-∑ j, QNeg Q i j) (-∑ j, QNeg Q j i))
    (max (∑ j, QPos Q i j) (∑ j, QPos Q j i))

/-- Definitional unfolding of `Papers.arxiv_2506_07952.quadDiag`. -/
theorem quadDiag_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadDiag Q i = max (max (-∑ j, QNeg Q i j) (-∑ j, QNeg Q j i))
      (max (∑ j, QPos Q i j) (∑ j, QPos Q j i)) := rfl

/-- Entrywise negative part `min (Q i j) 0` of an integer matrix `Q`. -/
def quadNegInt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ min (Q i j) 0

/-- Entrywise positive part `max (Q i j) 0` of an integer matrix `Q`. -/
def quadPosInt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ max (Q i j) 0

/-- Definitional unfolding of `Papers.arxiv_2506_07952.quadNegInt`. -/
theorem quadNegInt_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    quadNegInt Q i j = min (Q i j) 0 := rfl

/-- Definitional unfolding of `Papers.arxiv_2506_07952.quadPosInt`. -/
theorem quadPosInt_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    quadPosInt Q i j = max (Q i j) 0 := rfl

/-- Diagonal shift vector `D` over `ℤ` dominating row and column sums of `-Q⁻` and `Q⁺`. -/
def quadDiagInt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Fin n → ℤ :=
  fun i ↦ max (max (-∑ j, quadNegInt Q i j) (-∑ j, quadNegInt Q j i))
    (max (∑ j, quadPosInt Q i j) (∑ j, quadPosInt Q j i))

/-- Definitional unfolding of `Papers.arxiv_2506_07952.quadDiagInt`. -/
theorem quadDiagInt_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    quadDiagInt Q i = max (max (-∑ j, quadNegInt Q i j) (-∑ j, quadNegInt Q j i))
      (max (∑ j, quadPosInt Q i j) (∑ j, quadPosInt Q j i)) := rfl

private lemma quadForm_isLNaturalConvex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j : Fin n, i ≠ j → A i j ≤ 0)
    (hdiag : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, (A i j + A j i)) :
    IsLNaturalConvex
      (fun x : Fin n → ℤ ↦ (((fun i ↦ (x i : ℝ)) ⬝ᵥ (A *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : EReal)) := by
  let B : Fin n → Fin n → ℝ := fun i j ↦ A i j + A j i
  have hB_symm (i j : Fin n) : B i j = B j i := by simp only [B, add_comm]
  have hc_nn (i j : Fin n) (hij : i ≠ j) : 0 ≤ -B i j := by
    have := hoff i j hij; have := hoff j i hij.symm; dsimp only [B]; linarith
  let d : Fin n → ℝ := fun i ↦ ∑ j : Fin n, B i j
  let qf : (Fin n → ℤ) → ℝ := fun z ↦ (fun i ↦ (z i : ℝ)) ⬝ᵥ (A *ᵥ fun i ↦ (z i : ℝ))
  have h4qf (z : Fin n → ℤ) :
      4 * qf z = 2 * ∑ i : Fin n, d i * (z i : ℝ) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, (-B i j) * ((z i : ℝ) - (z j : ℝ)) ^ 2 := by
    let r : Fin n → ℝ := fun i ↦ (z i : ℝ)
    have hqf_sum : 2 * qf z = ∑ i : Fin n, ∑ j : Fin n, B i j * r i * r j := by
      simp only [qf, dotProduct, Matrix.mulVec, r, B]
      have hid1 : ∑ i : Fin n, r i * ∑ j : Fin n, A i j * r j =
          ∑ i : Fin n, ∑ j : Fin n, A i j * r i * r j := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hid2 : ∑ i : Fin n, ∑ j : Fin n, A j i * r i * r j =
          ∑ i : Fin n, ∑ j : Fin n, A i j * r i * r j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hid1, two_mul]; conv_lhs => rhs; rw [← hid2]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (-B i j) * (r i - r j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (-B i j * r i ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, (-B i j * r j ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, (2 * B i j * r i * r j) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (-B i j * r i ^ 2) = -∑ i : Fin n, d i * r i ^ 2 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_mul]; simp only [d, Finset.sum_neg_distrib]; ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, (-B i j * r j ^ 2) = -∑ i : Fin n, d i * r i ^ 2 := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul]; simp only [d, Finset.sum_neg_distrib]
        rw [Finset.sum_congr rfl fun i _ ↦ hB_symm i j]; ring
    have h3 : ∑ i : Fin n, ∑ j : Fin n, (2 * B i j * r i * r j) = 4 * qf z := by
      rw [show 4 * qf z = 2 * (2 * qf z) by ring, hqf_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, h1, h2, h3]; ring
  rw [isLNaturalConvex_iff]; intro x y; let u := intMidFloor x y; let v := intMidCeil x y
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change qf u + qf v ≤ qf x + qf y
  suffices h4 : 0 ≤ 4 * qf x + 4 * qf y - 4 * qf u - 4 * qf v by linarith
  rw [h4qf x, h4qf y, h4qf u, h4qf v]
  have hd_term : 0 ≤ 2 * ∑ i : Fin n,
      d i * ((x i : ℝ) ^ 2 + (y i : ℝ) ^ 2 - (u i : ℝ) ^ 2 - (v i : ℝ) ^ 2) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdiag i) ?_)
    have hg : (0 : ℝ) ≤ ((x i ^ 2 + y i ^ 2 - u i ^ 2 - v i ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast (scalar_sq_mid_gap (x i) (y i)).1
    push_cast at hg; exact hg
  have ho_term : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (-B i j) * (((x i : ℝ) - (x j : ℝ)) ^ 2 +
      ((y i : ℝ) - (y j : ℝ)) ^ 2 - ((u i : ℝ) - (u j : ℝ)) ^ 2 -
      ((v i : ℝ) - (v j : ℝ)) ^ 2) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    · refine mul_nonneg (hc_nn i j hij) ?_
      have hg : (0 : ℝ) ≤ (((x i - x j) ^ 2 + (y i - y j) ^ 2 - (u i - u j) ^ 2 -
          (v i - v j) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast (pair_diff_sq_mid_gap (x i) (x j) (y i) (y j)).1
      push_cast at hg; exact hg
  have hid :
      (2 * ∑ i : Fin n, d i * (x i : ℝ) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, (-B i j) * ((x i : ℝ) - (x j : ℝ)) ^ 2) +
      (2 * ∑ i : Fin n, d i * (y i : ℝ) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, (-B i j) * ((y i : ℝ) - (y j : ℝ)) ^ 2) -
      (2 * ∑ i : Fin n, d i * (u i : ℝ) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, (-B i j) * ((u i : ℝ) - (u j : ℝ)) ^ 2) -
      (2 * ∑ i : Fin n, d i * (v i : ℝ) ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, (-B i j) * ((v i : ℝ) - (v j : ℝ)) ^ 2) =
      2 * ∑ i : Fin n, d i * ((x i : ℝ) ^ 2 + (y i : ℝ) ^ 2 - (u i : ℝ) ^ 2 - (v i : ℝ) ^ 2) +
      ∑ i : Fin n, ∑ j : Fin n, (-B i j) * (((x i : ℝ) - (x j : ℝ)) ^ 2 +
        ((y i : ℝ) - (y j : ℝ)) ^ 2 - ((u i : ℝ) - (u j : ℝ)) ^ 2 -
        ((v i : ℝ) - (v j : ℝ)) ^ 2) := by
    simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  linarith

/-- **Repaired quadratic `L^\natural - L^\natural` decomposition (`ex:quadraticL-LDecomposition`)**:
for any `Q : Matrix (Fin n) (Fin n) ℝ`, both `G(x) = xᵀ (Q⁻ + D) x` and `H(x) = +xᵀ (-Q⁺ + D) x`
are `L^\natural`-convex on `ℤⁿ`, and `xᵀ Q x = G(x) - H(x)` for all `x ∈ ℤⁿ`. -/
theorem ex_quadraticLNaturalDecomp {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    let G : (Fin n → ℤ) → ℝ := fun x ↦
      (fun i ↦ (x i : ℝ)) ⬝ᵥ ((QNeg Q + Matrix.diagonal (quadDiag Q)) *ᵥ fun i ↦ (x i : ℝ))
    let H : (Fin n → ℤ) → ℝ := fun x ↦
      (fun i ↦ (x i : ℝ)) ⬝ᵥ ((-QPos Q + Matrix.diagonal (quadDiag Q)) *ᵥ fun i ↦ (x i : ℝ))
    IsLNaturalConvex (fun x ↦ (G x : EReal)) ∧ IsLNaturalConvex (fun x ↦ (H x : EReal)) ∧
    ∀ x : Fin n → ℤ, (fun i ↦ (x i : ℝ)) ⬝ᵥ (Q *ᵥ fun i ↦ (x i : ℝ)) = G x - H x := by
  intro G H; refine ⟨?_, ?_, ?_⟩
  · refine quadForm_isLNaturalConvex (QNeg Q + Matrix.diagonal (quadDiag Q)) ?_ ?_
    · intro i j hij
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero, QNeg_apply]
      exact min_le_right _ _
    · intro i
      have h1 : -∑ j, QNeg Q i j ≤ quadDiag Q i :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : -∑ j, QNeg Q j i ≤ quadDiag Q i :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      simp only [Matrix.add_apply, Finset.sum_add_distrib, Matrix.diagonal_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      linarith
  · refine quadForm_isLNaturalConvex (-QPos Q + Matrix.diagonal (quadDiag Q)) ?_ ?_
    · intro i j hij
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_ne _ hij, add_zero,
        QPos_apply, neg_nonpos]
      exact le_max_right _ _
    · intro i
      have h1 : ∑ j, QPos Q i j ≤ quadDiag Q i :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : ∑ j, QPos Q j i ≤ quadDiag Q i :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      simp only [Matrix.add_apply, Matrix.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      linarith
  · intro x
    have hQ : Q = (QNeg Q + Matrix.diagonal (quadDiag Q)) -
        (-QPos Q + Matrix.diagonal (quadDiag Q)) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, QNeg_apply,
        QPos_apply]
      linarith [min_add_max (Q i j) 0]
    dsimp only [G, H]; rw [← dotProduct_sub, ← Matrix.sub_mulVec, ← hQ]

/-- Integer specialization of `ex_quadraticLNaturalDecomp` for `Q : Matrix (Fin n) (Fin n) ℤ`. -/
theorem ex_quadraticLNaturalDecomp_int {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) :
    let G : (Fin n → ℤ) → ℤ := fun x ↦ x ⬝ᵥ ((quadNegInt Q + Matrix.diagonal (quadDiagInt Q)) *ᵥ x)
    let H : (Fin n → ℤ) → ℤ := fun x ↦ x ⬝ᵥ ((-quadPosInt Q + Matrix.diagonal (quadDiagInt Q)) *ᵥ x)
    IsLNaturalConvex (fun x ↦ ((G x : ℝ) : EReal)) ∧
    IsLNaturalConvex (fun x ↦ ((H x : ℝ) : EReal)) ∧
    ∀ x : Fin n → ℤ, x ⬝ᵥ (Q *ᵥ x) = G x - H x := by
  intro G H; let Qr : Matrix (Fin n) (Fin n) ℝ := Q.map Int.cast
  have hneg : QNeg Qr = (quadNegInt Q).map Int.cast := by
    ext i j; simp [QNeg_apply, quadNegInt_def, Qr, Int.cast_min]
  have hpos : QPos Qr = (quadPosInt Q).map Int.cast := by
    ext i j; simp [QPos_apply, quadPosInt_def, Qr, Int.cast_max]
  have hdiag : quadDiag Qr = fun i ↦ (quadDiagInt Q i : ℝ) := by
    ext i; simp only [quadDiag_def, quadDiagInt_def, hneg, hpos, Matrix.map_apply, Int.cast_max,
      Int.cast_neg, Int.cast_sum]
  have hG (x : Fin n → ℤ) :
      (fun i ↦ (x i : ℝ)) ⬝ᵥ ((QNeg Qr + Matrix.diagonal (quadDiag Qr)) *ᵥ fun i ↦ (x i : ℝ)) =
        (G x : ℝ) := by
    simp only [G, hneg, hdiag, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Int.cast_sum, Int.cast_mul, Int.cast_add]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs <;> simp
  have hH (x : Fin n → ℤ) :
      (fun i ↦ (x i : ℝ)) ⬝ᵥ ((-QPos Qr + Matrix.diagonal (quadDiag Qr)) *ᵥ fun i ↦ (x i : ℝ)) =
        (H x : ℝ) := by
    simp only [H, hpos, hdiag, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.neg_apply,
      Matrix.map_apply, Matrix.diagonal_apply, Int.cast_sum, Int.cast_mul, Int.cast_add,
      Int.cast_neg]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs <;> simp
  have hF (x : Fin n → ℤ) :
      (fun i ↦ (x i : ℝ)) ⬝ᵥ (Qr *ᵥ fun i ↦ (x i : ℝ)) = ((x ⬝ᵥ (Q *ᵥ x) : ℤ) : ℝ) := by
    simp [Qr, dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
  obtain ⟨hGL, hHL, hEq⟩ := ex_quadraticLNaturalDecomp Qr
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [isLNaturalConvex_iff] at hGL ⊢; intro x y; simpa only [hG] using hGL x y
  · rw [isLNaturalConvex_iff] at hHL ⊢; intro x y; simpa only [hH] using hHL x y
  · have hx := hEq x; dsimp only at hx; rw [hF, hG, hH, ← Int.cast_sub, Int.cast_inj] at hx
    exact hx

/-- Counterexample witnessing `appendix-classesRelations.tex:99-101`
(`ex:quadraticL-LDecomposition`): on `n = 2` with `Q_{ij} = 1_{i ≠ j}`, the printed formula
`H_bad(x) = -xᵀ(-Q⁺ + D)x` (with an extra outer minus sign) fails both `F = G - H_bad` at `(1, 0)`
and `L^\natural`-convexity of `H_bad`. -/
theorem ex_quadraticLNaturalDecomp_broken_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let F : (Fin 2 → ℤ) → ℝ := fun x ↦ (fun i ↦ (x i : ℝ)) ⬝ᵥ (Q *ᵥ fun i ↦ (x i : ℝ))
    let G : (Fin 2 → ℤ) → ℝ := fun x ↦
      (fun i ↦ (x i : ℝ)) ⬝ᵥ ((QNeg Q + Matrix.diagonal (quadDiag Q)) *ᵥ fun i ↦ (x i : ℝ))
    let H_bad : (Fin 2 → ℤ) → ℝ := fun x ↦ -((fun i ↦ (x i : ℝ)) ⬝ᵥ
      ((-QPos Q + Matrix.diagonal (quadDiag Q)) *ᵥ fun i ↦ (x i : ℝ)))
    let x₀ : Fin 2 → ℤ := Pi.single 0 1
    G x₀ - H_bad x₀ ≠ F x₀ ∧ ¬ IsLNaturalConvex (fun x ↦ (H_bad x : EReal)) := by
  intro Q F G H_bad x₀
  have hQneg : QNeg Q = 0 := by
    ext i j; simp only [QNeg_apply, Q, Matrix.of_apply, Matrix.zero_apply]; split_ifs <;> norm_num
  have hQpos : QPos Q = Q := by
    ext i j; simp only [QPos_apply, Q, Matrix.of_apply]; split_ifs <;> norm_num
  have hD (i : Fin 2) : quadDiag Q i = 1 := by
    rw [quadDiag_def, hQneg, hQpos]; fin_cases i <;> simp [Q, Fin.sum_univ_two]
  have hH_val (a : ℤ) : H_bad (Pi.single 0 a) = -((a : ℝ) ^ 2) := by
    simp only [H_bad, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.neg_apply, hQpos,
      Matrix.diagonal_apply, Fin.sum_univ_two, hD, Q, Matrix.of_apply]
    simp [Fin.isValue]; ring
  refine ⟨?_, fun hL ↦ ?_⟩
  · have hF0 : F x₀ = 0 := by simp [F, x₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q]
    have hG0 : G x₀ = 1 := by simp [G, x₀, hQneg, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hD]
    have hH0 : H_bad x₀ = -1 := by simpa [x₀] using hH_val 1
    rw [hF0, hG0, hH0]; norm_num
  · have h02 := (isLNaturalConvex_iff _).mp hL (Pi.single 0 0) (Pi.single 0 2)
    have hfl : intMidFloor (Pi.single (0 : Fin 2) (0 : ℤ)) (Pi.single 0 2) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [intMidFloor_apply]
    have hcl : intMidCeil (Pi.single (0 : Fin 2) (0 : ℤ)) (Pi.single 0 2) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [intMidCeil_apply]
    rw [hfl, hcl, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      hH_val 0, hH_val 2, hH_val 1] at h02
    norm_num at h02

private lemma lqNormPow_single_int_lt_two {n : ℕ} [NeZero n] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    let e1 : Fin n → ℤ := Pi.single 0 1
    let e2 : Fin n → ℤ := Pi.single 0 2
    lqNormPow q (fun i ↦ (e2 i : ℝ)) + lqNormPow q (fun i ↦ (((0 : Fin n → ℤ) i : ℤ) : ℝ)) <
      lqNormPow q (fun i ↦ (e1 i : ℝ)) + lqNormPow q (fun i ↦ (e1 i : ℝ)) := by
  intro e1 e2
  have hcast (a : ℤ) :
      (fun i : Fin n ↦ ((Pi.single (M := fun _ ↦ ℤ) 0 a i : ℤ) : ℝ)) = Pi.single 0 (a : ℝ) := by
    ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [Pi.single_eq_of_ne, *]
  have hy0 : lqNormPow q (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℤ) : ℝ)) = 0 := by
    convert lqNormPow_zero_vec (n := n) q; simp
  rw [hy0, add_zero]
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hval (a : ℤ) (ha : a ≠ 0) :
        lqNormPow 0 (fun i : Fin n ↦ ((Pi.single (M := fun _ ↦ ℤ) 0 a i : ℤ) : ℝ)) = 1 := by
      classical rw [lqNormPow_zero]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦
          ((Pi.single (M := fun _ ↦ ℤ) 0 a i : ℤ) : ℝ) ≠ 0) = {0} := by
        ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    have h1 := hval 1 one_ne_zero; have h2 := hval 2 (by norm_num)
    dsimp only [e1, e2]; rw [h1, h2]; norm_num
  · have hq_ne := hq_pos.ne'
    have hx_val : lqNormPow q (fun i ↦ (e2 i : ℝ)) = (2 : ℝ) ^ q := by
      dsimp only [e2]; rw [hcast 2, lqNormPow_single hq_ne]; norm_num
    have h1_val : lqNormPow q (fun i ↦ (e1 i : ℝ)) = 1 := by
      dsimp only [e1]; rw [hcast 1, lqNormPow_single hq_ne]; norm_num
    rw [hx_val, h1_val]
    have hlt2 : (2 : ℝ) ^ q < 2 := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq1
    linarith

/-- For `0 ≤ q < 1` and `n ≥ 1`, `x ↦ ‖x‖_q^q` on `ℤⁿ` is not `L^\natural`-convex. -/
theorem not_isLNaturalConvex_lqNormPow {n : ℕ} [NeZero n] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ¬ IsLNaturalConvex (fun x : Fin n → ℤ ↦ (lqNormPow q (fun i ↦ (x i : ℝ)) : EReal)) := by
  intro hL; let x : Fin n → ℤ := Pi.single 0 2; let y : Fin n → ℤ := 0
  have hxy := (isLNaturalConvex_iff _).mp hL x y
  have hfl : intMidFloor x y = Pi.single 0 1 := by
    ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [x, y, Pi.single_eq_of_ne, *]
  have hcl : intMidCeil x y = Pi.single 0 1 := by
    ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [x, y, Pi.single_eq_of_ne, *]
  rw [hfl, hcl, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hxy
  exact absurd hxy (not_le_of_gt (lqNormPow_single_int_lt_two hq0 hq1))

/-- For `0 ≤ q < 1` and `n ≥ 1`, `x ↦ ‖x‖_q^q` on `ℤⁿ` is not `M^\natural`-convex. -/
theorem not_isMNaturalConvex_lqNormPow {n : ℕ} [NeZero n] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ¬ IsMNaturalConvex (fun x : Fin n → ℤ ↦ (lqNormPow q (fun i ↦ (x i : ℝ)) : EReal)) := by
  intro hM; let x : Fin n → ℤ := Pi.single 0 2; let y : Fin n → ℤ := 0
  rcases (isMNaturalConvex_iff _).mp hM x y 0 (by simp [x, y]) with h1 | ⟨j, hj, _⟩
  · have hs1 : x - Pi.single 0 1 = Pi.single 0 1 := by
      ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [x, *]
    have hs2 : y + Pi.single 0 1 = Pi.single 0 1 := by simp [y]
    rw [hs1, hs2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact absurd h1 (not_le_of_gt (lqNormPow_single_int_lt_two hq0 hq1))
  · have hle : y j ≤ x j := by
      rcases eq_or_ne j 0 with rfl | hj0 <;> simp [x, y, Pi.single_eq_of_ne, *]
    exact not_lt_of_ge hle hj

end MaeharaMurotaAndQuadratic

end Papers.arxiv_2506_07952
