module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.StarSdp

/-!
# Reduced Star KKT Equations, Corrected Remark, and Corrected Eigenvalue Theorem

This module formalizes the reduced KKT coefficient and ratio identities (`eq:Eq20171114964`,
`eq:Eq201807237825`, `eq:Eq201807237841`, and the repaired `eq:Eq201810252968`) together with the
corrected Remark ($\boldsymbol{Z}_1 \ne 0 \lor \boldsymbol{Z}_3 \ne 0$) and corrected Eigenvalue
Theorem ($\widehat{\boldsymbol{P}}_0 \boldsymbol{Z}_1 = s \boldsymbol{Z}_1$,
$\widehat{\boldsymbol{P}}_0 \boldsymbol{Z}_2 = -s \boldsymbol{Z}_2$) from Section 4.1
(`ArXiv_Format.tex:6414-6471`) of Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on
friendship graph: Trade-off between transition probabilities among friends and convergence rate"*
(arXiv:2501.02117v1) under standard Lean axioms. Counterexamples to the corresponding source
discrepancies
are proved in `StarSdpErrata.lean`.

## Main declarations

* `Papers.arxiv_2501_02117.dotProduct_vStar_vStar`, `dotProduct_vStar_dualZ1`,
  `dotProduct_vStar_dualZ2`: inner products on the star difference basis.
* `Papers.arxiv_2501_02117.kkt_upper_inner`, `kkt_lower_inner`, `kkt_upper_coeff_eq`,
  `kkt_lower_coeff_eq`, `kkt_upper_ratio_mul_eq`, `kkt_lower_ratio_mul_eq`,
  `dual_trace_kkt_reduced`: reduced KKT equations for $\boldsymbol{a}$, $\boldsymbol{b}$ and
  repaired dual trace reduction.
* `Papers.arxiv_2501_02117.dualZ1_ne_zero_or_c_ne_zero`,
  `symmTransition_star_mulVec_dualZ1`, `symmTransition_star_mulVec_dualZ2`: corrected Remark and
  corrected Eigenvalue Theorem.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Reduced KKT Equations (`eq:Eq20171114964`, `eq:Eq201807237825`, `eq:Eq201807237841`) -/

/-- Inner product of two star basis vectors:
$(\boldsymbol{v}_i^*)^T \boldsymbol{v}_j^* = \vartheta_i \vartheta_j + \delta_{i,j}$. -/
theorem dotProduct_vStar_vStar {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i j : Fin m) :
    dotProduct (vStar π i) (vStar π j) =
      starSqrtRatio π i * starSqrtRatio π j + if i = j then 1 else 0 := by
  rw [dotProduct, Fin.sum_univ_succ, vStar_apply_zero, vStar_apply_zero]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [vStar_apply_succ, hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : i = k
    · subst hki; simp [vStar_apply_succ, Ne.symm hij]
    · simp [vStar_apply_succ, hki]

/-- Inner product $(\boldsymbol{v}_i^*)^T \boldsymbol{Z}_1 = a_i + \vartheta_i \sum_j
\vartheta_j a_j$. -/
theorem dotProduct_vStar_dualZ1 {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m)
    (i : Fin m) : dotProduct (vStar π i) (dualZ1 π Z) =
      Z.a i + starSqrtRatio π i * ∑ j : Fin m, starSqrtRatio π j * Z.a j := by
  rw [dualZ1_def, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_vStar_vStar, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Inner product $(\boldsymbol{v}_i^*)^T \boldsymbol{Z}_2 = b_i + \vartheta_i \sum_j
\vartheta_j b_j$. -/
theorem dotProduct_vStar_dualZ2 {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m)
    (i : Fin m) : dotProduct (vStar π i) (dualZ2 π Z) =
      Z.b i + starSqrtRatio π i * ∑ j : Fin m, starSqrtRatio π j * Z.b j := by
  rw [dualZ2_def, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_vStar_vStar, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Reduced upper KKT inner-product identity (`eq:Eq20171114964a`):
$(s - 1) a_i + \mu_i (\boldsymbol{v}_i^*)^T \boldsymbol{Z}_1 = 0$. -/
theorem kkt_upper_inner {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m)
    (hk1 : (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0))
    (i : Fin m) : (s - 1) * Z.a i + μ i * dotProduct (vStar π i) (dualZ1 π Z) = 0 := by
  have hvec : (∑ j : Fin m, ((s - 1) * Z.a j + μ j * dotProduct (vStar π j) (dualZ1 π Z)) •
      vStar π j) = 0 := by
    rw [add_mulVec, smul_mulVec, one_mulVec] at hk1
    nth_rw 1 [dualZ1_def] at hk1
    rw [Finset.smul_sum, sum_mulVec] at hk1
    have hr : (∑ j : Fin m, (μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z) =
        ∑ j : Fin m, (μ j * dotProduct (vStar π j) (dualZ1 π Z)) • vStar π j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mulVec]
      ext u
      simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ x : Fin (m + 1), vStar π j u * vStar π j x * dualZ1 π Z x) =
          vStar π j u * ∑ x : Fin (m + 1), vStar π j x * dualZ1 π Z x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum]; ring
    rw [hr, ← Finset.sum_add_distrib] at hk1
    convert hk1 using 2 with j
    rw [smul_smul, ← add_smul]
  exact (Fintype.linearIndependent_iff.mp (vStar_linearIndependent π)
    (fun j ↦ (s - 1) * Z.a j + μ j * dotProduct (vStar π j) (dualZ1 π Z)) hvec) i

/-- Reduced lower KKT inner-product identity (`eq:Eq20171114964b`):
$(s + 1) b_i - \mu_i (\boldsymbol{v}_i^*)^T \boldsymbol{Z}_2 = 0$. -/
theorem kkt_lower_inner {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m)
    (hk2 : (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0))
    (i : Fin m) : (s + 1) * Z.b i - μ i * dotProduct (vStar π i) (dualZ2 π Z) = 0 := by
  have hvec : (∑ j : Fin m, ((s + 1) * Z.b j - μ j * dotProduct (vStar π j) (dualZ2 π Z)) •
      vStar π j) = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hk2
    nth_rw 1 [dualZ2_def] at hk2
    rw [Finset.smul_sum, sum_mulVec] at hk2
    have hr : (∑ j : Fin m, (μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z) =
        ∑ j : Fin m, (μ j * dotProduct (vStar π j) (dualZ2 π Z)) • vStar π j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mulVec]
      ext u
      simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ x : Fin (m + 1), vStar π j u * vStar π j x * dualZ2 π Z x) =
          vStar π j u * ∑ x : Fin (m + 1), vStar π j x * dualZ2 π Z x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum]; ring
    rw [hr, ← Finset.sum_sub_distrib] at hk2
    convert hk2 using 2 with j
    rw [smul_smul, ← sub_smul]
  exact (Fintype.linearIndependent_iff.mp (vStar_linearIndependent π)
    (fun j ↦ (s + 1) * Z.b j - μ j * dotProduct (vStar π j) (dualZ2 π Z)) hvec) i

/-- Reduced KKT coefficient equation for $\boldsymbol{a}$ (`eq:Eq201807237825a`):
$a_i \mu_i + \mu_i \vartheta_i \sum_j \vartheta_j a_j = (1 - s) a_i$. -/
theorem kkt_upper_coeff_eq {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m)
    (hk1 : (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0))
    (i : Fin m) :
    Z.a i * μ i + μ i * starSqrtRatio π i * (∑ j : Fin m, starSqrtRatio π j * Z.a j) =
      (1 - s) * Z.a i := by
  have h := kkt_upper_inner π μ s Z hk1 i
  rw [dotProduct_vStar_dualZ1] at h
  linarith

/-- Reduced KKT coefficient equation for $\boldsymbol{b}$ (`eq:Eq201807237825b`):
$b_i \mu_i + \mu_i \vartheta_i \sum_j \vartheta_j b_j = (1 + s) b_i$. -/
theorem kkt_lower_coeff_eq {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m)
    (hk2 : (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0))
    (i : Fin m) :
    Z.b i * μ i + μ i * starSqrtRatio π i * (∑ j : Fin m, starSqrtRatio π j * Z.b j) =
      (1 + s) * Z.b i := by
  have h := kkt_lower_inner π μ s Z hk2 i
  rw [dotProduct_vStar_dualZ2] at h
  linarith

/-- Cross-multiplied ratio identity (`eq:Eq201807237841a`) for $\boldsymbol{a}$ (holding without
nonzero denominator assumptions). -/
theorem kkt_upper_ratio_mul_eq {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m)
    (hk1 : (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0))
    (i j : Fin m) :
    (μ i + s - 1) * Z.a i * (μ j * starSqrtRatio π j) =
      (μ j + s - 1) * Z.a j * (μ i * starSqrtRatio π i) := by
  have hi := kkt_upper_coeff_eq π μ s Z hk1 i
  have hj := kkt_upper_coeff_eq π μ s Z hk1 j
  have hi' : (μ i + s - 1) * Z.a i =
      -(μ i * starSqrtRatio π i) * ∑ k : Fin m, starSqrtRatio π k * Z.a k := by linarith
  have hj' : (μ j + s - 1) * Z.a j =
      -(μ j * starSqrtRatio π j) * ∑ k : Fin m, starSqrtRatio π k * Z.a k := by linarith
  rw [hi', hj']; ring

/-- Division form of `eq:Eq201807237841a` when $\pi > 0$ and $\mu_i, \mu_j \ne 0$. -/
theorem kkt_upper_ratio_div_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {μ : Fin m → ℝ} {s : ℝ} {Z : StarDualVar m}
    (hk1 : (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0))
    {i j : Fin m} (hμi : μ i ≠ 0) (hμj : μ j ≠ 0) :
    (μ i + s - 1) * Z.a i / (μ i * starSqrtRatio π i) =
      (μ j + s - 1) * Z.a j / (μ j * starSqrtRatio π j) := by
  have hi := mul_ne_zero hμi (starSqrtRatio_ne_zero hπ i)
  have hj := mul_ne_zero hμj (starSqrtRatio_ne_zero hπ j)
  exact (div_eq_div_iff hi hj).mpr (kkt_upper_ratio_mul_eq π μ s Z hk1 i j)

/-- Cross-multiplied ratio identity (`eq:Eq201807237841b`) for $\boldsymbol{b}$ (holding without
nonzero denominator assumptions). -/
theorem kkt_lower_ratio_mul_eq {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m)
    (hk2 : (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0))
    (i j : Fin m) :
    (μ i - s - 1) * Z.b i * (μ j * starSqrtRatio π j) =
      (μ j - s - 1) * Z.b j * (μ i * starSqrtRatio π i) := by
  have hi := kkt_lower_coeff_eq π μ s Z hk2 i
  have hj := kkt_lower_coeff_eq π μ s Z hk2 j
  have hi' : (μ i - s - 1) * Z.b i =
      -(μ i * starSqrtRatio π i) * ∑ k : Fin m, starSqrtRatio π k * Z.b k := by linarith
  have hj' : (μ j - s - 1) * Z.b j =
      -(μ j * starSqrtRatio π j) * ∑ k : Fin m, starSqrtRatio π k * Z.b k := by linarith
  rw [hi', hj']; ring

/-- Division form of `eq:Eq201807237841b` when $\pi > 0$ and $\mu_i, \mu_j \ne 0$. -/
theorem kkt_lower_ratio_div_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {μ : Fin m → ℝ} {s : ℝ} {Z : StarDualVar m}
    (hk2 : (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0))
    {i j : Fin m} (hμi : μ i ≠ 0) (hμj : μ j ≠ 0) :
    (μ i - s - 1) * Z.b i / (μ i * starSqrtRatio π i) =
      (μ j - s - 1) * Z.b j / (μ j * starSqrtRatio π j) := by
  have hi := mul_ne_zero hμi (starSqrtRatio_ne_zero hπ i)
  have hj := mul_ne_zero hμj (starSqrtRatio_ne_zero hπ j)
  exact (div_eq_div_iff hi hj).mpr (kkt_lower_ratio_mul_eq π μ s Z hk2 i j)

/-- **Repaired `eq:Eq201810252968`**: combining `eq:Eq20171114916` with `eq:Eq20171114964a/b`
when $\mu_i \ne 0$ substitutes $((s - 1) a_i / \mu_i)^2$ and $((s + 1) b_i / \mu_i)^2$ (without an
extra factor of $\vartheta_i$ in the denominator). -/
theorem dual_trace_kkt_reduced {m : ℕ} {π : Fin (2 * m + 1) → ℝ} {qFriend μ : Fin m → ℝ}
    {s : ℝ} {Z : StarDualVar m} (hdual : IsStarDualFeasible π Z)
    (hkkt : SatisfiesStarKkt π qFriend μ s Z) {i : Fin m} (hμi : μ i ≠ 0) :
    ((s - 1) * Z.a i / μ i) ^ 2 - ((s + 1) * Z.b i / μ i) ^ 2 +
      Z.c i ^ 2 - Z.d i ^ 2 - Z.e i ^ 2 - Z.f i ^ 2 - (Z.g * starSqrtRatio π i) ^ 2 = 0 := by
  rcases (isStarDualFeasible_def π Z).mp hdual with ⟨_, htr⟩
  rcases (satisfiesStarKkt_def π qFriend μ s Z).mp hkkt with ⟨hk1, hk2, _, _, _, _, _⟩
  have ha := kkt_upper_inner π μ s Z hk1 i
  have hb := kkt_lower_inner π μ s Z hk2 i
  have hda : dotProduct (vStar π i) (dualZ1 π Z) = -((s - 1) * Z.a i / μ i) := by
    field_simp [hμi]; linarith
  have hdb : dotProduct (vStar π i) (dualZ2 π Z) = (s + 1) * Z.b i / μ i := by
    field_simp [hμi]; linarith
  have htri := htr i
  rw [hda, hdb, neg_sq] at htri
  exact htri

/-! ### Corrected Remark and Eigenvalue Theorem (`ArXiv_Format.tex:6414-6471`) -/

/-- **Corrected Remark**: For any `IsStarDualFeasible` solution $\boldsymbol{Z}$, at least one of
$\boldsymbol{Z}_1$ or $\boldsymbol{Z}_3$ (`Z.c`) is nonzero. -/
theorem dualZ1_ne_zero_or_c_ne_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ) {Z : StarDualVar m}
    (hdual : IsStarDualFeasible π Z) : dualZ1 π Z ≠ 0 ∨ Z.c ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hZ1, hc⟩
  rcases (isStarDualFeasible_def π Z).mp hdual with ⟨hnorm, htr⟩
  have hzero : ∀ i : Fin m, dotProduct (vStar π i) (dualZ2 π Z) = 0 ∧ Z.d i = 0 := fun i ↦ by
    have hi := htr i
    rw [hZ1, dotProduct_zero, hc, Pi.zero_apply] at hi
    have hsum : (dotProduct (vStar π i) (dualZ2 π Z)) ^ 2 + Z.d i ^ 2 + Z.e i ^ 2 + Z.f i ^ 2 +
        (Z.g * starSqrtRatio π i) ^ 2 = 0 := by linarith
    have h1 : (dotProduct (vStar π i) (dualZ2 π Z)) ^ 2 = 0 := by
      linarith [sq_nonneg (dotProduct (vStar π i) (dualZ2 π Z)), sq_nonneg (Z.d i),
        sq_nonneg (Z.e i), sq_nonneg (Z.f i), sq_nonneg (Z.g * starSqrtRatio π i)]
    have h2 : Z.d i ^ 2 = 0 := by
      linarith [sq_nonneg (dotProduct (vStar π i) (dualZ2 π Z)), sq_nonneg (Z.d i),
        sq_nonneg (Z.e i), sq_nonneg (Z.f i), sq_nonneg (Z.g * starSqrtRatio π i)]
    exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  have hZ2_sq : dotProduct (dualZ2 π Z) (dualZ2 π Z) = 0 := by
    calc
      dotProduct (dualZ2 π Z) (dualZ2 π Z) =
          dotProduct (∑ i : Fin m, Z.b i • vStar π i) (dualZ2 π Z) := by rw [dualZ2_def]
      _ = ∑ i : Fin m, Z.b i * dotProduct (vStar π i) (dualZ2 π Z) := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_dotProduct, smul_eq_mul]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [(hzero i).1, mul_zero]
  have hc_sum : ∑ i : Fin m, Z.c i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hc, Pi.zero_apply, zero_pow (by norm_num)]
  have hd_sum : ∑ i : Fin m, Z.d i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(hzero i).2, zero_pow (by norm_num)]
  rw [hZ1, dotProduct_zero, hZ2_sq, hc_sum, hd_sum] at hnorm
  norm_num at hnorm

/-- **Corrected Eigenvalue Theorem (Part 1)**: Whenever the upper KKT equation
`eq:Eq20171114938a` holds, $\widehat{\boldsymbol{P}}_0 \boldsymbol{Z}_1 = s \boldsymbol{Z}_1$
(and $\widetilde{\boldsymbol{M}}_0 \boldsymbol{Z}_1 = s \boldsymbol{Z}_1$), so $s$ is an
eigenvalue of $\widehat{\boldsymbol{P}}_0$ when $\boldsymbol{Z}_1 \ne 0$ (not $1 - s$). -/
theorem symmTransition_star_mulVec_dualZ1 {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {μ : Fin m → ℝ} {s : ℝ} {Z : StarDualVar m}
    (hk1 : (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0)) :
    symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ dualZ1 π Z =
      s • dualZ1 π Z := by
  rw [symmTransition_star_eq_one_sub_sum hπ μ, sub_mulVec, one_mulVec]
  rw [add_mulVec, smul_mulVec, one_mulVec, sub_smul, one_smul] at hk1
  ext k
  have hk := congrFun hk1 k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  linarith

/-- Deflated version of `symmTransition_star_mulVec_dualZ1`: $\boldsymbol{Z}_1$ is also an
eigenvalue-$s$ eigenvector of `deflatedSymmTransition`. -/
theorem deflatedSymmTransition_star_mulVec_dualZ1 {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {μ : Fin m → ℝ} {s : ℝ} {Z : StarDualVar m}
    (hk1 : (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0)) :
    deflatedSymmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ
        dualZ1 π Z = s • dualZ1 π Z := by
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec,
    symmTransition_star_mulVec_dualZ1 hπ hk1, projJ_mulVec_dualZ1 hπ Z, sub_zero]

/-- **Corrected Eigenvalue Theorem (Part 2)**: Whenever the lower KKT equation
`eq:Eq20171114938b` holds, $\widehat{\boldsymbol{P}}_0 \boldsymbol{Z}_2 = -s \boldsymbol{Z}_2$
(and $\widetilde{\boldsymbol{M}}_0 \boldsymbol{Z}_2 = -s \boldsymbol{Z}_2$), so $-s$ is an
eigenvalue of $\widehat{\boldsymbol{P}}_0$ when $\boldsymbol{Z}_2 \ne 0$ (not $s + 1$). -/
theorem symmTransition_star_mulVec_dualZ2 {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {μ : Fin m → ℝ} {s : ℝ} {Z : StarDualVar m}
    (hk2 : (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0)) :
    symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ dualZ2 π Z =
      (-s) • dualZ2 π Z := by
  rw [symmTransition_star_eq_one_sub_sum hπ μ, sub_mulVec, one_mulVec]
  rw [sub_mulVec, smul_mulVec, one_mulVec, add_smul, one_smul] at hk2
  ext k
  have hk := congrFun hk2 k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  linarith

/-- Deflated version of `symmTransition_star_mulVec_dualZ2`: $\boldsymbol{Z}_2$ is also an
eigenvector of `deflatedSymmTransition` with eigenvalue $-s$. -/
theorem deflatedSymmTransition_star_mulVec_dualZ2 {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {μ : Fin m → ℝ} {s : ℝ} {Z : StarDualVar m}
    (hk2 : (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0)) :
    deflatedSymmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ
        dualZ2 π Z = (-s) • dualZ2 π Z := by
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec,
    symmTransition_star_mulVec_dualZ2 hπ hk2, projJ_mulVec_dualZ2 hπ Z, sub_zero]

end Papers.arxiv_2501_02117
