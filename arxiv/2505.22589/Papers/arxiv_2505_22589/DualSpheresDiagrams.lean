module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2505_22589.DualS3Flow
public import Papers.arxiv_2505_22589.DualS5Flow
public import Papers.arxiv_2505_22589.GeneralSpheresFlow
public import Papers.arxiv_2505_22589.O4DualElliptic
public import Papers.arxiv_2505_22589.O6DualElliptic
public import Papers.arxiv_2505_22589.SphereDeformation

/-!
# Coordinate-Restriction Diagrams Between Yang-Baxter and Dual Spheres

This module formalizes the coordinate-restriction pullback diagrams from Sections 2.4 and 3.1–3.3
(eqs. (2.51)–(2.52), (3.25), and (3.41)) of Bychkov and Litvinov, *On dual regime in Yang-Baxter
deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. `ybOdd_erase_chi`: dropping the isometric $\chi$-coordinate sends
   $\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$ to $\mathrm{YB}\text{-}\mathbb{S}^{2N}$.
2. `ybOdd_restrict_to_ybOdd_pred`: setting $\theta_{N+1} = \pi / 2$ and $\phi_{N+1} = c$ restricts
   $\mathrm{YB}\text{-}\mathbb{S}^{2N+3}$ to $\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$.
3. `ybOdd_restrict_to_dualOdd`: setting $\phi_1 = c_1$ and $\chi = c_2$ restricts
   $\mathrm{YB}\text{-}\mathbb{S}^{2m+3}$ to $\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$.
4. Low-dimensional specializations `ybOdd2_restrict_to_dualS3` and `ybOdd3_restrict_to_dualS5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Matrix

/-! ### 1. $\chi$-Fiber Erasure and Odd-Sphere Coordinate Restrictions -/

/-- **Fiber erasure $\mathrm{YB}\text{-}\mathbb{S}^{2N+1} \to \mathrm{YB}\text{-}\mathbb{S}^{2N}$**:
dropping the isometric $\chi$-coordinate (`Fin.castAdd 1`) pulls back the metric and $B$-field at
equal deformation coupling $\kappa$ from $\mathbb{S}^{2N+1}$ to $\mathbb{S}^{2N}$. -/
theorem ybOdd_erase_chi (N : ℕ) (c t : ℝ) (y : Fin (2 * N) → ℝ) :
    let x : Fin (2 * N + 1) → ℝ := Fin.snoc y c
    let t' : ℝ := ((2 * (N : ℝ) - 1) / (2 * (N : ℝ))) * t
    (ybOddMetric N t' x).submatrix (Fin.castAdd 1) (Fin.castAdd 1) = ybEvenMetric N t y ∧
      (ybOddBField N t' x).submatrix (Fin.castAdd 1) (Fin.castAdd 1) = ybEvenBField N t y := by
  intro x t'
  by_cases hN0 : N = 0
  · subst hN0; refine ⟨?_, ?_⟩ <;> ext i <;> exact i.elim0
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hκ : kappaRG (2 * (N : ℕ)) 1 t' = kappaRG (2 * (N : ℕ) - 1) 1 t := by
      simp only [kappaRG_apply, t', mul_one]
      congr 2; field_simp [hNne]
    have hsnoc : ∀ i : Fin (2 * N), x ⟨i.1, by omega⟩ = y i := fun i ↦ by
      change Fin.snoc (α := fun _ ↦ ℝ) y c i.castSucc = y i; simp
    have hθ : (fun k : Fin N ↦ x ⟨2 * k.1, by omega⟩) =
        fun k : Fin N ↦ y ⟨2 * k.1, by omega⟩ := by
      ext k; exact hsnoc ⟨2 * k.1, by omega⟩
    have hcos : ∀ i : Fin (2 * N), x ⟨2 * (i.1 / 2), by omega⟩ = y ⟨2 * (i.1 / 2), by omega⟩ :=
      fun i ↦ hsnoc ⟨2 * (i.1 / 2), by omega⟩
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.submatrix_apply, ybOddMetric_apply, ybEvenMetric_apply, hκ, hθ,
        Fin.val_castAdd, Fin.ext_iff, i.2, ↓reduceDIte]
      split_ifs with h1 h2
      · rfl
      · rw [hcos i]
      · rfl
    · ext i j
      simp only [Matrix.submatrix_apply, ybOddBField_apply, ybEvenBField_apply, hκ, hθ,
        Fin.val_castAdd, i.2, j.2, true_and]
      rfl

/-- Coordinate embedding for $\mathrm{YB}\text{-}\mathbb{S}^{2N+3} \to
\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$ setting $\theta_{N+1} = \pi / 2$ and $\phi_{N+1} = c$. -/
def restrictYBOddPredMap (N : ℕ) (c : ℝ) (y : Fin (2 * N + 1) → ℝ) :
    Fin (2 * N + 3) → ℝ :=
  fun i ↦ if _ : i.1 < 2 * N then y ⟨i.1, by omega⟩
    else if i.1 = 2 * N then Real.pi / 2
    else if i.1 = 2 * N + 1 then c
    else y ⟨2 * N, by omega⟩

theorem restrictYBOddPredMap_def (N : ℕ) (c : ℝ) : restrictYBOddPredMap N c = fun y i ↦
    if _ : i.1 < 2 * N then y ⟨i.1, by omega⟩
    else if i.1 = 2 * N then Real.pi / 2
    else if i.1 = 2 * N + 1 then c
    else y ⟨2 * N, by omega⟩ := by rfl

@[simp] theorem restrictYBOddPredMap_apply (N : ℕ) (c : ℝ) (y : Fin (2 * N + 1) → ℝ)
    (i : Fin (2 * N + 3)) : restrictYBOddPredMap N c y i =
      if _ : i.1 < 2 * N then y ⟨i.1, by omega⟩
      else if i.1 = 2 * N then Real.pi / 2
      else if i.1 = 2 * N + 1 then c
      else y ⟨2 * N, by omega⟩ := by rfl

/-- Submatrix index injection for $\mathrm{YB}\text{-}\mathbb{S}^{2N+3} \to
\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$. -/
def restrictYBOddPredIdx (N : ℕ) (i : Fin (2 * N + 1)) : Fin (2 * N + 3) :=
  if i.1 < 2 * N then ⟨i.1, by omega⟩ else ⟨2 * N + 2, by omega⟩

theorem restrictYBOddPredIdx_def (N : ℕ) : restrictYBOddPredIdx N = fun i ↦
    if i.1 < 2 * N then ⟨i.1, by omega⟩ else ⟨2 * N + 2, by omega⟩ := by rfl

@[simp] theorem restrictYBOddPredIdx_apply (N : ℕ) (i : Fin (2 * N + 1)) :
    restrictYBOddPredIdx N i =
      if i.1 < 2 * N then ⟨i.1, by omega⟩ else ⟨2 * N + 2, by omega⟩ := by rfl

/-- **Coordinate-restriction diagram $\mathrm{YB}\text{-}\mathbb{S}^{2N+3} \to
\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$** ($N \ge 1$, i.e. $\mathrm{YB}\text{-}\mathbb{S}^{2M+1} \to
\mathrm{YB}\text{-}\mathbb{S}^{2M-1}$ for $M = N + 1 \ge 2$): setting $\theta_M = \pi / 2$ and
$\phi_M = c$ pulls back the `(N + 1)`-metric and $B$-field (at equal coupling `κ`) to the
`N`-metric and $B$-field. -/
theorem ybOdd_restrict_to_ybOdd_pred (N : ℕ) (c : ℝ) (t : ℝ) (y : Fin (2 * N + 1) → ℝ) :
    let x := restrictYBOddPredMap N c y
    let t' := (N : ℝ) / ((N : ℝ) + 1) * t
    (ybOddMetric (N + 1) t' x).submatrix (restrictYBOddPredIdx N) (restrictYBOddPredIdx N) =
        ybOddMetric N t y ∧
      (ybOddBField (N + 1) t' x).submatrix (restrictYBOddPredIdx N) (restrictYBOddPredIdx N) =
        ybOddBField N t y := by
  intro x t'
  have hκ : kappaRG (2 * (N + 1 : ℕ)) 1 t' = kappaRG (2 * N) 1 t := by
    simp only [kappaRG_apply, t', Nat.cast_add, Nat.cast_one]
    congr 2; by_cases hN0 : N = 0
    · subst hN0; simp
    · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      field_simp [hNne]
  have hθ : ∀ k : Fin N, x ⟨2 * k.1, by omega⟩ = y ⟨2 * k.1, by omega⟩ := fun k ↦ by
    simp [x, show 2 * k.1 < 2 * N by omega]
  have hθlast : x ⟨2 * N, by omega⟩ = Real.pi / 2 := by simp [x]
  have hP : ∀ k : Fin N, sinProdSq (N + 1) (fun j : Fin (N + 1) ↦ x ⟨2 * j.1, by omega⟩)
      ⟨k.1, by omega⟩ = sinProdSq N (fun j : Fin N ↦ y ⟨2 * j.1, by omega⟩) k := fun k ↦ by
    rw [sinProdSq_apply, sinProdSq_apply]
    refine Finset.prod_bij (fun j _ ↦ ⟨j.1, by
        have hj := Finset.mem_filter.mp ‹_›; exact lt_trans hj.2 k.2⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨⟨b.1, Nat.lt_succ_of_lt b.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
      (fun j hj ↦ by
        dsimp only
        have hjN : j.1 < N := lt_trans (Finset.mem_filter.mp hj).2 k.2
        exact congrArg (fun r ↦ Real.sin r ^ 2) (hθ ⟨j.1, hjN⟩))
  have hF : ∀ k : Fin N, sphereF (N + 1) (kappaRG (2 * N) 1 t)
      (fun j : Fin (N + 1) ↦ x ⟨2 * j.1, by omega⟩) ⟨k.1, by omega⟩ =
      sphereF N (kappaRG (2 * N) 1 t) (fun j : Fin N ↦ y ⟨2 * j.1, by omega⟩) k := fun k ↦ by
    simp only [sphereF_apply, hP k, hθ k]
  have hS : ∀ k : Fin N, sphereS (N + 1) (kappaRG (2 * N) 1 t)
      (fun j : Fin (N + 1) ↦ x ⟨2 * j.1, by omega⟩) ⟨k.1, by omega⟩ =
      sphereS N (kappaRG (2 * N) 1 t) (fun j : Fin N ↦ y ⟨2 * j.1, by omega⟩) k := fun k ↦ by
    simp only [sphereS_apply, hP k, hF k]
  have hB : ∀ k : Fin N, sphereB (N + 1) (kappaRG (2 * N) 1 t)
      (fun j : Fin (N + 1) ↦ x ⟨2 * j.1, by omega⟩) ⟨k.1, by omega⟩ =
      sphereB N (kappaRG (2 * N) 1 t) (fun j : Fin N ↦ y ⟨2 * j.1, by omega⟩) k := fun k ↦ by
    simp only [sphereB_apply, hP k, hθ k, hF k]
  have hS0 : sphereS0 (N + 1) (kappaRG (2 * N) 1 t)
      (fun j : Fin (N + 1) ↦ x ⟨2 * j.1, by omega⟩) =
      sphereS0 N (kappaRG (2 * N) 1 t) (fun j : Fin N ↦ y ⟨2 * j.1, by omega⟩) := by
    simp only [sphereS0_apply, Fin.prod_univ_castSucc]
    have hsn : Real.sin (x ⟨2 * (Fin.last N).1, by omega⟩) ^ 2 = 1 := by
      simp [Fin.last, hθlast, Real.sin_pi_div_two]
    rw [hsn, mul_one]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
      change Real.sin (x ⟨2 * j.1, by omega⟩) ^ 2 = _; rw [hθ j]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.submatrix_apply, ybOddMetric_apply, hκ]
    have hinj : restrictYBOddPredIdx N i = restrictYBOddPredIdx N j ↔ i = j := by
      simp only [restrictYBOddPredIdx_apply, Fin.ext_iff]
      split_ifs <;> dsimp <;> omega
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, restrictYBOddPredIdx_apply]
      by_cases hi : i.1 < 2 * N
      · have hi' : i.1 < 2 * (N + 1) := by omega
        simp only [hi, ↓reduceIte, hi', ↓reduceDIte]
        split_ifs
        · exact congrArg Complex.ofReal (hS ⟨i.1 / 2, by omega⟩)
        · exact congrArg Complex.ofReal (by rw [hS ⟨i.1 / 2, by omega⟩, hθ ⟨i.1 / 2, by omega⟩])
      · simp only [hi, ↓reduceIte, show ¬(2 * N + 2 < 2 * (N + 1)) by omega, ↓reduceDIte]
        exact congrArg Complex.ofReal hS0
    · simp only [hij, ↓reduceIte, mt hinj.mp hij]
  · ext i j
    simp only [Matrix.submatrix_apply, ybOddBField_apply, hκ, restrictYBOddPredIdx_apply]
    by_cases hi : i.1 < 2 * N <;> by_cases hj : j.1 < 2 * N <;> simp only [hi, hj, ↓reduceIte]
    · have hi' : i.1 < 2 * (N + 1) := by omega
      have hj' : j.1 < 2 * (N + 1) := by omega
      by_cases h1 : i.1 % 2 = 0 ∧ j.1 % 2 = 1 ∧ i.1 / 2 = j.1 / 2
      · simp only [eq_true hi', eq_true hj', eq_true h1, true_and, ↓reduceDIte,
          hB ⟨i.1 / 2, by omega⟩]
      · simp only [eq_true hi', eq_true hj', eq_false h1, and_false, true_and, ↓reduceDIte]
        by_cases h2 : i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ i.1 / 2 = j.1 / 2
        · simp only [eq_true h2, ↓reduceDIte, hB ⟨i.1 / 2, by omega⟩]
        · simp only [eq_false h2, ↓reduceDIte]
    all_goals simp [show ¬(2 * N + 2 < 2 * (N + 1)) by omega]

/-! ### 2. Restrictions from Yang-Baxter Odd Spheres to Dual Odd Spheres -/

/-- Coordinate embedding for $\mathrm{YB}\text{-}\mathbb{S}^{2m+3} \to
\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$ setting $\phi_1 = c_1$ and $\chi = c_2$. -/
def restrictYBOddToDualMap (m : ℕ) (c₁ c₂ : ℝ) (y : Fin (2 * m + 1) → ℝ) :
    Fin (2 * (m + 1) + 1) → ℝ :=
  fun i ↦ if i.1 = 0 then y ⟨0, by omega⟩
    else if i.1 = 1 then c₁
    else if _ : i.1 < 2 * (m + 1) then y ⟨i.1 - 1, by omega⟩
    else c₂

theorem restrictYBOddToDualMap_def (m : ℕ) (c₁ c₂ : ℝ) : restrictYBOddToDualMap m c₁ c₂ =
    fun y i ↦ if i.1 = 0 then y ⟨0, by omega⟩
      else if i.1 = 1 then c₁
      else if _ : i.1 < 2 * (m + 1) then y ⟨i.1 - 1, by omega⟩
      else c₂ := by rfl

@[simp] theorem restrictYBOddToDualMap_apply (m : ℕ) (c₁ c₂ : ℝ) (y : Fin (2 * m + 1) → ℝ)
    (i : Fin (2 * (m + 1) + 1)) : restrictYBOddToDualMap m c₁ c₂ y i =
      if i.1 = 0 then y ⟨0, by omega⟩
      else if i.1 = 1 then c₁
      else if _ : i.1 < 2 * (m + 1) then y ⟨i.1 - 1, by omega⟩
      else c₂ := by rfl

/-- Submatrix index injection for $\mathrm{YB}\text{-}\mathbb{S}^{2m+3} \to
\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$. -/
def restrictYBOddToDualIdx (m : ℕ) (i : Fin (2 * m + 1)) : Fin (2 * (m + 1) + 1) :=
  if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩

theorem restrictYBOddToDualIdx_def (m : ℕ) : restrictYBOddToDualIdx m = fun i ↦
    if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩ := by rfl

@[simp] theorem restrictYBOddToDualIdx_apply (m : ℕ) (i : Fin (2 * m + 1)) :
    restrictYBOddToDualIdx m i = if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩ := by rfl

/-- **Coordinate-restriction diagram $\mathrm{YB}\text{-}\mathbb{S}^{2m+3} \to
\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$** (i.e. $\mathrm{YB}\text{-}\mathbb{S}^{2N+1} \to
\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ for $N = m + 1 \ge 2$): setting $\phi_1 = c_1$ and
$\chi = c_2$ pulls back the Yang-Baxter metric and $B$-field (at equal coupling $\kappa$) to
`dualOddMetric` and `dualOddBField`. -/
theorem ybOdd_restrict_to_dualOdd (m : ℕ) (c₁ c₂ : ℝ) (t : ℝ) (y : Fin (2 * m + 1) → ℝ) :
    let x := restrictYBOddToDualMap m c₁ c₂ y
    let t' := (m : ℝ) / ((m : ℝ) + 1) * t
    (ybOddMetric (m + 1) t' x).submatrix
          (restrictYBOddToDualIdx m) (restrictYBOddToDualIdx m) =
        dualOddMetric m t y ∧
      (ybOddBField (m + 1) t' x).submatrix
          (restrictYBOddToDualIdx m) (restrictYBOddToDualIdx m) =
        dualOddBField m t y := by
  intro x t'
  have hκ : kappaRG (2 * (m + 1 : ℕ)) 1 t' = kappaRG (2 * m) 1 t := by
    simp only [kappaRG_apply, t', Nat.cast_add, Nat.cast_one]
    congr 2; by_cases hm0 : m = 0
    · subst hm0; simp
    · have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      field_simp [hmne]
  have hθ : (fun k : Fin (m + 1) ↦ x ⟨2 * k.1, by omega⟩) = dualTheta y := by
    ext k; simp only [x, restrictYBOddToDualMap_apply, dualTheta_apply]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, show 2 * k.1 ≠ 0 by omega, show 2 * k.1 ≠ 1 by omega,
        show 2 * k.1 < 2 * (m + 1) by omega, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.submatrix_apply, ybOddMetric_apply, dualOddMetric_apply, hκ, hθ]
    have hinj : restrictYBOddToDualIdx m i = restrictYBOddToDualIdx m j ↔ i = j := by
      constructor
      · intro h
        rw [restrictYBOddToDualIdx_apply, restrictYBOddToDualIdx_apply] at h
        ext; split_ifs at h with h1 h2 <;> simp only [Fin.ext_iff] at h <;> omega
      · rintro rfl; rfl
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, restrictYBOddToDualIdx_apply]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte, show i.1 + 1 < 2 * (m + 1) by omega, ↓reduceDIte]
        by_cases hi1 : i.1 % 2 = 1
        · have heven : (i.1 + 1) % 2 = 0 := by omega
          simp only [hi1, heven, ↓reduceIte]
        · have hodd : (i.1 + 1) % 2 ≠ 0 := by omega
          have hdivNat : (i.1 + 1) / 2 = i.1 / 2 := by omega
          simp only [hi1, hodd, ↓reduceIte, hdivNat]
          rw [show x ⟨2 * (i.1 / 2), by omega⟩ = dualTheta y ⟨i.1 / 2, by omega⟩ from
            congrFun hθ ⟨i.1 / 2, by omega⟩]
    · simp only [hij, ↓reduceIte, mt hinj.mp hij]
  · ext i j
    simp only [Matrix.submatrix_apply, restrictYBOddToDualIdx_apply]
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;>
      simp only [hi0, hj0, ↓reduceIte] <;>
      simp only [ybOddBField_apply, dualOddBField_apply, hκ, hθ]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hi_lt : i.1 + 1 < 2 * (m + 1) := by omega
      have hj_lt : j.1 + 1 < 2 * (m + 1) := by omega
      by_cases h1 : i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ (i.1 + 1) / 2 = j.1 / 2
      · have h1L : i.1 + 1 < 2 * (m + 1) ∧ j.1 + 1 < 2 * (m + 1) ∧ (i.1 + 1) % 2 = 0 ∧
            (j.1 + 1) % 2 = 1 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2 := by omega
        have h1R : i.1 ≠ 0 ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ j.1 ≠ 0 ∧ (i.1 + 1) / 2 = j.1 / 2 :=
          ⟨hi0, h1.1, h1.2.1, hj0, h1.2.2⟩
        simp only [eq_true h1L, eq_true h1R, ↓reduceDIte, ↓reduceIte]
      · have nh1L : ¬(i.1 + 1 < 2 * (m + 1) ∧ j.1 + 1 < 2 * (m + 1) ∧ (i.1 + 1) % 2 = 0 ∧
            (j.1 + 1) % 2 = 1 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2) := by omega
        have nh1R : ¬(i.1 ≠ 0 ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ j.1 ≠ 0 ∧ (i.1 + 1) / 2 = j.1 / 2) :=
          fun h ↦ h1 ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
        simp only [eq_false nh1L, eq_false nh1R, ↓reduceDIte, ↓reduceIte]
        by_cases h2 : j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ (j.1 + 1) / 2 = i.1 / 2
        · have h2L : i.1 + 1 < 2 * (m + 1) ∧ j.1 + 1 < 2 * (m + 1) ∧ (i.1 + 1) % 2 = 1 ∧
              (j.1 + 1) % 2 = 0 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2 := by omega
          have h2R : j.1 ≠ 0 ∧ j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 ≠ 0 ∧ (j.1 + 1) / 2 = i.1 / 2 :=
            ⟨hj0, h2.1, h2.2.1, hi0, h2.2.2⟩
          simp only [eq_true h2L, eq_true h2R, ↓reduceDIte, ↓reduceIte]
          have hidx : (⟨(i.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨i.1 / 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]
        · have nh2L : ¬(i.1 + 1 < 2 * (m + 1) ∧ j.1 + 1 < 2 * (m + 1) ∧ (i.1 + 1) % 2 = 1 ∧
              (j.1 + 1) % 2 = 0 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2) := by omega
          have nh2R : ¬(j.1 ≠ 0 ∧ j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 ≠ 0 ∧ (j.1 + 1) / 2 = i.1 / 2) :=
            fun h ↦ h2 ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
          simp only [eq_false nh2L, eq_false nh2R, ↓reduceDIte, ↓reduceIte]

/-- **$\mathrm{YB}\text{-}\mathbb{S}^5 \to \mathrm{dual}\text{-}\mathbb{S}^3$ diagram (eq.
(3.25), `S3-S5-S3-dual`)**: setting $\phi_1 = c_1$ and $\chi = c_2$ pulls back
`(ybOddMetric 2, ybOddBField 2)` at $\kappa(t/2) = -\tanh(2t)$ to `(dualS3Metric, dualS3BField)`. -/
theorem ybOdd2_restrict_to_dualS3 (c₁ c₂ t : ℝ) (θ : Fin 3 → ℝ) :
    let x := restrictYBOddToDualMap 1 c₁ c₂ θ
    (ybOddMetric 2 (t / 2) x).submatrix (restrictYBOddToDualIdx 1) (restrictYBOddToDualIdx 1) =
        dualS3Metric (kappaRG 2 1 t) θ ∧
      (ybOddBField 2 (t / 2) x).submatrix (restrictYBOddToDualIdx 1) (restrictYBOddToDualIdx 1) =
        dualS3BField (kappaRG 2 1 t) θ := by
  have h := ybOdd_restrict_to_dualOdd 1 c₁ c₂ t θ
  have hnum : ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) * t = t / 2 := by norm_num; ring
  rw [hnum, (dualOdd_one_eq_dualS3 t θ).1, (dualOdd_one_eq_dualS3 t θ).2.1] at h
  exact h

/-- **$\mathrm{YB}\text{-}\mathbb{S}^7 \to \mathrm{dual}\text{-}\mathbb{S}^5$ diagram (eq.
(3.41), `S5-S7-S5-dual`)**: setting $\phi_1 = c_1$ and $\chi = c_2$ pulls back
`(ybOddMetric 3, ybOddBField 3)` at $\kappa(2t/3) = -\tanh(4t)$ (with $(\phi_2, \theta_3)$
ordered as $(\theta_3, \phi_2)$) to `(dualS5Metric, dualS5BField)`. -/
theorem ybOdd3_restrict_to_dualS5 (c₁ c₂ t : ℝ) (θ : Fin 5 → ℝ) :
    let e := Equiv.swap (2 : Fin 5) 3
    let idx := fun i ↦ restrictYBOddToDualIdx 2 (e i)
    let x := restrictYBOddToDualMap 2 c₁ c₂ (θ ∘ e.symm)
    (ybOddMetric 3 (2 * t / 3) x).submatrix idx idx = dualS5Metric (kappaRG 4 1 t) θ ∧
      (ybOddBField 3 (2 * t / 3) x).submatrix idx idx = dualS5BField (kappaRG 4 1 t) θ := by
  intro e idx x
  have h := ybOdd_restrict_to_dualOdd 2 c₁ c₂ t (θ ∘ e.symm)
  have hnum : ((2 : ℕ) : ℝ) / ((2 : ℕ) + 1) * t = 2 * t / 3 := by norm_num; ring
  rw [hnum] at h
  refine ⟨?_, ?_⟩
  · have hsub := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M.submatrix e e) h.1
    rw [Matrix.submatrix_submatrix, (dualOdd_two_swap_eq_dualS5 t θ).1] at hsub
    exact hsub
  · have hsub := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M.submatrix e e) h.2
    rw [Matrix.submatrix_submatrix, (dualOdd_two_swap_eq_dualS5 t θ).2.1] at hsub
    exact hsub

end Papers.arxiv_2505_22589
