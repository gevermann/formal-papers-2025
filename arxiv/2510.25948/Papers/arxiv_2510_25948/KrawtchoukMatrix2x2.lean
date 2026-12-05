module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25948.KrawtchoukMatrix

/-!
# Explicit $2 \times 2$ Krawtchouk Matrix-Valued Orthogonal Polynomials

Formalization of the explicit $2 \times 2$ Krawtchouk MVOP formulas in Section 4.1
(`MVOP_algebrav4.tex`, `lines 748–787`) of Labriet–Morey–Vinet, *Algebraic interpretation of
discrete families of matrix valued orthogonal polynomials* (`arXiv:2510.25948v2`).

- **Main declarations**: `krawtchoukAlternantL_two_eq`, `krawtchoukAlternantL_two_inv_eq`,
  `krawtchoukWeightMat_two_eq`, `krawtchoukA_two_eq`, `krawtchoukB_two_eq`,
  `krawtchoukAlternantR_two_eq`, `krawtchoukMVOP_two_eval_eq`, `krawtchoukTheta_two_eq`,
  `krawtchoukTheta_two_eq_lambda_sq`.
- **Source correspondence**: `MVOP_algebrav4.tex`, `lines 748–787` (`L(j)`, `L(j)⁻¹`, `W(j)`,
  `A_k`, `B_k`, `R_k(j)`, `Π_k(θ_j)`, and `θ_j`).
- **Source notes**: `arXiv:2510.25948v2` (`MVOP_algebrav4.tex`, `line 787`) fixes the spectral
  argument to `θ_j = L(j) diag(μ_{2j}^2, μ_{2j+1}^2) L(j)⁻¹` (agreeing with `P^2` since
  `(m - 2x)^2 = (2x - m)^2 = μ_x^2`; see `krawtchoukTheta_two_eq` and
  `krawtchoukTheta_two_eq_lambda_sq`), and `lines 773, 775` use notation `\rho_m^{-2}` for
  `(\rho_m^-)²`.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Module

section ExplicitTwoByTwo

private lemma krawtchoukKNormalized_zero (m : ℕ) (a : ℝ) (s : ℕ) :
    krawtchoukKNormalized m a 0 s = 1 := by
  simp [krawtchoukKNormalized_def, krawtchoukNorm_def]

/-- Explicit $2 \times 2$ alternant matrix `L(j)` (`MVOP_algebrav4.tex`, `lines 749–754`). -/
theorem krawtchoukAlternantL_two_eq (N : ℕ) (a : ℝ) (j : ℕ) :
    krawtchoukAlternantL 2 N a j = Matrix.of
      ![![1, 1],
        ![(krawtchoukKNormalized (2 * N + 1) a 1 (2 * j) : ℂ),
          (krawtchoukKNormalized (2 * N + 1) a 1 (2 * j + 1) : ℂ)]] := by
  ext r s
  have hm : 2 * N + 2 - 1 = 2 * N + 1 := by omega
  fin_cases r <;> fin_cases s <;>
    simp [krawtchoukAlternantL_apply, hm, krawtchoukKNormalized_zero]

/-- Explicit $2 \times 2$ inverse alternant matrix `L(j)⁻¹`
(`MVOP_algebrav4.tex`, `lines 756–761`). -/
theorem krawtchoukAlternantL_two_inv_eq (N : ℕ) {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : ℕ) :
    let m := 2 * N + 1
    let p := krawtchoukPParam a
    let h1 := krawtchoukNorm m p 1
    (krawtchoukAlternantL 2 N a j)⁻¹ = ((-p * (m : ℝ) : ℝ) : ℂ) • Matrix.of
      ![![(scalarKrawtchoukPoly 1 (2 * j + 1) p m : ℂ), (-Real.sqrt h1 : ℂ)],
        ![(-scalarKrawtchoukPoly 1 (2 * j) p m : ℂ), (Real.sqrt h1 : ℂ)]] := by
  intro m p h1
  refine Matrix.inv_eq_right_inv ?_
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hm1 : 1 ≤ m := by omega
  have hh1 : 0 < h1 := krawtchoukNorm_pos hp0 hp1 hm1
  have hsqrt : Real.sqrt h1 ≠ 0 := Real.sqrt_ne_zero'.mpr hh1
  have hdiff : (-p * (m : ℝ)) *
      (scalarKrawtchoukPoly 1 (2 * j + 1) p m - scalarKrawtchoukPoly 1 (2 * j) p m) = 1 := by
    rw [scalarKrawtchoukPoly_one hm1 p, scalarKrawtchoukPoly_one hm1 p]
    have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [m, p] at hm_ne ⊢
    field_simp [hp0.ne', hm_ne]; push_cast; ring
  rw [krawtchoukAlternantL_two_eq]
  ext r s
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, Fin.reduceEq, krawtchoukKNormalized_def,
      one_mul] <;>
    simp only [← Complex.ofReal_one, ← Complex.ofReal_zero, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
  · refine congrArg Complex.ofReal ?_
    linear_combination hdiff
  · refine congrArg Complex.ofReal ?_; ring
  · refine congrArg Complex.ofReal ?_; ring
  · refine congrArg Complex.ofReal ?_
    have hmul : (Real.sqrt h1)⁻¹ * Real.sqrt h1 = 1 := inv_mul_cancel₀ hsqrt
    change (-p * (m : ℝ)) *
        ((Real.sqrt h1)⁻¹ * scalarKrawtchoukPoly 1 (2 * j) p m * (-Real.sqrt h1) +
         (Real.sqrt h1)⁻¹ * scalarKrawtchoukPoly 1 (2 * j + 1) p m * Real.sqrt h1) = 1
    linear_combination hdiff + (-p * (m : ℝ)) *
      (scalarKrawtchoukPoly 1 (2 * j + 1) p m - scalarKrawtchoukPoly 1 (2 * j) p m) * hmul

/-- Explicit $2 \times 2$ weight factorization `W(j) = L(j) diag(w_{2j}, w_{2j+1}) L(j)^ᴴ`
(`MVOP_algebrav4.tex`, `line 762`). -/
theorem krawtchoukWeightMat_two_eq (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) :
    krawtchoukWeightMat 2 N a ha0 haπ j =
      krawtchoukAlternantL 2 N a j.1 *
        Matrix.diagonal ![(krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) (2 * j.1) : ℂ),
          (krawtchoukWeight (2 * N + 1) (krawtchoukPParam a) (2 * j.1 + 1) : ℂ)] *
        (krawtchoukAlternantL 2 N a j.1)ᴴ := by
  have hfac := (krawtchoukAlternant_factorization 2 N a ha0 haπ).2.2.1 j
  rw [hfac]
  congr 2; ext r s; fin_cases r <;> fin_cases s <;>
    simp [krawtchoukDiagW_def, show 2 * N + 2 - 1 = 2 * N + 1 by omega]

private lemma krawtchoukP_ket_uncond (m : ℕ) (a : ℝ) (s : Fin (m + 1)) :
    krawtchoukP m a (krawtchoukKet m s) =
      ((Real.sin a * krawtchoukRhoMinus m (s.1 + 1) : ℝ) : ℂ) •
        krawtchoukKet m ⟨min (s.1 + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
      ((Real.cos a * krawtchoukLambda m s.1 : ℝ) : ℂ) • krawtchoukKet m s +
      ((Real.sin a * krawtchoukRhoMinus m s.1 : ℝ) : ℂ) •
        krawtchoukKet m ⟨s.1 - 1, by omega⟩ := by
  rw [krawtchoukP_ket, krawtchoukRhoPlus_eq_rhoMinus_succ]
  have hrm0 : krawtchoukRhoMinus m 0 = 0 := krawtchoukRhoMinus_zero m
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (by simp [Complex.ofReal_mul])) ?_
  · split_ifs with hs1
    · rw [Complex.ofReal_mul]; congr 2; ext; exact (min_eq_left hs1).symm
    · have : s.1 + 1 = m + 1 := by omega
      simp [this]
  · split_ifs with hs0
    · simp [Complex.ofReal_mul]
    · have : s.1 = 0 := by omega
      simp [this, hrm0]

private lemma inner_krawtchoukP_sq (m : ℕ) (a : ℝ) (t s : Fin (m + 1)) :
    let δ : ℕ → ℕ → ℝ := fun p q ↦ if p = q then 1 else 0
    let cp : ℕ → ℝ := fun r ↦ Real.sin a * krawtchoukRhoMinus m (r + 1)
    let c0 : ℕ → ℝ := fun r ↦ Real.cos a * krawtchoukLambda m r
    let cm : ℕ → ℝ := fun r ↦ Real.sin a * krawtchoukRhoMinus m r
    ⟪krawtchoukKet m t, (krawtchoukP m a ^ 2) (krawtchoukKet m s)⟫_ℂ =
      ((cp t.1 * cp s.1 * δ (t.1 + 1) (s.1 + 1) + cp t.1 * c0 s.1 * δ (t.1 + 1) s.1 +
        cp t.1 * cm s.1 * δ (t.1 + 1) (s.1 - 1) + c0 t.1 * cp s.1 * δ t.1 (s.1 + 1) +
        c0 t.1 * c0 s.1 * δ t.1 s.1 + c0 t.1 * cm s.1 * δ t.1 (s.1 - 1) +
        cm t.1 * cp s.1 * δ (t.1 - 1) (s.1 + 1) + cm t.1 * c0 s.1 * δ (t.1 - 1) s.1 +
        cm t.1 * cm s.1 * δ (t.1 - 1) (s.1 - 1) : ℝ) : ℂ) := by
  intro δ cp c0 cm
  rw [sq, mul_apply_eq_comp, ← krawtchoukP_isSymmetric m a, krawtchoukP_ket_uncond,
    krawtchoukP_ket_uncond]
  have hket (u v : Fin (m + 1)) : ⟪krawtchoukKet m u, krawtchoukKet m v⟫_ℂ = (δ u.1 v.1 : ℂ) := by
    rw [krawtchoukKet_inner_ket]
    by_cases h : u = v
    · subst h; simp [δ]
    · simp [δ, Fin.val_ne_of_ne h, h]
  have hminL (u : Fin (m + 1)) (idx : ℕ) :
      Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ (min (u.1 + 1) m) idx =
        Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ (u.1 + 1) idx := by
    by_cases hu : u.1 + 1 ≤ m
    · rw [min_eq_left hu]
    · have : u.1 + 1 = m + 1 := by omega
      simp [this]
  have hminR (u : Fin (m + 1)) (idx : ℕ) :
      Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ idx (min (u.1 + 1) m) =
        Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ idx (u.1 + 1) := by
    by_cases hu : u.1 + 1 ≤ m
    · rw [min_eq_left hu]
    · have : u.1 + 1 = m + 1 := by omega
      simp [this]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hket, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  refine congrArg Complex.ofReal ?_
  have hminLL :
      (Real.sin a * krawtchoukRhoMinus m (s.1 + 1)) *
          ((Real.sin a * krawtchoukRhoMinus m (t.1 + 1)) *
            δ (min (t.1 + 1) m) (min (s.1 + 1) m)) =
        cp t.1 * cp s.1 * δ (t.1 + 1) (s.1 + 1) := by
    calc (Real.sin a * krawtchoukRhoMinus m (s.1 + 1)) *
          ((Real.sin a * krawtchoukRhoMinus m (t.1 + 1)) *
            δ (min (t.1 + 1) m) (min (s.1 + 1) m))
        = (Real.sin a * krawtchoukRhoMinus m (s.1 + 1)) *
            (Real.sin a * krawtchoukRhoMinus m (t.1 + 1) *
              δ (min (t.1 + 1) m) (min (s.1 + 1) m)) := rfl
      _ = (Real.sin a * krawtchoukRhoMinus m (t.1 + 1)) *
            (Real.sin a * krawtchoukRhoMinus m (s.1 + 1) *
              δ (t.1 + 1) (min (s.1 + 1) m)) := by rw [hminL]; ring
      _ = cp t.1 * cp s.1 * δ (t.1 + 1) (s.1 + 1) := by rw [hminR]; dsimp [cp]; ring
  have hmin1 (u : Fin (m + 1)) (idx : ℕ) (x : ℝ) :
      x * ((Real.sin a * krawtchoukRhoMinus m (u.1 + 1)) * δ (min (u.1 + 1) m) idx) =
        x * (Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ (u.1 + 1) idx) := by
    rw [hminL]
  have hmin2 (u : Fin (m + 1)) (idx : ℕ) (x : ℝ) :
      (Real.sin a * krawtchoukRhoMinus m (u.1 + 1)) * (x * δ idx (min (u.1 + 1) m)) =
        x * (Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ idx (u.1 + 1)) := by
    calc (Real.sin a * krawtchoukRhoMinus m (u.1 + 1)) * (x * δ idx (min (u.1 + 1) m))
        = x * (Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ idx (min (u.1 + 1) m)) := by ring
      _ = x * (Real.sin a * krawtchoukRhoMinus m (u.1 + 1) * δ idx (u.1 + 1)) := by rw [hminR]
  simp only [mul_add]
  rw [hminLL, hmin1 t s.1, hmin1 t (s.1 - 1), hmin2 s t.1, hmin2 s (t.1 - 1)]
  dsimp only [cp, c0, cm]; ring

private lemma inner_krawtchoukP_sq_diag (m : ℕ) (a : ℝ) (t : Fin (m + 1)) :
    ⟪krawtchoukKet m t, (krawtchoukP m a ^ 2) (krawtchoukKet m t)⟫_ℂ =
      ((Real.sin a ^ 2 * krawtchoukRhoMinus m t.1 ^ 2 +
        Real.sin a ^ 2 * krawtchoukRhoMinus m (t.1 + 1) ^ 2 +
        Real.cos a ^ 2 * krawtchoukLambda m t.1 ^ 2 : ℝ) : ℂ) := by
  have hrm0 : krawtchoukRhoMinus m 0 = 0 := krawtchoukRhoMinus_zero m
  rw [inner_krawtchoukP_sq]; refine congrArg Complex.ofReal ?_; dsimp only
  cases h : t.1 with
  | zero => simp [hrm0]; ring
  | succ u =>
    simp [show u + 1 + 1 ≠ u by omega, show u ≠ u + 1 + 1 by omega]; ring

private lemma inner_krawtchoukP_sq_add_one (m : ℕ) (a : ℝ) (t : Fin (m + 1))
    (ht : t.1 + 1 ≤ m) :
    ⟪krawtchoukKet m t, (krawtchoukP m a ^ 2) (krawtchoukKet m ⟨t.1 + 1, by omega⟩)⟫_ℂ =
      ((Real.sin a * Real.cos a * (krawtchoukLambda m t.1 * krawtchoukRhoMinus m (t.1 + 1) +
        krawtchoukRhoMinus m (t.1 + 1) * krawtchoukLambda m (t.1 + 1)) : ℝ) : ℂ) := by
  have hrm0 : krawtchoukRhoMinus m 0 = 0 := krawtchoukRhoMinus_zero m
  rw [inner_krawtchoukP_sq]; refine congrArg Complex.ofReal ?_; dsimp only
  cases h : t.1 with
  | zero => simp [hrm0]; ring
  | succ u =>
    simp [show u ≠ u + 1 + 2 by omega, show u ≠ u + 1 + 1 by omega]; ring

private lemma inner_krawtchoukP_sq_add_two (m : ℕ) (a : ℝ) (t : Fin (m + 1))
    (ht : t.1 + 2 ≤ m) :
    ⟪krawtchoukKet m t, (krawtchoukP m a ^ 2) (krawtchoukKet m ⟨t.1 + 2, by omega⟩)⟫_ℂ =
      ((Real.sin a ^ 2 * krawtchoukRhoMinus m (t.1 + 2) *
        krawtchoukRhoMinus m (t.1 + 1) : ℝ) : ℂ) := by
  rw [inner_krawtchoukP_sq]; refine congrArg Complex.ofReal ?_; dsimp only
  simp [show t.1 ≠ t.1 + 3 by omega, show t.1 - 1 ≠ t.1 + 3 by omega,
    show t.1 - 1 ≠ t.1 + 2 by omega, show t.1 - 1 ≠ t.1 + 1 by omega]; ring

private lemma inner_krawtchoukP_sq_zero_of_lt (m : ℕ) (a : ℝ) {t s : Fin (m + 1)}
    (hts : t.1 + 2 < s.1) :
    ⟪krawtchoukKet m t, (krawtchoukP m a ^ 2) (krawtchoukKet m s)⟫_ℂ = 0 := by
  rw [inner_krawtchoukP_sq]; refine (congrArg Complex.ofReal ?_).trans Complex.ofReal_zero
  dsimp only
  simp [show t.1 + 1 ≠ s.1 by omega, show t.1 + 1 ≠ s.1 - 1 by omega,
    show t.1 ≠ s.1 + 1 by omega, show t.1 ≠ s.1 by omega, show t.1 ≠ s.1 - 1 by omega,
    show t.1 - 1 ≠ s.1 + 1 by omega, show t.1 - 1 ≠ s.1 by omega,
    show t.1 - 1 ≠ s.1 - 1 by omega]

private lemma inner_krawtchoukP_sq_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂) (a : ℝ)
    (t₁ s₁ : Fin (m₁ + 1)) (t₂ s₂ : Fin (m₂ + 1)) (ht : t₁.1 = t₂.1) (hs : s₁.1 = s₂.1) :
    ⟪krawtchoukKet m₁ t₁, (krawtchoukP m₁ a ^ 2) (krawtchoukKet m₁ s₁)⟫_ℂ =
      ⟪krawtchoukKet m₂ t₂, (krawtchoukP m₂ a ^ 2) (krawtchoukKet m₂ s₂)⟫_ℂ := by
  subst hm; rw [Fin.ext ht, Fin.ext hs]

/-- Explicit $2 \times 2$ upper-triangular recurrence block `A_k`
(`1 ≤ k`, `MVOP_algebrav4.tex`, `lines 763–769`). -/
theorem krawtchoukA_two_eq (N : ℕ) (a : ℝ) (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    let m := 2 * N + 1
    krawtchoukA 2 N a k = Matrix.of
      ![![((Real.sin a ^ 2 * krawtchoukRhoMinus m (2 * k.1) *
            krawtchoukRhoMinus m (2 * k.1 - 1) : ℝ) : ℂ),
          ((Real.sin a * Real.cos a * krawtchoukRhoMinus m (2 * k.1) *
            (krawtchoukLambda m (2 * k.1) + krawtchoukLambda m (2 * k.1 - 1)) : ℝ) : ℂ)],
        ![0, ((Real.sin a ^ 2 * krawtchoukRhoMinus m (2 * k.1) *
            krawtchoukRhoMinus m (2 * k.1 + 1) : ℝ) : ℂ)]] := by
  intro m
  have hk0 : 0 < k.1 := hk
  have hklt : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
  have hm_eq : 2 * N + 2 - 1 = m := by omega
  ext r c
  simp only [krawtchoukA_apply_pos _ _ _ hk0, matInner_fun_apply, LinearMap.mapMatrixModule_apply,
    LinearMap.compLeft_apply, Function.comp_apply, krawtchoukBlockE_apply]
  fin_cases r <;> fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * (k.1 - 1), by dsimp [m]; omega⟩
      ⟨2 * (k.1 - 1) + 2, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val])
      (by simp [krawtchoukBlockIndexEquiv_val]; omega),
      inner_krawtchoukP_sq_add_two m a ⟨2 * (k.1 - 1), by dsimp [m]; omega⟩ (by dsimp [m]; omega)]
    exact congrArg Complex.ofReal (by
      rw [show 2 * (k.1 - 1) + 2 = 2 * k.1 by omega,
        show 2 * (k.1 - 1) + 1 = 2 * k.1 - 1 by omega])
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * k.1 - 1, by dsimp [m]; omega⟩
      ⟨(2 * k.1 - 1) + 1, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val]; omega)
      (by simp [krawtchoukBlockIndexEquiv_val]; omega),
      inner_krawtchoukP_sq_add_one m a ⟨2 * k.1 - 1, by dsimp [m]; omega⟩ (by dsimp [m]; omega)]
    exact congrArg Complex.ofReal (by rw [show 2 * k.1 - 1 + 1 = 2 * k.1 by omega]; ring)
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * (k.1 - 1), by dsimp [m]; omega⟩
      ⟨2 * k.1 + 1, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val])
      (by simp [krawtchoukBlockIndexEquiv_val])]
    exact inner_krawtchoukP_sq_zero_of_lt m a (by dsimp; omega)
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * k.1 - 1, by dsimp [m]; omega⟩
      ⟨(2 * k.1 - 1) + 2, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val]; omega)
      (by simp [krawtchoukBlockIndexEquiv_val]; omega),
      inner_krawtchoukP_sq_add_two m a ⟨2 * k.1 - 1, by dsimp [m]; omega⟩ (by dsimp [m]; omega)]
    exact congrArg Complex.ofReal (by
      rw [show 2 * k.1 - 1 + 2 = 2 * k.1 + 1 by omega,
        show 2 * k.1 - 1 + 1 = 2 * k.1 by omega]; ring)

/-- Explicit $2 \times 2$ Hermitian recurrence block `B_k` (`MVOP_algebrav4.tex`, `lines 771–777`;
`lines 773, 775` use `\rho_m^{-2}` for `(\rho_m^-)²`). -/
theorem krawtchoukB_two_eq (N : ℕ) (a : ℝ) (k : Fin (N + 1)) :
    let m := 2 * N + 1
    krawtchoukB 2 N a k = Matrix.of
      ![![((Real.sin a ^ 2 * krawtchoukRhoMinus m (2 * k.1) ^ 2 +
            Real.sin a ^ 2 * krawtchoukRhoMinus m (2 * k.1 + 1) ^ 2 +
            Real.cos a ^ 2 * krawtchoukLambda m (2 * k.1) ^ 2 : ℝ) : ℂ),
          ((Real.sin a * Real.cos a *
            (krawtchoukLambda m (2 * k.1) * krawtchoukRhoMinus m (2 * k.1 + 1) +
              krawtchoukRhoMinus m (2 * k.1 + 1) * krawtchoukLambda m (2 * k.1 + 1)) : ℝ) : ℂ)],
        ![((Real.sin a * Real.cos a *
            (krawtchoukLambda m (2 * k.1) * krawtchoukRhoMinus m (2 * k.1 + 1) +
              krawtchoukRhoMinus m (2 * k.1 + 1) * krawtchoukLambda m (2 * k.1 + 1)) : ℝ) : ℂ),
          ((Real.sin a ^ 2 * krawtchoukRhoMinus m (2 * k.1 + 1) ^ 2 +
            Real.sin a ^ 2 * krawtchoukRhoMinus m (2 * k.1 + 2) ^ 2 +
            Real.cos a ^ 2 * krawtchoukLambda m (2 * k.1 + 1) ^ 2 : ℝ) : ℂ)]] := by
  intro m
  have hklt : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
  have hm_eq : 2 * N + 2 - 1 = m := by omega
  have hsym2 : (krawtchoukP m a ^ 2).IsSymmetric := fun x y ↦ by
    simp only [sq, mul_apply_eq_comp]; rw [krawtchoukP_isSymmetric, krawtchoukP_isSymmetric]
  ext r c
  simp only [krawtchoukB_def, matInner_fun_apply, LinearMap.mapMatrixModule_apply,
    LinearMap.compLeft_apply, Function.comp_apply, krawtchoukBlockE_apply]
  fin_cases r <;> fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * k.1, by dsimp [m]; omega⟩
      ⟨2 * k.1, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val])
      (by simp [krawtchoukBlockIndexEquiv_val]),
      inner_krawtchoukP_sq_diag m a ⟨2 * k.1, by dsimp [m]; omega⟩]
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * k.1 + 1, by dsimp [m]; omega⟩
      ⟨2 * k.1, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val])
      (by simp [krawtchoukBlockIndexEquiv_val]),
      ← inner_conj_symm, hsym2,
      inner_krawtchoukP_sq_add_one m a ⟨2 * k.1, by dsimp [m]; omega⟩ (by dsimp [m]; omega),
      Complex.conj_ofReal]
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * k.1, by dsimp [m]; omega⟩
      ⟨2 * k.1 + 1, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val])
      (by simp [krawtchoukBlockIndexEquiv_val]),
      inner_krawtchoukP_sq_add_one m a ⟨2 * k.1, by dsimp [m]; omega⟩ (by dsimp [m]; omega)]
  · rw [inner_krawtchoukP_sq_cast hm_eq a _ _ ⟨2 * k.1 + 1, by dsimp [m]; omega⟩
      ⟨2 * k.1 + 1, by dsimp [m]; omega⟩ (by simp [krawtchoukBlockIndexEquiv_val])
      (by simp [krawtchoukBlockIndexEquiv_val]),
      inner_krawtchoukP_sq_diag m a ⟨2 * k.1 + 1, by dsimp [m]; omega⟩]

/-- Explicit $2 \times 2$ block polynomial matrix `R_k(j)`
(`MVOP_algebrav4.tex`, `lines 781–786`). -/
theorem krawtchoukAlternantR_two_eq (N : ℕ) (a : ℝ) (k j : ℕ) :
    krawtchoukAlternantR 2 N a k j = Matrix.of
      ![![(krawtchoukKNormalized (2 * N + 1) a (2 * k) (2 * j) : ℂ),
          (krawtchoukKNormalized (2 * N + 1) a (2 * k) (2 * j + 1) : ℂ)],
        ![(krawtchoukKNormalized (2 * N + 1) a (2 * k + 1) (2 * j) : ℂ),
          (krawtchoukKNormalized (2 * N + 1) a (2 * k + 1) (2 * j + 1) : ℂ)]] := by
  have hm : 2 * N + 2 - 1 = 2 * N + 1 := by omega
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [krawtchoukAlternantR_apply, hm]

/-- Explicit $2 \times 2$ alternant evaluation formula `Π_k(θ_j) = R_k(j) L(j)⁻¹`
(`MVOP_algebrav4.tex`, `line 780`). -/
theorem krawtchoukMVOP_two_eval_eq (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (k j : Fin (N + 1)) :
    (krawtchoukMVOP 2 N a k.1).eval (krawtchoukTheta 2 N a ha0 haπ j) =
      krawtchoukAlternantR 2 N a k.1 j.1 * (krawtchoukAlternantL 2 N a j.1)⁻¹ := by
  rw [(krawtchoukMVOP_orthogonality 2 N a ha0 haπ).2.2.1 k j, Matrix.nonsing_inv_eq_ringInverse]

/-- Spectral argument `θ_j = L(j) diag((m - 2(2j))^2, (m - 2(2j+1))^2) L(j)⁻¹`
(`MVOP_algebrav4.tex`, `line 787`), where `(m - 2x)^2 = (2x - m)^2 = (krawtchoukLambda m x)^2`
so `diag(μ_{2j}^2, μ_{2j+1}^2)` agrees with the eigenvalues of `P^2`. -/
theorem krawtchoukTheta_two_eq (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) :
    let m := 2 * N + 1
    let L := krawtchoukAlternantL 2 N a j.1
    krawtchoukTheta 2 N a ha0 haπ j =
      L * Matrix.diagonal ![((m : ℂ) - 2 * ((2 * j.1 : ℕ) : ℂ)) ^ 2,
        ((m : ℂ) - 2 * ((2 * j.1 + 1 : ℕ) : ℂ)) ^ 2] * L⁻¹ := by
  intro m L
  let p := krawtchoukPParam a
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  let Dsq : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun ℓ : Fin 2 ↦ (Real.sqrt (krawtchoukWeight m p (2 * j.1 + ℓ.1)) : ℂ)
  have hDsq : IsUnit Dsq := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (krawtchoukWeight_pos hp0 hp1 (by
        have := j.2; have := ℓ.2; omega))))
  have hfac : matInner (n := 2) (krawtchoukBlockE 2 N 0)
      (krawtchoukBlockPhi 2 N a ha0 haπ j) = L * Dsq := by
    simpa [L, p, Dsq, show 2 * N + 2 - 1 = m by omega] using
      (krawtchoukAlternant_factorization 2 N a ha0 haπ).1 j
  have hαh : (krawtchoukAlpha 2 N j)ᴴ = krawtchoukAlpha 2 N j := by
    ext r c; by_cases hrc : r = c
    · subst hrc; simp [krawtchoukAlpha_def, conjTranspose_apply]
    · simp [krawtchoukAlpha_def, hrc, Ne.symm hrc]
  have hcomm : Dsq * krawtchoukAlpha 2 N j = krawtchoukAlpha 2 N j * Dsq := by
    ext r c; by_cases hrc : r = c <;> simp [Dsq, krawtchoukAlpha_def, hrc, mul_comm]
  have hL : IsUnit L := krawtchoukAlternantL_isUnit 2 N a ha0 haπ j.1
  change matInner (n := 2) (krawtchoukBlockE 2 N 0) (krawtchoukBlockPhi 2 N a ha0 haπ j) *
      (krawtchoukAlpha 2 N j)ᴴ *
      Ring.inverse (matInner (n := 2) (krawtchoukBlockE 2 N 0)
        (krawtchoukBlockPhi 2 N a ha0 haπ j)) = _
  rw [hfac, hαh, Ring.inverse_mul (Or.inl hL), Matrix.nonsing_inv_eq_ringInverse]
  change L * Dsq * krawtchoukAlpha 2 N j * (Ring.inverse Dsq * Ring.inverse L) = _
  rw [show L * Dsq * krawtchoukAlpha 2 N j * (Ring.inverse Dsq * Ring.inverse L) =
      L * (Dsq * krawtchoukAlpha 2 N j) * Ring.inverse Dsq * Ring.inverse L by noncomm_ring,
    hcomm, show L * (krawtchoukAlpha 2 N j * Dsq) * Ring.inverse Dsq * Ring.inverse L =
      L * krawtchoukAlpha 2 N j * (Dsq * Ring.inverse Dsq) * Ring.inverse L by noncomm_ring,
    Ring.mul_inverse_cancel _ hDsq, mul_one]
  congr 2; ext r c; fin_cases r <;> fin_cases c <;>
    simp [krawtchoukAlpha_def, show 2 * N + 2 - 1 = m by omega]

/-- Spectral argument `θ_j = L(j) diag(μ_{2j}^2, μ_{2j+1}^2) L(j)⁻¹` written directly in terms of
`krawtchoukLambda (2 * N + 1) x = 2x - m` (`MVOP_algebrav4.tex`, `line 787`). -/
theorem krawtchoukTheta_two_eq_lambda_sq (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) :
    let L := krawtchoukAlternantL 2 N a j.1
    krawtchoukTheta 2 N a ha0 haπ j =
      L * Matrix.diagonal ![((krawtchoukLambda (2 * N + 1) (2 * j.1) : ℂ) ^ 2),
        ((krawtchoukLambda (2 * N + 1) (2 * j.1 + 1) : ℂ) ^ 2)] * L⁻¹ := by
  intro L
  rw [krawtchoukTheta_two_eq N a ha0 haπ j]
  have hsq (x : ℕ) : (((2 * N + 1 : ℕ) : ℂ) - 2 * (x : ℂ)) ^ 2 =
      ((krawtchoukLambda (2 * N + 1) x : ℂ) ^ 2) := by
    rw [krawtchoukLambda_eq]
    push_cast
    ring
  rw [hsq (2 * j.1), hsq (2 * j.1 + 1)]

end ExplicitTwoByTwo

end Papers.arxiv_2510_25948
