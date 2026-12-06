module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2503_19899.R2Observability

/-!
# Observability on the Subgroups of $R_3$, $R_{3,\lambda}$, $R'_{3,\lambda}$, and $E$

This module formalizes Subsections 3.3, 3.4, and 3.5 (lines 927–1087) of Victor Ayala,
Thiago Matheus Cavalheiro, and Alexandre José Santana,
*"Observability on the classes of non-nilpotent solvable three-dimensional Lie groups"*
(`arXiv:2503.19899v1`):

1. **Subgroups and observability on $R_3$ (Subsection 3.3, lines 927–996)**:
   the five simply connected subgroups $G_1, \dots, G_5 \le R_3$, their explicit group isomorphisms
   onto $\mathrm{Aff}^+_2(\mathbb{R})$, $\mathbb{R}^2$, and $\mathbb{R}$, the homomorphisms
   $h : R_3 \to G_i$, their kernels, local and global observability for $G_1$ ($\beta_3 \ne 0$,
   requiring $[\mathcal{D}^*] \simeq \begin{bmatrix} a & -b \\ b & a \end{bmatrix}$ with $b \ne 0$),
   and non-observability for $\beta_3 = 0$ and for $G_2, G_3, G_4, G_5$.
2. **Subgroups and observability on $R_{3,\lambda}$ (Subsection 3.4, lines 997–1063)**:
   the six simply connected subgroups $G_1, \dots, G_6 \le R_{3,\lambda}$, the explicit isomorphism
   `AffPlus2R ≃* r3LambdaSubgroupG3 lam` via $(t, x) \mapsto (\lambda^{-1} t, 0, x)$ for
   $\lambda \ne 0$ (line 1015), the homomorphisms $h : R_{3,\lambda} \to G_i$ (including both
   $h_1(t, x, y) = (t, 0, \beta_3 y)$ via `r3LambdaHomG3` and the coordinate-swap repair
   $h_2(t, x, y) = (\lambda^{-1} t, 0, \beta_2 x)$ for $\lambda \ne 0$ via `r3LambdaHomG3'` into
   $G_3$), and the complete local and global observability classification across $G_1, \dots, G_6$.
3. **Subgroups and non-observability on $R'_{3,\lambda}$ and $E$
   (Subsection 3.5, lines 1064–1087)**:
   the simply connected subgroups $G_1 = \{0\} \times \mathbb{R}^2$ and
   $G_2 = \mathbb{R} \times \{0\}^2$, the homomorphisms $h : R'_{3,\lambda} \to G_i$ (and
   $E = R'_{3,0}$), their kernels $\{G, \{t = 0\}\}$, and universal failure of local
   observability on $R'_{3,\lambda}$ and $E$.

## Main declarations

* `r3SubgroupG1`, `r3SubgroupG2`, `r3SubgroupG3`, `r3SubgroupG4`, `r3SubgroupG5`,
  `r3SubgroupG1MulEquiv`, `r3HomG1`, `r3HomG2`, `r3HomG3`, `r3HomG4`, `r3HomG5`,
  `r3Group_observability`: subgroups, homomorphisms, and observability on $R_3$.
* `r3LambdaSubgroupG1`, `r3LambdaSubgroupG2`, `r3LambdaSubgroupG3`, `r3LambdaSubgroupG4`,
  `r3LambdaSubgroupG5`, `r3LambdaSubgroupG6`, `r3LambdaSubgroupG2MulEquiv`,
  `r3LambdaSubgroupG3MulEquiv`, `r3LambdaHomG1`, `r3LambdaHomG2`, `r3LambdaHomG3`,
  `r3LambdaHomG3'`, `r3LambdaHomG4`, `r3LambdaHomG5`, `r3LambdaHomG6`,
  `r3LambdaGroup_observability`: subgroups, homomorphisms, and observability on $R_{3,\lambda}$.
* `r3LambdaPrimeSubgroupG1`, `r3LambdaPrimeSubgroupG2`, `eSubgroupG1`, `eSubgroupG2`,
  `r3LambdaPrimeHomG1`, `r3LambdaPrimeHomG2`, `r3LambdaPrimeGroup_not_locallyObservable`,
  `eGroup_not_locallyObservable`: subgroups, homomorphisms, and non-observability on
  $R'_{3,\lambda}$ and $E$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.19899v1`), Subsections 3.3–3.5
(lines 927–1087):
* Subsection 3.3 (lines 927–996): `r3SubgroupG1`–`r3SubgroupG5`, `r3HomG1`–`r3HomG5`,
  `r3Group_observability`.
* Subsection 3.4 (lines 997–1063): `r3LambdaSubgroupG1`–`r3LambdaSubgroupG6`,
  `r3LambdaSubgroupG3MulEquiv` (line 1015), `r3LambdaHomG1`–`r3LambdaHomG6` and
  `r3LambdaHomG3'`, `r3LambdaGroup_observability`.
* Subsection 3.5 (lines 1064–1087): `r3LambdaPrimeSubgroupG1`–`r3LambdaPrimeSubgroupG2`,
  `eSubgroupG1`–`eSubgroupG2`, `r3LambdaPrimeHomG1`–`r3LambdaPrimeHomG2`,
  `r3LambdaPrimeGroup_not_locallyObservable`, `eGroup_not_locallyObservable`.

## Formalization Notes

* In `arXiv:2503.19899v1`, Section 3.4.3 (line 1046), for $G_3 = \mathbb{R} \times \{0\} \times
  \mathbb{R} \le R_{3,\lambda}$, the paper writes $h(t, x, y) = (\lambda^{-1} t, \beta_2 x, 0)$,
  which lands in $G_2$ rather than $G_3$ and is not a homomorphism for $\lambda \ne 1$. Two valid
  continuous homomorphism families into $G_3$ are formalized: the coordinate-swap repair
  $h_2(t, x, y) = (\lambda^{-1} t, 0, \beta_2 x)$ for $\lambda \ne 0$ (`r3LambdaHomG3'`, obtained
  by composing `r3LambdaHomG2` with the $G_2 \simeq^* \mathrm{Aff}^+_2(\mathbb{R}) \simeq^* G_3$
  isomorphism of line 1015), whose kernel is $G_6 = \{t = x = 0\}$ for $\beta_2 \ne 0$ and
  $G_1 = \{t = 0\}$ for $\beta_2 = 0$; and the direct homomorphism
  $h_1(t, x, y) = (t, 0, \beta_3 y)$ (`r3LambdaHomG3`, valid for all $\lambda \in \mathbb{R}$),
  whose kernel is $G_5 = \{t = y = 0\}$ for $\beta_3 \ne 0$ and $G_1 = \{t = 0\}$ for
  $\beta_3 = 0$. `r3LambdaGroup_observability` proves the complete local and global observability
  classification for both $G_5$ and $G_6$.
-/

public section

namespace Papers.arxiv_2503_19899

open LieGroup
open scoped Matrix

noncomputable section

/-! ### 1. General Fiber Observability Helpers for `{t = x = 0}` and `{t = y = 0}` -/

section GeneralFiberCriteria

/-- Generalization of Proposition 3.1 / 3.4 / 3.8 / 3.10 to any structure matrix `θ`:
for `K = {p | p.x = 0 ∧ p.t = 0}`, `(X, π_K)` is locally and globally observable when
`P * Dstar * P⁻¹ = jordanMat2 lam` with `(P⁻¹) 0 0 ≠ 0` or `[D^*] ~ rotScaleMat2 a b` (`b ≠ 0`),
and not locally observable when `P * Dstar * P⁻¹ = diagMat2 lam mu` with `(P⁻¹) 0 1 = 0`. -/
theorem semidirect_tx_zero_observability (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ))
    (hK : ∀ p : SemidirectLieGroup3D θ, p ∈ K ↔ p.x = 0 ∧ p.t = 0) :
    (∀ (lam : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 →
      semidirectIsLocallyObservable θ Dstar ξ K ∧ semidirectIsObservable θ Dstar ξ K) ∧
    (∀ a b : ℝ, b ≠ 0 → IsSimilarGL2 Dstar (rotScaleMat2 a b) →
      semidirectIsLocallyObservable θ Dstar ξ K ∧ semidirectIsObservable θ Dstar ξ K) ∧
    (∀ (lam mu : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        diagMat2 lam mu →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 →
      ¬ semidirectIsLocallyObservable θ Dstar ξ K) := by
  obtain ⟨hobs_iff, hloc_iff⟩ := semidirectIsObservable_iff_of_subset_t_eq_zero
    (θ := θ) (Dstar := Dstar) (ξ := ξ) (K := K)
    (fun p hp ↦ ((hK p).mp hp).2)
    (fun c v hv ↦ by
      rw [hK] at hv ⊢
      refine ⟨?_, rfl⟩
      rw [SemidirectLieGroup3D.x_mk, Pi.smul_apply, smul_eq_mul]
      have hv0 : v 0 = 0 := by simpa [SemidirectLieGroup3D.x_mk] using hv.1
      rw [hv0, mul_zero])
  refine ⟨?_, ?_, ?_⟩
  · intro lam P hP hP00
    have htriv : ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := θ) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈ K) →
          v = 0 := by
      intro v hv
      let w : Fin 2 → ℝ := (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
      let c₀ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      let c₁ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      have hlin : ∀ s : ℝ,
          c₀ * ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) 0 +
          c₁ * ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) 1 = 0 := by
        intro s
        have hs := ((hK _).mp (hv s)).1
        rw [SemidirectLieGroup3D.x_mk] at hs
        have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
            jordanMat2 lam := by simpa using hP
        have hconj := exp_smul_conj_mulVec P Dstar s v
        rw [hP'] at hconj
        have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v =
            (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) := by
          calc NormedSpace.exp (s • Dstar) *ᵥ v
              = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
                  NormedSpace.exp (s • Dstar)) *ᵥ v := by simp
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((NormedSpace.exp (s • jordanMat2 lam)) *ᵥ w) := by
                rw [← hconj]
        rw [hv_eq] at hs
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c₀, c₁] using hs
      have heq0 : c₀ * w 0 + c₁ * w 1 = 0 := by
        have h0 := hlin 0
        rw [exp_smul_jordanMat2] at h0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have heq1 : c₀ * (w 0 + w 1) + c₁ * w 1 = 0 := by
        have h1 := hlin 1
        rw [exp_smul_jordanMat2] at h1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
          one_mul, zero_mul, zero_add] at h1
        have hfac : Real.exp lam * (c₀ * (w 0 + w 1) + c₁ * w 1) = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_ne_zero _)
      have hw1 : w 1 = 0 := by
        have hmul1 : c₀ * w 1 = 0 := by linear_combination heq1 - heq0
        exact (mul_eq_zero.mp hmul1).resolve_left hP00
      have hw0 : w 0 = 0 := by
        have hmul0 : c₀ * w 0 = 0 := by linear_combination heq0 - c₁ * hw1
        exact (mul_eq_zero.mp hmul0).resolve_left hP00
      have hwvec : w = 0 := by ext i; fin_cases i <;> simp [hw0, hw1]
      calc v = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v := by
            simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hwvec, Matrix.mulVec_zero]
    exact ⟨hloc_iff.mpr htriv, hobs_iff.mpr htriv⟩
  · intro a b hb hsim
    rw [isSimilarGL2_iff] at hsim
    obtain ⟨P, hP⟩ := hsim
    have htriv : ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := θ) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈ K) →
          v = 0 := by
      intro v hv
      let w : Fin 2 → ℝ := (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
      let c₀ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      let c₁ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      have hc_ne : c₀ ^ 2 + c₁ ^ 2 ≠ 0 := by
        intro hsum
        have hc0 : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hmul : (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          simp
        have h00 := congrFun (congrFun hmul 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
        change c₀ * (P : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
          c₁ * (P : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 at h00
        rw [hc0, hc1] at h00
        norm_num at h00
      have hlin : ∀ s : ℝ,
          c₀ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 0 +
          c₁ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 1 = 0 := by
        intro s
        have hs := ((hK _).mp (hv s)).1
        rw [SemidirectLieGroup3D.x_mk] at hs
        have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
            rotScaleMat2 a b := by simpa using hP
        have hconj := exp_smul_conj_mulVec P Dstar s v
        rw [hP'] at hconj
        have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v =
            (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
          calc NormedSpace.exp (s • Dstar) *ᵥ v
              = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
                  NormedSpace.exp (s • Dstar)) *ᵥ v := by simp
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
                rw [← hconj]
        rw [hv_eq] at hs
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c₀, c₁] using hs
      have heq0 : c₀ * w 0 + c₁ * w 1 = 0 := by
        have h0 := hlin 0
        rw [exp_smul_rotScaleMat2] at h0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have heq1 : c₀ * w 1 - c₁ * w 0 = 0 := by
        have hpi := hlin (Real.pi / (2 * b))
        rw [exp_smul_rotScaleMat2] at hpi
        have harg : Real.pi / (2 * b) * b = Real.pi / 2 := by field_simp [hb]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, harg, Real.cos_pi_div_two,
          Real.sin_pi_div_two, rotScaleMat2_zero_zero, rotScaleMat2_zero_one,
          rotScaleMat2_one_zero, rotScaleMat2_one_one, Matrix.smul_apply,
          smul_eq_mul, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hpi
        have hfac : Real.exp (Real.pi / (2 * b) * a) * (c₀ * w 1 - c₁ * w 0) = 0 := by
          linarith
        exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_ne_zero _)
      have hw0 : w 0 = 0 := by
        have hmul0 : (c₀ ^ 2 + c₁ ^ 2) * w 0 = 0 := by
          linear_combination c₀ * heq0 - c₁ * heq1
        exact (mul_eq_zero.mp hmul0).resolve_left hc_ne
      have hw1 : w 1 = 0 := by
        have hmul1 : (c₀ ^ 2 + c₁ ^ 2) * w 1 = 0 := by
          linear_combination c₁ * heq0 + c₀ * heq1
        exact (mul_eq_zero.mp hmul1).resolve_left hc_ne
      have hwvec : w = 0 := by ext i; fin_cases i <;> simp [hw0, hw1]
      calc v = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v := by
            simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hwvec, Matrix.mulVec_zero]
    exact ⟨hloc_iff.mpr htriv, hobs_iff.mpr htriv⟩
  · intro lam mu P hP hP01 hloc
    let v₀ : Fin 2 → ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1]
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) h0
      simp [v₀, Matrix.mulVec_mulVec] at h1
    apply hloc_iff.mp hloc v₀ (fun s ↦ ?_) |> hv₀
    rw [hK]
    refine ⟨?_, rfl⟩
    rw [SemidirectLieGroup3D.x_mk]
    have hPv : (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v₀ = ![0, 1] := by
      simp [v₀, Matrix.mulVec_mulVec]
    have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        diagMat2 lam mu := by simpa using hP
    have hconj := exp_smul_conj_mulVec P Dstar s v₀
    rw [hP', hPv] at hconj
    have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v₀ =
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![0, 1]) := by
      calc NormedSpace.exp (s • Dstar) *ᵥ v₀
          = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
              NormedSpace.exp (s • Dstar)) *ᵥ v₀ := by simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v₀)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![0, 1]) := by
            rw [← hconj]
    rw [hv_eq, exp_smul_diagMat2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP01]

/-- Generalization of Proposition 3.5 & 3.6 to any structure matrix `θ`:
for `K = {p | p.y = 0 ∧ p.t = 0}`, `(X, π_K)` is locally and globally observable when
`[D^*] ~ rotScaleMat2 a b` (`b ≠ 0`), and not locally observable when
`P * Dstar * P⁻¹ = diagMat2 lam mu` with `(P⁻¹) 1 0 = 0` or `P * Dstar * P⁻¹ = jordanMat2 lam`
with `(P⁻¹) 1 0 = 0`. -/
theorem semidirect_ty_zero_observability (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (K : Subgroup (SemidirectLieGroup3D θ))
    (hK : ∀ p : SemidirectLieGroup3D θ, p ∈ K ↔ p.y = 0 ∧ p.t = 0) :
    (∀ a b : ℝ, b ≠ 0 → IsSimilarGL2 Dstar (rotScaleMat2 a b) →
      semidirectIsLocallyObservable θ Dstar ξ K ∧ semidirectIsObservable θ Dstar ξ K) ∧
    (∀ (lam mu : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        diagMat2 lam mu →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable θ Dstar ξ K) ∧
    (∀ (lam : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable θ Dstar ξ K) := by
  obtain ⟨hobs_iff, hloc_iff⟩ := semidirectIsObservable_iff_of_subset_t_eq_zero
    (θ := θ) (Dstar := Dstar) (ξ := ξ) (K := K)
    (fun p hp ↦ ((hK p).mp hp).2)
    (fun c v hv ↦ by
      rw [hK] at hv ⊢
      refine ⟨?_, rfl⟩
      rw [SemidirectLieGroup3D.y_mk, Pi.smul_apply, smul_eq_mul]
      have hv1 : v 1 = 0 := by simpa [SemidirectLieGroup3D.y_mk] using hv.1
      rw [hv1, mul_zero])
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb hsim
    rw [isSimilarGL2_iff] at hsim
    obtain ⟨P, hP⟩ := hsim
    have htriv : ∀ v : Fin 2 → ℝ,
        (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := θ) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈ K) →
          v = 0 := by
      intro v hv
      let w : Fin 2 → ℝ := (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
      let c₀ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      let c₁ : ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      have hc_ne : c₀ ^ 2 + c₁ ^ 2 ≠ 0 := by
        intro hsum
        have hc0 : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hmul : (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          simp
        have h11 := congrFun (congrFun hmul 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h11
        change c₀ * (P : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
          c₁ * (P : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 at h11
        rw [hc0, hc1] at h11
        norm_num at h11
      have hlin : ∀ s : ℝ,
          c₀ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 0 +
          c₁ * ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) 1 = 0 := by
        intro s
        have hs := ((hK _).mp (hv s)).1
        rw [SemidirectLieGroup3D.y_mk] at hs
        have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
            rotScaleMat2 a b := by simpa using hP
        have hconj := exp_smul_conj_mulVec P Dstar s v
        rw [hP'] at hconj
        have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v =
            (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
          calc NormedSpace.exp (s • Dstar) *ᵥ v
              = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
                  NormedSpace.exp (s • Dstar)) *ᵥ v := by simp
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
                  ((NormedSpace.exp (s • rotScaleMat2 a b)) *ᵥ w) := by
                rw [← hconj]
        rw [hv_eq] at hs
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c₀, c₁] using hs
      have heq0 : c₀ * w 0 + c₁ * w 1 = 0 := by
        have h0 := hlin 0
        rw [exp_smul_rotScaleMat2] at h0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have heq1 : c₀ * w 1 - c₁ * w 0 = 0 := by
        have hpi := hlin (Real.pi / (2 * b))
        rw [exp_smul_rotScaleMat2] at hpi
        have harg : Real.pi / (2 * b) * b = Real.pi / 2 := by field_simp [hb]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, harg, Real.cos_pi_div_two,
          Real.sin_pi_div_two, rotScaleMat2_zero_zero, rotScaleMat2_zero_one,
          rotScaleMat2_one_zero, rotScaleMat2_one_one, Matrix.smul_apply,
          smul_eq_mul, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hpi
        have hfac : Real.exp (Real.pi / (2 * b) * a) * (c₀ * w 1 - c₁ * w 0) = 0 := by
          linarith
        exact (mul_eq_zero.mp hfac).resolve_left (Real.exp_ne_zero _)
      have hw0 : w 0 = 0 := by
        have hmul0 : (c₀ ^ 2 + c₁ ^ 2) * w 0 = 0 := by
          linear_combination c₀ * heq0 - c₁ * heq1
        exact (mul_eq_zero.mp hmul0).resolve_left hc_ne
      have hw1 : w 1 = 0 := by
        have hmul1 : (c₀ ^ 2 + c₁ ^ 2) * w 1 = 0 := by
          linear_combination c₁ * heq0 + c₀ * heq1
        exact (mul_eq_zero.mp hmul1).resolve_left hc_ne
      have hwvec : w = 0 := by ext i; fin_cases i <;> simp [hw0, hw1]
      calc v = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v := by
            simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hwvec, Matrix.mulVec_zero]
    exact ⟨hloc_iff.mpr htriv, hobs_iff.mpr htriv⟩
  · intro lam mu P hP hP10 hloc
    let v₀ : Fin 2 → ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) h0
      simp [v₀, Matrix.mulVec_mulVec] at h1
    apply hloc_iff.mp hloc v₀ (fun s ↦ ?_) |> hv₀
    rw [hK]
    refine ⟨?_, rfl⟩
    rw [SemidirectLieGroup3D.y_mk]
    have hPv : (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v₀ = ![1, 0] := by
      simp [v₀, Matrix.mulVec_mulVec]
    have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        diagMat2 lam mu := by simpa using hP
    have hconj := exp_smul_conj_mulVec P Dstar s v₀
    rw [hP', hPv] at hconj
    have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v₀ =
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![1, 0]) := by
      calc NormedSpace.exp (s • Dstar) *ᵥ v₀
          = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
              NormedSpace.exp (s • Dstar)) *ᵥ v₀ := by simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v₀)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (NormedSpace.exp (s • diagMat2 lam mu) *ᵥ ![1, 0]) := by
            rw [← hconj]
    rw [hv_eq, exp_smul_diagMat2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP10]
  · intro lam P hP hP10 hloc
    let v₀ : Fin 2 → ℝ := (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u ↦ (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) h0
      simp [v₀, Matrix.mulVec_mulVec] at h1
    apply hloc_iff.mp hloc v₀ (fun s ↦ ?_) |> hv₀
    rw [hK]
    refine ⟨?_, rfl⟩
    rw [SemidirectLieGroup3D.y_mk]
    have hPv : (P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v₀ = ![1, 0] := by
      simp [v₀, Matrix.mulVec_mulVec]
    have hP' : (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        jordanMat2 lam := by simpa using hP
    have hconj := exp_smul_conj_mulVec P Dstar s v₀
    rw [hP', hPv] at hconj
    have hv_eq : NormedSpace.exp (s • Dstar) *ᵥ v₀ =
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • jordanMat2 lam) *ᵥ ![1, 0]) := by
      calc NormedSpace.exp (s • Dstar) *ᵥ v₀
          = ((P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) *
              NormedSpace.exp (s • Dstar)) *ᵥ v₀ := by simp
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ v₀)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (NormedSpace.exp (s • jordanMat2 lam) *ᵥ ![1, 0]) := by
            rw [← hconj]
    rw [hv_eq, exp_smul_jordanMat2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP10]

end GeneralFiberCriteria

private lemma semidirect_t_eq_zero_of_mkCoord_zero_mul {θ : Matrix (Fin 2) (Fin 2) ℝ}
    {α β : ℝ} (h : ¬ (α = 0 ∧ β = 0)) {p : SemidirectLieGroup3D θ}
    (heq : SemidirectLieGroup3D.mkCoord (θ := θ) 0 (α * p.t) (β * p.t) = 1) : p.t = 0 := by
  have hx := congrArg SemidirectLieGroup3D.x heq
  have hy := congrArg SemidirectLieGroup3D.y heq
  simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.y_mkCoord,
    SemidirectLieGroup3D.x_one, SemidirectLieGroup3D.y_one] at hx hy
  by_cases hα : α = 0
  · exact (mul_eq_zero.mp hy).resolve_left (fun hβ ↦ h ⟨hα, hβ⟩)
  · exact (mul_eq_zero.mp hx).resolve_left hα

/-! ### 2. Subgroups and Observability on $R_3$ (Subsection 3.3, lines 927–996) -/

section R3Observability

/-- $G_1 = \mathbb{R} \ltimes_\rho (\mathbb{R} \times \{0\}) \le R_3$, isomorphic to
$\mathrm{Aff}^+_2(\mathbb{R})$. -/
def r3SubgroupG1 : Subgroup R₃Group where
  carrier := {p | p.y = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t p.x 0 :=
      SemidirectLieGroup3D.ext_coord rfl rfl hp
    have hq' : q = SemidirectLieGroup3D.mkCoord q.t q.x 0 :=
      SemidirectLieGroup3D.ext_coord rfl rfl hq
    rw [hp', hq', r3Group_mkCoord_mul]
    simp
  one_mem' := rfl
  inv_mem' {p} hp := by
    change p⁻¹.v 1 = 0
    rw [SemidirectLieGroup3D.v_inv, exp_smul_thetaR3]
    simpa [dotProduct, Fin.sum_univ_two] using hp

/-- $G_2 = \{0\} \ltimes_\rho \mathbb{R}^2 \le R_3$, isomorphic to $\mathbb{R}^2$. -/
def r3SubgroupG2 : Subgroup R₃Group where
  carrier := {p | p.t = 0}
  mul_mem' {p q} hp hq := by
    change (p * q).t = 0
    rw [SemidirectLieGroup3D.t_mul, hp, hq, add_zero]
  one_mem' := rfl
  inv_mem' {p} hp := by
    change p⁻¹.t = 0
    rw [SemidirectLieGroup3D.t_inv, hp, neg_zero]

/-- $G_3 = \{0\} \ltimes_\rho (\{0\} \times \mathbb{R}) \le R_3$, isomorphic to $\mathbb{R}$. -/
def r3SubgroupG3 : Subgroup R₃Group where
  carrier := {p | p.x = 0 ∧ p.t = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord 0 0 p.y :=
      SemidirectLieGroup3D.ext_coord hp.2 hp.1 rfl
    have hq' : q = SemidirectLieGroup3D.mkCoord 0 0 q.y :=
      SemidirectLieGroup3D.ext_coord hq.2 hq.1 rfl
    rw [hp', hq', r3Group_mkCoord_mul]
    simp
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {p} hp := by
    refine ⟨?_, by simp [SemidirectLieGroup3D.t_inv, hp.2]⟩
    change p⁻¹.v 0 = 0
    rw [SemidirectLieGroup3D.v_inv, exp_smul_thetaR3]
    simp [dotProduct, Fin.sum_univ_two, hp.1, hp.2]

/-- $G_4 = \{0\} \ltimes_\rho (\mathbb{R} \times \{0\}) \le R_3$, isomorphic to $\mathbb{R}$. -/
def r3SubgroupG4 : Subgroup R₃Group where
  carrier := {p | p.y = 0 ∧ p.t = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord 0 p.x 0 :=
      SemidirectLieGroup3D.ext_coord hp.2 rfl hp.1
    have hq' : q = SemidirectLieGroup3D.mkCoord 0 q.x 0 :=
      SemidirectLieGroup3D.ext_coord hq.2 rfl hq.1
    rw [hp', hq', r3Group_mkCoord_mul]
    simp
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {p} hp := by
    refine ⟨?_, by simp [SemidirectLieGroup3D.t_inv, hp.2]⟩
    change p⁻¹.v 1 = 0
    rw [SemidirectLieGroup3D.v_inv, exp_smul_thetaR3]
    simp [dotProduct, Fin.sum_univ_two, hp.1]

/-- $G_5 = \mathbb{R} \ltimes_\rho \{0\}^2 \le R_3$, isomorphic to $\mathbb{R}$. -/
def r3SubgroupG5 : Subgroup R₃Group where
  carrier := {p | p.x = 0 ∧ p.y = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t 0 0 :=
      SemidirectLieGroup3D.ext_coord rfl hp.1 hp.2
    have hq' : q = SemidirectLieGroup3D.mkCoord q.t 0 0 :=
      SemidirectLieGroup3D.ext_coord rfl hq.1 hq.2
    rw [hp', hq', r3Group_mkCoord_mul]
    simp
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {p} hp := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t 0 0 :=
      SemidirectLieGroup3D.ext_coord rfl hp.1 hp.2
    rw [hp']
    refine ⟨?_, ?_⟩ <;>
    · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3) p.t 0 0)⁻¹.v _ = 0
      rw [SemidirectLieGroup3D.v_inv]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem mem_r3SubgroupG1 (p : R₃Group) : p ∈ r3SubgroupG1 ↔ p.y = 0 := by
  simp only [r3SubgroupG1]; rfl
@[simp] theorem mem_r3SubgroupG2 (p : R₃Group) : p ∈ r3SubgroupG2 ↔ p.t = 0 := by
  simp only [r3SubgroupG2]; rfl
theorem mem_r3SubgroupG3 (p : R₃Group) : p ∈ r3SubgroupG3 ↔ p.x = 0 ∧ p.t = 0 := by
  simp only [r3SubgroupG3]; rfl
theorem mem_r3SubgroupG4 (p : R₃Group) : p ∈ r3SubgroupG4 ↔ p.y = 0 ∧ p.t = 0 := by
  simp only [r3SubgroupG4]; rfl
theorem mem_r3SubgroupG5 (p : R₃Group) : p ∈ r3SubgroupG5 ↔ p.x = 0 ∧ p.y = 0 := by
  simp only [r3SubgroupG5]; rfl

/-- Explicit group isomorphism `AffPlus2R ≃* r3SubgroupG1` (line 943). -/
def r3SubgroupG1MulEquiv : AffPlus2R ≃* r3SubgroupG1 where
  toFun tx := ⟨SemidirectLieGroup3D.mkCoord tx.t tx.x 0, rfl⟩
  invFun p := AffPlus2R.mk p.1.t p.1.x
  left_inv _ := rfl
  right_inv p := Subtype.ext (SemidirectLieGroup3D.ext_coord rfl rfl p.2.symm)
  map_mul' a b := Subtype.ext (by
    simpa [AffPlus2R.t_mul, AffPlus2R.x_mul] using
      (r3Group_mkCoord_mul a.t a.x 0 b.t b.x 0).symm)

@[simp] theorem r3SubgroupG1MulEquiv_apply (tx : AffPlus2R) :
    ((r3SubgroupG1MulEquiv tx : r3SubgroupG1) : R₃Group) =
      SemidirectLieGroup3D.mkCoord tx.t tx.x 0 := by rfl

/-- Group homomorphism $R_3 \to G_1$, $h(t, x, y) = (t, \beta_3 y, 0)$ (lines 947–966). -/
def r3HomG1 (β₃ : ℝ) : R₃Group →* r3SubgroupG1 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord p.t (β₃ * p.y) 0
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3Group_mkCoord_mul, r3Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp) }
    r3SubgroupG1 (fun _ ↦ rfl)

@[simp] theorem r3HomG1_apply (β₃ : ℝ) (p : R₃Group) :
    ((r3HomG1 β₃ p : r3SubgroupG1) : R₃Group) =
      SemidirectLieGroup3D.mkCoord p.t (β₃ * p.y) 0 := by
  dsimp [r3HomG1]; rfl

theorem r3HomG1_ker_of_ne_zero {β₃ : ℝ} (hβ : β₃ ≠ 0) :
    (r3HomG1 β₃).ker = r3SubgroupG4 := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3SubgroupG4, r3HomG1_apply]
  refine ⟨fun heq ↦ ?_, fun ⟨hy, ht⟩ ↦ SemidirectLieGroup3D.ext_coord ht (by simp [hy]) rfl⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  have hx := congrArg SemidirectLieGroup3D.x heq
  simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.x_mkCoord,
    SemidirectLieGroup3D.t_one, SemidirectLieGroup3D.x_one] at ht hx
  exact ⟨(mul_eq_zero.mp hx).resolve_left hβ, ht⟩

theorem r3HomG1_ker_zero : (r3HomG1 0).ker = r3SubgroupG2 := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3SubgroupG2, r3HomG1_apply]
  refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord ht (by simp) rfl⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  simpa using ht

/-- Group homomorphisms $R_3 \to G_2$, $R_3 \to G_3$, $R_3 \to G_4$, $R_3 \to G_5$
(lines 969–996). -/
def r3HomG2 (α₁ β₁ : ℝ) : R₃Group →* r3SubgroupG2 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) (β₁ * p.t)
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3Group_mkCoord_mul, r3Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp; ring) }
    r3SubgroupG2 (fun _ ↦ rfl)

@[simp] theorem r3HomG2_apply (α₁ β₁ : ℝ) (p : R₃Group) :
    ((r3HomG2 α₁ β₁ p : r3SubgroupG2) : R₃Group) =
      SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) (β₁ * p.t) := by
  dsimp [r3HomG2]; rfl

theorem r3HomG2_ker (α₁ β₁ : ℝ) :
    (r3HomG2 α₁ β₁).ker = if α₁ = 0 ∧ β₁ = 0 then ⊤ else r3SubgroupG2 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)))
      trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3SubgroupG2,
      r3HomG2_apply]
    exact ⟨fun heq ↦ semidirect_t_eq_zero_of_mkCoord_zero_mul h heq,
      fun ht ↦ SemidirectLieGroup3D.ext_coord rfl (by simp [ht]) (by simp [ht])⟩

/-- Group homomorphism $R_3 \to G_3$, $h(t, x, y) = (0, 0, \alpha t)$ (line 993). -/
def r3HomG3 (α : ℝ) : R₃Group →* r3SubgroupG3 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord 0 0 (α * p.t)
      map_one' := SemidirectLieGroup3D.ext_coord rfl rfl (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3Group_mkCoord_mul, r3Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp; ring) }
    r3SubgroupG3 (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r3HomG3_apply (α : ℝ) (p : R₃Group) :
    ((r3HomG3 α p : r3SubgroupG3) : R₃Group) =
      SemidirectLieGroup3D.mkCoord 0 0 (α * p.t) := by
  dsimp [r3HomG3]; rfl

theorem r3HomG3_ker (α : ℝ) :
    (r3HomG3 α).ker = if α = 0 then ⊤ else r3SubgroupG2 := by
  split_ifs with h
  · subst h; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord rfl rfl (by simp))) trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3SubgroupG2,
      r3HomG3_apply]
    refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord rfl rfl (by simp [ht])⟩
    have hy := congrArg SemidirectLieGroup3D.y heq
    simp only [SemidirectLieGroup3D.y_mkCoord, SemidirectLieGroup3D.y_one] at hy
    exact (mul_eq_zero.mp hy).resolve_left h

/-- Group homomorphism $R_3 \to G_4$, $h(t, x, y) = (0, \alpha t, 0)$. -/
def r3HomG4 (α : ℝ) : R₃Group →* r3SubgroupG4 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord 0 (α * p.t) 0
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3Group_mkCoord_mul, r3Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp) }
    r3SubgroupG4 (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r3HomG4_apply (α : ℝ) (p : R₃Group) :
    ((r3HomG4 α p : r3SubgroupG4) : R₃Group) =
      SemidirectLieGroup3D.mkCoord 0 (α * p.t) 0 := by
  dsimp [r3HomG4]; rfl

theorem r3HomG4_ker (α : ℝ) :
    (r3HomG4 α).ker = if α = 0 then ⊤ else r3SubgroupG2 := by
  split_ifs with h
  · subst h; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord rfl (by simp) rfl)) trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3SubgroupG2,
      r3HomG4_apply]
    refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord rfl (by simp [ht]) rfl⟩
    have hx := congrArg SemidirectLieGroup3D.x heq
    simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.x_one] at hx
    exact (mul_eq_zero.mp hx).resolve_left h

/-- Group homomorphism $R_3 \to G_5$, $h(t, x, y) = (\alpha t, 0, 0)$. -/
def r3HomG5 (α : ℝ) : R₃Group →* r3SubgroupG5 :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (α * p.t) 0 0
      map_one' := SemidirectLieGroup3D.ext_coord (by simp) rfl rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3Group_mkCoord_mul, r3Group_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp; ring) (by simp) (by simp) }
    r3SubgroupG5 (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r3HomG5_apply (α : ℝ) (p : R₃Group) :
    ((r3HomG5 α p : r3SubgroupG5) : R₃Group) =
      SemidirectLieGroup3D.mkCoord (α * p.t) 0 0 := by
  dsimp [r3HomG5]; rfl

theorem r3HomG5_ker (α : ℝ) :
    (r3HomG5 α).ker = if α = 0 then ⊤ else r3SubgroupG2 := by
  split_ifs with h
  · subst h; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord (by simp) rfl rfl)) trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3SubgroupG2,
      r3HomG5_apply]
    refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord (by simp [ht]) rfl rfl⟩
    have ht := congrArg SemidirectLieGroup3D.t heq
    simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.t_one] at ht
    exact (mul_eq_zero.mp ht).resolve_left h

/-- **Subsection 3.3 (`Subgroups of R_3`, lines 927–996)**:
observability classification on $R_3$ for $G_1$ ($\beta_3 \ne 0$ giving kernel
$G_4 = \{t = y = 0\}$, and $\beta_3 = 0$ giving kernel $G_2 = \{t = 0\}$) and non-observability
for $G_2, G_3, G_4, G_5$. -/
theorem r3Group_observability (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (∀ a b : ℝ, b ≠ 0 → IsSimilarGL2 Dstar (rotScaleMat2 a b) →
      semidirectIsLocallyObservable thetaR3 Dstar ξ r3SubgroupG4 ∧
      semidirectIsObservable thetaR3 Dstar ξ r3SubgroupG4) ∧
    (∀ (lam mu : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        diagMat2 lam mu →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable thetaR3 Dstar ξ r3SubgroupG4) ∧
    (∀ (lam : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable thetaR3 Dstar ξ r3SubgroupG4) ∧
    (¬ semidirectIsLocallyObservable thetaR3 Dstar ξ r3SubgroupG2) ∧
    (¬ semidirectIsLocallyObservable thetaR3 Dstar ξ ⊤) := by
  refine ⟨(semidirect_ty_zero_observability thetaR3 Dstar ξ r3SubgroupG4 mem_r3SubgroupG4).1,
    (semidirect_ty_zero_observability thetaR3 Dstar ξ r3SubgroupG4 mem_r3SubgroupG4).2.1,
    (semidirect_ty_zero_observability thetaR3 Dstar ξ r3SubgroupG4 mem_r3SubgroupG4).2.2,
    not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ rfl),
    not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ trivial)⟩

end R3Observability

/-! ### 3. Subgroups and Observability on $R_{3,\lambda}$ (Subsection 3.4, lines 997–1063) -/

section R3LambdaObservability

/-- $G_1 = \{0\} \times \mathbb{R}^2 \le R_{3,\lambda}$, isomorphic to $\mathbb{R}^2$. -/
def r3LambdaSubgroupG1 (lam : ℝ) : Subgroup (R₃LambdaGroup lam) where
  carrier := {p | p.t = 0}
  mul_mem' {p q} hp hq := by
    change (p * q).t = 0
    rw [SemidirectLieGroup3D.t_mul, hp, hq, add_zero]
  one_mem' := rfl
  inv_mem' {p} hp := by
    change p⁻¹.t = 0
    rw [SemidirectLieGroup3D.t_inv, hp, neg_zero]

/-- $G_2 = \mathbb{R} \times \mathbb{R} \times \{0\} \le R_{3,\lambda}$, isomorphic to
$\mathrm{Aff}^+_2(\mathbb{R})$. -/
def r3LambdaSubgroupG2 (lam : ℝ) : Subgroup (R₃LambdaGroup lam) where
  carrier := {p | p.y = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t p.x 0 :=
      SemidirectLieGroup3D.ext_coord rfl rfl hp
    have hq' : q = SemidirectLieGroup3D.mkCoord q.t q.x 0 :=
      SemidirectLieGroup3D.ext_coord rfl rfl hq
    rw [hp', hq', r3LambdaGroup_mkCoord_mul]
    simp
  one_mem' := rfl
  inv_mem' {p} hp := by
    change p⁻¹.v 1 = 0
    rw [SemidirectLieGroup3D.v_inv, exp_smul_thetaR3Lambda]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagMat2_one_zero,
      diagMat2_one_one, zero_mul, zero_add, neg_eq_zero]
    exact mul_eq_zero_of_right _ hp

/-- $G_3 = \mathbb{R} \times \{0\} \times \mathbb{R} \le R_{3,\lambda}$, isomorphic to
$\mathrm{Aff}^+_2(\mathbb{R})$ for $\lambda \ne 0$. -/
def r3LambdaSubgroupG3 (lam : ℝ) : Subgroup (R₃LambdaGroup lam) where
  carrier := {p | p.x = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t 0 p.y :=
      SemidirectLieGroup3D.ext_coord rfl hp rfl
    have hq' : q = SemidirectLieGroup3D.mkCoord q.t 0 q.y :=
      SemidirectLieGroup3D.ext_coord rfl hq rfl
    rw [hp', hq', r3LambdaGroup_mkCoord_mul]
    simp
  one_mem' := rfl
  inv_mem' {p} hp := by
    change p⁻¹.v 0 = 0
    rw [SemidirectLieGroup3D.v_inv, exp_smul_thetaR3Lambda]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagMat2_zero_zero,
      diagMat2_zero_one, zero_mul, add_zero, neg_eq_zero]
    exact mul_eq_zero_of_right _ hp

/-- $G_4 = \mathbb{R} \times \{0\}^2 \le R_{3,\lambda}$, isomorphic to $\mathbb{R}$. -/
def r3LambdaSubgroupG4 (lam : ℝ) : Subgroup (R₃LambdaGroup lam) :=
  r3LambdaSubgroupG2 lam ⊓ r3LambdaSubgroupG3 lam

/-- $G_5 = \{0\} \times \mathbb{R} \times \{0\} \le R_{3,\lambda}$, isomorphic to $\mathbb{R}$. -/
def r3LambdaSubgroupG5 (lam : ℝ) : Subgroup (R₃LambdaGroup lam) :=
  r3LambdaSubgroupG1 lam ⊓ r3LambdaSubgroupG2 lam

/-- $G_6 = \{0\} \times \{0\} \times \mathbb{R} \le R_{3,\lambda}$, isomorphic to $\mathbb{R}$. -/
def r3LambdaSubgroupG6 (lam : ℝ) : Subgroup (R₃LambdaGroup lam) :=
  r3LambdaSubgroupG1 lam ⊓ r3LambdaSubgroupG3 lam

@[simp] theorem mem_r3LambdaSubgroupG1 (lam : ℝ) (p : R₃LambdaGroup lam) :
    p ∈ r3LambdaSubgroupG1 lam ↔ p.t = 0 := by simp only [r3LambdaSubgroupG1]; rfl
@[simp] theorem mem_r3LambdaSubgroupG2 (lam : ℝ) (p : R₃LambdaGroup lam) :
    p ∈ r3LambdaSubgroupG2 lam ↔ p.y = 0 := by simp only [r3LambdaSubgroupG2]; rfl
@[simp] theorem mem_r3LambdaSubgroupG3 (lam : ℝ) (p : R₃LambdaGroup lam) :
    p ∈ r3LambdaSubgroupG3 lam ↔ p.x = 0 := by simp only [r3LambdaSubgroupG3]; rfl
theorem mem_r3LambdaSubgroupG4 (lam : ℝ) (p : R₃LambdaGroup lam) :
    p ∈ r3LambdaSubgroupG4 lam ↔ p.y = 0 ∧ p.x = 0 := by
  simp [r3LambdaSubgroupG4, Subgroup.mem_inf]
theorem mem_r3LambdaSubgroupG5 (lam : ℝ) (p : R₃LambdaGroup lam) :
    p ∈ r3LambdaSubgroupG5 lam ↔ p.t = 0 ∧ p.y = 0 := by
  simp [r3LambdaSubgroupG5, Subgroup.mem_inf]
theorem mem_r3LambdaSubgroupG6 (lam : ℝ) (p : R₃LambdaGroup lam) :
    p ∈ r3LambdaSubgroupG6 lam ↔ p.t = 0 ∧ p.x = 0 := by
  simp [r3LambdaSubgroupG6, Subgroup.mem_inf]

/-- Explicit group isomorphism `AffPlus2R ≃* r3LambdaSubgroupG2 lam` (line 1013). -/
def r3LambdaSubgroupG2MulEquiv (lam : ℝ) : AffPlus2R ≃* r3LambdaSubgroupG2 lam where
  toFun tx := ⟨SemidirectLieGroup3D.mkCoord tx.t tx.x 0, rfl⟩
  invFun p := AffPlus2R.mk p.1.t p.1.x
  left_inv _ := rfl
  right_inv p := Subtype.ext (SemidirectLieGroup3D.ext_coord rfl rfl p.2.symm)
  map_mul' a b := Subtype.ext (by
    simpa [AffPlus2R.t_mul, AffPlus2R.x_mul] using
      (r3LambdaGroup_mkCoord_mul lam a.t a.x 0 b.t b.x 0).symm)

@[simp] theorem r3LambdaSubgroupG2MulEquiv_apply (lam : ℝ) (tx : AffPlus2R) :
    ((r3LambdaSubgroupG2MulEquiv lam tx : r3LambdaSubgroupG2 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord tx.t tx.x 0 := by rfl

/-- Explicit group isomorphism `AffPlus2R ≃* r3LambdaSubgroupG3 lam` via
`(t, x) ↦ (λ⁻¹ t, 0, x)` for `λ ≠ 0` (line 1015). -/
def r3LambdaSubgroupG3MulEquiv {lam : ℝ} (hlam : lam ≠ 0) :
    AffPlus2R ≃* r3LambdaSubgroupG3 lam where
  toFun tx := ⟨SemidirectLieGroup3D.mkCoord (lam⁻¹ * tx.t) 0 tx.x, rfl⟩
  invFun p := AffPlus2R.mk (lam * p.1.t) p.1.y
  left_inv tx := AffPlus2R.ext (mul_inv_cancel_left₀ hlam tx.t) rfl
  right_inv p := Subtype.ext
    (SemidirectLieGroup3D.ext_coord (inv_mul_cancel_left₀ hlam p.1.t) p.2.symm rfl)
  map_mul' a b := Subtype.ext (by
    change SemidirectLieGroup3D.mkCoord (lam⁻¹ * (a * b).t) 0 (a * b).x =
      SemidirectLieGroup3D.mkCoord (lam⁻¹ * a.t) 0 a.x *
      SemidirectLieGroup3D.mkCoord (lam⁻¹ * b.t) 0 b.x
    rw [AffPlus2R.t_mul, AffPlus2R.x_mul, r3LambdaGroup_mkCoord_mul]
    refine SemidirectLieGroup3D.ext_coord (by simp [mul_add]) (by simp) ?_
    simp [mul_inv_cancel_left₀ hlam])

@[simp] theorem r3LambdaSubgroupG3MulEquiv_apply {lam : ℝ} (hlam : lam ≠ 0) (tx : AffPlus2R) :
    ((r3LambdaSubgroupG3MulEquiv hlam tx : r3LambdaSubgroupG3 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord (lam⁻¹ * tx.t) 0 tx.x := by rfl

/-- Group homomorphism $R_{3,\lambda} \to G_1$, $h(t, x, y) = (0, \alpha_1 t, \beta_1 t)$
(line 1023). -/
def r3LambdaHomG1 (lam α₁ β₁ : ℝ) : R₃LambdaGroup lam →* r3LambdaSubgroupG1 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) (β₁ * p.t)
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp; ring) }
    (r3LambdaSubgroupG1 lam) (fun _ ↦ rfl)

@[simp] theorem r3LambdaHomG1_apply (lam α₁ β₁ : ℝ) (p : R₃LambdaGroup lam) :
    ((r3LambdaHomG1 lam α₁ β₁ p : r3LambdaSubgroupG1 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) (β₁ * p.t) := by
  dsimp [r3LambdaHomG1]; rfl

theorem r3LambdaHomG1_ker (lam α₁ β₁ : ℝ) :
    (r3LambdaHomG1 lam α₁ β₁).ker =
      if α₁ = 0 ∧ β₁ = 0 then ⊤ else r3LambdaSubgroupG1 lam := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)))
      trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG1,
      r3LambdaHomG1_apply]
    exact ⟨fun heq ↦ semidirect_t_eq_zero_of_mkCoord_zero_mul h heq,
      fun ht ↦ SemidirectLieGroup3D.ext_coord rfl (by simp [ht]) (by simp [ht])⟩

/-- Group homomorphism $R_{3,\lambda} \to G_2$, $h(t, x, y) = (t, \beta_2 x, 0)$ (line 1031). -/
def r3LambdaHomG2 (lam β₂ : ℝ) : R₃LambdaGroup lam →* r3LambdaSubgroupG2 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord p.t (β₂ * p.x) 0
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp) }
    (r3LambdaSubgroupG2 lam) (fun _ ↦ rfl)

@[simp] theorem r3LambdaHomG2_apply (lam β₂ : ℝ) (p : R₃LambdaGroup lam) :
    ((r3LambdaHomG2 lam β₂ p : r3LambdaSubgroupG2 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord p.t (β₂ * p.x) 0 := by
  dsimp [r3LambdaHomG2]; rfl

theorem r3LambdaHomG2_ker_of_ne_zero {lam β₂ : ℝ} (hβ : β₂ ≠ 0) :
    (r3LambdaHomG2 lam β₂).ker = r3LambdaSubgroupG6 lam := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG6,
    r3LambdaHomG2_apply]
  refine ⟨fun heq ↦ ?_, fun ⟨ht, hx⟩ ↦ SemidirectLieGroup3D.ext_coord ht (by simp [hx]) rfl⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  have hx := congrArg SemidirectLieGroup3D.x heq
  simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.x_mkCoord,
    SemidirectLieGroup3D.t_one, SemidirectLieGroup3D.x_one] at ht hx
  exact ⟨ht, (mul_eq_zero.mp hx).resolve_left hβ⟩

theorem r3LambdaHomG2_ker_zero (lam : ℝ) :
    (r3LambdaHomG2 lam 0).ker = r3LambdaSubgroupG1 lam := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG1,
    r3LambdaHomG2_apply]
  refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord ht (by simp) rfl⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  simpa using ht

/-- Direct continuous group homomorphism $R_{3,\lambda} \to G_3$,
$h_1(t, x, y) = (t, 0, \beta_3 y)$ (valid for all $\lambda \in \mathbb{R}$, with kernel $G_5$ for
$\beta_3 \ne 0$). -/
def r3LambdaHomG3 (lam β₃ : ℝ) : R₃LambdaGroup lam →* r3LambdaSubgroupG3 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord p.t 0 (β₃ * p.y)
      map_one' := SemidirectLieGroup3D.ext_coord rfl rfl (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp; ring) }
    (r3LambdaSubgroupG3 lam) (fun _ ↦ rfl)

@[simp] theorem r3LambdaHomG3_apply (lam β₃ : ℝ) (p : R₃LambdaGroup lam) :
    ((r3LambdaHomG3 lam β₃ p : r3LambdaSubgroupG3 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord p.t 0 (β₃ * p.y) := by
  dsimp [r3LambdaHomG3]; rfl

theorem r3LambdaHomG3_ker_of_ne_zero {lam β₃ : ℝ} (hβ : β₃ ≠ 0) :
    (r3LambdaHomG3 lam β₃).ker = r3LambdaSubgroupG5 lam := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG5,
    r3LambdaHomG3_apply]
  refine ⟨fun heq ↦ ?_, fun ⟨ht, hy⟩ ↦ SemidirectLieGroup3D.ext_coord ht rfl (by simp [hy])⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  have hy := congrArg SemidirectLieGroup3D.y heq
  simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.y_mkCoord,
    SemidirectLieGroup3D.t_one, SemidirectLieGroup3D.y_one] at ht hy
  exact ⟨ht, (mul_eq_zero.mp hy).resolve_left hβ⟩

theorem r3LambdaHomG3_ker_zero (lam : ℝ) :
    (r3LambdaHomG3 lam 0).ker = r3LambdaSubgroupG1 lam := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG1,
    r3LambdaHomG3_apply]
  refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord ht rfl (by simp)⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  simpa using ht

/-- Second continuous group homomorphism family $R_{3,\lambda} \to G_3$ for $\lambda \ne 0$,
$h_2(t, x, y) = (\lambda^{-1} t, 0, \beta_2 x)$, obtained by composing `r3LambdaHomG2 lam β₂`
with $G_2 \simeq^* \mathrm{Aff}^+_2(\mathbb{R}) \simeq^* G_3$ (coordinate-swap repair of
line 1046). -/
def r3LambdaHomG3' {lam : ℝ} (hlam : lam ≠ 0) (β₂ : ℝ) :
    R₃LambdaGroup lam →* r3LambdaSubgroupG3 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (lam⁻¹ * p.t) 0 (β₂ * p.x)
      map_one' := SemidirectLieGroup3D.ext_coord (by simp) rfl (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul]
        refine SemidirectLieGroup3D.ext_coord (by simp [mul_add]) (by simp) ?_
        simp [mul_inv_cancel_left₀ hlam, mul_add]; ring }
    (r3LambdaSubgroupG3 lam) (fun _ ↦ rfl)

@[simp] theorem r3LambdaHomG3'_apply {lam : ℝ} (hlam : lam ≠ 0) (β₂ : ℝ) (p : R₃LambdaGroup lam) :
    ((r3LambdaHomG3' hlam β₂ p : r3LambdaSubgroupG3 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord (lam⁻¹ * p.t) 0 (β₂ * p.x) := by
  dsimp [r3LambdaHomG3']; rfl

theorem r3LambdaHomG3'_eq_comp {lam : ℝ} (hlam : lam ≠ 0) (β₂ : ℝ) :
    r3LambdaHomG3' hlam β₂ =
      ((r3LambdaSubgroupG3MulEquiv hlam).toMonoidHom.comp
        (r3LambdaSubgroupG2MulEquiv lam).symm.toMonoidHom).comp
        (r3LambdaHomG2 lam β₂) :=
  MonoidHom.ext fun _ ↦ Subtype.ext (SemidirectLieGroup3D.ext_coord rfl rfl rfl)

theorem r3LambdaHomG3'_ker_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {β₂ : ℝ} (hβ : β₂ ≠ 0) :
    (r3LambdaHomG3' hlam β₂).ker = r3LambdaSubgroupG6 lam := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG6,
    r3LambdaHomG3'_apply]
  refine ⟨fun heq ↦ ?_, fun ⟨ht, hx⟩ ↦
    SemidirectLieGroup3D.ext_coord (by simp [ht]) rfl (by simp [hx])⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  have hy := congrArg SemidirectLieGroup3D.y heq
  simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.y_mkCoord,
    SemidirectLieGroup3D.t_one, SemidirectLieGroup3D.y_one] at ht hy
  exact ⟨(mul_eq_zero.mp ht).resolve_left (inv_ne_zero hlam),
    (mul_eq_zero.mp hy).resolve_left hβ⟩

theorem r3LambdaHomG3'_ker_zero {lam : ℝ} (hlam : lam ≠ 0) :
    (r3LambdaHomG3' hlam 0).ker = r3LambdaSubgroupG1 lam := by
  ext p
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG1,
    r3LambdaHomG3'_apply]
  refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord (by simp [ht]) rfl (by simp)⟩
  have ht := congrArg SemidirectLieGroup3D.t heq
  simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.t_one] at ht
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero hlam)

/-- Group homomorphisms $R_{3,\lambda} \to G_4$, $R_{3,\lambda} \to G_5$, $R_{3,\lambda} \to G_6$
(lines 1048–1063). -/
def r3LambdaHomG4 (lam α₁ : ℝ) : R₃LambdaGroup lam →* r3LambdaSubgroupG4 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (α₁ * p.t) 0 0
      map_one' := SemidirectLieGroup3D.ext_coord (by simp) rfl rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp; ring) (by simp) (by simp) }
    (r3LambdaSubgroupG4 lam) (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r3LambdaHomG4_apply (lam α₁ : ℝ) (p : R₃LambdaGroup lam) :
    ((r3LambdaHomG4 lam α₁ p : r3LambdaSubgroupG4 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord (α₁ * p.t) 0 0 := by
  dsimp [r3LambdaHomG4]; rfl

theorem r3LambdaHomG4_ker (lam α₁ : ℝ) :
    (r3LambdaHomG4 lam α₁).ker = if α₁ = 0 then ⊤ else r3LambdaSubgroupG1 lam := by
  split_ifs with h
  · subst h; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord (by simp) rfl rfl)) trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG1,
      r3LambdaHomG4_apply]
    refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord (by simp [ht]) rfl rfl⟩
    have ht := congrArg SemidirectLieGroup3D.t heq
    simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.t_one] at ht
    exact (mul_eq_zero.mp ht).resolve_left h

/-- Group homomorphism $R_{3,\lambda} \to G_5$, $h(t, x, y) = (0, \alpha_1 t, 0)$. -/
def r3LambdaHomG5 (lam α₁ : ℝ) : R₃LambdaGroup lam →* r3LambdaSubgroupG5 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) 0
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp) }
    (r3LambdaSubgroupG5 lam) (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r3LambdaHomG5_apply (lam α₁ : ℝ) (p : R₃LambdaGroup lam) :
    ((r3LambdaHomG5 lam α₁ p : r3LambdaSubgroupG5 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) 0 := by
  dsimp [r3LambdaHomG5]; rfl

theorem r3LambdaHomG5_ker (lam α₁ : ℝ) :
    (r3LambdaHomG5 lam α₁).ker = if α₁ = 0 then ⊤ else r3LambdaSubgroupG1 lam := by
  split_ifs with h
  · subst h; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord rfl (by simp) rfl)) trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG1,
      r3LambdaHomG5_apply]
    refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord rfl (by simp [ht]) rfl⟩
    have hx := congrArg SemidirectLieGroup3D.x heq
    simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.x_one] at hx
    exact (mul_eq_zero.mp hx).resolve_left h

/-- Group homomorphism $R_{3,\lambda} \to G_6$, $h(t, x, y) = (0, 0, \alpha_1 t)$. -/
def r3LambdaHomG6 (lam α₁ : ℝ) : R₃LambdaGroup lam →* r3LambdaSubgroupG6 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord 0 0 (α₁ * p.t)
      map_one' := SemidirectLieGroup3D.ext_coord rfl rfl (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp; ring) }
    (r3LambdaSubgroupG6 lam) (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r3LambdaHomG6_apply (lam α₁ : ℝ) (p : R₃LambdaGroup lam) :
    ((r3LambdaHomG6 lam α₁ p : r3LambdaSubgroupG6 lam) : R₃LambdaGroup lam) =
      SemidirectLieGroup3D.mkCoord 0 0 (α₁ * p.t) := by
  dsimp [r3LambdaHomG6]; rfl

theorem r3LambdaHomG6_ker (lam α₁ : ℝ) :
    (r3LambdaHomG6 lam α₁).ker = if α₁ = 0 then ⊤ else r3LambdaSubgroupG1 lam := by
  split_ifs with h
  · subst h; ext p
    exact iff_of_true (Subtype.ext (SemidirectLieGroup3D.ext_coord rfl rfl (by simp))) trivial
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r3LambdaSubgroupG1,
      r3LambdaHomG6_apply]
    refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord rfl rfl (by simp [ht])⟩
    have hy := congrArg SemidirectLieGroup3D.y heq
    simp only [SemidirectLieGroup3D.y_mkCoord, SemidirectLieGroup3D.y_one] at hy
    exact (mul_eq_zero.mp hy).resolve_left h

/-- **Subsection 3.4 (`The Subgroups of R_{3,\lambda}`, lines 997–1063)**:
complete observability classification on $R_{3,\lambda}$ across $G_1, \dots, G_6$. -/
theorem r3LambdaGroup_observability (lam : ℝ) (Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) :
    (∀ (lam₀ : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam₀ →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 →
      semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG6 lam) ∧
      semidirectIsObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG6 lam)) ∧
    (∀ a b : ℝ, b ≠ 0 → IsSimilarGL2 Dstar (rotScaleMat2 a b) →
      semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG6 lam) ∧
      semidirectIsObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG6 lam) ∧
      semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG5 lam) ∧
      semidirectIsObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG5 lam)) ∧
    (∀ (lam₁ mu₁ : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        diagMat2 lam₁ mu₁ →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 →
      ¬ semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG6 lam)) ∧
    (∀ (lam₁ mu₁ : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        diagMat2 lam₁ mu₁ →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG5 lam)) ∧
    (∀ (lam₀ : ℝ) (P : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        jordanMat2 lam₀ →
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
      ¬ semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG5 lam)) ∧
    (¬ semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG1 lam)) ∧
    (¬ semidirectIsLocallyObservable (thetaR3Lambda lam) Dstar ξ ⊤) := by
  have hG6 : ∀ p : R₃LambdaGroup lam, p ∈ r3LambdaSubgroupG6 lam ↔ p.x = 0 ∧ p.t = 0 :=
    fun p ↦ (mem_r3LambdaSubgroupG6 lam p).trans and_comm
  have hG5 : ∀ p : R₃LambdaGroup lam, p ∈ r3LambdaSubgroupG5 lam ↔ p.y = 0 ∧ p.t = 0 :=
    fun p ↦ (mem_r3LambdaSubgroupG5 lam p).trans and_comm
  obtain ⟨h6_j, h6_r, h6_d⟩ :=
    semidirect_tx_zero_observability (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG6 lam) hG6
  obtain ⟨h5_r, h5_d, h5_j⟩ :=
    semidirect_ty_zero_observability (thetaR3Lambda lam) Dstar ξ (r3LambdaSubgroupG5 lam) hG5
  refine ⟨h6_j,
    fun a b hb hsim ↦ ⟨(h6_r a b hb hsim).1, (h6_r a b hb hsim).2,
      (h5_r a b hb hsim).1, (h5_r a b hb hsim).2⟩,
    h6_d, h5_d, h5_j,
    not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ rfl),
    not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
      (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ trivial)⟩

end R3LambdaObservability

/-! ### 4. Subgroups and Non-Observability on $R'_{3,\lambda}$ and $E$ (Subsection 3.5) -/

section R3LambdaPrimeAndEObservability

/-- $G_1 = \{0\} \times \mathbb{R}^2 \le R'_{3,\lambda}$, isomorphic to $\mathbb{R}^2$. -/
def r3LambdaPrimeSubgroupG1 (lam : ℝ) : Subgroup (R₃LambdaPrimeGroup lam) where
  carrier := {p | p.t = 0}
  mul_mem' {p q} hp hq := by
    change (p * q).t = 0
    rw [SemidirectLieGroup3D.t_mul, hp, hq, add_zero]
  one_mem' := rfl
  inv_mem' {p} hp := by
    change p⁻¹.t = 0
    rw [SemidirectLieGroup3D.t_inv, hp, neg_zero]

/-- $G_2 = \mathbb{R} \times \{0\}^2 \le R'_{3,\lambda}$, isomorphic to $\mathbb{R}$. -/
def r3LambdaPrimeSubgroupG2 (lam : ℝ) : Subgroup (R₃LambdaPrimeGroup lam) where
  carrier := {p | p.x = 0 ∧ p.y = 0}
  mul_mem' {p q} hp hq := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t 0 0 :=
      SemidirectLieGroup3D.ext_coord rfl hp.1 hp.2
    have hq' : q = SemidirectLieGroup3D.mkCoord q.t 0 0 :=
      SemidirectLieGroup3D.ext_coord rfl hq.1 hq.2
    rw [hp', hq', r3LambdaPrimeGroup_mkCoord_mul]
    simp
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {p} hp := by
    have hp' : p = SemidirectLieGroup3D.mkCoord p.t 0 0 :=
      SemidirectLieGroup3D.ext_coord rfl hp.1 hp.2
    rw [hp']
    refine ⟨?_, ?_⟩ <;>
    · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3LambdaPrime lam) p.t 0 0)⁻¹.v _ = 0
      rw [SemidirectLieGroup3D.v_inv]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem mem_r3LambdaPrimeSubgroupG1 (lam : ℝ) (p : R₃LambdaPrimeGroup lam) :
    p ∈ r3LambdaPrimeSubgroupG1 lam ↔ p.t = 0 := by simp only [r3LambdaPrimeSubgroupG1]; rfl
theorem mem_r3LambdaPrimeSubgroupG2 (lam : ℝ) (p : R₃LambdaPrimeGroup lam) :
    p ∈ r3LambdaPrimeSubgroupG2 lam ↔ p.x = 0 ∧ p.y = 0 := by
  simp only [r3LambdaPrimeSubgroupG2]; rfl

/-- Subgroup $G_1 = \{0\} \times \mathbb{R}^2 \le E$ ($\lambda = 0$). -/
abbrev eSubgroupG1 : Subgroup EGroup := r3LambdaPrimeSubgroupG1 0

/-- Subgroup $G_2 = \mathbb{R} \times \{0\}^2 \le E$ ($\lambda = 0$). -/
abbrev eSubgroupG2 : Subgroup EGroup := r3LambdaPrimeSubgroupG2 0

/-- Group homomorphism $R'_{3,\lambda} \to G_1$, $h(t, x, y) = (0, \alpha_1 t, \beta_1 t)$
(line 1080). -/
def r3LambdaPrimeHomG1 (lam α₁ β₁ : ℝ) :
    R₃LambdaPrimeGroup lam →* r3LambdaPrimeSubgroupG1 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) (β₁ * p.t)
      map_one' := SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaPrimeGroup_mkCoord_mul, r3LambdaPrimeGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp) (by simp; ring) (by simp; ring) }
    (r3LambdaPrimeSubgroupG1 lam) (fun _ ↦ rfl)

@[simp] theorem r3LambdaPrimeHomG1_apply (lam α₁ β₁ : ℝ) (p : R₃LambdaPrimeGroup lam) :
    ((r3LambdaPrimeHomG1 lam α₁ β₁ p : r3LambdaPrimeSubgroupG1 lam) : R₃LambdaPrimeGroup lam) =
      SemidirectLieGroup3D.mkCoord 0 (α₁ * p.t) (β₁ * p.t) := by
  dsimp [r3LambdaPrimeHomG1]; rfl

/-- Group homomorphism $R'_{3,\lambda} \to G_2$, $h(t, x, y) = (\alpha_1 t, 0, 0)$ (line 1086). -/
def r3LambdaPrimeHomG2 (lam α₁ : ℝ) :
    R₃LambdaPrimeGroup lam →* r3LambdaPrimeSubgroupG2 lam :=
  MonoidHom.codRestrict
    { toFun := fun p ↦ SemidirectLieGroup3D.mkCoord (α₁ * p.t) 0 0
      map_one' := SemidirectLieGroup3D.ext_coord (by simp) rfl rfl
      map_mul' := fun p q ↦ by
        conv_lhs => rw [(SemidirectLieGroup3D.mkCoord_t_x_y p).symm,
          (SemidirectLieGroup3D.mkCoord_t_x_y q).symm]
        rw [r3LambdaPrimeGroup_mkCoord_mul, r3LambdaPrimeGroup_mkCoord_mul]
        exact SemidirectLieGroup3D.ext_coord (by simp; ring) (by simp) (by simp) }
    (r3LambdaPrimeSubgroupG2 lam) (fun _ ↦ ⟨rfl, rfl⟩)

@[simp] theorem r3LambdaPrimeHomG2_apply (lam α₁ : ℝ) (p : R₃LambdaPrimeGroup lam) :
    ((r3LambdaPrimeHomG2 lam α₁ p : r3LambdaPrimeSubgroupG2 lam) : R₃LambdaPrimeGroup lam) =
      SemidirectLieGroup3D.mkCoord (α₁ * p.t) 0 0 := by
  dsimp [r3LambdaPrimeHomG2]; rfl

theorem r3LambdaPrimeHomG1_ker (lam α₁ β₁ : ℝ) :
    (r3LambdaPrimeHomG1 lam α₁ β₁).ker =
      if α₁ = 0 ∧ β₁ = 0 then ⊤ else r3LambdaPrimeSubgroupG1 lam := by
  split_ifs with h0
  · rcases h0 with ⟨rfl, rfl⟩
    ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r3LambdaPrimeHomG1_apply,
      Subgroup.mem_top, iff_true]
    exact SemidirectLieGroup3D.ext_coord rfl (by simp) (by simp)
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r3LambdaPrimeHomG1_apply,
      mem_r3LambdaPrimeSubgroupG1]
    constructor
    · intro heq
      have hx := congrArg SemidirectLieGroup3D.x heq
      have hy := congrArg SemidirectLieGroup3D.y heq
      simp only [SemidirectLieGroup3D.x_mkCoord, SemidirectLieGroup3D.y_mkCoord,
        SemidirectLieGroup3D.x_one, SemidirectLieGroup3D.y_one] at hx hy
      by_cases hα : α₁ = 0
      · have hβ : β₁ ≠ 0 := fun h ↦ h0 ⟨hα, h⟩
        exact (mul_eq_zero.mp hy).resolve_left hβ
      · exact (mul_eq_zero.mp hx).resolve_left hα
    · intro ht
      exact SemidirectLieGroup3D.ext_coord rfl (by simp [ht]) (by simp [ht])

theorem r3LambdaPrimeHomG2_ker (lam α₁ : ℝ) :
    (r3LambdaPrimeHomG2 lam α₁).ker =
      if α₁ = 0 then ⊤ else r3LambdaPrimeSubgroupG1 lam := by
  split_ifs with h0
  · subst h0
    ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r3LambdaPrimeHomG2_apply,
      Subgroup.mem_top, iff_true]
    exact SemidirectLieGroup3D.ext_coord (by simp) rfl rfl
  · ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, r3LambdaPrimeHomG2_apply,
      mem_r3LambdaPrimeSubgroupG1]
    constructor
    · intro heq
      have ht := congrArg SemidirectLieGroup3D.t heq
      simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.t_one] at ht
      exact (mul_eq_zero.mp ht).resolve_left h0
    · intro ht
      exact SemidirectLieGroup3D.ext_coord (by simp [ht]) rfl rfl

/-- **Subsection 3.5 (`The Subgroups of R'_{3,\lambda} and E`, lines 1064–1087)**:
for every homomorphism $h$ into $G_1$ or $G_2$, the pair $(\mathcal{X}, \pi_{\ker h})$ is never
locally observable on $R'_{3,\lambda}$ or on $E$ ($\lambda = 0$). -/
theorem r3LambdaPrimeGroup_not_locallyObservable (lam : ℝ)
    (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) (α₁ β₁ : ℝ) :
    ¬ semidirectIsLocallyObservable (thetaR3LambdaPrime lam) Dstar ξ
        (r3LambdaPrimeHomG1 lam α₁ β₁).ker ∧
    ¬ semidirectIsLocallyObservable (thetaR3LambdaPrime lam) Dstar ξ
        (r3LambdaPrimeHomG2 lam α₁).ker := by
  refine ⟨?_, ?_⟩
  · rw [r3LambdaPrimeHomG1_ker]
    split_ifs
    · exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
        (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ trivial)
    · exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
        (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ rfl)
  · rw [r3LambdaPrimeHomG2_ker]
    split_ifs
    · exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
        (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ trivial)
    · exact not_semidirectIsLocallyObservable_of_invariant_line (v := ![0, 1])
        (fun h ↦ one_ne_zero (congrFun h 1)) (fun _ _ ↦ rfl)

/-- Specialization of `r3LambdaPrimeGroup_not_locallyObservable` to the universal cover
$E = \widetilde{\mathrm{SE}}(2)$ ($\lambda = 0$). -/
theorem eGroup_not_locallyObservable
    (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) (α₁ β₁ : ℝ) :
    ¬ semidirectIsLocallyObservable thetaE Dstar ξ (r3LambdaPrimeHomG1 0 α₁ β₁).ker ∧
    ¬ semidirectIsLocallyObservable thetaE Dstar ξ (r3LambdaPrimeHomG2 0 α₁).ker :=
  r3LambdaPrimeGroup_not_locallyObservable 0 Dstar ξ α₁ β₁

end R3LambdaPrimeAndEObservability

end
end Papers.arxiv_2503_19899
