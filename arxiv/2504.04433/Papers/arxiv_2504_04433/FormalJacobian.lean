module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motaz Mokatren, "On composition of
   muiltivariable formal power series", arXiv:2504.04433, https://arxiv.org/abs/2504.04433.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2504_04433.ChainRule

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Formal Jacobian Matrix and Matrix Chain Rule for Multivariate Power Series

This module formalizes the formal Jacobian matrix $J_G = [D_j(G_i)]_{i,j}$, its origin evaluation
compatibility with `MvPowerSeries.originJacobian`, the matrix chain rule $J_{F \circ G} = J_F(G)
\cdot J_G$ (under `AdmitsAddition`, `HasFormalComp`, and `HasBinomialSeries`), and the genuine
counterexample showing that existence of $f \circ G$ alone does not imply existence of $J_f(G)$,
from Section 3 (Definition 22 and Remark 23) of Motaz Mokatren, *On composition of muiltivariable
formal power series* (`arXiv:2504.04433v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.formalJacobian`, `Papers.arxiv_2504_04433.formalJacobianAt`,
  `Papers.arxiv_2504_04433.map_constantCoeff_formalJacobian`:
  formal Jacobian matrices $J_G$ and $J_F(G)$ and bridge to `MvPowerSeries.originJacobian`.
- `Papers.arxiv_2504_04433.formalJacobian_formalVecComp_of_admitsAddition`,
  `Papers.arxiv_2504_04433.formalJacobian_formalComp_of_admitsAddition`,
  `Papers.arxiv_2504_04433.formalJacobian_formalComp_of_hasFormalComp`,
  `Papers.arxiv_2504_04433.formalJacobian_formalVecComp_of_hasBinomialSeries`,
  `Papers.arxiv_2504_04433.formalJacobian_formalComp_of_hasBinomialSeries`:
  vector and scalar formal Jacobian chain rules.
- `Papers.arxiv_2504_04433.errata_hasFormalComp_not_hasFormalComp_pderiv`:
  genuine-carrier counterexample over $\mathbb{R}$ showing `HasFormalComp f G` does not imply
  `HasFormalComp (pderiv 0 f) G`.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 3, Definition 22** (`main.tex`, lines 396–402):
  `formalJacobian`, `formalJacobian_def`, `formalJacobian_apply`,
  `map_constantCoeff_formalJacobian`.
- **Section 3, Remark 23** (`main.tex`, lines 403–406):
  `formalJacobianAt`, `formalJacobianAt_def`, `formalJacobianAt_apply`,
  `formalJacobian_formalVecComp_of_admitsAddition`, `formalJacobian_formalComp_of_admitsAddition`,
  `formalJacobian_formalComp_of_hasFormalComp`,
  `formalJacobian_formalVecComp_of_hasBinomialSeries`,
  `formalJacobian_formalComp_of_hasBinomialSeries`,
  `errata_hasFormalComp_not_hasFormalComp_pderiv`.

## Formalization Notes

- **Missing derivative-composition hypothesis in Remark 23 (`main.tex`, lines 403–406,
  `arXiv:2504.04433v1`)**:
  Remark 23 asserts $J_{f \circ G} = J_f(G) \cdot J_G$ assuming only that $f \circ G$ exists.
  Over $\mathbb{R}$, for $f = \sum_{m \ge 1} \frac{1}{m(m+1)} x_1^m x_2^m$ and
  $G = (1 + x_1, (1 + x_1)^{-1})$, $f \circ G = 1$ exists, whereas $(D_1 f) \circ G$ diverges at
  constant coefficient as $\sum_{m \ge 1} \frac{1}{m+1}$
  (`errata_hasFormalComp_not_hasFormalComp_pderiv`). Adding `AdmitsAddition (fpsMonomial G)`,
  `HasBinomialSeries f G`, or `∀ i, HasFormalComp (pderiv i f) G` restores the identity.
-/

public section

namespace Papers.arxiv_2504_04433

open Filter MvPowerSeries

/-! ### 1. Formal Jacobian matrices, matrix chain rule, and derivative-existence erratum -/

section FormalJacobian

/-- Formal Jacobian matrix $J_G = [D_j(G_i)]_{i, j}$ of a family `G : ι → MvPowerSeries σ R`. -/
noncomputable def formalJacobian {ι σ R : Type*} [CommSemiring R]
    (G : ι → MvPowerSeries σ R) : Matrix ι σ (MvPowerSeries σ R) :=
  Matrix.of fun i j ↦ pderiv j (G i)

/-- Definitional formula for `formalJacobian`. -/
theorem formalJacobian_def {ι σ R : Type*} [CommSemiring R]
    (G : ι → MvPowerSeries σ R) :
    formalJacobian G = Matrix.of fun i j ↦ pderiv j (G i) := by
  rfl

/-- Entrywise evaluation of `formalJacobian`. -/
@[simp, grind =]
theorem formalJacobian_apply {ι σ R : Type*} [CommSemiring R]
    (G : ι → MvPowerSeries σ R) (i : ι) (j : σ) :
    formalJacobian G i j = pderiv j (G i) := by
  rfl

/-- Mapping `constantCoeff` across `formalJacobian G` recovers the scalar origin Jacobian
`MvPowerSeries.originJacobian G`. -/
@[simp]
theorem map_constantCoeff_formalJacobian {ι σ R : Type*} [CommRing R]
    (G : ι → MvPowerSeries σ R) :
    (formalJacobian G).map (constantCoeff (σ := σ) (R := R)) = originJacobian G := by
  ext i j
  simp

/-- Evaluated formal Jacobian matrix $J_F(G) = [(D_i F_k) \circ G]_{k, i}$ of an outer family `F`
composed at `G`. -/
noncomputable def formalJacobianAt {ι : Type*} {n : ℕ} {σ R : Type*}
    [CommSemiring R] [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) :
    Matrix ι (Fin n) (MvPowerSeries σ R) :=
  Matrix.of fun k i ↦ formalComp (pderiv i (F k)) G

/-- Definitional formula for `formalJacobianAt`. -/
theorem formalJacobianAt_def {ι : Type*} {n : ℕ} {σ R : Type*}
    [CommSemiring R] [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) :
    formalJacobianAt F G = Matrix.of fun k i ↦ formalComp (pderiv i (F k)) G := by
  rfl

/-- Entrywise evaluation of `formalJacobianAt`. -/
@[simp, grind =]
theorem formalJacobianAt_apply {ι : Type*} {n : ℕ} {σ R : Type*}
    [CommSemiring R] [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) (k : ι) (i : Fin n) :
    formalJacobianAt F G k i = formalComp (pderiv i (F k)) G := by
  rfl

/-- Vector formal Jacobian chain rule $J_{F \circ G} = J_F(G) \cdot J_G$ when `fpsMonomial G`
admits addition. -/
theorem formalJacobian_formalVecComp_of_admitsAddition {ι : Type*} {n : ℕ} {σ R : Type*}
    [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {G : Fin n → MvPowerSeries σ R} (hG : AdmitsAddition (fpsMonomial G))
    (F : ι → MvPowerSeries (Fin n) R) :
    formalJacobian (formalVecComp F G) = formalJacobianAt F G * formalJacobian G := by
  ext k j
  simp [Matrix.mul_apply, pderiv_formalComp_of_admitsAddition hG]

/-- Scalar formal Jacobian chain rule $J_{f \circ G} = J_f(G) \cdot J_G$ when `fpsMonomial G`
admits addition. -/
theorem formalJacobian_formalComp_of_admitsAddition {n : ℕ} {σ R : Type*}
    [CommSemiring R] [TopologicalSpace R] [T2Space R]
    {G : Fin n → MvPowerSeries σ R} (hG : AdmitsAddition (fpsMonomial G))
    (f : MvPowerSeries (Fin n) R) :
    formalJacobian (fun _ : Fin 1 ↦ formalComp f G) =
      formalJacobianAt (fun _ : Fin 1 ↦ f) G * formalJacobian G := by
  rw [← formalVecComp_def]
  exact formalJacobian_formalVecComp_of_admitsAddition hG (fun _ : Fin 1 ↦ f)

/-- Sharp repaired formal Jacobian chain rule $J_{f \circ G} = J_f(G) \cdot J_G$ when both
`HasFormalComp f G` and `∀ i, HasFormalComp (pderiv i f) G` hold. -/
theorem formalJacobian_formalComp_of_hasFormalComp {n : ℕ} {σ R : Type*}
    [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] [T2Space R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hf : HasFormalComp f G) (hpf : ∀ i : Fin n, HasFormalComp (pderiv i f) G) :
    formalJacobian (fun _ : Fin 1 ↦ formalComp f G) =
      formalJacobianAt (fun _ : Fin 1 ↦ f) G * formalJacobian G := by
  ext k j
  simp [Matrix.mul_apply, pderiv_formalComp_of_hasFormalComp hf hpf]

/-- Vector formal Jacobian chain rule $J_{F \circ G} = J_F(G) \cdot J_G$ under componentwise
`HasBinomialSeries`. -/
theorem formalJacobian_formalVecComp_of_hasBinomialSeries {ι : Type*} {n : ℕ} {σ R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {F : ι → MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hF : ∀ k : ι, HasBinomialSeries (F k) G) :
    formalJacobian (formalVecComp F G) = formalJacobianAt F G * formalJacobian G := by
  ext k j
  simp [Matrix.mul_apply, pderiv_formalComp_of_hasBinomialSeries (hF k)]

/-- Scalar formal Jacobian chain rule $J_{f \circ G} = J_f(G) \cdot J_G$ under
`HasBinomialSeries f G`. -/
theorem formalJacobian_formalComp_of_hasBinomialSeries {n : ℕ} {σ R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hf : HasBinomialSeries f G) :
    formalJacobian (fun _ : Fin 1 ↦ formalComp f G) =
      formalJacobianAt (fun _ : Fin 1 ↦ f) G * formalJacobian G := by
  rw [← formalVecComp_def]
  exact formalJacobian_formalVecComp_of_hasBinomialSeries fun _ ↦ hf

private noncomputable def errataOuter : MvPowerSeries (Fin 2) ℝ :=
  fun α ↦ if α 0 = α 1 ∧ 1 ≤ α 0 then (1 : ℝ) / ((α 0 : ℝ) * ((α 0 : ℝ) + 1)) else 0

private noncomputable def errataInv : MvPowerSeries (Fin 2) ℝ :=
  fun α ↦ if α 1 = 0 then (-1 : ℝ) ^ (α 0) else 0

private noncomputable def errataInner : Fin 2 → MvPowerSeries (Fin 2) ℝ :=
  ![1 + X 0, errataInv]

private lemma mul_errataInv :
    (1 + X 0 : MvPowerSeries (Fin 2) ℝ) * errataInv = 1 := by
  classical
  ext γ
  rw [add_mul, one_mul, map_add]
  by_cases hγ0 : γ 0 = 0
  · have hX0 : coeff γ (X 0 * errataInv) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 : p.1 ≠ Finsupp.single 0 1 := fun heq ↦ by
        have hc := congrArg (fun δ : Fin 2 →₀ ℕ ↦ δ 0) (Finset.mem_antidiagonal.mp hp)
        simp [heq, hγ0] at hc
      simp [coeff_X, hp1]
    rw [hX0, add_zero]
    by_cases hγ1 : γ 1 = 0
    · have hγ_zero : γ = 0 := by ext i; fin_cases i <;> assumption
      subst hγ_zero
      change (if (0 : ℕ) = 0 then (-1 : ℝ) ^ 0 else 0) = coeff 0 1
      simp
    · have hγ_ne : γ ≠ 0 := fun h ↦ hγ1 (by simp [h])
      change (if γ 1 = 0 then (-1 : ℝ) ^ (γ 0) else 0) = coeff γ 1
      simp [hγ1, coeff_one, hγ_ne]
  · have hγ_ne : γ ≠ 0 := fun h ↦ hγ0 (by simp [h])
    let γ' : Fin 2 →₀ ℕ := γ - Finsupp.single 0 1
    have hX : coeff γ (X 0 * errataInv) = coeff γ' errataInv := by
      rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 0 1, γ')]
      · simp
      · rintro ⟨p₁, p₂⟩ hp hne
        by_cases hp1 : p₁ = Finsupp.single 0 1
        · exfalso
          apply hne
          have hsum := Finset.mem_antidiagonal.mp hp
          subst hp1
          ext1
          · rfl
          · dsimp [γ'] at hsum ⊢; rw [← hsum, add_tsub_cancel_left]
        · simp [coeff_X, hp1]
      · intro hmem
        refine (hmem (Finset.mem_antidiagonal.mpr ?_)).elim
        ext i
        fin_cases i
        · simp [γ']; omega
        · simp [γ']
    have h1 : γ' 1 = γ 1 := by simp [γ']
    have h0 : γ 0 = γ' 0 + 1 := by simp [γ']; omega
    rw [hX, coeff_one, ite_eq_right_iff.mpr fun h ↦ (hγ_ne h).elim]
    change (if γ 1 = 0 then (-1 : ℝ) ^ (γ 0) else 0) +
      (if γ' 1 = 0 then (-1 : ℝ) ^ (γ' 0) else 0) = 0
    rw [h1, h0]
    split_ifs
    · rw [pow_succ]; ring
    · simp

private lemma sum_telescoping_inv :
    ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) =
      1 - 1 / ((M : ℝ) + 1)
  | 0 => by simp
  | M + 1 => by
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), sum_telescoping_inv M, Nat.cast_add, Nat.cast_one]
    have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (M : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

private lemma formalCompPartialSum_errataOuter (β : Fin 2 →₀ ℕ) :
    formalCompPartialSum errataOuter errataInner β =
      C (1 - 1 / (((min (β 0) (β 1) : ℕ) : ℝ) + 1)) := by
  classical
  rw [formalCompPartialSum_def, ← sum_telescoping_inv (min (β 0) (β 1)), map_sum]
  let diagFun : ℕ → Fin 2 →₀ ℕ := fun m ↦ Finsupp.single 0 m + Finsupp.single 1 m
  have hd0 : ∀ m : ℕ, diagFun m 0 = m := fun m ↦ by simp [diagFun]
  have hd1 : ∀ m : ℕ, diagFun m 1 = m := fun m ↦ by simp [diagFun]
  have hinj : Function.Injective diagFun := fun m₁ m₂ h ↦ by
    simpa [hd0] using congrArg (fun δ : Fin 2 →₀ ℕ ↦ δ 0) h
  let diagEmb : ℕ ↪ (Fin 2 →₀ ℕ) := ⟨diagFun, hinj⟩
  have hsub : (Finset.Icc 1 (min (β 0) (β 1))).map diagEmb ⊆ Finset.Iic β := fun α hα ↦ by
    rcases Finset.mem_map.mp hα with ⟨m, hm, rfl⟩
    refine Finset.mem_Iic.mpr fun i ↦ ?_
    fin_cases i
    · simpa [diagEmb, hd0] using le_trans (Finset.mem_Icc.mp hm).2 (min_le_left _ _)
    · simpa [diagEmb, hd1] using le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [diagEmb, Function.Embedding.coeFn_mk]
    have hmon : fpsMonomial errataInner (diagFun m) = 1 := by
      rw [fpsMonomial_eq_prod, Fin.prod_univ_two]
      simp only [errataInner, Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd1]
      rw [← mul_pow, mul_errataInv, one_pow]
    have hc : coeff (diagFun m) errataOuter = (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
      change (if diagFun m 0 = diagFun m 1 ∧ 1 ≤ diagFun m 0 then _ else 0) = _
      simp [hd0, hd1, (Finset.mem_Icc.mp hm).1]
    rw [hmon, hc, mul_one]
  · intro α hα hnotmem
    have hc0 : coeff α errataOuter = 0 := by
      change (if α 0 = α 1 ∧ 1 ≤ α 0 then _ else 0) = 0
      rw [ite_eq_right_iff]
      rintro ⟨heq, hle1⟩
      refine (hnotmem (Finset.mem_map.mpr ⟨α 0, Finset.mem_Icc.mpr ⟨hle1,
        le_min (Finset.mem_Iic.mp hα 0) (heq ▸ Finset.mem_Iic.mp hα 1)⟩, ?_⟩)).elim
      ext i
      fin_cases i
      · simp [diagEmb, hd0]
      · simp [diagEmb, hd1, heq]
    simp [hc0]

private lemma sum_range_harmonic_shift :
    ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), (n : ℝ)⁻¹ =
      1 + ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ)⁻¹
  | 0 => by simp [Finset.sum_range_succ]
  | N + 1 => by
    rw [show N + 1 + 2 = (N + 2) + 1 by omega, Finset.sum_range_succ,
      sum_range_harmonic_shift N, Finset.sum_range_succ, add_assoc]

/-- Counterexample demonstrating that `HasFormalComp f G` does not imply existence of the
derivative compositions `(pderiv i f) ∘ G` appearing in $J_f(G)$: on `MvPowerSeries (Fin 2) ℝ`,
there exist $f$ and $G$ with $f \circ G = 1$, while `¬ HasFormalComp (pderiv 0 f) G`. -/
theorem errata_hasFormalComp_not_hasFormalComp_pderiv :
    ∃ (f : MvPowerSeries (Fin 2) ℝ) (G : Fin 2 → MvPowerSeries (Fin 2) ℝ),
      HasFormalComp f G ∧ formalComp f G = 1 ∧ ¬ HasFormalComp (pderiv 0 f) G := by
  have htend : ∀ γ : Fin 2 →₀ ℕ,
      Tendsto (fun β : Fin 2 →₀ ℕ ↦ coeff γ (formalCompPartialSum errataOuter errataInner β))
        atTop (nhds (coeff γ (1 : MvPowerSeries (Fin 2) ℝ))) := fun γ ↦ by
    simp_rw [formalCompPartialSum_errataOuter]
    by_cases hγ : γ = 0
    · subst hγ
      simp only [coeff_zero_eq_constantCoeff, constantCoeff_C, map_one]
      have hmin : Tendsto (fun β : Fin 2 →₀ ℕ ↦ min (β 0) (β 1)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦
          ⟨Finsupp.single 0 N + Finsupp.single 1 N, fun β hβ ↦
            le_min (by simpa using hβ 0) (by simpa using hβ 1)⟩
      simpa [Function.comp_def] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).comp hmin)
    · simp [coeff_C, coeff_one, hγ]
  refine ⟨errataOuter, errataInner, hasFormalComp_iff.mpr fun γ ↦ ⟨_, htend γ⟩,
    formalComp_eq_of_tendsto htend, fun hcomp ↦ ?_⟩
  rcases hasFormalComp_iff.mp hcomp 0 with ⟨c, hc⟩
  let diag : ℕ → Fin 2 →₀ ℕ := fun N ↦ Finsupp.single 0 N + Finsupp.single 1 N
  have hdiag_top : Tendsto diag atTop atTop :=
    tendsto_atTop_atTop.mpr fun β₀ ↦
      ⟨max (β₀ 0) (β₀ 1), fun N hN i ↦ by
        fin_cases i
        · simpa [diag] using le_trans (le_max_left _ _) hN
        · simpa [diag] using le_trans (le_max_right _ _) hN⟩
  have hc_diag :
      ∀ N : ℕ, coeff 0 (formalCompPartialSum (pderiv 0 errataOuter) errataInner (diag N)) =
        ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ)⁻¹ := fun N ↦ by
    classical
    rw [coeff_formalCompPartialSum]
    let offDiag : ℕ ↪ (Fin 2 →₀ ℕ) :=
      ⟨fun k ↦ Finsupp.single 0 k + Finsupp.single 1 (k + 1), fun k₁ k₂ h ↦ by
        simpa using congrArg (fun δ : Fin 2 →₀ ℕ ↦ δ 0) h⟩
    have hsub : (Finset.range N).map offDiag ⊆ Finset.Iic (diag N) := fun α hα ↦ by
      rcases Finset.mem_map.mp hα with ⟨k, hk, rfl⟩
      have hklt := Finset.mem_range.mp hk
      refine Finset.mem_Iic.mpr fun i ↦ ?_
      fin_cases i <;> simp [offDiag, diag] <;> omega
    rw [← Finset.sum_subset hsub, Finset.sum_map]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmon0 : coeff 0 (fpsMonomial errataInner (offDiag k)) = 1 := by
        have hc0 : constantCoeff (errataInner 0) = 1 := by simp [errataInner]
        have hc1 : constantCoeff (errataInner 1) = 1 := by
          change (if (0 : ℕ) = 0 then (-1 : ℝ) ^ 0 else 0) = 1; simp
        rw [coeff_zero_eq_constantCoeff, fpsMonomial_eq_prod, Fin.prod_univ_two, map_mul,
          map_pow, map_pow, hc0, hc1, one_pow, one_pow, mul_one]
      let shifted : Fin 2 →₀ ℕ := offDiag k + Finsupp.single 0 1
      have h0 : (offDiag k) 0 = k := by simp [offDiag]
      have h1 : shifted 0 = k + 1 := by simp [shifted, offDiag]
      have h2 : shifted 1 = k + 1 := by simp [shifted, offDiag]
      have hc_out : coeff shifted errataOuter =
          (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
        change (if shifted 0 = shifted 1 ∧ 1 ≤ shifted 0 then _ else 0) = _
        simp [h1, h2]
      rw [hmon0, mul_one, coeff_pderiv_fps, h0]
      change ((k : ℝ) + 1) * coeff shifted errataOuter = _
      rw [hc_out]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp; ring
    · intro α hα hnotmem
      rw [coeff_pderiv_fps]
      let αs : Fin 2 →₀ ℕ := α + Finsupp.single 0 1
      have hc0 : coeff αs errataOuter = 0 := by
        change (if αs 0 = αs 1 ∧ 1 ≤ αs 0 then _ else 0) = 0
        rw [ite_eq_right_iff]
        rintro ⟨heq, _⟩
        have hα1 : α 1 = α 0 + 1 := by simpa [αs] using heq.symm
        have hle1 : α 1 ≤ N := by simpa [diag] using Finset.mem_Iic.mp hα 1
        refine (hnotmem (Finset.mem_map.mpr ⟨α 0, Finset.mem_range.mpr (by omega), ?_⟩)).elim
        ext i
        fin_cases i
        · simp [offDiag]
        · simp [offDiag, ← hα1]
      change ((α 0 : ℝ) + 1) * coeff αs errataOuter * _ = 0
      rw [hc0, mul_zero, zero_mul]
  have hconv : Tendsto (fun N : ℕ ↦ 1 + ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ)⁻¹)
      atTop (nhds (1 + c)) := by
    have hsub_lim := hc.comp hdiag_top
    simp_rw [Function.comp_def, hc_diag] at hsub_lim
    exact tendsto_const_nhds.add hsub_lim
  have hdiv_full : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, (n : ℝ)⁻¹) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦ by positivity).mp
      Real.not_summable_natCast_inv
  have hdiv : Tendsto (fun N : ℕ ↦ 1 + ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ)⁻¹)
      atTop atTop := by
    have hshift2 : Tendsto (fun N : ℕ ↦ N + 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ by omega⟩
    simpa only [Function.comp_def, sum_range_harmonic_shift] using hdiv_full.comp hshift2
  have hev_lt := hconv.eventually (Iio_mem_nhds (show 1 + c < 1 + c + 1 by linarith))
  have hev_ge := tendsto_atTop.mp hdiv (1 + c + 1)
  rcases (hev_lt.and hev_ge).exists with ⟨N, hlt, hge⟩
  linarith

end FormalJacobian

end Papers.arxiv_2504_04433
