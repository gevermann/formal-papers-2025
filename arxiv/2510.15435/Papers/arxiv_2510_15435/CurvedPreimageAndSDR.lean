module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization", arXiv:2510.15435,
   https://arxiv.org/abs/2510.15435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Matrix.LDL

/-!
# Curved-Preimage Benchmarks, Sequential Domain Reduction, and Latent Calibration

Formalization of the mathematical constructions and structural properties in Appendices B, D, and E
of Luo Long, Coralia Cartis, and Paz Fink Shustin, *Nonlinear Dimensionality Reduction Techniques
for Bayesian Optimization* (`arXiv:2510.15435`).

## Main declarations

- **Appendix B (Curved-preimage benchmark construction)**:
  - `Papers.arxiv_2510_15435.orthogonal_block_identities` and
    `Papers.arxiv_2510_15435.orthogonal_fromRows_identities`: block orthogonality and
    completeness identities $AA^\top = I$, $CC^\top = I$, $AC^\top = 0$, $A^\top A + C^\top C = I$.
  - `Papers.arxiv_2510_15435.curvedPerturb`: centered sinusoidal–tanh perturbation $G$, with
    `curvedPerturb_zero` ($G(0) = 0$) and `abs_curvedPerturb_le_one` ($|G(c)_i| \le 1$).
  - `Papers.arxiv_2510_15435.nonlinearEffectiveMap` and
    `Papers.arxiv_2510_15435.curvedPreimageParam`: $\Phi_\alpha(x) = Ax + \alpha G(Cx)$ and
    its exact preimage parametrization $x(c) = A^\top(z - \alpha G(c)) + C^\top c$, including both
    directions (`nonlinearEffectiveMap_curvedPreimageParam`,
    `eq_curvedPreimageParam_of_nonlinearEffectiveMap_eq`, `nonlinearEffectiveMap_eq_iff`).
  - `Papers.arxiv_2510_15435.curvedPreimage_preserves_global_min`: exact preservation of known
    global minima, norm preservation $\|A^\top z^\star\|_2 = \|z^\star\|_2$, and feasibility in
    $[-1, 1]^D$ when $\|z^\star\|_2 \le 1$.
  - `Papers.arxiv_2510_15435.zHat`, `transformAckley`, `transformRastrigin`,
    `transformRosenbrock`, `transformBraninHoo`, and `transformBraninHooInv`: exact ranges,
    closures, global minimizer mappings, and Branin–Hoo inverse identities.
- **Appendix D (Sequential domain reduction)**:
  - `Papers.arxiv_2510_15435.sdrSideLength`, `sdrLower`, `sdrUpper`, `axisBox`, `sdrUpdateBox`,
    `sdrPanningDamping`, and `sdrContractionFactor`.
  - `Papers.arxiv_2510_15435.sdr_feasible`, `sdrUpdateBox_subset_initialBox`,
    `sdrUpdateBox_nonempty`, `incumbent_mem_sdrUpdateBox`, `exists_sdr_non_nested`, and
    `exists_sdr_expansion`.
- **Appendix E (Latent coordinate calibration)**:
  - `Papers.arxiv_2510_15435.empLatentMean` and `regEmpCov`, with `regEmpCov_posDef` and
    Cholesky factorization `exists_cholesky_regEmpCov`.
  - `Papers.arxiv_2510_15435.sdrToCalibrated`, `calibratedToSdr`, `sdrCalibratedEquiv`,
    `calibratedToRawLatent`, `rawLatentToCalibrated`, `sdrToRawLatent`, `rawLatentToSdr`, and
    `sdrToRawLatentEquiv`, establishing the exact affine bijection between $[0, 1]^d$, $[-r, r]^d$,
    and raw latent coordinates $z = c + Lv$.

## Source correspondence

- `sn-article.tex` (`arXiv:2510.15435`):
  - Appendix B (lines 1624–1889).
  - Appendix D (*Sequential domain reduction in brief*, lines 2324–2437).
  - Appendix E (*Additional Implementation Details*, lines 2473–2536).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_15435

/-! ### Part 1: Curved-Preimage Benchmark Construction (Appendix B) -/

section OrthogonalBlocks

/-- Block orthogonality and completeness identities for a row-partitioned orthogonal matrix
`Q = Matrix.fromRows A C`. -/
theorem orthogonal_fromRows_identities {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hRow : Matrix.fromRows A C * (Matrix.fromRows A C)ᵀ = 1)
    (hCol : (Matrix.fromRows A C)ᵀ * Matrix.fromRows A C = 1) :
    A * Aᵀ = 1 ∧ C * Cᵀ = 1 ∧ A * Cᵀ = 0 ∧ Aᵀ * A + Cᵀ * C = 1 := by
  have hblocks : Matrix.fromBlocks (A * Aᵀ) (A * Cᵀ) (C * Aᵀ) (C * Cᵀ) =
      Matrix.fromBlocks (1 : Matrix (Fin d_e) (Fin d_e) ℝ) 0 0 1 := by
    rw [← Matrix.fromRows_mul_fromCols, ← Matrix.transpose_fromRows, hRow, Matrix.fromBlocks_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact congrArg Matrix.toBlocks₁₁ hblocks
  · exact congrArg Matrix.toBlocks₂₂ hblocks
  · exact congrArg Matrix.toBlocks₁₂ hblocks
  · rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows] at hCol
    exact hCol

/-- Block orthogonality and completeness identities extracted from an orthogonal matrix
`Q : Matrix (Fin d_e ⊕ Fin m) (Fin D) ℝ` via its upper and lower row blocks. -/
theorem orthogonal_block_identities {d_e m D : ℕ}
    {Q : Matrix (Fin d_e ⊕ Fin m) (Fin D) ℝ}
    (hRow : Q * Qᵀ = 1) (hCol : Qᵀ * Q = 1) :
    Q.submatrix Sum.inl id * (Q.submatrix Sum.inl id)ᵀ = 1 ∧
      Q.submatrix Sum.inr id * (Q.submatrix Sum.inr id)ᵀ = 1 ∧
      Q.submatrix Sum.inl id * (Q.submatrix Sum.inr id)ᵀ = 0 ∧
      (Q.submatrix Sum.inl id)ᵀ * Q.submatrix Sum.inl id +
        (Q.submatrix Sum.inr id)ᵀ * Q.submatrix Sum.inr id = 1 := by
  have hQ : Matrix.fromRows (Q.submatrix Sum.inl id) (Q.submatrix Sum.inr id) = Q := by
    ext (_ | _) _ <;> rfl
  rw [← hQ] at hRow hCol
  exact orthogonal_fromRows_identities hRow hCol

end OrthogonalBlocks

section CurvedPerturbation

/-- Uncentered sinusoidal–tanh component `g_i(c)` of the curved-preimage perturbation. -/
noncomputable def curvedPerturbRaw {d_e m : ℕ}
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) (i : Fin d_e) : ℝ :=
  Real.tanh ((Real.sqrt (m : ℝ))⁻¹ * ∑ k : Fin m, W i k * Real.sin (Real.pi * c k + θ i k))

theorem curvedPerturbRaw_def {d_e m : ℕ}
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) (i : Fin d_e) :
    curvedPerturbRaw W θ c i =
      Real.tanh ((Real.sqrt (m : ℝ))⁻¹ *
        ∑ k : Fin m, W i k * Real.sin (Real.pi * c k + θ i k)) := by
  rfl

/-- Centered nonlinear perturbation `G(c)` in Appendix B: coordinate `0` vanishes identically, and
every higher coordinate `i ≥ 1` equals `(g_i(c) - g_i(0)) / 2`. -/
noncomputable def curvedPerturb {d_e m : ℕ}
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) : Fin d_e → ℝ :=
  fun i ↦ if i.val = 0 then 0 else (curvedPerturbRaw W θ c i - curvedPerturbRaw W θ 0 i) / 2

theorem curvedPerturb_def {d_e m : ℕ}
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) :
    curvedPerturb W θ c = fun i ↦
      if i.val = 0 then 0 else (curvedPerturbRaw W θ c i - curvedPerturbRaw W θ 0 i) / 2 := by
  rfl

/-- The first coordinate of `curvedPerturb` is identically zero. -/
@[simp]
theorem curvedPerturb_apply_zero {d_e m : ℕ} [NeZero d_e]
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) :
    curvedPerturb W θ c 0 = 0 := by
  simp [curvedPerturb]

/-- Coordinate formula for `curvedPerturb` at any nonzero index `i`. -/
theorem curvedPerturb_apply_of_ne_zero {d_e m : ℕ}
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) {i : Fin d_e} (hi : i.val ≠ 0) :
    curvedPerturb W θ c i = (curvedPerturbRaw W θ c i - curvedPerturbRaw W θ 0 i) / 2 := by
  simp [curvedPerturb, hi]

/-- The centering construction ensures `G(0) = 0`. -/
@[simp]
theorem curvedPerturb_zero {d_e m : ℕ} (W θ : Matrix (Fin d_e) (Fin m) ℝ) :
    curvedPerturb W θ 0 = 0 := by
  ext i
  by_cases hi : i.val = 0 <;> simp [curvedPerturb, hi]

/-- Each coordinate of `curvedPerturb` has absolute value strictly less than `1`. -/
theorem abs_curvedPerturb_lt_one {d_e m : ℕ}
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) (i : Fin d_e) :
    |curvedPerturb W θ c i| < 1 := by
  by_cases hi : i.val = 0
  · simp [curvedPerturb, hi]
  · rw [curvedPerturb_apply_of_ne_zero W θ c hi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |curvedPerturbRaw W θ c i| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have h2 : |curvedPerturbRaw W θ 0 i| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have htri : |curvedPerturbRaw W θ c i - curvedPerturbRaw W θ 0 i| ≤
        |curvedPerturbRaw W θ c i| + |curvedPerturbRaw W θ 0 i| :=
      abs_sub _ _
    linarith

/-- Each coordinate of `curvedPerturb` has absolute value at most `1`. -/
theorem abs_curvedPerturb_le_one {d_e m : ℕ}
    (W θ : Matrix (Fin d_e) (Fin m) ℝ) (c : Fin m → ℝ) (i : Fin d_e) :
    |curvedPerturb W θ c i| ≤ 1 :=
  (abs_curvedPerturb_lt_one W θ c i).le

end CurvedPerturbation

section CurvedPreimage

/-- Nonlinear effective mapping `Φ_α(x) = A *ᵥ x + α • G (C *ᵥ x)`. -/
def nonlinearEffectiveMap {d_e m D : ℕ}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (x : Fin D → ℝ) : Fin d_e → ℝ :=
  A *ᵥ x + α • G (C *ᵥ x)

theorem nonlinearEffectiveMap_def {d_e m D : ℕ}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (x : Fin D → ℝ) :
    nonlinearEffectiveMap A C G α x = A *ᵥ x + α • G (C *ᵥ x) := by
  rfl

/-- At `α = 0`, `nonlinearEffectiveMap` reduces to the linear projection `A *ᵥ x`. -/
@[simp]
theorem nonlinearEffectiveMap_zero_alpha {d_e m D : ℕ}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (x : Fin D → ℝ) :
    nonlinearEffectiveMap A C G 0 x = A *ᵥ x := by
  simp [nonlinearEffectiveMap]

/-- Parametrization `x(c) = Aᵀ *ᵥ (z - α • G c) + Cᵀ *ᵥ c` of the curved preimage
`{x | Φ_α(x) = z}`. -/
def curvedPreimageParam {d_e m D : ℕ}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (z : Fin d_e → ℝ) (c : Fin m → ℝ) : Fin D → ℝ :=
  Aᵀ *ᵥ (z - α • G c) + Cᵀ *ᵥ c

theorem curvedPreimageParam_def {d_e m D : ℕ}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (z : Fin d_e → ℝ) (c : Fin m → ℝ) :
    curvedPreimageParam A C G α z c = Aᵀ *ᵥ (z - α • G c) + Cᵀ *ᵥ c := by
  rfl

/-- At `α = 0`, `curvedPreimageParam` reduces to the affine preimage `Aᵀ *ᵥ z + Cᵀ *ᵥ c`. -/
@[simp]
theorem curvedPreimageParam_zero_alpha {d_e m D : ℕ}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (z : Fin d_e → ℝ) (c : Fin m → ℝ) :
    curvedPreimageParam A C G 0 z c = Aᵀ *ᵥ z + Cᵀ *ᵥ c := by
  simp [curvedPreimageParam]

private lemma mul_transpose_eq_zero_symm {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hAC : A * Cᵀ = 0) : C * Aᵀ = 0 := by
  rw [← Matrix.transpose_transpose C, ← Matrix.transpose_mul, hAC, Matrix.transpose_zero]

/-- Applying `A` to `curvedPreimageParam A C G α z c` recovers the active coordinate
`z - α • G c`. -/
theorem mulVec_curvedPreimageParam_left {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hAA : A * Aᵀ = 1) (hAC : A * Cᵀ = 0)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (z : Fin d_e → ℝ) (c : Fin m → ℝ) :
    A *ᵥ curvedPreimageParam A C G α z c = z - α • G c := by
  simp [curvedPreimageParam, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAA, hAC]

/-- Applying `C` to `curvedPreimageParam A C G α z c` recovers the complementary coordinate `c`. -/
theorem mulVec_curvedPreimageParam_right {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hCC : C * Cᵀ = 1) (hAC : A * Cᵀ = 0)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (z : Fin d_e → ℝ) (c : Fin m → ℝ) :
    C *ᵥ curvedPreimageParam A C G α z c = c := by
  have hCA : C * Aᵀ = 0 := mul_transpose_eq_zero_symm hAC
  simp [curvedPreimageParam, Matrix.mulVec_add, Matrix.mulVec_mulVec, hCC, hCA]

/-- Every point `curvedPreimageParam A C G α z c` lies in the preimage of `z` under
`nonlinearEffectiveMap A C G α`. -/
theorem nonlinearEffectiveMap_curvedPreimageParam {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hAA : A * Aᵀ = 1) (hCC : C * Cᵀ = 1) (hAC : A * Cᵀ = 0)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (z : Fin d_e → ℝ) (c : Fin m → ℝ) :
    nonlinearEffectiveMap A C G α (curvedPreimageParam A C G α z c) = z := by
  rw [nonlinearEffectiveMap, mulVec_curvedPreimageParam_left hAA hAC,
    mulVec_curvedPreimageParam_right hCC hAC, sub_add_cancel]

/-- Converse preimage parametrization: when `Aᵀ * A + Cᵀ * C = 1`, every `x` satisfying
`nonlinearEffectiveMap A C G α x = z` equals `curvedPreimageParam A C G α z (C *ᵥ x)`. -/
theorem eq_curvedPreimageParam_of_nonlinearEffectiveMap_eq {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hComp : Aᵀ * A + Cᵀ * C = 1)
    {G : (Fin m → ℝ) → (Fin d_e → ℝ)} {α : ℝ} {x : Fin D → ℝ} {z : Fin d_e → ℝ}
    (hx : nonlinearEffectiveMap A C G α x = z) :
    x = curvedPreimageParam A C G α z (C *ᵥ x) := by
  have hz : z - α • G (C *ᵥ x) = A *ᵥ x := by
    rw [← hx, nonlinearEffectiveMap, add_sub_cancel_right]
  rw [curvedPreimageParam, hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.add_mulVec, hComp, Matrix.one_mulVec]

/-- Complete characterization of the preimage `{x | Φ_α(x) = z}` under orthogonal block matrices. -/
theorem nonlinearEffectiveMap_eq_iff {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hAA : A * Aᵀ = 1) (hCC : C * Cᵀ = 1) (hAC : A * Cᵀ = 0) (hComp : Aᵀ * A + Cᵀ * C = 1)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (α : ℝ) (x : Fin D → ℝ) (z : Fin d_e → ℝ) :
    nonlinearEffectiveMap A C G α x = z ↔ ∃ c, x = curvedPreimageParam A C G α z c := by
  refine ⟨fun hx ↦ ⟨C *ᵥ x, eq_curvedPreimageParam_of_nonlinearEffectiveMap_eq hComp hx⟩, ?_⟩
  rintro ⟨c, rfl⟩
  exact nonlinearEffectiveMap_curvedPreimageParam hAA hCC hAC G α z c

/-- Lifted ambient-space benchmark objective `F_α(x) = h(T_h(Φ_α(x)))`. -/
def liftedObjective {d_e m D : ℕ} {β : Type*}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (T_h : (Fin d_e → ℝ) → β) (h : β → ℝ)
    (α : ℝ) (x : Fin D → ℝ) : ℝ :=
  h (T_h (nonlinearEffectiveMap A C G α x))

theorem liftedObjective_def {d_e m D : ℕ} {β : Type*}
    (A : Matrix (Fin d_e) (Fin D) ℝ) (C : Matrix (Fin m) (Fin D) ℝ)
    (G : (Fin m → ℝ) → (Fin d_e → ℝ)) (T_h : (Fin d_e → ℝ) → β) (h : β → ℝ)
    (α : ℝ) (x : Fin D → ℝ) :
    liftedObjective A C G T_h h α x = h (T_h (nonlinearEffectiveMap A C G α x)) := by
  rfl

private lemma mulVec_transpose_mulVec_self {d_e D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} (hAA : A * Aᵀ = 1) (z : Fin d_e → ℝ) :
    A *ᵥ (Aᵀ *ᵥ z) = z := by
  rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]

private lemma mulVec_transpose_mulVec_orth {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    (hAC : A * Cᵀ = 0) (z : Fin d_e → ℝ) :
    C *ᵥ (Aᵀ *ᵥ z) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_transpose_eq_zero_symm hAC, Matrix.zero_mulVec]

/-- When `G 0 = 0`, `A * Aᵀ = 1`, and `A * Cᵀ = 0`, the embedded witness `x⋆ = Aᵀ *ᵥ z⋆` satisfies
`Φ_α(x⋆) = z⋆` for every nonlinearity parameter `α`. -/
theorem nonlinearEffectiveMap_transpose_mulVec {d_e m D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    {G : (Fin m → ℝ) → (Fin d_e → ℝ)}
    (hG0 : G 0 = 0) (hAA : A * Aᵀ = 1) (hAC : A * Cᵀ = 0)
    (α : ℝ) (z : Fin d_e → ℝ) :
    nonlinearEffectiveMap A C G α (Aᵀ *ᵥ z) = z := by
  rw [nonlinearEffectiveMap, mulVec_transpose_mulVec_self hAA,
    mulVec_transpose_mulVec_orth hAC, hG0, smul_zero, add_zero]

/-- Embedding by `Aᵀ` preserves Euclidean `ℓ²` norm whenever `A * Aᵀ = 1`. -/
theorem norm_transpose_mulVec_of_mul_transpose_eq_one {d_e D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} (hAA : A * Aᵀ = 1) (z : Fin d_e → ℝ) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  have hsq : ‖WithLp.toLp 2 (Aᵀ *ᵥ z)‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hdot : (Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z) = z ⬝ᵥ z := by
      calc (Aᵀ *ᵥ z) ⬝ᵥ (Aᵀ *ᵥ z)
          = (z ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ z) := by rw [Matrix.mulVec_transpose]
        _ = z ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ z)) := by rw [← Matrix.dotProduct_mulVec]
        _ = z ⬝ᵥ z := by rw [mulVec_transpose_mulVec_self hAA]
    simp only [Real.norm_eq_abs, sq_abs]
    simpa only [dotProduct, sq] using hdot
  nlinarith [norm_nonneg (WithLp.toLp 2 (Aᵀ *ᵥ z)), norm_nonneg (WithLp.toLp 2 z)]

/-- Every ambient coordinate of `Aᵀ *ᵥ z` is bounded in absolute value by `‖z‖₂`. -/
theorem abs_transpose_mulVec_le_norm {d_e D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} (hAA : A * Aᵀ = 1) (z : Fin d_e → ℝ) (j : Fin D) :
    |(Aᵀ *ᵥ z) j| ≤ ‖WithLp.toLp 2 z‖ := by
  rw [← norm_transpose_mulVec_of_mul_transpose_eq_one hAA z]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (Aᵀ *ᵥ z)) j

/-- If `‖z‖₂ ≤ 1` and `A * Aᵀ = 1`, then `Aᵀ *ᵥ z` lies inside the ambient unit cube `[-1, 1]^D`. -/
theorem transpose_mulVec_mem_unitCube {d_e D : ℕ}
    {A : Matrix (Fin d_e) (Fin D) ℝ} (hAA : A * Aᵀ = 1) {z : Fin d_e → ℝ}
    (hz : ‖WithLp.toLp 2 z‖ ≤ 1) :
    Aᵀ *ᵥ z ∈ Set.pi Set.univ (fun _ : Fin D ↦ Set.Icc (-1 : ℝ) 1) := by
  intro j _
  exact abs_le.mp ((abs_transpose_mulVec_le_norm hAA z j).trans hz)

/-- Exact preservation of known global minima for the curved-preimage construction (Appendix B):
for `x⋆ = Aᵀ *ᵥ z⋆`, we have `A *ᵥ x⋆ = z⋆`, `C *ᵥ x⋆ = 0`, `Φ_α(x⋆) = z⋆`,
`h(T_h(Φ_α(x⋆))) = h⋆`, global optimality `∀ x, h⋆ ≤ h(T_h(Φ_α(x)))`, Euclidean norm preservation
`‖x⋆‖₂ = ‖z⋆‖₂`, and coordinate bound `|x⋆ j| ≤ ‖z⋆‖₂`. -/
theorem curvedPreimage_preserves_global_min {d_e m D : ℕ} {β : Type*}
    {A : Matrix (Fin d_e) (Fin D) ℝ} {C : Matrix (Fin m) (Fin D) ℝ}
    {G : (Fin m → ℝ) → (Fin d_e → ℝ)}
    (hG0 : G 0 = 0) (hAA : A * Aᵀ = 1) (hAC : A * Cᵀ = 0)
    (T_h : (Fin d_e → ℝ) → β) (h : β → ℝ)
    {zStar : Fin d_e → ℝ} {hStar : ℝ}
    (hmin : h (T_h zStar) = hStar) (hopt : ∀ u, hStar ≤ h u) (α : ℝ) :
    A *ᵥ (Aᵀ *ᵥ zStar) = zStar ∧
      C *ᵥ (Aᵀ *ᵥ zStar) = 0 ∧
      nonlinearEffectiveMap A C G α (Aᵀ *ᵥ zStar) = zStar ∧
      h (T_h (nonlinearEffectiveMap A C G α (Aᵀ *ᵥ zStar))) = hStar ∧
      (∀ x, hStar ≤ h (T_h (nonlinearEffectiveMap A C G α x))) ∧
      ‖WithLp.toLp 2 (Aᵀ *ᵥ zStar)‖ = ‖WithLp.toLp 2 zStar‖ ∧
      (∀ j, |(Aᵀ *ᵥ zStar) j| ≤ ‖WithLp.toLp 2 zStar‖) := by
  refine ⟨mulVec_transpose_mulVec_self hAA zStar,
    mulVec_transpose_mulVec_orth hAC zStar,
    nonlinearEffectiveMap_transpose_mulVec hG0 hAA hAC α zStar, ?_, ?_,
    norm_transpose_mulVec_of_mul_transpose_eq_one hAA zStar,
    abs_transpose_mulVec_le_norm hAA zStar⟩
  · rw [nonlinearEffectiveMap_transpose_mulVec hG0 hAA hAC α zStar, hmin]
  · intro x
    exact hopt (T_h (nonlinearEffectiveMap A C G α x))

end CurvedPreimage

section BenchmarkTransforms

/-- Shared base-coordinate minimizer `ẑ = (1/2, 0, 0, 0) ∈ ℝ^4` for Ackley, Rastrigin, and
Rosenbrock. -/
noncomputable def zHat : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]

theorem zHat_def : zHat = ![1 / 2, 0, 0, 0] := by rfl

@[simp] theorem zHat_zero : zHat 0 = 1 / 2 := by rfl
@[simp] theorem zHat_one : zHat 1 = 0 := by rfl
@[simp] theorem zHat_two : zHat 2 = 0 := by rfl
@[simp] theorem zHat_three : zHat 3 = 0 := by rfl

/-- The Euclidean norm of `zHat` equals `1 / 2`. -/
theorem norm_zHat : ‖WithLp.toLp 2 zHat‖ = 1 / 2 := by
  have hsq : ‖WithLp.toLp 2 zHat‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp [zHat]
  nlinarith [norm_nonneg (WithLp.toLp 2 zHat)]

private lemma range_affine_tanh {a b c : ℝ} (hb : 0 < b) :
    Set.range (fun t : ℝ ↦ a + b * Real.tanh (t - c)) = Set.Ioo (a - b) (a + b) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    have hlt : -1 < Real.tanh (t - c) := Real.neg_one_lt_tanh _
    have hgt : Real.tanh (t - c) < 1 := Real.tanh_lt_one _
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    have hs : (y - a) / b ∈ Set.Ioo (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hb]; linarith
      · rw [div_lt_iff₀ hb]; linarith
    refine ⟨c + Real.artanh ((y - a) / b), ?_⟩
    dsimp only
    rw [add_sub_cancel_left, Real.tanh_artanh hs]
    field_simp [hb.ne']
    ring

private lemma range_coordwise_affine_tanh {n : ℕ} {a b : ℝ} (hb : 0 < b) (c : Fin n → ℝ) :
    Set.range (fun z : Fin n → ℝ ↦ fun j ↦ a + b * Real.tanh (z j - c j)) =
      Set.pi Set.univ (fun _ ↦ Set.Ioo (a - b) (a + b)) := by
  ext u
  constructor
  · rintro ⟨z, rfl⟩ j _
    rw [← range_affine_tanh (a := a) (b := b) (c := c j) hb]
    exact ⟨z j, rfl⟩
  · intro hu
    have hmem : ∀ j : Fin n, ∃ t : ℝ, a + b * Real.tanh (t - c j) = u j := fun j ↦ by
      have hj : u j ∈ Set.Ioo (a - b) (a + b) := hu j (Set.mem_univ j)
      rwa [← range_affine_tanh (a := a) (b := b) (c := c j) hb] at hj
    choose z hz using hmem
    exact ⟨z, funext hz⟩

private lemma closure_pi_univ_Ioo {n : ℕ} {lo hi : ℝ} (hne : lo ≠ hi) :
    closure (Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo lo hi)) =
      Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc lo hi) := by
  rw [closure_pi_set]
  simp only [closure_Ioo hne]

/-- Coordinate transformation `T_A(z) = 30 * tanh(z - ẑ)` for the 4D Ackley benchmark. -/
noncomputable def transformAckley (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j ↦ 30 * Real.tanh (z j - zHat j)

theorem transformAckley_def (z : Fin 4 → ℝ) :
    transformAckley z = fun j ↦ 30 * Real.tanh (z j - zHat j) := by
  rfl

@[simp]
theorem transformAckley_apply (z : Fin 4 → ℝ) (j : Fin 4) :
    transformAckley z j = 30 * Real.tanh (z j - zHat j) := by
  rfl

/-- Exact image of `transformAckley`: `(-30, 30)^4`. -/
theorem range_transformAckley :
    Set.range transformAckley = Set.pi Set.univ (fun _ ↦ Set.Ioo (-30 : ℝ) 30) := by
  have heq : transformAckley =
      fun z : Fin 4 → ℝ ↦ fun j ↦ (0 : ℝ) + 30 * Real.tanh (z j - zHat j) := by
    ext z j
    simp [transformAckley]
  rw [heq]
  simpa using range_coordwise_affine_tanh (a := 0) (b := 30) (by norm_num) zHat

/-- Closure of the image of `transformAckley`: `[-30, 30]^4`. -/
theorem closure_range_transformAckley :
    closure (Set.range transformAckley) = Set.pi Set.univ (fun _ ↦ Set.Icc (-30 : ℝ) 30) := by
  rw [range_transformAckley]
  exact closure_pi_univ_Ioo (by norm_num)

/-- `transformAckley` sends `zHat` to the Ackley global minimizer `0`. -/
theorem transformAckley_zHat : transformAckley zHat = 0 := by
  ext j
  simp [transformAckley]

/-- Coordinate transformation `T_Ra(z) = 5.12 * tanh(z - ẑ)` for the 4D Rastrigin benchmark. -/
noncomputable def transformRastrigin (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j ↦ (5.12 : ℝ) * Real.tanh (z j - zHat j)

theorem transformRastrigin_def (z : Fin 4 → ℝ) :
    transformRastrigin z = fun j ↦ (5.12 : ℝ) * Real.tanh (z j - zHat j) := by
  rfl

@[simp]
theorem transformRastrigin_apply (z : Fin 4 → ℝ) (j : Fin 4) :
    transformRastrigin z j = (5.12 : ℝ) * Real.tanh (z j - zHat j) := by
  rfl

/-- Exact image of `transformRastrigin`: `(-5.12, 5.12)^4`. -/
theorem range_transformRastrigin :
    Set.range transformRastrigin = Set.pi Set.univ (fun _ ↦ Set.Ioo (-5.12 : ℝ) 5.12) := by
  have heq : transformRastrigin =
      fun z : Fin 4 → ℝ ↦ fun j ↦ (0 : ℝ) + (5.12 : ℝ) * Real.tanh (z j - zHat j) := by
    ext z j
    simp [transformRastrigin]
  rw [heq]
  simpa using range_coordwise_affine_tanh (a := 0) (b := (5.12 : ℝ)) (by norm_num) zHat

/-- Closure of the image of `transformRastrigin`: `[-5.12, 5.12]^4`. -/
theorem closure_range_transformRastrigin :
    closure (Set.range transformRastrigin) =
      Set.pi Set.univ (fun _ ↦ Set.Icc (-5.12 : ℝ) 5.12) := by
  rw [range_transformRastrigin]
  exact closure_pi_univ_Ioo (by norm_num)

/-- `transformRastrigin` sends `zHat` to the Rastrigin global minimizer `0`. -/
theorem transformRastrigin_zHat : transformRastrigin zHat = 0 := by
  ext j
  simp [transformRastrigin]

/-- Shift scalar `ρ_R = artanh(-1/5)` used to align the Rosenbrock minimizer with `zHat`. -/
noncomputable def rosenbrockShift : ℝ := Real.artanh (-1 / 5)

theorem rosenbrockShift_def : rosenbrockShift = Real.artanh (-1 / 5) := by rfl

/-- Coordinatewise shift vector `b = ẑ - ρ_R 1` for the Rosenbrock transformation. -/
noncomputable def rosenbrockOffset : Fin 4 → ℝ := fun j ↦ zHat j - rosenbrockShift

theorem rosenbrockOffset_def : rosenbrockOffset = fun j ↦ zHat j - rosenbrockShift := by rfl

@[simp]
theorem rosenbrockOffset_apply (j : Fin 4) : rosenbrockOffset j = zHat j - rosenbrockShift := by
  rfl

/-- Coordinate transformation `T_Ro(z)_j = -5 + (15 / 2) * (1 + tanh(z_j - b_j))` for the 4D
Rosenbrock benchmark. -/
noncomputable def transformRosenbrock (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j ↦ -5 + (15 / 2 : ℝ) * (1 + Real.tanh (z j - rosenbrockOffset j))

theorem transformRosenbrock_def (z : Fin 4 → ℝ) :
    transformRosenbrock z =
      fun j ↦ -5 + (15 / 2 : ℝ) * (1 + Real.tanh (z j - rosenbrockOffset j)) := by
  rfl

@[simp]
theorem transformRosenbrock_apply (z : Fin 4 → ℝ) (j : Fin 4) :
    transformRosenbrock z j = -5 + (15 / 2 : ℝ) * (1 + Real.tanh (z j - rosenbrockOffset j)) := by
  rfl

/-- Exact image of `transformRosenbrock`: `(-5, 10)^4`. -/
theorem range_transformRosenbrock :
    Set.range transformRosenbrock = Set.pi Set.univ (fun _ ↦ Set.Ioo (-5 : ℝ) 10) := by
  have heq : transformRosenbrock = fun z : Fin 4 → ℝ ↦
      fun j ↦ (5 / 2 : ℝ) + (15 / 2 : ℝ) * Real.tanh (z j - rosenbrockOffset j) := by
    ext z j
    simp only [transformRosenbrock]
    ring
  rw [heq]
  have h := range_coordwise_affine_tanh (a := (5 / 2 : ℝ)) (b := (15 / 2 : ℝ)) (by norm_num)
    rosenbrockOffset
  convert h using 2
  ext x
  norm_num

/-- Closure of the image of `transformRosenbrock`: `[-5, 10]^4`. -/
theorem closure_range_transformRosenbrock :
    closure (Set.range transformRosenbrock) = Set.pi Set.univ (fun _ ↦ Set.Icc (-5 : ℝ) 10) := by
  rw [range_transformRosenbrock]
  exact closure_pi_univ_Ioo (by norm_num)

/-- `transformRosenbrock` sends `zHat` to the Rosenbrock global minimizer `(1, 1, 1, 1)`. -/
theorem transformRosenbrock_zHat : transformRosenbrock zHat = fun _ ↦ 1 := by
  ext j
  have hsub : zHat j - rosenbrockOffset j = Real.artanh (-1 / 5) := by
    simp [rosenbrockOffset, rosenbrockShift]
  rw [transformRosenbrock_apply, hsub, Real.tanh_artanh (by constructor <;> norm_num)]
  norm_num

/-- Coordinate transformation `T_B` for the 2D Branin–Hoo benchmark. -/
noncomputable def transformBraninHoo (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-5 + (15 / 2 : ℝ) * (1 + Real.tanh (4 * z 0)),
    (15 / 2 : ℝ) * (1 + Real.tanh (4 * z 1))]

theorem transformBraninHoo_def (z : Fin 2 → ℝ) :
    transformBraninHoo z =
      ![-5 + (15 / 2 : ℝ) * (1 + Real.tanh (4 * z 0)),
        (15 / 2 : ℝ) * (1 + Real.tanh (4 * z 1))] := by
  rfl

@[simp]
theorem transformBraninHoo_zero (z : Fin 2 → ℝ) :
    transformBraninHoo z 0 = -5 + (15 / 2 : ℝ) * (1 + Real.tanh (4 * z 0)) := by
  rfl

@[simp]
theorem transformBraninHoo_one (z : Fin 2 → ℝ) :
    transformBraninHoo z 1 = (15 / 2 : ℝ) * (1 + Real.tanh (4 * z 1)) := by
  rfl

/-- Inverse coordinate transformation `T_B⁻¹` on `(-5, 10) × (0, 15)` for the Branin–Hoo
benchmark. -/
noncomputable def transformBraninHooInv (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 / 4 : ℝ) * Real.artanh (2 * ((u 0 + 5) / 15) - 1),
    (1 / 4 : ℝ) * Real.artanh (2 * (u 1 / 15) - 1)]

theorem transformBraninHooInv_def (u : Fin 2 → ℝ) :
    transformBraninHooInv u =
      ![(1 / 4 : ℝ) * Real.artanh (2 * ((u 0 + 5) / 15) - 1),
        (1 / 4 : ℝ) * Real.artanh (2 * (u 1 / 15) - 1)] := by
  rfl

@[simp]
theorem transformBraninHooInv_zero (u : Fin 2 → ℝ) :
    transformBraninHooInv u 0 = (1 / 4 : ℝ) * Real.artanh (2 * ((u 0 + 5) / 15) - 1) := by
  rfl

@[simp]
theorem transformBraninHooInv_one (u : Fin 2 → ℝ) :
    transformBraninHooInv u 1 = (1 / 4 : ℝ) * Real.artanh (2 * (u 1 / 15) - 1) := by
  rfl

/-- Exact right-inverse identity `T_B(T_B⁻¹(u)) = u` on `(-5, 10) × (0, 15)`. -/
theorem transformBraninHoo_transformBraninHooInv {u : Fin 2 → ℝ}
    (hu0 : u 0 ∈ Set.Ioo (-5 : ℝ) 10) (hu1 : u 1 ∈ Set.Ioo (0 : ℝ) 15) :
    transformBraninHoo (transformBraninHooInv u) = u := by
  ext i
  fin_cases i
  · have harg : 2 * ((u 0 + 5) / 15) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> linarith [hu0.1, hu0.2]
    simp only [Fin.zero_eta, transformBraninHoo_zero, transformBraninHooInv_zero]
    have h4 : (4 : ℝ) * ((1 / 4 : ℝ) * Real.artanh (2 * ((u 0 + 5) / 15) - 1)) =
        Real.artanh (2 * ((u 0 + 5) / 15) - 1) := by ring
    rw [h4, Real.tanh_artanh harg]
    ring
  · have harg : 2 * (u 1 / 15) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> linarith [hu1.1, hu1.2]
    simp only [Fin.mk_one, transformBraninHoo_one, transformBraninHooInv_one]
    have h4 : (4 : ℝ) * ((1 / 4 : ℝ) * Real.artanh (2 * (u 1 / 15) - 1)) =
        Real.artanh (2 * (u 1 / 15) - 1) := by ring
    rw [h4, Real.tanh_artanh harg]
    ring

/-- Exact left-inverse identity `T_B⁻¹(T_B(z)) = z` for every `z ∈ ℝ^2`. -/
theorem transformBraninHooInv_transformBraninHoo (z : Fin 2 → ℝ) :
    transformBraninHooInv (transformBraninHoo z) = z := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, transformBraninHooInv_zero, transformBraninHoo_zero]
    have harg : 2 * ((-5 + (15 / 2 : ℝ) * (1 + Real.tanh (4 * z 0)) + 5) / 15) - 1 =
        Real.tanh (4 * z 0) := by ring
    rw [harg, Real.artanh_tanh]
    ring
  · simp only [Fin.mk_one, transformBraninHooInv_one, transformBraninHoo_one]
    have harg : 2 * ((15 / 2 : ℝ) * (1 + Real.tanh (4 * z 1)) / 15) - 1 =
        Real.tanh (4 * z 1) := by ring
    rw [harg, Real.artanh_tanh]
    ring

/-- Exact image of `transformBraninHoo`: `(-5, 10) × (0, 15)`. -/
theorem range_transformBraninHoo :
    Set.range transformBraninHoo =
      {u : Fin 2 → ℝ | u 0 ∈ Set.Ioo (-5 : ℝ) 10 ∧ u 1 ∈ Set.Ioo (0 : ℝ) 15} := by
  ext u
  constructor
  · rintro ⟨z, rfl⟩
    have h0lo := Real.neg_one_lt_tanh (4 * z 0)
    have h0hi := Real.tanh_lt_one (4 * z 0)
    have h1lo := Real.neg_one_lt_tanh (4 * z 1)
    have h1hi := Real.tanh_lt_one (4 * z 1)
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  · rintro ⟨hu0, hu1⟩
    exact ⟨transformBraninHooInv u, transformBraninHoo_transformBraninHooInv hu0 hu1⟩

/-- Closure of the image of `transformBraninHoo`: `[-5, 10] × [0, 15]`. -/
theorem closure_range_transformBraninHoo :
    closure (Set.range transformBraninHoo) =
      {u : Fin 2 → ℝ | u 0 ∈ Set.Icc (-5 : ℝ) 10 ∧ u 1 ∈ Set.Icc (0 : ℝ) 15} := by
  have hpi : {u : Fin 2 → ℝ | u 0 ∈ Set.Ioo (-5 : ℝ) 10 ∧ u 1 ∈ Set.Ioo (0 : ℝ) 15} =
      Set.pi Set.univ ![Set.Ioo (-5 : ℝ) 10, Set.Ioo (0 : ℝ) 15] := by
    ext u
    simp [Fin.forall_fin_two]
  have hpiClosed : {u : Fin 2 → ℝ | u 0 ∈ Set.Icc (-5 : ℝ) 10 ∧ u 1 ∈ Set.Icc (0 : ℝ) 15} =
      Set.pi Set.univ ![Set.Icc (-5 : ℝ) 10, Set.Icc (0 : ℝ) 15] := by
    ext u
    simp [Fin.forall_fin_two]
  rw [range_transformBraninHoo, hpi, closure_pi_set, hpiClosed]
  ext u
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [closure_Ioo (by norm_num : (-5 : ℝ) ≠ 10), closure_Ioo (by norm_num : (0 : ℝ) ≠ 15)]

end BenchmarkTransforms

/-! ### Part 2: Sequential Domain Reduction (SDR) Feasibility & Non-Nesting (Appendix D) -/

section SequentialDomainReduction

/-- Clipped proposed SDR coordinate side length
`r̃ = min (b - a) (max t_min (lam * r_prev))`. -/
def sdrSideLength (a b t_min lam r_prev : ℝ) : ℝ :=
  min (b - a) (max t_min (lam * r_prev))

theorem sdrSideLength_def (a b t_min lam r_prev : ℝ) :
    sdrSideLength a b t_min lam r_prev = min (b - a) (max t_min (lam * r_prev)) := by
  rfl

/-- Shifted SDR lower coordinate bound
`ℓ = min (max (x_inc - r_tilde / 2) a) (b - r_tilde)`. -/
noncomputable def sdrLower (a b x_inc r_tilde : ℝ) : ℝ :=
  min (max (x_inc - r_tilde / 2) a) (b - r_tilde)

theorem sdrLower_def (a b x_inc r_tilde : ℝ) :
    sdrLower a b x_inc r_tilde = min (max (x_inc - r_tilde / 2) a) (b - r_tilde) := by
  rfl

/-- Shifted SDR upper coordinate bound `u = ℓ + r_tilde`. -/
noncomputable def sdrUpper (a b x_inc r_tilde : ℝ) : ℝ :=
  sdrLower a b x_inc r_tilde + r_tilde

theorem sdrUpper_def (a b x_inc r_tilde : ℝ) :
    sdrUpper a b x_inc r_tilde = sdrLower a b x_inc r_tilde + r_tilde := by
  rfl

/-- The updated SDR interval width equals `r_tilde`. -/
@[simp]
theorem sdrUpper_sub_sdrLower (a b x_inc r_tilde : ℝ) :
    sdrUpper a b x_inc r_tilde - sdrLower a b x_inc r_tilde = r_tilde := by
  simp [sdrUpper]

/-- Coordinatewise SDR feasibility and side-length bounds (Appendix D):
whenever `0 ≤ t_min` and `t_min ≤ b - a`, the updated interval `[ℓ, u]` is nonempty (`ℓ ≤ u`),
lies inside `[a, b]`, and its length satisfies `t_min ≤ u - ℓ ≤ b - a`. -/
theorem sdr_feasible {a b t_min lam r_prev x_inc : ℝ}
    (ht_nonneg : 0 ≤ t_min) (ht_le : t_min ≤ b - a) :
    a ≤ sdrLower a b x_inc (sdrSideLength a b t_min lam r_prev) ∧
      sdrLower a b x_inc (sdrSideLength a b t_min lam r_prev) ≤
        sdrUpper a b x_inc (sdrSideLength a b t_min lam r_prev) ∧
      sdrUpper a b x_inc (sdrSideLength a b t_min lam r_prev) ≤ b ∧
      t_min ≤ sdrUpper a b x_inc (sdrSideLength a b t_min lam r_prev) -
        sdrLower a b x_inc (sdrSideLength a b t_min lam r_prev) ∧
      sdrUpper a b x_inc (sdrSideLength a b t_min lam r_prev) -
        sdrLower a b x_inc (sdrSideLength a b t_min lam r_prev) ≤ b - a := by
  have hr_ge : t_min ≤ sdrSideLength a b t_min lam r_prev :=
    le_min ht_le (le_max_left t_min (lam * r_prev))
  have hr_le : sdrSideLength a b t_min lam r_prev ≤ b - a :=
    min_le_left (b - a) (max t_min (lam * r_prev))
  have hr_nonneg : 0 ≤ sdrSideLength a b t_min lam r_prev := ht_nonneg.trans hr_ge
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_min (le_max_right _ a) (by linarith)
  · rw [sdrUpper]
    linarith
  · rw [sdrUpper, sdrLower]
    linarith [min_le_right (max (x_inc - sdrSideLength a b t_min lam r_prev / 2) a)
      (b - sdrSideLength a b t_min lam r_prev)]
  · simpa [sdrUpper_sub_sdrLower] using hr_ge
  · simpa [sdrUpper_sub_sdrLower] using hr_le

/-- Axis-aligned box `∏ i, [a i, b i]` in `ℝ^D`. -/
def axisBox {D : ℕ} (a b : Fin D → ℝ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i))

theorem axisBox_def {D : ℕ} (a b : Fin D → ℝ) :
    axisBox a b = Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) := by
  rfl

@[simp]
theorem mem_axisBox {D : ℕ} {a b x : Fin D → ℝ} :
    x ∈ axisBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  simp only [axisBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

/-- Updated SDR region of interest `R_k = ∏ i, [ℓ_{k,i}, u_{k,i}]` in `ℝ^D`. -/
noncomputable def sdrUpdateBox {D : ℕ} (a b x_inc lam r_prev : Fin D → ℝ) (t_min : ℝ) :
    Set (Fin D → ℝ) :=
  axisBox
    (fun i ↦ sdrLower (a i) (b i) (x_inc i)
      (sdrSideLength (a i) (b i) t_min (lam i) (r_prev i)))
    (fun i ↦ sdrUpper (a i) (b i) (x_inc i)
      (sdrSideLength (a i) (b i) t_min (lam i) (r_prev i)))

theorem sdrUpdateBox_def {D : ℕ} (a b x_inc lam r_prev : Fin D → ℝ) (t_min : ℝ) :
    sdrUpdateBox a b x_inc lam r_prev t_min =
      axisBox
        (fun i ↦ sdrLower (a i) (b i) (x_inc i)
          (sdrSideLength (a i) (b i) t_min (lam i) (r_prev i)))
        (fun i ↦ sdrUpper (a i) (b i) (x_inc i)
          (sdrSideLength (a i) (b i) t_min (lam i) (r_prev i))) := by
  rfl

/-- Box-level SDR feasibility: `sdrUpdateBox ⊆ axisBox a b`. -/
theorem sdrUpdateBox_subset_initialBox {D : ℕ}
    (a b x_inc lam r_prev : Fin D → ℝ) (t_min : ℝ) :
    sdrUpdateBox a b x_inc lam r_prev t_min ⊆ axisBox a b := by
  intro x hx
  rw [sdrUpdateBox, mem_axisBox] at hx
  rw [mem_axisBox]
  intro i
  have hr_le : sdrSideLength (a i) (b i) t_min (lam i) (r_prev i) ≤ b i - a i :=
    min_le_left _ _
  have hlo : a i ≤ sdrLower (a i) (b i) (x_inc i)
      (sdrSideLength (a i) (b i) t_min (lam i) (r_prev i)) :=
    le_min (le_max_right _ _) (by linarith)
  have hhi : sdrUpper (a i) (b i) (x_inc i)
      (sdrSideLength (a i) (b i) t_min (lam i) (r_prev i)) ≤ b i := by
    rw [sdrUpper, sdrLower]
    linarith [min_le_right
      (max (x_inc i - sdrSideLength (a i) (b i) t_min (lam i) (r_prev i) / 2) (a i))
      (b i - sdrSideLength (a i) (b i) t_min (lam i) (r_prev i))]
  exact ⟨hlo.trans (hx i).1, (hx i).2.trans hhi⟩

/-- Nonemptiness of the updated SDR region whenever `0 ≤ t_min` and `t_min ≤ b i - a i` for all
coordinates `i`. -/
theorem sdrUpdateBox_nonempty {D : ℕ}
    {a b x_inc lam r_prev : Fin D → ℝ} {t_min : ℝ}
    (ht_nonneg : 0 ≤ t_min) (hwidth : ∀ i, t_min ≤ b i - a i) :
    (sdrUpdateBox a b x_inc lam r_prev t_min).Nonempty := by
  refine ⟨fun i ↦ sdrLower (a i) (b i) (x_inc i)
      (sdrSideLength (a i) (b i) t_min (lam i) (r_prev i)), ?_⟩
  rw [sdrUpdateBox, mem_axisBox]
  intro i
  obtain ⟨-, hle, -, -, -⟩ := sdr_feasible (lam := lam i) (r_prev := r_prev i) (x_inc := x_inc i)
    ht_nonneg (hwidth i)
  exact ⟨le_rfl, hle⟩

/-- Whenever the incumbent `x_inc` belongs to the initial box `axisBox a b`, it also belongs to the
updated SDR region `sdrUpdateBox`. -/
theorem incumbent_mem_sdrUpdateBox {D : ℕ}
    {a b x_inc lam r_prev : Fin D → ℝ} {t_min : ℝ}
    (ht_nonneg : 0 ≤ t_min) (hwidth : ∀ i, t_min ≤ b i - a i)
    (hx : x_inc ∈ axisBox a b) :
    x_inc ∈ sdrUpdateBox a b x_inc lam r_prev t_min := by
  rw [mem_axisBox] at hx
  rw [sdrUpdateBox, mem_axisBox]
  intro i
  set r := sdrSideLength (a i) (b i) t_min (lam i) (r_prev i)
  have hr_nonneg : 0 ≤ r := ht_nonneg.trans (le_min (hwidth i) (le_max_left _ _))
  have h1 : sdrLower (a i) (b i) (x_inc i) r ≤ x_inc i := by
    by_cases hcase : x_inc i - r / 2 ≤ a i
    · calc sdrLower (a i) (b i) (x_inc i) r
          ≤ max (x_inc i - r / 2) (a i) := min_le_left _ _
        _ = a i := max_eq_right hcase
        _ ≤ x_inc i := (hx i).1
    · calc sdrLower (a i) (b i) (x_inc i) r
          ≤ max (x_inc i - r / 2) (a i) := min_le_left _ _
        _ = x_inc i - r / 2 := max_eq_left (le_of_not_ge hcase)
        _ ≤ x_inc i := by linarith
  have h2 : x_inc i ≤ sdrUpper (a i) (b i) (x_inc i) r := by
    rw [sdrUpper, sdrLower]
    by_cases hcase : max (x_inc i - r / 2) (a i) ≤ b i - r
    · rw [min_eq_left hcase]
      linarith [le_max_left (x_inc i - r / 2) (a i)]
    · rw [min_eq_right (le_of_not_ge hcase)]
      linarith [(hx i).2]
  exact ⟨h1, h2⟩

/-- Non-nesting of SDR regions (Appendix D): recentring around a new incumbent inside the previous
region can violate `R_k ⊆ R_{k-1}` even when every side length strictly decreases. -/
theorem exists_sdr_non_nested :
    ∃ (a b ℓ_prev u_prev x_inc lam : Fin 1 → ℝ) (t_min : ℝ),
      0 < t_min ∧
      (∀ i, t_min ≤ b i - a i) ∧
      axisBox ℓ_prev u_prev ⊆ axisBox a b ∧
      x_inc ∈ axisBox ℓ_prev u_prev ∧
      (∀ i, sdrSideLength (a i) (b i) t_min (lam i) (u_prev i - ℓ_prev i) < u_prev i - ℓ_prev i) ∧
      ¬ (sdrUpdateBox a b x_inc lam (fun i ↦ u_prev i - ℓ_prev i) t_min ⊆
        axisBox ℓ_prev u_prev) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 10, fun _ ↦ 0, fun _ ↦ 4, fun _ ↦ 7 / 2, fun _ ↦ 1 / 2, 1,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; norm_num
  · intro x hx
    rw [mem_axisBox] at hx ⊢
    intro i
    exact ⟨(hx i).1, by linarith [(hx i).2]⟩
  · rw [mem_axisBox]
    intro _; constructor <;> norm_num
  · intro _
    simp only [sdrSideLength]
    norm_num
  · intro hsub
    have hpt : (fun _ : Fin 1 ↦ (9 / 2 : ℝ)) ∈
        sdrUpdateBox (fun _ ↦ 0) (fun _ ↦ 10) (fun _ ↦ 7 / 2) (fun _ ↦ 1 / 2)
          (fun _ ↦ 4 - 0) 1 := by
      rw [sdrUpdateBox, mem_axisBox]
      intro _
      simp only [sdrSideLength, sdrLower, sdrUpper]
      constructor <;> norm_num
    have hmem := hsub hpt
    rw [mem_axisBox] at hmem
    linarith [(hmem 0).2]

/-- Coordinatewise SDR panning–damping parameter
`γ = (1 / 2) * (γ_p * (1 + c_hat) + γ_o * (1 - c_hat))`. -/
noncomputable def sdrPanningDamping (γ_p γ_o c_hat : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (γ_p * (1 + c_hat) + γ_o * (1 - c_hat))

theorem sdrPanningDamping_def (γ_p γ_o c_hat : ℝ) :
    sdrPanningDamping γ_p γ_o c_hat = (1 / 2 : ℝ) * (γ_p * (1 + c_hat) + γ_o * (1 - c_hat)) := by
  rfl

/-- Coordinatewise SDR contraction/scaling factor
`λ = η_SDR + |s| * (γ - η_SDR)`. -/
def sdrContractionFactor (η_SDR γ s : ℝ) : ℝ :=
  η_SDR + |s| * (γ - η_SDR)

theorem sdrContractionFactor_def (η_SDR γ s : ℝ) :
    sdrContractionFactor η_SDR γ s = η_SDR + |s| * (γ - η_SDR) := by
  rfl

/-- Coordinatewise SDR scaled incumbent movement
`s = 2 * (x_curr - x_prev) / r_prev` (Appendix D). -/
noncomputable def sdrScaledMovement (x_curr x_prev r_prev : ℝ) : ℝ :=
  2 * (x_curr - x_prev) / r_prev

theorem sdrScaledMovement_def (x_curr x_prev r_prev : ℝ) :
    sdrScaledMovement x_curr x_prev r_prev = 2 * (x_curr - x_prev) / r_prev := by
  rfl

/-- For incumbents `x_prev, x_curr ∈ [ℓ, u]` with `ℓ < u`, the scaled incumbent movement satisfies
`|s| ≤ 2` (Appendix D). -/
theorem abs_sdrScaledMovement_le_two {ℓ u x_prev x_curr : ℝ} (hlu : ℓ < u)
    (hx_prev : x_prev ∈ Set.Icc ℓ u) (hx_curr : x_curr ∈ Set.Icc ℓ u) :
    |sdrScaledMovement x_curr x_prev (u - ℓ)| ≤ 2 := by
  have hw : 0 < u - ℓ := sub_pos.mpr hlu
  rw [sdrScaledMovement, abs_le]
  constructor
  · rw [le_div_iff₀ hw]
    linarith [hx_curr.1, hx_prev.2]
  · rw [div_le_iff₀ hw]
    linarith [hx_curr.2, hx_prev.1]

/-- Coordinatewise SDR oscillation indicator
`c_hat = sgn(s_curr * s_prev) * sqrt(|s_curr * s_prev|)` (Appendix D). -/
noncomputable def sdrOscillationIndicator (s_curr s_prev : ℝ) : ℝ :=
  (SignType.sign (s_curr * s_prev) : ℝ) * Real.sqrt |s_curr * s_prev|

theorem sdrOscillationIndicator_def (s_curr s_prev : ℝ) :
    sdrOscillationIndicator s_curr s_prev =
      (SignType.sign (s_curr * s_prev) : ℝ) * Real.sqrt |s_curr * s_prev| := by
  rfl

/-- Under physically admissible sustained incumbent movement (`ℓ_prev < u_prev`,
`x_prev, x_curr ∈ [ℓ_prev, u_prev]`, `s = sdrScaledMovement x_curr x_prev (u_prev - ℓ_prev)`,
`|s| ≤ 2`, `|s_prev| ≤ 2`, and `c_hat = sdrOscillationIndicator s s_prev`), the SDR scaling factor
can exceed `1`, permitting temporary side-length expansion (Appendix D). -/
theorem exists_sdr_expansion :
    ∃ (η_SDR γ_p γ_o ℓ_prev u_prev x_prev x_curr s_prev s c_hat : ℝ),
      η_SDR ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
      γ_o ∈ Set.Icc (1 / 2 : ℝ) (7 / 10) ∧
      γ_p = 1 ∧
      ℓ_prev < u_prev ∧
      x_prev ∈ Set.Icc ℓ_prev u_prev ∧
      x_curr ∈ Set.Icc ℓ_prev u_prev ∧
      s = sdrScaledMovement x_curr x_prev (u_prev - ℓ_prev) ∧
      |s| ≤ 2 ∧
      |s_prev| ≤ 2 ∧
      c_hat = sdrOscillationIndicator s s_prev ∧
      1 < sdrContractionFactor η_SDR (sdrPanningDamping γ_p γ_o c_hat) s := by
  refine ⟨1 / 2, 1, 3 / 5, 0, 1, 0, 1, 1 / 2, 2, 1,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, rfl, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · simp only [sdrScaledMovement]
    norm_num
  · have hc : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [sdrOscillationIndicator, hc, abs_one, Real.sqrt_one, sign_pos zero_lt_one,
      SignType.coe_one, mul_one]
  · simp only [sdrContractionFactor, sdrPanningDamping]
    norm_num

end SequentialDomainReduction

/-! ### Part 3: Latent Coordinate Calibration Bijection (Appendix E) -/

section LatentCalibration

/-- Empirical latent mean `c = N⁻¹ • ∑ i, z i` of encoded dataset points `z_1, ..., z_N`. -/
noncomputable def empLatentMean {N d : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, z i

theorem empLatentMean_def {N d : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    empLatentMean z = ((N : ℝ)⁻¹) • ∑ i : Fin N, z i := by
  rfl

/-- Regularized empirical covariance matrix
`Σ_ε = (N - 1)⁻¹ • ∑ i, (z_i - c)(z_i - c)ᵀ + ε I_d` (Appendix E). -/
noncomputable def regEmpCov {N d : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((N : ℝ) - 1)⁻¹) •
      ∑ i : Fin N,
        Matrix.vecMulVec (WithLp.ofLp (z i - empLatentMean z))
          (WithLp.ofLp (z i - empLatentMean z)) +
    ε • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem regEmpCov_def {N d : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    regEmpCov z ε =
      (((N : ℝ) - 1)⁻¹) •
          ∑ i : Fin N,
            Matrix.vecMulVec (WithLp.ofLp (z i - empLatentMean z))
              (WithLp.ofLp (z i - empLatentMean z)) +
        ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- The regularized empirical covariance matrix `regEmpCov z ε` is positive definite whenever
`2 ≤ N` and `0 < ε`. -/
theorem regEmpCov_posDef {N d : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hN : 2 ≤ N) (hε : 0 < ε) :
    (regEmpCov z ε).PosDef := by
  have hsum : (∑ i : Fin N,
      Matrix.vecMulVec (WithLp.ofLp (z i - empLatentMean z))
        (WithLp.ofLp (z i - empLatentMean z))).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    simpa only [Pi.star_def, star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp (z i - empLatentMean z))
  have hscale : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact inv_nonneg.mpr (by linarith)
  have hpsd : ((((N : ℝ) - 1)⁻¹) •
      ∑ i : Fin N,
        Matrix.vecMulVec (WithLp.ofLp (z i - empLatentMean z))
          (WithLp.ofLp (z i - empLatentMean z))).PosSemidef :=
    hsum.smul hscale
  have hreg : (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hε
  exact Matrix.PosDef.posSemidef_add hpsd hreg

/-- Existence of an invertible lower-triangular Cholesky factor `L` with positive diagonal
satisfying `L * Lᵀ = regEmpCov z ε` whenever `2 ≤ N` and `0 < ε`. -/
theorem exists_cholesky_regEmpCov {N d : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hN : 2 ≤ N) (hε : 0 < ε) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = regEmpCov z ε ∧ IsUnit L := by
  cases d with
  | zero =>
    refine ⟨1, fun i _ _ ↦ i.elim0, fun i ↦ i.elim0, ?_, isUnit_one⟩
    ext i
    exact i.elim0
  | succ d' =>
    have hpd : (regEmpCov z ε).PosDef := regEmpCov_posDef z hN hε
    obtain ⟨B, hBtri, hBdiag, hBB⟩ := hpd.exists_isUpperTriangular_conjTranspose_mul_self_eq
    have hLL : Bᵀ * Bᵀᵀ = regEmpCov z ε := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
        using hBB
    have hunit : IsUnit Bᵀ := by
      have hdet : IsUnit (Bᵀ * Bᵀᵀ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hLL.symm ▸ hpd.isUnit)
      rw [Matrix.det_mul] at hdet
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)
    exact ⟨Bᵀ, hBtri.transpose, hBdiag, hLL, hunit⟩

/-- Forward map from normalized SDR coordinates `u ∈ [0, 1]^d` to calibrated latent coordinates
`v = 2r • u - r • 1 ∈ [-r, r]^d`. -/
def sdrToCalibrated {d : ℕ} (r : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  (2 * r) • u - r • (1 : Fin d → ℝ)

theorem sdrToCalibrated_def {d : ℕ} (r : ℝ) (u : Fin d → ℝ) :
    sdrToCalibrated r u = (2 * r) • u - r • (1 : Fin d → ℝ) := by
  rfl

@[simp]
theorem sdrToCalibrated_apply {d : ℕ} (r : ℝ) (u : Fin d → ℝ) (j : Fin d) :
    sdrToCalibrated r u j = 2 * r * u j - r := by
  simp [sdrToCalibrated]

/-- Inverse map from calibrated latent coordinates `v ∈ [-r, r]^d` to normalized SDR coordinates
`u = (v + r • 1) / (2r) ∈ [0, 1]^d`. -/
noncomputable def calibratedToSdr {d : ℕ} (r : ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (v j + r) / (2 * r)

theorem calibratedToSdr_def {d : ℕ} (r : ℝ) (v : Fin d → ℝ) :
    calibratedToSdr r v = fun j ↦ (v j + r) / (2 * r) := by
  rfl

@[simp]
theorem calibratedToSdr_apply {d : ℕ} (r : ℝ) (v : Fin d → ℝ) (j : Fin d) :
    calibratedToSdr r v j = (v j + r) / (2 * r) := by
  rfl

/-- Left inverse: `calibratedToSdr r (sdrToCalibrated r u) = u` for `r ≠ 0`. -/
theorem calibratedToSdr_sdrToCalibrated {d : ℕ} {r : ℝ} (hr : r ≠ 0) (u : Fin d → ℝ) :
    calibratedToSdr r (sdrToCalibrated r u) = u := by
  ext j
  simp only [calibratedToSdr_apply, sdrToCalibrated_apply]
  field_simp [hr]
  ring

/-- Right inverse: `sdrToCalibrated r (calibratedToSdr r v) = v` for `r ≠ 0`. -/
theorem sdrToCalibrated_calibratedToSdr {d : ℕ} {r : ℝ} (hr : r ≠ 0) (v : Fin d → ℝ) :
    sdrToCalibrated r (calibratedToSdr r v) = v := by
  ext j
  simp only [sdrToCalibrated_apply, calibratedToSdr_apply]
  field_simp [hr]
  ring

/-- Bundled equivalence between normalized SDR coordinates and calibrated latent coordinates for
`r > 0`. -/
noncomputable def sdrCalibratedEquiv {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (Fin d → ℝ) ≃ (Fin d → ℝ) where
  toFun := sdrToCalibrated r
  invFun := calibratedToSdr r
  left_inv := calibratedToSdr_sdrToCalibrated hr.ne'
  right_inv := sdrToCalibrated_calibratedToSdr hr.ne'

@[simp]
theorem sdrCalibratedEquiv_apply {d : ℕ} {r : ℝ} (hr : 0 < r) (u : Fin d → ℝ) :
    sdrCalibratedEquiv hr u = sdrToCalibrated r u := by
  rfl

@[simp]
theorem sdrCalibratedEquiv_symm_apply {d : ℕ} {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    (sdrCalibratedEquiv hr).symm v = calibratedToSdr r v := by
  rfl

/-- Membership equivalence: `2r • u - r • 1 ∈ [-r, r]^d ↔ u ∈ [0, 1]^d` for `r > 0`. -/
theorem sdrToCalibrated_mem_calibratedBox_iff {d : ℕ} {r : ℝ} (hr : 0 < r) (u : Fin d → ℝ) :
    sdrToCalibrated r u ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-r) r) ↔
      u ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, sdrToCalibrated_apply]
  refine forall_congr' fun j ↦ ⟨fun ⟨hlo, hhi⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Membership equivalence: `(v + r • 1) / (2r) ∈ [0, 1]^d ↔ v ∈ [-r, r]^d` for `r > 0`. -/
theorem calibratedToSdr_mem_unitBox_iff {d : ℕ} {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    calibratedToSdr r v ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ↔
      v ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-r) r) := by
  rw [← sdrToCalibrated_mem_calibratedBox_iff hr, sdrToCalibrated_calibratedToSdr hr.ne']

/-- Exact box image: `sdrToCalibrated r` maps `[0, 1]^d` onto `[-r, r]^d` for `r > 0`. -/
theorem image_sdrToCalibrated_unitBox {d : ℕ} {r : ℝ} (hr : 0 < r) :
    sdrToCalibrated r '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-r) r) := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (sdrToCalibrated_mem_calibratedBox_iff hr u).mpr hu
  · intro hv
    exact ⟨calibratedToSdr r v, (calibratedToSdr_mem_unitBox_iff hr v).mpr hv,
      sdrToCalibrated_calibratedToSdr hr.ne' v⟩

/-- Exact box image: `calibratedToSdr r` maps `[-r, r]^d` onto `[0, 1]^d` for `r > 0`. -/
theorem image_calibratedToSdr_calibratedBox {d : ℕ} {r : ℝ} (hr : 0 < r) :
    calibratedToSdr r '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-r) r) =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (calibratedToSdr_mem_unitBox_iff hr v).mpr hv
  · intro hu
    exact ⟨sdrToCalibrated r u, (sdrToCalibrated_mem_calibratedBox_iff hr u).mpr hu,
      calibratedToSdr_sdrToCalibrated hr.ne' u⟩

/-- Affine map `v ↦ c + L *ᵥ v` from calibrated latent coordinates to raw VAE latent space. -/
def calibratedToRawLatent {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : Fin d → ℝ :=
  c + L *ᵥ v

theorem calibratedToRawLatent_def {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    calibratedToRawLatent c L v = c + L *ᵥ v := by
  rfl

/-- Inverse affine map `z ↦ L⁻¹ *ᵥ (z - c)` from raw VAE latent space to calibrated latent
coordinates. -/
noncomputable def rawLatentToCalibrated {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) : Fin d → ℝ :=
  L⁻¹ *ᵥ (z - c)

theorem rawLatentToCalibrated_def {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) :
    rawLatentToCalibrated c L z = L⁻¹ *ᵥ (z - c) := by
  rfl

/-- Left inverse: `L⁻¹ *ᵥ ((c + L *ᵥ v) - c) = v` when `L` is invertible. -/
theorem rawLatentToCalibrated_calibratedToRawLatent {d : ℕ} (c : Fin d → ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : IsUnit L) (v : Fin d → ℝ) :
    rawLatentToCalibrated c L (calibratedToRawLatent c L v) = v := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [rawLatentToCalibrated, calibratedToRawLatent, add_sub_cancel_left,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hdet, Matrix.one_mulVec]

/-- Right inverse: `c + L *ᵥ (L⁻¹ *ᵥ (z - c)) = z` when `L` is invertible. -/
theorem calibratedToRawLatent_rawLatentToCalibrated {d : ℕ} (c : Fin d → ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : IsUnit L) (z : Fin d → ℝ) :
    calibratedToRawLatent c L (rawLatentToCalibrated c L z) = z := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [calibratedToRawLatent, rawLatentToCalibrated, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv L hdet, Matrix.one_mulVec, add_sub_cancel]

/-- Composite transformation `u ↦ c + L *ᵥ (2r • u - r • 1)` from SDR coordinates to raw VAE
latent coordinates (Appendix E). -/
def sdrToRawLatent {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (r : ℝ)
    (u : Fin d → ℝ) : Fin d → ℝ :=
  calibratedToRawLatent c L (sdrToCalibrated r u)

theorem sdrToRawLatent_def {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (r : ℝ)
    (u : Fin d → ℝ) :
    sdrToRawLatent c L r u = c + L *ᵥ ((2 * r) • u - r • (1 : Fin d → ℝ)) := by
  rfl

/-- Composite inverse transformation `z ↦ calibratedToSdr r (L⁻¹ *ᵥ (z - c))` from raw VAE latent
coordinates to SDR coordinates. -/
noncomputable def rawLatentToSdr {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (r : ℝ)
    (z : Fin d → ℝ) : Fin d → ℝ :=
  calibratedToSdr r (rawLatentToCalibrated c L z)

theorem rawLatentToSdr_def {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (r : ℝ)
    (z : Fin d → ℝ) :
    rawLatentToSdr c L r z = calibratedToSdr r (L⁻¹ *ᵥ (z - c)) := by
  rfl

/-- Left inverse of the composite calibration map for `IsUnit L` and `r ≠ 0`. -/
theorem rawLatentToSdr_sdrToRawLatent {d : ℕ} (c : Fin d → ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hL : IsUnit L) (hr : r ≠ 0) (u : Fin d → ℝ) :
    rawLatentToSdr c L r (sdrToRawLatent c L r u) = u := by
  rw [rawLatentToSdr, sdrToRawLatent, rawLatentToCalibrated_calibratedToRawLatent c hL,
    calibratedToSdr_sdrToCalibrated hr]

/-- Right inverse of the composite calibration map for `IsUnit L` and `r ≠ 0`. -/
theorem sdrToRawLatent_rawLatentToSdr {d : ℕ} (c : Fin d → ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hL : IsUnit L) (hr : r ≠ 0) (z : Fin d → ℝ) :
    sdrToRawLatent c L r (rawLatentToSdr c L r z) = z := by
  rw [sdrToRawLatent, rawLatentToSdr, sdrToCalibrated_calibratedToSdr hr,
    calibratedToRawLatent_rawLatentToCalibrated c hL]

/-- Bundled affine equivalence between normalized SDR coordinates and raw VAE latent space for
invertible `L` and `r > 0`. -/
noncomputable def sdrToRawLatentEquiv {d : ℕ} (c : Fin d → ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hL : IsUnit L) (hr : 0 < r) :
    (Fin d → ℝ) ≃ (Fin d → ℝ) where
  toFun := sdrToRawLatent c L r
  invFun := rawLatentToSdr c L r
  left_inv := rawLatentToSdr_sdrToRawLatent c hL hr.ne'
  right_inv := sdrToRawLatent_rawLatentToSdr c hL hr.ne'

@[simp]
theorem sdrToRawLatentEquiv_apply {d : ℕ} (c : Fin d → ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hL : IsUnit L) (hr : 0 < r) (u : Fin d → ℝ) :
    sdrToRawLatentEquiv c hL hr u = sdrToRawLatent c L r u := by
  rfl

@[simp]
theorem sdrToRawLatentEquiv_symm_apply {d : ℕ} (c : Fin d → ℝ)
    {L : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hL : IsUnit L) (hr : 0 < r) (z : Fin d → ℝ) :
    (sdrToRawLatentEquiv c hL hr).symm z = rawLatentToSdr c L r z := by
  rfl

/-- Exact image of the initial SDR unit cube `[0, 1]^d` under `sdrToRawLatent c L r`:
the affine image of `[-r, r]^d` under `v ↦ c + L *ᵥ v`. -/
theorem image_sdrToRawLatent_unitBox {d : ℕ} (c : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ} (hr : 0 < r) :
    sdrToRawLatent c L r '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
      calibratedToRawLatent c L '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-r) r) := by
  change (calibratedToRawLatent c L ∘ sdrToCalibrated r) '' _ = _
  rw [Set.image_comp, image_sdrToCalibrated_unitBox hr]

end LatentCalibration

end Papers.arxiv_2510_15435
