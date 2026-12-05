module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moysey Brio, Jean-Guy Caputo, "Numerical
   analysis of scattering on combinatorial graphs", arXiv:2508.20781 (v1),
   https://arxiv.org/abs/2508.20781v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2508_20781.ScatteringFormalism
public import Papers.arxiv_2508_20781.TriangleExample

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Singularity Loci, Resonances, Band Endpoints, and Sharp Repairs

This module formalizes the singularity locus of the scattering matrices `S` and `H`, the special
cases of graph resonance and internal graph resonance, the band-edge `k = 0, 2` asymptotics and
solvability behavior, and counterexamples plus sharp repairs for the source-equation and
resonance claims in Moysey Brio and Jean-Guy Caputo, "Numerical analysis of scattering on
combinatorial graphs" (`arXiv:2508.20781v1`).

## Main declarations

- `Papers.arxiv_2508_20781.waveEquation_plus_rhs_false`: counterexample to the positive-RHS
  time-harmonic forced wave equation.
- `Papers.arxiv_2508_20781.cexp_neg_dispersionAlpha_im_eq_zero_iff`,
  `Papers.arxiv_2508_20781.isUnit_scatteringMatrix`,
  `Papers.arxiv_2508_20781.not_isUnit_scatteringDenom_kZero`: characterization of the
  singularity locus of `H` and `S` across `[0, 2]`.
- `Papers.arxiv_2508_20781.graphResonance_dirichlet_false`,
  `Papers.arxiv_2508_20781.interiorMatrix_singular_fredholm_orthog`,
  `Papers.arxiv_2508_20781.singleLead_graphResonance_dirichlet`: refutation of unconditional
  Dirichlet reflection at a singular `F`, Fredholm orthogonality repair, and single-lead sharp
  result.
- `Papers.arxiv_2508_20781.internalResonance_perfectReflection_false`,
  `Papers.arxiv_2508_20781.internalSolution_neumann_interface_reflection`: `K_2` counterexample
  to perfect reflection from an internal Laplacian eigenvalue alone, and sharp reflection law when
  the scattering interior wavefunction itself is an internal Laplacian eigenvector.
- `Papers.arxiv_2508_20781.endpoint_chain_general_sol`,
  `Papers.arxiv_2508_20781.endpoint_kTwo_singular_compatible_counterexample`,
  `Papers.arxiv_2508_20781.endpoint_kTwo_zero_phi_ne_zero`,
  `Papers.arxiv_2508_20781.endpoint_kTwo_invertible_zero_phi_false`,
  `Papers.arxiv_2508_20781.endpoint_kTwo_invertible_unique_sol`: linear endpoint growth at
  `k = 0, 2`, counterexamples to the `k = 2` incompatibility and `φ = 0` claims, and the unique
  nonzero inverse solution when `F` is invertible.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

/-! ## Shared Matrix and Eigenvalue Helpers -/

/-- A square matrix over a field with a nonzero kernel vector is singular and has determinant 0. -/
private theorem not_isUnit_and_det_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Field R] {M : Matrix n n R} {v : n → R} (hv : v ≠ 0) (hmul : M *ᵥ v = 0) :
    ¬ IsUnit M ∧ M.det = 0 := by
  have hnu : ¬ IsUnit M := by
    rintro ⟨u, hu⟩
    have h0 : v = 0 := by
      calc
        v = ((↑u⁻¹ : Matrix n n R) * ↑u) *ᵥ v := by simp
        _ = (↑u⁻¹ : Matrix n n R) *ᵥ (M *ᵥ v) := by rw [hu, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact hv h0
  refine ⟨hnu, ?_⟩
  by_contra hdet
  exact hnu ((Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet))

/-- Complexifying matrix multiplication commutes with `*`. -/
private theorem map_ofReal_mul_matrix {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Action of `(leadMatrix attach)ᵀ.map Complex.ofReal` on the constant-one vector equals `1`. -/
private theorem leadMatrix_transpose_mulVec_one_complex {V L : Type*} [Fintype V] [DecidableEq V]
    (attach : L → V) :
    (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ (1 : V → ℂ) = (1 : L → ℂ) := by
  ext l
  rw [leadMatrix_transpose_mulVec]
  rfl

/-- Constant-one vector on any nonempty index type is nonzero. -/
private theorem one_ne_zero_of_nonempty {L : Type*} [Nonempty L] : (1 : L → ℂ) ≠ 0 := by
  intro h
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have hl := congrFun h l₀
  simp at hl

/-! ## Wave-Equation Sign Discrepancy -/

/-- Counterexample showing that separating `u(t) = e^{i k t} ψ` in `u'' - L u = +F` fails for the
positive sign on the right-hand side (`u'' - L u = -e^{i k t} F` is required, as in
`waveEquation_harmonic_iff`). -/
theorem waveEquation_plus_rhs_false :
    let G : SimpleGraph (Fin 1) := ⊥
    let k : ℝ := 1
    let ψ : Fin 1 → ℂ := 1
    let F : Fin 1 → ℂ := 1
    let t : ℝ := 0
    (-(G.lapMatrix ℂ)) *ᵥ ψ + ((k : ℂ) ^ 2) • ψ = F ∧
      deriv (deriv (harmonicWave k ψ)) t - (-(G.lapMatrix ℂ)) *ᵥ harmonicWave k ψ t ≠
        Complex.exp (Complex.I * k * t) • F := by
  dsimp only
  have hhelm :
      (-( (⊥ : SimpleGraph (Fin 1)).lapMatrix ℂ)) *ᵥ (1 : Fin 1 → ℂ) +
          (((1 : ℝ) : ℂ) ^ 2) • (1 : Fin 1 → ℂ) =
        (1 : Fin 1 → ℂ) := by
    rw [Matrix.neg_mulVec, SimpleGraph.lapMatrix_mulVec_one_eq_zero]
    simp
  refine ⟨hhelm, ?_⟩
  have hwave := (waveEquation_harmonic_iff (⊥ : SimpleGraph (Fin 1)) 1 (1 : Fin 1 → ℂ)
    (1 : Fin 1 → ℂ) 0).mpr hhelm
  rw [hwave]
  intro heq
  have h0 := congrFun heq 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
    one_smul, Pi.neg_apply, Pi.one_apply] at h0
  norm_num at h0

/-! ## Singularity Locus of `S` and `H` -/

/-- On the propagating band `[0, 2]`, `e^{-i α(k)}` is real iff `k = 0` or `k = 2`. -/
theorem cexp_neg_dispersionAlpha_im_eq_zero_iff {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    (Complex.exp (-Complex.I * dispersionAlpha k)).im = 0 ↔ k = 0 ∨ k = 2 := by
  rw [cexp_neg_dispersionAlpha_im, neg_eq_zero]
  constructor
  · intro hsin
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · by_cases hk2 : k = 2
      · exact Or.inr hk2
      · exfalso
        exact sin_dispersionAlpha_ne_zero (lt_of_le_of_ne hk.1 (Ne.symm hk0))
          (lt_of_le_of_ne hk.2 hk2) hsin
  · rintro (rfl | rfl)
    · simp [dispersionAlpha_zero]
    · simp [dispersionAlpha_two]

/-- Away from interior resonances, `scatteringMatrix` is a unit in `Matrix L L ℂ` throughout
the open propagating band `(0, 2)`. -/
theorem isUnit_scatteringMatrix {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2) :
    IsUnit (scatteringMatrix G attach v k) := by
  have hU := scatteringMatrix_mem_unitaryGroup hF hk0 hk2
  exact ⟨⟨scatteringMatrix G attach v k, (scatteringMatrix G attach v k)ᴴ,
    Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩, rfl⟩

/-- At the lower band endpoint `k = 0`, whenever `F` is invertible and at least one lead is
attached, `1` lies in the kernel of `scatteringDenom G attach v 0`, so `H` is singular. -/
theorem not_isUnit_scatteringDenom_kZero {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L] [Nonempty L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v : ℝ}
    (hF : IsUnit (interiorMatrix G attach v 0)) :
    scatteringDenom G attach v 0 *ᵥ (1 : L → ℂ) = 0 ∧
      ¬ IsUnit (scatteringDenom G attach v 0) := by
  set F_C := (interiorMatrix G attach v 0).map Complex.ofReal
  set Finv_C := (interiorMatrix G attach v 0)⁻¹.map Complex.ofReal
  set W_C := (leadMatrix attach).map Complex.ofReal
  set WT_C := (leadMatrix attach)ᵀ.map Complex.ofReal
  have hFdet : IsUnit (interiorMatrix G attach v 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hF
  have hFinv : Finv_C * F_C = 1 := by
    dsimp only [Finv_C, F_C]
    rw [← map_ofReal_mul_matrix, Matrix.nonsing_inv_mul _ hFdet,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hk0 := (kZero_constant_solution G attach v (0 : L → ℂ)).1
  have hF1 : F_C *ᵥ (1 : V → ℂ) = W_C *ᵥ (1 : L → ℂ) := by
    have hneg : internalHelmholtz G attach v 0 = -(interiorMatrix G attach v 0) := by
      rw [interiorMatrix_def, neg_neg]
    dsimp only [F_C, W_C]
    rw [hneg, Matrix.map_neg _ Complex.ofReal_neg, Matrix.neg_mulVec] at hk0
    exact neg_add_eq_zero.mp hk0
  have hR1 : couplingResolvent G attach v 0 *ᵥ (1 : L → ℂ) = (1 : L → ℂ) := by
    calc
      couplingResolvent G attach v 0 *ᵥ (1 : L → ℂ)
          = (WT_C * Finv_C) *ᵥ (W_C *ᵥ (1 : L → ℂ)) := by
              rw [couplingResolvent_def, map_ofReal_mul_matrix, map_ofReal_mul_matrix,
                ← Matrix.mulVec_mulVec]
      _ = (WT_C * Finv_C) *ᵥ (F_C *ᵥ (1 : V → ℂ)) := by rw [← hF1]
      _ = (WT_C * (Finv_C * F_C)) *ᵥ (1 : V → ℂ) := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = WT_C *ᵥ (1 : V → ℂ) := by rw [hFinv, Matrix.mul_one]
      _ = (1 : L → ℂ) := leadMatrix_transpose_mulVec_one_complex attach
  have hH1 : scatteringDenom G attach v 0 *ᵥ (1 : L → ℂ) = 0 := by
    rw [scatteringDenom_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hR1,
      dispersionAlpha_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, sub_self]
  exact ⟨hH1, (not_isUnit_and_det_zero_of_mulVec_eq_zero one_ne_zero_of_nonempty hH1).1⟩

/-! ## Graph Resonance (`F` Singular) and Fredholm Orthogonality Repair -/

/-- Counterexample on `K_3` refuting the claim that singular `F` forces Dirichlet reflection
`ψ₀ = 0` (`b = -a`): at `k = √(2 - √2) ∈ (0, 2)`, `F` has nonzero kernel vector `![1, √2, 1]`,
yet the `scatSys` solution has `b 0 = triangleA k ≠ 0`, `leadPsi0 a b ≠ 0`, and `b ≠ -a`. -/
theorem graphResonance_dirichlet_false :
    let k : ℝ := Real.sqrt (2 - Real.sqrt 2)
    let a : Fin 2 → ℂ := ![0, 1]
    let φ : Fin 3 → ℂ := trianglePsi k
    let b : Fin 2 → ℂ := ![triangleA k, triangleB k]
    k ∈ Set.Ioo 0 2 ∧
      ¬ IsUnit (interiorMatrix triangleGraph triangleAttach 1 k) ∧
      (interiorMatrix triangleGraph triangleAttach 1 k).det = 0 ∧
      interiorMatrix triangleGraph triangleAttach 1 k *ᵥ ![(1 : ℝ), Real.sqrt 2, 1] = 0 ∧
      (![(1 : ℝ), Real.sqrt 2, 1] : Fin 3 → ℝ) ≠ 0 ∧
      scatteringBlockMatrix triangleGraph triangleAttach 1 k *ᵥ Sum.elim φ b =
        scatteringBlockRhs triangleAttach k a ∧
      leadPsi0 a b ≠ 0 ∧
      b 0 = triangleA k ∧
      b 0 ≠ 0 ∧
      ‖b 0‖ ^ 2 = (3 - (2 - Real.sqrt 2)) ^ 2 / (9 - 2 * (2 - Real.sqrt 2)) ∧
      ‖b 0‖ ^ 2 ≠ 0 ∧
      b ≠ -a := by
  dsimp only
  set k : ℝ := Real.sqrt (2 - Real.sqrt 2)
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrad_pos : 0 < 2 - Real.sqrt 2 := by linarith
  have hk0 : 0 < k := Real.sqrt_pos.mpr hrad_pos
  have hk2 : k < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hk_mem : k ∈ Set.Ioo 0 2 := ⟨hk0, hk2⟩
  have hksq : k ^ 2 = 2 - Real.sqrt 2 := Real.sq_sqrt hrad_pos.le
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let v₀ : Fin 3 → ℝ := ![1, Real.sqrt 2, 1]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v₀] at h0
  have hFker : interiorMatrix triangleGraph triangleAttach 1 k *ᵥ v₀ = 0 := by
    rw [interiorMatrix_def, internalHelmholtz_def, internalLap_triangleGraph,
      leadDegreeMatrix_triangleAttach]
    have h0 : (3 - k ^ 2) - Real.sqrt 2 - 1 = 0 := by rw [hksq]; ring
    have h1 : -1 + (2 - k ^ 2) * Real.sqrt 2 - 1 = 0 := by rw [hksq]; nlinarith [hsqrt2_sq]
    have h2 : -1 - Real.sqrt 2 + (3 - k ^ 2) = 0 := by rw [hksq]; ring
    ext i
    fin_cases i
    · simpa [v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using by linarith [h0]
    · simpa [v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using by linarith [h1]
    · simpa [v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using by linarith [h2]
  have hsing := not_isUnit_and_det_zero_of_mulVec_eq_zero hv₀_ne hFker
  have hsol := triangle_solves_scatSys ⟨hk0.le, hk2.le⟩
  have hnormsq : ‖triangleA k‖ ^ 2 =
      (3 - (2 - Real.sqrt 2)) ^ 2 / (9 - 2 * (2 - Real.sqrt 2)) := by
    rw [norm_sq_triangleA ⟨hk0.le, hk2.le⟩, hksq]
  have hnorm_ne : ‖triangleA k‖ ^ 2 ≠ 0 := by
    rw [hnormsq]
    have hbase : 0 < 3 - (2 - Real.sqrt 2) := by linarith
    have hnum_pos : 0 < (3 - (2 - Real.sqrt 2)) ^ 2 := sq_pos_of_pos hbase
    have hden_pos : 0 < 9 - 2 * (2 - Real.sqrt 2) := by linarith
    exact div_ne_zero hnum_pos.ne' hden_pos.ne'
  have ha_ne : triangleA k ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hnorm_ne
    exact hnorm_ne rfl
  have hpsi0_ne : leadPsi0 (![0, 1] : Fin 2 → ℂ) ![triangleA k, triangleB k] ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [leadPsi0_apply, Matrix.cons_val_zero, zero_add, Pi.zero_apply] at h0
    exact ha_ne h0
  have hb_ne : (![triangleA k, triangleB k] : Fin 2 → ℂ) ≠ -(![0, 1] : Fin 2 → ℂ) := by
    intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.neg_apply, neg_zero] at h0
    exact ha_ne h0
  exact ⟨hk_mem, hsing.1, hsing.2, hFker, hv₀_ne, hsol, hpsi0_ne, rfl, ha_ne, hnormsq,
    hnorm_ne, hb_ne⟩

/-- Fredholm orthogonality repair at a singular `F`: if `φ₀` lies in `ker F` and `(φ, ψ₀)`
solves the interior Helmholtz equation, then `Wᵀ φ₀` is orthogonal to `ψ₀`. -/
theorem interiorMatrix_singular_fredholm_orthog {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    {φ₀ φ : V → ℂ} {ψ₀ : L → ℂ}
    (hker : (interiorMatrix G attach v k).map Complex.ofReal *ᵥ φ₀ = 0)
    (hint : (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
      (leadMatrix attach).map Complex.ofReal *ᵥ ψ₀ = 0) :
    ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ₀) ⬝ᵥ ψ₀ = 0 := by
  set F_C := (interiorMatrix G attach v k).map Complex.ofReal
  have hneg : internalHelmholtz G attach v k = -(interiorMatrix G attach v k) := by
    rw [interiorMatrix_def, neg_neg]
  rw [hneg, Matrix.map_neg _ Complex.ofReal_neg, Matrix.neg_mulVec] at hint
  have hWψ : (leadMatrix attach).map Complex.ofReal *ᵥ ψ₀ = F_C *ᵥ φ :=
    (neg_add_eq_zero.mp hint).symm
  have hFsymm : F_Cᵀ = F_C := by
    dsimp only [F_C]
    rw [← Matrix.transpose_map, (isSymm_interiorMatrix G attach v k).eq]
  have hWT : ((leadMatrix attach).map Complex.ofReal)ᵀ = (leadMatrix attach)ᵀ.map Complex.ofReal :=
    Matrix.transpose_map.symm
  calc
    ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ₀) ⬝ᵥ ψ₀
        = (φ₀ ᵥ* (leadMatrix attach).map Complex.ofReal) ⬝ᵥ ψ₀ := by
            rw [← Matrix.mulVec_transpose, hWT]
    _ = φ₀ ⬝ᵥ ((leadMatrix attach).map Complex.ofReal *ᵥ ψ₀) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
    _ = φ₀ ⬝ᵥ (F_C *ᵥ φ) := by rw [hWψ]
    _ = (φ₀ ᵥ* F_C) ⬝ᵥ φ := Matrix.dotProduct_mulVec _ _ _
    _ = (F_C *ᵥ φ₀) ⬝ᵥ φ := by rw [← Matrix.mulVec_transpose, hFsymm]
    _ = 0 := by rw [hker, zero_dotProduct]

/-- Sharp single-lead graph-resonance theorem: when `L` is a subsingleton and a kernel vector
`φ₀` of `F` is nonzero at the attachment vertex `attach l₀`, every interior solution satisfies
`ψ₀ = 0`, and every `scatSys` solution exhibits perfect Dirichlet reflection `b = -a`. -/
theorem singleLead_graphResonance_dirichlet {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L] [Subsingleton L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    {φ₀ : V → ℂ} (hker : (interiorMatrix G attach v k).map Complex.ofReal *ᵥ φ₀ = 0)
    (l₀ : L) (hl₀ : φ₀ (attach l₀) ≠ 0) :
    (∀ (φ : V → ℂ) (ψ₀ : L → ℂ),
      (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
          (leadMatrix attach).map Complex.ofReal *ᵥ ψ₀ = 0 →
        ψ₀ = 0) ∧
      (∀ (a b : L → ℂ) (φ : V → ℂ),
        scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b = scatteringBlockRhs attach k a →
          leadPsi0 a b = 0 ∧ b = -a) := by
  have hint_zero : ∀ (φ : V → ℂ) (ψ₀ : L → ℂ),
      (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
          (leadMatrix attach).map Complex.ofReal *ᵥ ψ₀ = 0 →
        ψ₀ = 0 := by
    intro φ ψ₀ hint
    have horth := interiorMatrix_singular_fredholm_orthog hker hint
    have huniv : (Finset.univ : Finset L) = {l₀} := by
      ext l
      simp [Subsingleton.elim l l₀]
    have hmul0 : φ₀ (attach l₀) * ψ₀ l₀ = 0 := by
      simpa [dotProduct, huniv, leadMatrix_transpose_mulVec] using horth
    have hψ0 : ψ₀ l₀ = 0 := (mul_eq_zero.mp hmul0).resolve_left hl₀
    ext l
    rw [Subsingleton.elim l l₀, hψ0, Pi.zero_apply]
  refine ⟨hint_zero, fun a b φ hsol ↦ ?_⟩
  have hrow1 : (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
      (leadMatrix attach).map Complex.ofReal *ᵥ b =
      -((leadMatrix attach).map Complex.ofReal *ᵥ a) := by
    have h1 := congrArg (fun f ↦ f ∘ Sum.inl) hsol
    simpa [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def] using h1
  have hint : (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
      (leadMatrix attach).map Complex.ofReal *ᵥ leadPsi0 a b = 0 := by
    rw [leadPsi0_def, Matrix.mulVec_add]
    calc
      (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
          ((leadMatrix attach).map Complex.ofReal *ᵥ a +
            (leadMatrix attach).map Complex.ofReal *ᵥ b)
          = ((internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
              (leadMatrix attach).map Complex.ofReal *ᵥ b) +
            (leadMatrix attach).map Complex.ofReal *ᵥ a := by abel
      _ = 0 := by rw [hrow1, neg_add_cancel]
  have hpsi0 := hint_zero φ (leadPsi0 a b) hint
  exact ⟨hpsi0, (dirichlet_reflection_iff a b).mp hpsi0⟩

/-! ## Internal Graph Resonance and Sharp Interface Continuity Repair -/

/-- Exact dispersion phase `α(√2) = π / 2`. -/
private theorem dispersionAlpha_sqrt_two : dispersionAlpha (Real.sqrt 2) = Real.pi / 2 := by
  rw [dispersionAlpha_apply]
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have harc : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 :=
    Real.arcsin_eq_of_sin_eq hsin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [harc]
  ring

/-- Explicit graph Laplacian of `K_2`. -/
private theorem lapMatrix_kTwo :
    (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ = !![(1 : ℝ), -1; -1, 1] := by
  have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 :=
    fun v ↦ by fin_cases v <;> decide
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, SimpleGraph.top_adj]
  fin_cases i <;> fin_cases j <;> simp [hdeg]

/-- Counterexample on `K_2` (`id` attachment, `v = 1`, `k = √2`) refuting the claim that an
internal Laplacian eigenvalue alone forces total/Neumann reflection: here `k^2 = 2` is an
eigenvalue of `-K_2.lapMatrix ℝ` with nonzero eigenvector `![1, -1]`, yet `F` is invertible and
the incident wave `![1, 0]` transmits completely (`b 0 = 0`, `‖b 1‖ = 1`), violating both total
reflection and `ψ₀ = ψ₁`. -/
theorem internalResonance_perfectReflection_false :
    let G : SimpleGraph (Fin 2) := ⊤
    let k : ℝ := Real.sqrt 2
    let a : Fin 2 → ℂ := ![1, 0]
    let φ : Fin 2 → ℂ := ![Complex.I, -1]
    let b : Fin 2 → ℂ := ![0, -Complex.I]
    k ∈ Set.Ioo 0 2 ∧
      ((1 : ℝ) • internalLap G *ᵥ ![(1 : ℝ), -1] + (k ^ 2) • ![(1 : ℝ), -1] = 0 ∧
        (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0) ∧
      IsUnit (interiorMatrix G id 1 k) ∧
      scatteringBlockMatrix G id 1 k *ᵥ Sum.elim φ b = scatteringBlockRhs id k a ∧
      scatteringMatrix G id 1 k *ᵥ a = b ∧
      b 0 = 0 ∧
      ‖b 1‖ = 1 ∧
      leadPsi0 a b ≠ leadPsi1 (dispersionAlpha k) a b := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set k : ℝ := Real.sqrt 2
  set a : Fin 2 → ℂ := ![1, 0]
  set φ : Fin 2 → ℂ := ![Complex.I, -1]
  set b : Fin 2 → ℂ := ![0, -Complex.I]
  have hk0 : 0 < k := Real.sqrt_pos.mpr (by norm_num)
  have hk2 : k < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hk_mem : k ∈ Set.Ioo 0 2 := ⟨hk0, hk2⟩
  have hksq : k ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL0 : internalLap G = !![(-1 : ℝ), 1; 1, -1] := by
    rw [internalLap_def, lapMatrix_kTwo]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hW : leadMatrix (id : Fin 2 → Fin 2) = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [leadMatrix_apply]
  have hD : leadDegreeMatrix (id : Fin 2 → Fin 2) = 1 := by
    rw [leadDegreeMatrix_def, hW, Matrix.transpose_one, mul_one]
  have heig : (1 : ℝ) • internalLap G *ᵥ ![(1 : ℝ), -1] + (k ^ 2) • ![(1 : ℝ), -1] = 0 := by
    rw [hL0, hksq]
    ext i
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_smul]
        norm_num
  have hv_ne : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hF_eq : interiorMatrix G id 1 k = !![(0 : ℝ), -1; -1, 0] := by
    rw [interiorMatrix_def, internalHelmholtz_def, hL0, hD, hksq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hF_sq : interiorMatrix G id 1 k * interiorMatrix G id 1 k = 1 := by
    rw [hF_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hF_unit : IsUnit (interiorMatrix G id 1 k) :=
    ⟨⟨interiorMatrix G id 1 k, interiorMatrix G id 1 k, hF_sq, hF_sq⟩, rfl⟩
  have hexp_pos : Complex.exp (Complex.I * dispersionAlpha k) = Complex.I := by
    rw [dispersionAlpha_sqrt_two, mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hexp_neg : Complex.exp (-Complex.I * dispersionAlpha k) = -Complex.I := by
    rw [dispersionAlpha_sqrt_two]
    have h : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hH_eq : (internalHelmholtz G id 1 k).map Complex.ofReal = !![(0 : ℂ), 1; 1, 0] := by
    have hneg : internalHelmholtz G id 1 k = -(interiorMatrix G id 1 k) := by
      rw [interiorMatrix_def, neg_neg]
    rw [hneg, hF_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hW_C : (leadMatrix (id : Fin 2 → Fin 2)).map Complex.ofReal = 1 := by
    rw [hW, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hWT_C : (leadMatrix (id : Fin 2 → Fin 2))ᵀ.map Complex.ofReal = 1 := by
    rw [hW, Matrix.transpose_one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hsol : scatteringBlockMatrix G id 1 k *ᵥ Sum.elim φ b = scatteringBlockRhs id k a := by
    rw [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def, hH_eq, hW_C, hWT_C, hexp_pos,
      hexp_neg, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
    congr 1
    · ext i
      fin_cases i <;> simp [φ, b, a]
    · ext l
      fin_cases l <;> simp [φ, b, a]
  have hS : scatteringMatrix G id 1 k *ᵥ a = b :=
    ((scatSys_iff_scatteringMatrix hF_unit hk0 hk2 a b φ).mp hsol).1.symm
  have hb0 : b 0 = 0 := rfl
  have hb1 : ‖b 1‖ = 1 := by simp [b]
  have hneu : leadPsi0 a b ≠ leadPsi1 (dispersionAlpha k) a b := by
    intro h
    have h0 := congrFun h 0
    simp only [leadPsi0_apply, leadPsi1_apply, hexp_pos, hexp_neg, a, b, Matrix.cons_val_zero,
      mul_zero, add_zero, mul_one] at h0
    have hre := congrArg Complex.re h0
    simp at hre
  exact ⟨hk_mem, ⟨heig, hv_ne⟩, hF_unit, hsol, hS, hb0, hb1, hneu⟩

/-- Sharp internal-resonance theorem: if `(φ, b)` solves `scatSys` on `(0, 2]` with injective lead
attachment AND the solution vector `φ` itself lies in `ker (v^2 L₀ + k^2 I)`, then interface
continuity `Wᵀ φ = a + b` holds, `b = e^{i α(k)} a`, and `‖b l‖ = ‖a l‖` for every lead `l`. -/
theorem internalSolution_neumann_interface_reflection {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hk0 : 0 < k) (hk2 : k ≤ 2) (hAttach : Function.Injective attach)
    {a b : L → ℂ} {φ : V → ℂ}
    (hsol : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b = scatteringBlockRhs attach k a)
    (heig : (((v ^ 2) • internalLap G + (k ^ 2) • 1).map Complex.ofReal) *ᵥ φ = 0) :
    (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ = leadPsi0 a b ∧
      b = Complex.exp (Complex.I * dispersionAlpha k) • a ∧
      ∀ l : L, ‖b l‖ = ‖a l‖ := by
  have hrow1 : (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
      (leadMatrix attach).map Complex.ofReal *ᵥ b =
      -((leadMatrix attach).map Complex.ofReal *ᵥ a) := by
    have h1 := congrArg (fun f ↦ f ∘ Sum.inl) hsol
    simpa [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def] using h1
  have hrow2 : (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ -
      Complex.exp (-Complex.I * dispersionAlpha k) • b =
      Complex.exp (Complex.I * dispersionAlpha k) • a := by
    have h2 := congrArg (fun f ↦ f ∘ Sum.inr) hsol
    simpa [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def] using h2
  have hHdecomp : internalHelmholtz G attach v k =
      ((v ^ 2) • internalLap G + (k ^ 2) • 1) - leadDegreeMatrix attach := by
    rw [internalHelmholtz_def]
    abel
  have hDφ : -((leadDegreeMatrix attach).map Complex.ofReal *ᵥ φ) +
      (leadMatrix attach).map Complex.ofReal *ᵥ b =
      -((leadMatrix attach).map Complex.ofReal *ᵥ a) := by
    have hHmap : (internalHelmholtz G attach v k).map Complex.ofReal =
        ((v ^ 2) • internalLap G + (k ^ 2) • 1).map Complex.ofReal -
          (leadDegreeMatrix attach).map Complex.ofReal := by
      rw [hHdecomp, Matrix.map_sub _ Complex.ofReal_sub]
    rw [hHmap, Matrix.sub_mulVec, heig, zero_sub] at hrow1
    exact hrow1
  have hWmul : (leadMatrix attach).map Complex.ofReal *ᵥ
      ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ) =
      (leadMatrix attach).map Complex.ofReal *ᵥ (a + b) := by
    rw [leadDegreeMatrix_def, map_ofReal_mul_matrix, ← Matrix.mulVec_mulVec] at hDφ
    rw [Matrix.mulVec_add]
    calc
      (leadMatrix attach).map Complex.ofReal *ᵥ ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ)
          = -(-((leadMatrix attach).map Complex.ofReal *ᵥ
              ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ))) := by abel
      _ = -(-((leadMatrix attach).map Complex.ofReal *ᵥ a) -
            (leadMatrix attach).map Complex.ofReal *ᵥ b) := by
          congr 1
          calc
            -((leadMatrix attach).map Complex.ofReal *ᵥ
                ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ))
                = (-((leadMatrix attach).map Complex.ofReal *ᵥ
                    ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ)) +
                    (leadMatrix attach).map Complex.ofReal *ᵥ b) -
                  (leadMatrix attach).map Complex.ofReal *ᵥ b := by abel
            _ = -((leadMatrix attach).map Complex.ofReal *ᵥ a) -
                  (leadMatrix attach).map Complex.ofReal *ᵥ b := by rw [hDφ]
      _ = (leadMatrix attach).map Complex.ofReal *ᵥ a +
            (leadMatrix attach).map Complex.ofReal *ᵥ b := by abel
  have hWT_W : (leadMatrix attach)ᵀ.map Complex.ofReal *
      (leadMatrix attach).map Complex.ofReal = (1 : Matrix L L ℂ) := by
    rw [← map_ofReal_mul_matrix, leadMatrix_transpose_mul_self hAttach,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hcont : (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ = leadPsi0 a b := by
    calc
      (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ
          = ((leadMatrix attach)ᵀ.map Complex.ofReal *
              (leadMatrix attach).map Complex.ofReal) *ᵥ
              ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ) := by
            rw [hWT_W, Matrix.one_mulVec]
      _ = (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ
            ((leadMatrix attach).map Complex.ofReal *ᵥ
              ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ
            ((leadMatrix attach).map Complex.ofReal *ᵥ (a + b)) := by rw [hWmul]
      _ = ((leadMatrix attach)ᵀ.map Complex.ofReal *
            (leadMatrix attach).map Complex.ofReal) *ᵥ (a + b) :=
            Matrix.mulVec_mulVec _ _ _
      _ = leadPsi0 a b := by rw [hWT_W, Matrix.one_mulVec, leadPsi0_def]
  rw [hcont, leadPsi0_def] at hrow2
  have hexp_mul : Complex.exp (-Complex.I * dispersionAlpha k) *
      Complex.exp (Complex.I * dispersionAlpha k) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hne : 1 - Complex.exp (-Complex.I * dispersionAlpha k) ≠ 0 := by
    intro h
    have hneg1 : Complex.exp (-Complex.I * dispersionAlpha k) = 1 := (sub_eq_zero.mp h).symm
    have hpos1 : Complex.exp (Complex.I * dispersionAlpha k) = 1 := by
      calc
        Complex.exp (Complex.I * dispersionAlpha k)
            = 1 * Complex.exp (Complex.I * dispersionAlpha k) := (one_mul _).symm
        _ = Complex.exp (-Complex.I * dispersionAlpha k) *
              Complex.exp (Complex.I * dispersionAlpha k) := by rw [hneg1]
        _ = 1 := hexp_mul
    exact cexp_dispersionAlpha_ne_one hk0 hk2 hpos1
  have hb : b = Complex.exp (Complex.I * dispersionAlpha k) • a := by
    ext l
    have hl := congrFun hrow2 l
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
    have hmul : (1 - Complex.exp (-Complex.I * dispersionAlpha k)) * b l =
        (1 - Complex.exp (-Complex.I * dispersionAlpha k)) *
          (Complex.exp (Complex.I * dispersionAlpha k) * a l) := by
      calc
        (1 - Complex.exp (-Complex.I * dispersionAlpha k)) * b l
            = a l + b l - Complex.exp (-Complex.I * dispersionAlpha k) * b l - a l := by ring
        _ = Complex.exp (Complex.I * dispersionAlpha k) * a l - a l := by rw [hl]
        _ = (Complex.exp (Complex.I * dispersionAlpha k) - 1) * a l := by ring
        _ = (Complex.exp (Complex.I * dispersionAlpha k) -
              Complex.exp (-Complex.I * dispersionAlpha k) *
                Complex.exp (Complex.I * dispersionAlpha k)) * a l := by rw [hexp_mul]
        _ = (1 - Complex.exp (-Complex.I * dispersionAlpha k)) *
              (Complex.exp (Complex.I * dispersionAlpha k) * a l) := by ring
    exact mul_left_cancel₀ hne hmul
  have hnorm : ∀ l : L, ‖b l‖ = ‖a l‖ := by
    intro l
    rw [hb, Pi.smul_apply, smul_eq_mul, norm_mul]
    have hmul : Complex.I * (dispersionAlpha k : ℂ) = (dispersionAlpha k : ℂ) * Complex.I :=
      mul_comm _ _
    rw [hmul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ⟨hcont, hb, hnorm⟩

/-! ## Band Endpoints `k = 0, 2`: Linear Growth and Solvability -/

/-- Quadratic binomial lower bound `(1 + δ)^n ≥ 1 + n δ + n (n - 1) / 2 * δ^2` for `δ ≥ 0`. -/
private theorem quad_bernoulli {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := quad_bernoulli hδ n
      have h1δ : 0 ≤ 1 + δ := by linarith
      have hn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        rcases n with _ | m
        · norm_num
        · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          push_cast
          nlinarith
      have hmul : (1 + δ) * (1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) ≤
          (1 + δ) ^ (n + 1) := by
        rw [pow_succ' (1 + δ) n]
        exact mul_le_mul_of_nonneg_left ih h1δ
      have hcube : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 3 := by positivity
      push_cast
      linarith

/-- At the band endpoints `k = 0` (`s = 1`) and `k = 2` (`s = -1`), the general lead solution
`ψ j = (a + b j) s^j` solves `chainHelmholtz k ψ j = 0` for all `j : ℤ`, grows at most
linearly `‖ψ j‖ ≤ (‖a‖ + ‖b‖) (1 + |j|)`, and when `b ≠ 0` grows strictly linearly (never
exponentially: no `c * r^n ≤ ‖ψ n‖` with `c > 0` and `r > 1`). -/
theorem endpoint_chain_general_sol {k s : ℝ}
    (hks : (k = 0 ∧ s = 1) ∨ (k = 2 ∧ s = -1)) (a b : ℂ) :
    let ψ : ℤ → ℂ := fun j ↦ (a + b * (j : ℂ)) * (s : ℂ) ^ j
    (∀ j : ℤ, chainHelmholtz k ψ j = 0) ∧
      (∀ j : ℤ, ‖ψ j‖ ≤ (‖a‖ + ‖b‖) * (1 + |(j : ℝ)|)) ∧
      (b ≠ 0 →
        (∃ c > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * (n : ℝ) ≤ ‖ψ (n : ℤ)‖) ∧
          ∀ r : ℝ, 1 < r → ¬ ∃ c > 0, ∀ n : ℕ, c * r ^ n ≤ ‖ψ (n : ℤ)‖) := by
  dsimp only
  set ψ : ℤ → ℂ := fun j ↦ (a + b * (j : ℂ)) * (s : ℂ) ^ j
  have hsC : (s : ℂ) ≠ 0 := by
    rcases hks with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hs_sq : (s : ℂ) ^ 2 = 1 := by
    rcases hks with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hchar : -2 + (s : ℂ) + (s : ℂ) + (k : ℂ) ^ 2 = 0 := by
    rcases hks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hs_inv : (s : ℂ)⁻¹ = (s : ℂ) := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs_sq)
  have hhelm : ∀ j : ℤ, chainHelmholtz k ψ j = 0 := by
    intro j
    rw [chainHelmholtz_apply]
    have hm : (s : ℂ) ^ (j - 1) = (s : ℂ) ^ j * (s : ℂ) := by
      rw [zpow_sub_one₀ hsC, hs_inv]
    have hp : (s : ℂ) ^ (j + 1) = (s : ℂ) ^ j * (s : ℂ) := zpow_add_one₀ hsC j
    change -2 * ((a + b * (j : ℂ)) * (s : ℂ) ^ j) +
        (a + b * ((j - 1 : ℤ) : ℂ)) * (s : ℂ) ^ (j - 1) +
        (a + b * ((j + 1 : ℤ) : ℂ)) * (s : ℂ) ^ (j + 1) +
        (k : ℂ) ^ 2 * ((a + b * (j : ℂ)) * (s : ℂ) ^ j) = 0
    rw [hm, hp]
    push_cast
    calc
      -2 * ((a + b * (j : ℂ)) * (s : ℂ) ^ j) +
          (a + b * ((j : ℂ) - 1)) * ((s : ℂ) ^ j * (s : ℂ)) +
          (a + b * ((j : ℂ) + 1)) * ((s : ℂ) ^ j * (s : ℂ)) +
          (k : ℂ) ^ 2 * ((a + b * (j : ℂ)) * (s : ℂ) ^ j)
          = (-2 + (s : ℂ) + (s : ℂ) + (k : ℂ) ^ 2) * (a + b * (j : ℂ)) * (s : ℂ) ^ j := by ring
      _ = 0 := by rw [hchar]; ring
  have hs_abs : |s| = 1 := by
    rcases hks with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hψ_norm : ∀ j : ℤ, ‖ψ j‖ = ‖a + b * (j : ℂ)‖ := by
    intro j
    simp [ψ, norm_zpow, hs_abs]
  have hlin_ub : ∀ j : ℤ, ‖ψ j‖ ≤ (‖a‖ + ‖b‖) * (1 + |(j : ℝ)|) := by
    intro j
    rw [hψ_norm]
    have hj : ‖(j : ℂ)‖ = |(j : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖a + b * (j : ℂ)‖ ≤ ‖a‖ + ‖b‖ * |(j : ℝ)| := by
      calc
        ‖a + b * (j : ℂ)‖ ≤ ‖a‖ + ‖b * (j : ℂ)‖ := norm_add_le _ _
        _ = ‖a‖ + ‖b‖ * |(j : ℝ)| := by rw [norm_mul, hj]
    nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg (j : ℝ)]
  refine ⟨hhelm, hlin_ub, fun hb ↦ ⟨?_, ?_⟩⟩
  · have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖ / ‖b‖)
    refine ⟨‖b‖ / 2, half_pos hbpos, N, fun n hn ↦ ?_⟩
    rw [hψ_norm]
    have hN' : 2 * ‖a‖ / ‖b‖ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have h2a : 2 * ‖a‖ < ‖b‖ * (n : ℝ) := (div_lt_iff₀' hbpos).mp hN'
    have hn_norm : ‖((n : ℤ) : ℂ)‖ = (n : ℝ) := by
      rw [Int.cast_natCast, Complex.norm_natCast]
    have hrev : ‖b‖ * (n : ℝ) - ‖a‖ ≤ ‖a + b * ((n : ℤ) : ℂ)‖ := by
      have h := norm_sub_norm_le (b * ((n : ℤ) : ℂ)) (-a)
      simpa [sub_neg_eq_add, add_comm, norm_mul, hn_norm] using h
    linarith
  · intro r hr ⟨c, hc, hcexp⟩
    set δ : ℝ := r - 1
    have hδ : 0 < δ := sub_pos.mpr hr
    set M : ℝ := ‖a‖ + ‖b‖
    have hM : 0 ≤ M := add_nonneg (norm_nonneg a) (norm_nonneg b)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 + 4 * M / (c * δ ^ 2))
    set n : ℕ := max N 3
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 3
    have hN' : 1 + 4 * M / (c * δ ^ 2) < (n : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 3))
    have hub : ‖ψ (n : ℤ)‖ ≤ M * (1 + (n : ℝ)) := by
      simpa [M] using hlin_ub (n : ℤ)
    have hbern : (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ r ^ n := by
      have hq := quad_bernoulli hδ.le n
      have hr1 : 1 + δ = r := by dsimp only [δ]; ring
      rw [hr1] at hq
      have h1n : 0 ≤ 1 + (n : ℝ) * δ := by positivity
      linarith
    have hlow : c * ((n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) ≤ ‖ψ (n : ℤ)‖ :=
      le_trans (mul_le_mul_of_nonneg_left hbern hc.le) (hcexp n)
    have hratio : 4 * M < c * δ ^ 2 * ((n : ℝ) - 1) := by
      have hden : 0 < c * δ ^ 2 := mul_pos hc (sq_pos_of_pos hδ)
      exact (div_lt_iff₀' hden).mp (by linarith)
    have hup2 : M * (1 + (n : ℝ)) ≤ 2 * M * (n : ℝ) := by
      nlinarith
    have hlow2 : 2 * M * (n : ℝ) < c * ((n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) := by
      have hstep : 4 * M * (n : ℝ) < c * δ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by
        nlinarith [show 0 < (n : ℝ) by linarith]
      linarith
    linarith

/-- Counterexample on `K_3` at `k = 2`: `-4` lies in the spectrum of `L₀ - D̃` with nonzero
eigenvector `![1, 0, -1]` (so `F` is singular), YET the `k = 2, ψ₀ = 1` system IS compatible with
`φ = ![-1, 1, -1]`. -/
theorem endpoint_kTwo_singular_compatible_counterexample :
    (internalLap triangleGraph - leadDegreeMatrix triangleAttach) *ᵥ ![(1 : ℝ), 0, -1] =
        (-4 : ℝ) • ![(1 : ℝ), 0, -1] ∧
      (![(1 : ℝ), 0, -1] : Fin 3 → ℝ) ≠ 0 ∧
      interiorMatrix triangleGraph triangleAttach 1 2 *ᵥ ![(1 : ℝ), 0, -1] = 0 ∧
      ¬ IsUnit (interiorMatrix triangleGraph triangleAttach 1 2) ∧
      (interiorMatrix triangleGraph triangleAttach 1 2).det = 0 ∧
      (internalHelmholtz triangleGraph triangleAttach 1 2).map Complex.ofReal *ᵥ
          ![-1, 1, -1] +
        (leadMatrix triangleAttach).map Complex.ofReal *ᵥ (1 : Fin 2 → ℂ) = 0 := by
  let v₀ : Fin 3 → ℝ := ![1, 0, -1]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v₀] at h0
  have heig : (internalLap triangleGraph - leadDegreeMatrix triangleAttach) *ᵥ v₀ =
      (-4 : ℝ) • v₀ := by
    rw [internalLap_triangleGraph, leadDegreeMatrix_triangleAttach]
    ext i
    fin_cases i <;>
      · simp only [v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
          Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        norm_num
  have hFker : interiorMatrix triangleGraph triangleAttach 1 2 *ᵥ v₀ = 0 := by
    rw [interiorMatrix_def, internalHelmholtz_def, one_pow, one_smul, Matrix.neg_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig]
    ext i
    fin_cases i <;> simp [v₀] <;> norm_num
  have hsing := not_isUnit_and_det_zero_of_mulVec_eq_zero hv₀_ne hFker
  have hcompat : (internalHelmholtz triangleGraph triangleAttach 1 2).map Complex.ofReal *ᵥ
        ![-1, 1, -1] +
      (leadMatrix triangleAttach).map Complex.ofReal *ᵥ (1 : Fin 2 → ℂ) = 0 := by
    rw [internalHelmholtz_def, internalLap_triangleGraph, leadDegreeMatrix_triangleAttach,
      leadMatrix_triangleAttach]
    ext i
    fin_cases i <;>
      · simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, Pi.zero_apply, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        norm_num
  exact ⟨heig, hv₀_ne, hFker, hsing.1, hsing.2, hcompat⟩

/-- Whenever `attach` is injective and `ψ₀ ≠ 0`, `φ = 0` cannot solve the `k = 2` interior
Helmholtz equation with lead data `ψ₀`. -/
theorem endpoint_kTwo_zero_phi_ne_zero {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {attach : L → V}
    (hAttach : Function.Injective attach) (v : ℝ) {ψ₀ : L → ℂ} (hψ₀ : ψ₀ ≠ 0) :
    (internalHelmholtz G attach v 2).map Complex.ofReal *ᵥ 0 +
      (leadMatrix attach).map Complex.ofReal *ᵥ ψ₀ ≠ 0 := by
  classical
  rw [Matrix.mulVec_zero, zero_add]
  intro hW
  have hWT_W : (leadMatrix attach)ᵀ.map Complex.ofReal *
      (leadMatrix attach).map Complex.ofReal = (1 : Matrix L L ℂ) := by
    rw [← map_ofReal_mul_matrix, leadMatrix_transpose_mul_self hAttach,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hzero : ψ₀ = 0 := by
    calc
      ψ₀ = ((leadMatrix attach)ᵀ.map Complex.ofReal *
            (leadMatrix attach).map Complex.ofReal) *ᵥ ψ₀ := by
          rw [hWT_W, Matrix.one_mulVec]
      _ = (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ
            ((leadMatrix attach).map Complex.ofReal *ᵥ ψ₀) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hW, Matrix.mulVec_zero]
  exact hψ₀ hzero

/-- Refutation of the `φ = 0` claim when `F` is invertible at `k = 2`: both generally (for any
injective attachment with `ψ₀ ≠ 0`, in particular `[Nonempty L]` and `ψ₀ = 1`) and concretely
on `K_2` with `id` attachment and `v = 1`, where `F` is invertible. -/
theorem endpoint_kTwo_invertible_zero_phi_false :
    (∀ {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {attach : L → V},
        Function.Injective attach → ∀ (v : ℝ) {ψ₀ : L → ℂ}, ψ₀ ≠ 0 →
          (internalHelmholtz G attach v 2).map Complex.ofReal *ᵥ 0 +
            (leadMatrix attach).map Complex.ofReal *ᵥ ψ₀ ≠ 0) ∧
      (∀ {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty L]
          (G : SimpleGraph V) [DecidableRel G.Adj] {attach : L → V},
          Function.Injective attach → ∀ (v : ℝ),
            (internalHelmholtz G attach v 2).map Complex.ofReal *ᵥ 0 +
              (leadMatrix attach).map Complex.ofReal *ᵥ (1 : L → ℂ) ≠ 0) ∧
      (IsUnit (interiorMatrix (⊤ : SimpleGraph (Fin 2)) id 1 2) ∧
        (internalHelmholtz (⊤ : SimpleGraph (Fin 2)) id 1 2).map Complex.ofReal *ᵥ 0 +
          (leadMatrix (id : Fin 2 → Fin 2)).map Complex.ofReal *ᵥ (1 : Fin 2 → ℂ) ≠ 0) := by
  have hF_eq : interiorMatrix (⊤ : SimpleGraph (Fin 2)) id 1 2 = !![(-2 : ℝ), -1; -1, -2] := by
    have hL0 : internalLap (⊤ : SimpleGraph (Fin 2)) = !![(-1 : ℝ), 1; 1, -1] := by
      rw [internalLap_def, lapMatrix_kTwo]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hD : leadDegreeMatrix (id : Fin 2 → Fin 2) = 1 := by
      have hW : leadMatrix (id : Fin 2 → Fin 2) = 1 := by
        ext i l
        fin_cases i <;> fin_cases l <;> simp [leadMatrix_apply]
      rw [leadDegreeMatrix_def, hW, Matrix.transpose_one, mul_one]
    rw [interiorMatrix_def, internalHelmholtz_def, hL0, hD]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let Finv : Matrix (Fin 2) (Fin 2) ℝ := !![(-(2 / 3) : ℝ), 1 / 3; 1 / 3, -(2 / 3)]
  have hmul1 : interiorMatrix (⊤ : SimpleGraph (Fin 2)) id 1 2 * Finv = 1 := by
    rw [hF_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Finv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have hmul2 : Finv * interiorMatrix (⊤ : SimpleGraph (Fin 2)) id 1 2 = 1 := by
    rw [hF_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Finv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have hF_unit : IsUnit (interiorMatrix (⊤ : SimpleGraph (Fin 2)) id 1 2) :=
    ⟨⟨interiorMatrix (⊤ : SimpleGraph (Fin 2)) id 1 2, Finv, hmul1, hmul2⟩, rfl⟩
  refine ⟨?_, ?_, hF_unit, ?_⟩
  · intro V L _ _ _ G _ attach hA v ψ₀ hψ
    exact endpoint_kTwo_zero_phi_ne_zero G hA v hψ
  · intro V L _ _ _ _ G _ attach hA v
    exact endpoint_kTwo_zero_phi_ne_zero G hA v one_ne_zero_of_nonempty
  · exact endpoint_kTwo_zero_phi_ne_zero (⊤ : SimpleGraph (Fin 2)) Function.injective_id 1
      one_ne_zero_of_nonempty

/-- Sharp `k = 2` solvability repair: when `F = interiorMatrix G attach v 2` is invertible, the
interior Helmholtz equation has the unique solution `φ = F⁻¹ W ψ₀`, which is nonzero whenever
`attach` is injective and `ψ₀ ≠ 0`. -/
theorem endpoint_kTwo_invertible_unique_sol {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v : ℝ}
    (hF : IsUnit (interiorMatrix G attach v 2)) (φ : V → ℂ) (ψ₀ : L → ℂ) :
    ((internalHelmholtz G attach v 2).map Complex.ofReal *ᵥ φ +
          (leadMatrix attach).map Complex.ofReal *ᵥ ψ₀ = 0 ↔
        φ = (interiorMatrix G attach v 2)⁻¹.map Complex.ofReal *ᵥ
          ((leadMatrix attach).map Complex.ofReal *ᵥ ψ₀)) ∧
      (Function.Injective attach → ψ₀ ≠ 0 →
        (interiorMatrix G attach v 2)⁻¹.map Complex.ofReal *ᵥ
          ((leadMatrix attach).map Complex.ofReal *ᵥ ψ₀) ≠ 0) := by
  set F := interiorMatrix G attach v 2
  set F_C := F.map Complex.ofReal
  set Finv_C := F⁻¹.map Complex.ofReal
  set W_C := (leadMatrix attach).map Complex.ofReal
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hFmul : F_C * Finv_C = 1 := by
    dsimp only [F_C, Finv_C]
    rw [← map_ofReal_mul_matrix, Matrix.mul_nonsing_inv F hFdet,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hFinv : Finv_C * F_C = 1 := by
    dsimp only [F_C, Finv_C]
    rw [← map_ofReal_mul_matrix, Matrix.nonsing_inv_mul F hFdet,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hneg : internalHelmholtz G attach v 2 = -F := by
    dsimp only [F]
    rw [interiorMatrix_def, neg_neg]
  have hiff : ∀ ψ : V → ℂ,
      (internalHelmholtz G attach v 2).map Complex.ofReal *ᵥ ψ + W_C *ᵥ ψ₀ = 0 ↔
        ψ = Finv_C *ᵥ (W_C *ᵥ ψ₀) := by
    intro ψ
    rw [hneg, Matrix.map_neg _ Complex.ofReal_neg, Matrix.neg_mulVec, neg_add_eq_zero]
    change F_C *ᵥ ψ = W_C *ᵥ ψ₀ ↔ ψ = Finv_C *ᵥ (W_C *ᵥ ψ₀)
    constructor
    · intro h
      calc
        ψ = (Finv_C * F_C) *ᵥ ψ := by rw [hFinv, Matrix.one_mulVec]
        _ = Finv_C *ᵥ (F_C *ᵥ ψ) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Finv_C *ᵥ (W_C *ᵥ ψ₀) := by rw [h]
    · intro h
      calc
        F_C *ᵥ ψ = (F_C * Finv_C) *ᵥ (W_C *ᵥ ψ₀) := by
          rw [h, Matrix.mulVec_mulVec]
        _ = W_C *ᵥ ψ₀ := by rw [hFmul, Matrix.one_mulVec]
  refine ⟨hiff φ, fun hAttach hψ₀ hzero ↦ ?_⟩
  have hsol0 : (internalHelmholtz G attach v 2).map Complex.ofReal *ᵥ 0 + W_C *ᵥ ψ₀ = 0 :=
    (hiff 0).mpr hzero.symm
  exact endpoint_kTwo_zero_phi_ne_zero G hAttach v hψ₀ hsol0

end Papers.arxiv_2508_20781
