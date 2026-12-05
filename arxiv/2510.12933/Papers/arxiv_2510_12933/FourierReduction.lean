module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   Mehtaab Sawhney, "On random matrices with large corank", arXiv:2510.12933,
   https://arxiv.org/abs/2510.12933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12933.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fourier Reduction and Trigonometric Inequality

Fourier-analytic reduction for subspace containment under lazy Rademacher laws and the elementary
trigonometric comparison inequality under standard Lean axioms:

- `abs_cos_mul_abs_cos_le`: trigonometric inequality comparing products of half-angle cosines to
  squared lazy Rademacher Fourier factors.
- `exists_orth_int_matrix`: integral orthogonal-complement matrix `L` with diagonal `Z * I_k`
  after a column permutation `σ`.
- `torusHalfCosAbs`, `torusHalfCosAbs_mk`, `continuous_torusHalfCosAbs`,
  `torusHalfCosAbs_double`, `integral_comp_two_nsmul`: continuous half-angle cosine function on
  `UnitAddTorus (Fin k)` and invariance of Haar integration under `θ ↦ 2 • θ`.
- `integral_mFourier_eq_ite`, `prob_add_mem_subspace_le_integral`,
  `prob_lazy_mem_subspace_eq_integral`: Fourier inversion formulas for shifted
  `μ_{1/2}^{\otimes n}` and unshifted `μ_p^{\otimes n}` subspace containment probabilities.
-/

public section

namespace Papers.arxiv_2510_12933

section TrigInequality

/-- Elementary trigonometric inequality: for `p ∈ (0, 1 / 32]` and all `φ, φ' ∈ ℝ`,
`|cos φ| * |cos φ'| ≤ (1 - 2 * p + 2 * p * cos (2 * φ + 2 * φ')) ^ 2`. -/
theorem abs_cos_mul_abs_cos_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) (φ φ' : ℝ) :
    |Real.cos φ| * |Real.cos φ'| ≤ (1 - 2 * p + 2 * p * Real.cos (2 * φ + 2 * φ')) ^ 2 := by
  let m : ℤ := ⌊φ / Real.pi + 1 / 2⌋
  let m' : ℤ := ⌊φ' / Real.pi + 1 / 2⌋
  let ψ : ℝ := φ - (m : ℝ) * Real.pi
  let ψ' : ℝ := φ' - (m' : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem (u : ℝ) :
      u - (⌊u / Real.pi + 1 / 2⌋ : ℝ) * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 := Int.floor_le (u / Real.pi + 1 / 2)
    have h2 := Int.lt_floor_add_one (u / Real.pi + 1 / 2)
    have hu := div_mul_cancel₀ u hpi.ne'
    constructor <;> nlinarith
  have hψ : ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := hmem φ
  have hψ' : ψ' ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := hmem φ'
  have hcos_abs (u : ℝ) (k : ℤ)
      (hk : u - (k : ℝ) * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
      |Real.cos u| = Real.cos (u - (k : ℝ) * Real.pi) := by
    conv_lhs => rw [show u = (u - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi by ring,
      Real.cos_add_int_mul_pi]
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hk)]
  rw [hcos_abs φ m hψ, hcos_abs φ' m' hψ',
    show 2 * φ + 2 * φ' = (2 * ψ + 2 * ψ') + ((2 * (m + m') : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.cos_add_int_mul_pi, zpow_mul,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
  let a : ℝ := (ψ + ψ') / 2
  let b : ℝ := (ψ - ψ') / 2
  let x : ℝ := Real.cos a
  have hprod : Real.cos ψ * Real.cos ψ' = x ^ 2 - (Real.sin b) ^ 2 := by
    rw [show ψ = a + b by ring, show ψ' = a - b by ring, Real.cos_add, Real.cos_sub]
    calc (Real.cos a * Real.cos b - Real.sin a * Real.sin b) *
          (Real.cos a * Real.cos b + Real.sin a * Real.sin b)
      _ = Real.cos a ^ 2 * Real.cos b ^ 2 - Real.sin a ^ 2 * Real.sin b ^ 2 := by ring
      _ = x ^ 2 - Real.sin b ^ 2 := by rw [Real.sin_sq a, Real.sin_sq b]; dsimp [x]; ring
  have hle_sq : Real.cos ψ * Real.cos ψ' ≤ x ^ 2 := by linarith [hprod, sq_nonneg (Real.sin b)]
  have hx0 : 0 ≤ x := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp [a]; linarith [hψ.1, hψ'.1], by dsimp [a]; linarith [hψ.2, hψ'.2]⟩
  have hcos4 : Real.cos (2 * ψ + 2 * ψ') = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
    rw [show 2 * ψ + 2 * ψ' = 2 * (2 * a) by ring, Real.cos_two_mul, Real.cos_two_mul]
    dsimp [x]; ring
  have hx_le16 : x ≤ 15 / 16 + (1 / 16) * Real.cos (2 * ψ + 2 * ψ') := by
    rw [hcos4]
    have hsq : 0 ≤ (x - 1) ^ 2 * ((x + 1) ^ 2 + 1) / 2 := by positivity
    linarith
  have h16_le : 15 / 16 + (1 / 16) * Real.cos (2 * ψ + 2 * ψ') ≤
      1 - 2 * p + 2 * p * Real.cos (2 * ψ + 2 * ψ') := by
    have hgap : 0 ≤ (1 / 16 - 2 * p) * (1 - Real.cos (2 * ψ + 2 * ψ')) :=
      mul_nonneg (by linarith [hp0]) (by linarith [Real.cos_le_one (2 * ψ + 2 * ψ')])
    linarith
  exact hle_sq.trans (pow_le_pow_left₀ hx0 (hx_le16.trans h16_le) 2)

end TrigInequality

section IntegralOrthMatrix

private lemma exists_perm_of_embedding {n k : ℕ} (hk : k ≤ n) (c : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin k, σ (Fin.castLE hk j) = c j := by
  classical
  let S : Finset (Fin n) := Finset.univ \ Finset.image c Finset.univ
  have hcard : Fintype.card S = n - k := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_image_of_injective _ c.injective, Finset.card_fin]
  let eS : Fin (n - k) ≃ S :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin S).symm
  let g : Fin n → Fin n := fun j ↦
    if hj : (j : ℕ) < k then c ⟨j, hj⟩ else (eS ⟨j - k, by omega⟩).1
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
    dsimp [g] at h
    by_cases h1 : (j₁ : ℕ) < k <;> by_cases h2 : (j₂ : ℕ) < k <;>
      simp only [h1, h2, ↓reduceDIte] at h
    · exact Fin.ext (by simpa using congrArg Fin.val (c.injective h))
    · have hmem : c ⟨j₁, h1⟩ ∈ S := h ▸ (eS ⟨j₂ - k, by omega⟩).2
      rw [Finset.mem_sdiff, Finset.mem_image] at hmem
      exact (hmem.2 ⟨⟨j₁, h1⟩, Finset.mem_univ _, rfl⟩).elim
    · have hmem : c ⟨j₂, h2⟩ ∈ S := h.symm ▸ (eS ⟨j₁ - k, by omega⟩).2
      rw [Finset.mem_sdiff, Finset.mem_image] at hmem
      exact (hmem.2 ⟨⟨j₂, h2⟩, Finset.mem_univ _, rfl⟩).elim
    · have hval := congrArg Fin.val (eS.injective (Subtype.ext h))
      dsimp at hval; exact Fin.ext (by omega)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
    fun j ↦ by simp [Equiv.ofBijective, g, j.isLt]⟩

/-- For every `(n - k)`-dimensional subspace `V ⊆ ℚ^n` (with `k ≤ n`), there exist a column
permutation `σ`, a positive integer `Z`, and an integral `k × n` matrix `L` whose first `k × k`
block is `Z * I_k` such that `x ∈ V ↔ L * (x ∘ σ) = 0`. -/
theorem exists_orth_int_matrix {n k : ℕ} (hk : k ≤ n) (V : Submodule ℚ (Fin n → ℚ))
    (hV : Module.finrank ℚ V = n - k) :
    ∃ (σ : Equiv.Perm (Fin n)) (Z : ℤ) (L : Matrix (Fin k) (Fin n) ℤ),
      0 < Z ∧ (∀ i j : Fin k, L i (Fin.castLE hk j) = if i = j then Z else 0) ∧
      (∀ x : Fin n → ℚ, x ∈ V ↔
        (L.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ x (σ j)) = 0) := by
  classical
  have hfin_q : Module.finrank ℚ ((Fin n → ℚ) ⧸ V) = k := by
    have hadd := Submodule.finrank_quotient_add_finrank V
    rw [Module.finrank_fin_fun, hV] at hadd; omega
  let e : ((Fin n → ℚ) ⧸ V) ≃ₗ[ℚ] (Fin k → ℚ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hfin_q, Module.finrank_fin_fun])
  let φ : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) := e.toLinearMap.comp V.mkQ
  have hker : LinearMap.ker φ = V := by
    rw [LinearMap.ker_comp, e.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  let A : Matrix (Fin k) (Fin n) ℚ :=
    LinearMap.toMatrix (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin k)) φ
  have hA_toLin : Matrix.toLin (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin k)) A = φ :=
    Matrix.toLin_toMatrix (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin k)) φ
  have hA_mul : A.mulVecLin = φ := by
    apply LinearMap.ext; intro x; ext i
    have h1 := congrFun (LinearMap.congr_fun hA_toLin x) i
    simpa [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  have hφ_surj : Function.Surjective φ := e.surjective.comp (Submodule.mkQ_surjective V)
  have hA_rank : k ≤ A.rank := by
    rw [Matrix.rank, hA_mul, LinearMap.range_eq_top.mpr hφ_surj, finrank_top,
      Module.finrank_fin_fun]
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hA_rank
  let ρ : Equiv.Perm (Fin k) :=
    Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
  have hdet_id : (A.submatrix id c).det ≠ 0 := by
    rw [show A.submatrix r c = (A.submatrix id c).submatrix ρ id from rfl,
      Matrix.det_permute] at hdet
    exact right_ne_zero_of_mul hdet
  obtain ⟨σ, hσ⟩ := exists_perm_of_embedding hk c
  let A' : Matrix (Fin k) (Fin n) ℚ := A.submatrix id σ
  let B : Matrix (Fin k) (Fin k) ℚ := A'.submatrix id (Fin.castLE hk)
  have hB_det_unit : IsUnit B.det := by
    rw [show B = A.submatrix id c from Matrix.ext fun i j ↦ by simp [B, A', hσ j]]
    exact isUnit_iff_ne_zero.mpr hdet_id
  let M : Matrix (Fin k) (Fin n) ℚ := B⁻¹ * A'
  let Z : ℤ := ∏ ij : Fin k × Fin n, ((M ij.1 ij.2).den : ℤ)
  have hZ_pos : 0 < Z := Finset.prod_pos fun ij _ ↦ Int.natCast_pos.mpr (M ij.1 ij.2).pos
  let L : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun i j ↦
    (M i j).num * ∏ ab ∈ Finset.univ.erase (i, j), ((M ab.1 ab.2).den : ℤ)
  have hLM : L.map (Int.cast : ℤ → ℚ) = (Z : ℚ) • M := by
    ext i j
    have hden_ne : ((M i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M i j).den_nz
    have hZ_eq : Z = ((M i j).den : ℤ) *
        ∏ ab ∈ Finset.univ.erase (i, j), ((M ab.1 ab.2).den : ℤ) :=
      (Finset.mul_prod_erase Finset.univ (fun ab : Fin k × Fin n ↦ ((M ab.1 ab.2).den : ℤ))
        (Finset.mem_univ (i, j))).symm
    have hLij : L i j = (M i j).num *
        ∏ ab ∈ Finset.univ.erase (i, j), ((M ab.1 ab.2).den : ℤ) := rfl
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hLij, hZ_eq]; push_cast
    rw [(div_eq_iff hden_ne).mp (Rat.num_div_den (M i j))]; ring
  refine ⟨σ, Z, L, hZ_pos, fun i j ↦ ?_, fun x ↦ ?_⟩
  · have hMB : (M.submatrix id (Fin.castLE hk)) i j = if i = j then (1 : ℚ) else 0 := by
      rw [show M.submatrix id (Fin.castLE hk) = B⁻¹ * B from
        Matrix.ext fun a b ↦ by simp [M, B, Matrix.mul_apply],
        Matrix.nonsing_inv_mul B hB_det_unit, Matrix.one_apply]
    apply Int.cast_injective (α := ℚ)
    have h1 := congrArg (fun N : Matrix (Fin k) (Fin n) ℚ ↦ N i (Fin.castLE hk j)) hLM
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [h1]; change (Z : ℚ) * (M.submatrix id (Fin.castLE hk)) i j = _
    rw [hMB]; split_ifs <;> simp
  · have hmul_perm : A'.mulVec (fun j ↦ x (σ j)) = A.mulVec x :=
      funext fun i ↦ Equiv.sum_comp σ fun j ↦ A i j * x j
    have hM_iff : M.mulVec (fun j ↦ x (σ j)) = 0 ↔ A'.mulVec (fun j ↦ x (σ j)) = 0 := by
      rw [show M = B⁻¹ * A' from rfl, ← Matrix.mulVec_mulVec]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
      have h1 := congrArg B.mulVec h
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    rw [hLM, Matrix.smul_mulVec, smul_eq_zero, or_iff_right (Int.cast_ne_zero.mpr hZ_pos.ne'),
      hM_iff, hmul_perm, ← hker]
    change φ x = 0 ↔ A.mulVec x = 0
    rw [← hA_mul, Matrix.mulVecLin_apply]

end IntegralOrthMatrix

section TorusHalfCos

open MeasureTheory

/-- Well-defined half-angle cosine function `|cos (π * ∑ i, w_i θ_i)|` on `UnitAddTorus (Fin k)`,
evaluated via the `[0, 1)` lift `AddCircle.equivIco 1 0`. -/
noncomputable def torusHalfCosAbs {k : ℕ} (w : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) : ℝ :=
  |Real.cos (Real.pi * ∑ i : Fin k, (w i : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ))|

lemma torusHalfCosAbs_def {k : ℕ} (w : Fin k → ℤ) :
    torusHalfCosAbs w = fun θ ↦ |Real.cos (Real.pi *
      ∑ i : Fin k, (w i : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ))| := by rfl

@[simp]
lemma torusHalfCosAbs_apply {k : ℕ} (w : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    torusHalfCosAbs w θ = |Real.cos (Real.pi *
      ∑ i : Fin k, (w i : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ))| := by rfl

/-- Evaluation of `torusHalfCosAbs` on lifted coordinates `x : Fin k → ℝ` is invariant under
integer shifts of each coordinate. -/
lemma torusHalfCosAbs_mk {k : ℕ} (w : Fin k → ℤ) (x : Fin k → ℝ) :
    torusHalfCosAbs w (fun i ↦ (x i : UnitAddCircle)) =
      |Real.cos (Real.pi * ∑ i : Fin k, (w i : ℝ) * x i)| := by
  have hshift (i : Fin k) :
      ∃ m : ℤ, (AddCircle.equivIco (1 : ℝ) 0 (x i : UnitAddCircle) : ℝ) = x i + (m : ℝ) := by
    have hsub : (((AddCircle.equivIco (1 : ℝ) 0 (x i : UnitAddCircle) : ℝ) - x i : ℝ) :
        UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hsub
    obtain ⟨m, hm⟩ := hsub
    exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linarith⟩
  choose m hm using hshift
  let M : ℤ := ∑ i : Fin k, w i * m i
  have harg : Real.pi * ∑ i : Fin k, (w i : ℝ) *
      (AddCircle.equivIco (1 : ℝ) 0 (x i : UnitAddCircle) : ℝ) =
      Real.pi * ∑ i : Fin k, (w i : ℝ) * x i + (M : ℝ) * Real.pi := by
    simp_rw [hm, mul_add, Finset.sum_add_distrib, mul_add]; congr 1; simp only [M]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [torusHalfCosAbs_apply, harg, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg,
    abs_one, one_zpow, one_mul]

/-- Continuity of `torusHalfCosAbs w` on `UnitAddTorus (Fin k)`. -/
@[fun_prop]
lemma continuous_torusHalfCosAbs {k : ℕ} (w : Fin k → ℤ) : Continuous (torusHalfCosAbs w) := by
  let q : (Fin k → ℝ) → UnitAddTorus (Fin k) := Pi.map fun _ ↦ ((↑) : ℝ → UnitAddCircle)
  have hq : Topology.IsQuotientMap q :=
    (IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)).isQuotientMap
      (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i))
      (Function.Surjective.piMap fun _ ↦ QuotientAddGroup.mk_surjective)
  rw [hq.continuous_iff, show (torusHalfCosAbs w ∘ q) =
      fun x : Fin k → ℝ ↦ |Real.cos (Real.pi * ∑ i : Fin k, (w i : ℝ) * x i)| from
    funext (torusHalfCosAbs_mk w)]
  continuity

/-- Doubling relation `torusHalfCosAbs w (2 • φ) = |(UnitAddTorus.mFourier w φ).re|`. -/
lemma torusHalfCosAbs_double {k : ℕ} (w : Fin k → ℤ) (φ : UnitAddTorus (Fin k)) :
    torusHalfCosAbs w (2 • φ) = |(UnitAddTorus.mFourier w φ).re| := by
  choose x hx using fun i : Fin k ↦ QuotientAddGroup.mk_surjective (φ i)
  have hφ : φ = fun i ↦ (x i : UnitAddCircle) := funext fun i ↦ (hx i).symm
  subst hφ
  have htwo : (2 • fun i : Fin k ↦ (x i : UnitAddCircle)) =
      fun i ↦ ((2 * x i : ℝ) : UnitAddCircle) := by ext i; simp [two_nsmul, two_mul]
  rw [htwo, torusHalfCosAbs_mk, show Real.pi * ∑ i : Fin k, (w i : ℝ) * (2 * x i) =
      2 * Real.pi * ∑ i : Fin k, (w i : ℝ) * x i by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hm : UnitAddTorus.mFourier w (fun i ↦ (x i : UnitAddCircle)) =
      Complex.exp (↑(2 * Real.pi * ∑ i : Fin k, (w i : ℝ) * x i) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum]; congr 1; push_cast
    rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_one]; ring
  rw [hm, Complex.exp_ofReal_mul_I_re]

/-- Invariance of the Haar integral on `UnitAddTorus (Fin k)` under `θ ↦ 2 • θ`. -/
lemma integral_comp_two_nsmul {k : ℕ} (f : UnitAddTorus (Fin k) → ℝ) (hf : Continuous f) :
    ∫ θ : UnitAddTorus (Fin k), f (2 • θ) = ∫ θ : UnitAddTorus (Fin k), f θ := by
  let g : UnitAddTorus (Fin k) →+ UnitAddTorus (Fin k) :=
    2 • AddMonoidHom.id (UnitAddTorus (Fin k))
  have hg_apply : ∀ θ : UnitAddTorus (Fin k), g θ = 2 • θ := fun _ ↦ rfl
  have hcont : Continuous g := by change Continuous fun θ : UnitAddTorus (Fin k) ↦ 2 • θ; fun_prop
  have hsurj : Function.Surjective g := fun θ ↦ by
    choose x hx using fun i : Fin k ↦ QuotientAddGroup.mk_surjective (θ i)
    exact ⟨fun i ↦ ((x i / 2 : ℝ) : UnitAddCircle),
      funext fun i ↦ by simp [hg_apply, two_nsmul, ← AddCircle.coe_add, ← hx i]⟩
  have hmp : MeasurePreserving g volume volume := AddMonoidHom.measurePreserving hcont hsurj rfl
  have hmap := integral_map_of_stronglyMeasurable (μ := volume) hmp.measurable hf.stronglyMeasurable
  rw [hmp.map_eq] at hmap; simpa [hg_apply] using hmap.symm

end TorusHalfCos

section FourierInversion

open MeasureTheory

/-- Orthogonality of characters on `UnitAddTorus (Fin k)`. -/
theorem integral_mFourier_eq_ite {k : ℕ} (v : Fin k → ℤ) :
    ∫ θ : UnitAddTorus (Fin k), UnitAddTorus.mFourier v θ = if v = 0 then (1 : ℂ) else 0 := by
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin k)) 0 v
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
    ← UnitAddTorus.mFourier_add, neg_zero, add_zero] at horth
  have hcoeff := TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume
    (fun _ : UnitAddTorus (Fin k) ↦ (1 : ℂ)) (-v)
  simp only [neg_neg, smul_eq_mul, mul_one] at hcoeff
  rw [← hcoeff, UnitAddTorus.mFourierCoeff]
  simp only [neg_neg, smul_eq_mul, mul_one]
  exact horth.trans (if_congr eq_comm rfl rfl)

private lemma integrable_finset_sum_c {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i : ι, Integrable (f i) μ) :
    Integrable (fun x : α ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp_rw [Finset.sum_insert hi]; exact (hf i).add ih

private lemma integral_univ_sum {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (f : ι → α → ℂ) (hf : ∀ i : ι, Integrable (f i) μ) :
    (∫ x : α, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x : α, f i x ∂μ := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i) (integrable_finset_sum_c s f hf), ih]

private lemma mFourier_sum_zsmul {k n : ℕ} (c : Fin n → ℤ) (w : Fin n → Fin k → ℤ)
    (θ : UnitAddTorus (Fin k)) :
    UnitAddTorus.mFourier (∑ j : Fin n, c j • w j) θ =
      ∏ j : Fin n, UnitAddTorus.mFourier (c j • w j) θ := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [UnitAddTorus.mFourier_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, UnitAddTorus.mFourier_add, Finset.prod_insert hj, ih]

private lemma norm_mFourier_apply {k : ℕ} (v : Fin k → ℤ) (θ : UnitAddTorus (Fin k)) :
    ‖UnitAddTorus.mFourier v θ‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

private lemma integrable_mFourier_mul {k : ℕ} (u v : Fin k → ℤ) :
    Integrable (fun θ : UnitAddTorus (Fin k) ↦
      UnitAddTorus.mFourier u θ * UnitAddTorus.mFourier v θ) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin k))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  exact ((UnitAddTorus.mFourier u).continuous.mul
    (UnitAddTorus.mFourier v).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def optToInt : Option Bool → ℤ | none => 0 | some true => 1 | some false => -1
private def optWt (p : ℝ) : Option Bool → ℝ | none => 1 - 2 * p | some _ => p

private lemma optToInt_cast_injective :
    Function.Injective (fun a : Option Bool ↦ (optToInt a : ℚ)) := by
  rintro (_ | _ | _) (_ | _ | _) h <;> norm_num [optToInt] at h <;> rfl

private lemma mem_pmOneZeroFinset_iff_exists_optToInt (q : ℚ) :
    q ∈ pmOneZeroFinset ↔ ∃ a : Option Bool, (optToInt a : ℚ) = q := by
  rw [mem_pmOneZeroFinset_iff]
  refine ⟨?_, fun ⟨a, ha⟩ ↦ by rcases a with _ | _ | _ <;> simp [optToInt] at ha <;> simp [← ha]⟩
  rintro (rfl | rfl | rfl); exacts [⟨some false, rfl⟩, ⟨none, rfl⟩, ⟨some true, rfl⟩]

private lemma lazyRademacherRatMeasure_real_optToInt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (a : Option Bool) : (lazyRademacherRatMeasure p).real {(optToInt a : ℚ)} = optWt p a := by
  rcases a with _ | _ | _
  · simpa [optToInt, optWt] using lazyRademacherRatMeasure_real_singleton_zero hp1
  · simpa [optToInt, optWt] using lazyRademacherRatMeasure_real_singleton_neg_one hp0
  · simpa [optToInt, optWt] using lazyRademacherRatMeasure_real_singleton_one hp0

private lemma lazyRademacherVecLaw_real_eq_sum {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (σ : Equiv.Perm (Fin n)) (S : Set (Fin n → ℚ)) [DecidablePred (· ∈ S)] :
    (lazyRademacherVecLaw n p).real S = ∑ b : Fin n → Option Bool,
      if (fun j ↦ (optToInt (b (σ.symm j)) : ℚ)) ∈ S then ∏ j : Fin n, optWt p (b j) else 0 := by
  let E : Set (Fin n → ℚ) := {x | ∀ i, x i ∈ pmOneZeroFinset}
  have hcompl : lazyRademacherVecLaw n p Eᶜ = 0 := lazyRademacherVecLaw_compl_pmOneZero n p
  have hS_eq : (lazyRademacherVecLaw n p).real S = (lazyRademacherVecLaw n p).real (S ∩ E) := by
    refine le_antisymm ?_ (measureReal_mono Set.inter_subset_left)
    calc (lazyRademacherVecLaw n p).real S
      _ ≤ (lazyRademacherVecLaw n p).real ((S ∩ E) ∪ Eᶜ) := measureReal_mono fun x hx ↦
        if he : x ∈ E then Or.inl ⟨hx, he⟩ else Or.inr he
      _ ≤ (lazyRademacherVecLaw n p).real (S ∩ E) + (lazyRademacherVecLaw n p).real Eᶜ :=
        measureReal_union_le _ _
      _ = (lazyRademacherVecLaw n p).real (S ∩ E) := by simp [Measure.real, hcompl]
  let emb (b : Fin n → Option Bool) : Fin n → ℚ := fun j ↦ (optToInt (b (σ.symm j)) : ℚ)
  have hemb_inj : Function.Injective emb := fun b₁ b₂ h ↦ funext fun j ↦
    optToInt_cast_injective (by simpa [emb] using congrFun h (σ j))
  let F : Finset (Fin n → Option Bool) := Finset.univ.filter (fun b ↦ emb b ∈ S)
  have hSE : S ∩ E = ⋃ b ∈ F, {emb b} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_singleton_iff, E, F]
    refine ⟨fun ⟨hxS, hxE⟩ ↦ ?_, fun ⟨b, hbS, hbx⟩ ↦ ?_⟩
    · choose b hb using fun j : Fin n ↦ (mem_pmOneZeroFinset_iff_exists_optToInt _).mp (hxE (σ j))
      have heq : emb b = x := funext fun j ↦ by simpa [emb] using hb (σ.symm j)
      exact ⟨b, heq.symm ▸ hxS, heq.symm⟩
    · subst hbx
      exact ⟨hbS, fun j ↦ (mem_pmOneZeroFinset_iff_exists_optToInt _).mpr ⟨b (σ.symm j), rfl⟩⟩
  have hdisj : Set.Pairwise (F : Set (Fin n → Option Bool))
      (Function.onFun Disjoint fun b ↦ ({emb b} : Set _)) :=
    fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (hemb_inj h)
  rw [hS_eq, hSE, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hb
  · rw [lazyRademacherVecLaw_real_apply_singleton]
    simp_rw [emb, lazyRademacherRatMeasure_real_optToInt hp0 hp1]
    exact Equiv.prod_comp σ.symm fun j ↦ optWt p (b j)
  · rfl

private lemma L_mulVec_int_eq {k n : ℕ} (L : Matrix (Fin k) (Fin n) ℤ) (z : Fin n → ℤ) :
    (L.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ (z j : ℚ)) =
      fun i ↦ ((L.mulVec z i : ℤ) : ℚ) := by ext i; simp [Matrix.mulVec, dotProduct]

private lemma L_mulVec_eq_sum {k n : ℕ} (L : Matrix (Fin k) (Fin n) ℤ) (z : Fin n → ℤ) :
    L.mulVec z = ∑ j : Fin n, z j • fun i ↦ L i j := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Fourier upper bound for shifted Rademacher (`p = 1 / 2`) subspace containment
probabilities (`draft.tex`, lines 316–325). -/
theorem prob_add_mem_subspace_le_integral {n k : ℕ} {V : Submodule ℚ (Fin n → ℚ)}
    {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin k) (Fin n) ℤ}
    (hVL : ∀ x : Fin n → ℚ, x ∈ V ↔
      (L.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ x (σ j)) = 0)
    (t : Fin n → ℚ) :
    (lazyRademacherVecLaw n (1 / 2)).real {x | x + t ∈ V} ≤
      ∫ θ : UnitAddTorus (Fin k), ∏ j : Fin n, torusHalfCosAbs (fun i ↦ L i j) θ := by
  classical
  rw [lazyRademacherVecLaw_real_eq_sum (by norm_num) le_rfl σ {x | x + t ∈ V}]
  let P_sum : ℝ := ∑ b : Fin n → Bool,
    if (fun j ↦ (optToInt (some (b (σ.symm j))) : ℚ)) + t ∈ V then (1 / 2 : ℝ) ^ n else 0
  have hP_eq : (∑ b : Fin n → Option Bool,
      if (fun j ↦ (optToInt (b (σ.symm j)) : ℚ)) ∈ {x | x + t ∈ V} then
        ∏ j : Fin n, optWt (1 / 2) (b j) else 0) = P_sum := by
    let f (b : Fin n → Option Bool) : ℝ :=
      if (fun j ↦ (optToInt (b (σ.symm j)) : ℚ)) + t ∈ V then
        ∏ j : Fin n, optWt (1 / 2) (b j) else 0
    let lift : (Fin n → Bool) → (Fin n → Option Bool) := fun b j ↦ some (b j)
    have hinj : Function.Injective lift := fun b₁ b₂ h ↦ funext fun j ↦
      Option.some_injective _ (congrFun h j)
    have hsome : (∑ b : Fin n → Option Bool, f b) = ∑ b : Fin n → Bool, f (lift b) := by
      rw [← Finset.sum_image (f := f) (fun b₁ _ b₂ _ h ↦ hinj h)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
      by_cases hnone : ∃ j, b j = none
      · obtain ⟨j, hj⟩ := hnone; dsimp [f]; split_ifs
        · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, optWt])
        · rfl
      · push Not at hnone; refine (hb ?_).elim
        simp only [Finset.mem_image, Finset.mem_univ, true_and, lift]
        refine ⟨fun j ↦ (b j).getD false, funext fun j ↦ ?_⟩
        rcases hb_j : b j with _ | x; · exact (hnone j hb_j).elim
        simp [hb_j]
    change (∑ b : Fin n → Option Bool, f b) = P_sum; rw [hsome]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [f, P_sum, lift]; split_ifs <;> simp [optWt]
  rw [hP_eq]
  let r : Fin k → ℚ := -((L.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ t (σ j)))
  by_cases hr : ∃ t' : Fin k → ℤ, (fun i ↦ (t' i : ℚ)) = r
  · obtain ⟨t', ht'⟩ := hr
    have hcond : ∀ b : Fin n → Bool,
        ((fun j ↦ (optToInt (some (b (σ.symm j))) : ℚ)) + t ∈ V) ↔
          L.mulVec (fun j ↦ optToInt (some (b j))) = t' := fun b ↦ by
      rw [hVL]
      have hvec : (fun j ↦ ((fun j' ↦ (optToInt (some (b (σ.symm j'))) : ℚ)) + t) (σ j)) =
          (fun j ↦ (optToInt (some (b j)) : ℚ)) + fun j ↦ t (σ j) := by ext j; simp
      rw [hvec, Matrix.mulVec_add, add_eq_zero_iff_eq_neg, L_mulVec_int_eq]
      change (fun i ↦ ((L.mulVec (fun j ↦ optToInt (some (b j))) i : ℤ) : ℚ)) = r ↔ _
      rw [← ht']
      exact ⟨fun h ↦ funext fun i ↦ Int.cast_injective (congrFun h i), fun h ↦ by rw [h]⟩
    have hP_nonneg : 0 ≤ P_sum := Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity
    let col : Fin n → Fin k → ℤ := fun j i ↦ L i j
    have hP_complex : (P_sum : ℂ) = ∫ θ : UnitAddTorus (Fin k),
        UnitAddTorus.mFourier (-t') θ *
          ∏ j : Fin n, ((UnitAddTorus.mFourier (col j) θ).re : ℂ) := by
      have hsum_c : (P_sum : ℂ) = ∑ b : Fin n → Bool,
          ∫ θ : UnitAddTorus (Fin k), UnitAddTorus.mFourier (-t') θ *
            ((1 / 2 : ℂ) ^ n *
              ∏ j : Fin n, UnitAddTorus.mFourier (optToInt (some (b j)) • col j) θ) := by
        dsimp [P_sum]; push_cast; refine Finset.sum_congr rfl fun b _ ↦ ?_
        have heq_int : (∫ θ : UnitAddTorus (Fin k), UnitAddTorus.mFourier (-t') θ *
            ((1 / 2 : ℂ) ^ n *
              ∏ j : Fin n, UnitAddTorus.mFourier (optToInt (some (b j)) • col j) θ)) =
            (1 / 2 : ℂ) ^ n * ∫ θ : UnitAddTorus (Fin k),
              UnitAddTorus.mFourier (L.mulVec (fun j ↦ optToInt (some (b j))) - t') θ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          rw [sub_eq_neg_add, UnitAddTorus.mFourier_add, L_mulVec_eq_sum L, mFourier_sum_zsmul]
          ring
        rw [heq_int, integral_mFourier_eq_ite]
        simp only [sub_eq_zero, ← hcond b]; split_ifs <;> simp
      have hint : ∀ b : Fin n → Bool, Integrable (fun θ : UnitAddTorus (Fin k) ↦
          UnitAddTorus.mFourier (-t') θ * ((1 / 2 : ℂ) ^ n *
            ∏ j : Fin n, UnitAddTorus.mFourier (optToInt (some (b j)) • col j) θ)) := fun b ↦
        ((integrable_mFourier_mul (-t') (∑ j : Fin n, optToInt (some (b j)) • col j)).const_mul
          ((1 / 2 : ℂ) ^ n)).congr (Filter.Eventually.of_forall fun θ ↦ by
            dsimp only; rw [mFourier_sum_zsmul]; ring)
      rw [hsum_c, ← integral_univ_sum _ hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [← Finset.mul_sum]; congr 1
      have hpow : (1 / 2 : ℂ) ^ n = ∏ _j : Fin n, (1 / 2 : ℂ) := by simp
      simp_rw [hpow, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun j (c : Bool) ↦
        (1 / 2 : ℂ) * UnitAddTorus.mFourier (optToInt (some c) • col j) θ]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool, show optToInt (some true) • col j = col j by simp [optToInt],
        show optToInt (some false) • col j = -col j by simp [optToInt],
        UnitAddTorus.mFourier_neg, ← mul_add, Complex.add_conj]
      push_cast; ring
    have hnorm : P_sum ≤
        ∫ θ : UnitAddTorus (Fin k), ∏ j : Fin n, |(UnitAddTorus.mFourier (col j) θ).re| := by
      rw [show P_sum = ‖(P_sum : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg hP_nonneg],
        hP_complex]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_))
      dsimp only; rw [norm_mul, norm_mFourier_apply, one_mul, norm_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
    refine hnorm.trans_eq ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
      Finset.prod_congr rfl fun j _ ↦ (torusHalfCosAbs_double (col j) θ).symm)]
    exact integral_comp_two_nsmul (fun θ ↦ ∏ j : Fin n, torusHalfCosAbs (col j) θ) (by fun_prop)
  · have hP_zero : P_sum = 0 := Finset.sum_eq_zero fun b _ ↦ by
      split_ifs with h
      · exfalso; apply hr; rw [hVL] at h
        have hvec : (fun j ↦ ((fun j' ↦ (optToInt (some (b (σ.symm j'))) : ℚ)) + t) (σ j)) =
            (fun j ↦ (optToInt (some (b j)) : ℚ)) + fun j ↦ t (σ j) := by ext j; simp
        rw [hvec, Matrix.mulVec_add, add_eq_zero_iff_eq_neg, L_mulVec_int_eq] at h
        exact ⟨L.mulVec (fun j ↦ optToInt (some (b j))), h⟩
      · rfl
    rw [hP_zero]
    exact integral_nonneg fun θ ↦ Finset.prod_nonneg fun j _ ↦ by simp

/-- Exact Fourier formula for lazy Rademacher (`0 ≤ p ≤ 1 / 2`) subspace containment
probabilities (`draft.tex`, lines 327–330). -/
theorem prob_lazy_mem_subspace_eq_integral {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {V : Submodule ℚ (Fin n → ℚ)} {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin k) (Fin n) ℤ}
    (hVL : ∀ x : Fin n → ℚ, x ∈ V ↔
      (L.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ x (σ j)) = 0) :
    (lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ)) =
      ∫ θ : UnitAddTorus (Fin k), ∏ j : Fin n,
        (1 - 2 * p + 2 * p * (UnitAddTorus.mFourier (fun i ↦ L i j) θ).re) := by
  classical
  rw [lazyRademacherVecLaw_real_eq_sum hp0 hp1 σ (V : Set (Fin n → ℚ))]
  let col : Fin n → Fin k → ℤ := fun j i ↦ L i j
  have hcond : ∀ b : Fin n → Option Bool,
      ((fun j ↦ (optToInt (b (σ.symm j)) : ℚ)) ∈ (V : Set (Fin n → ℚ))) ↔
        L.mulVec (fun j ↦ optToInt (b j)) = 0 := fun b ↦ by
    rw [SetLike.mem_coe, hVL]
    have hvec : (fun j ↦ (optToInt (b (σ.symm (σ j))) : ℚ)) = fun j ↦ (optToInt (b j) : ℚ) := by
      ext j; rw [σ.symm_apply_apply]
    change (L.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ (optToInt (b (σ.symm (σ j))) : ℚ)) = 0 ↔ _
    rw [hvec, L_mulVec_int_eq]
    exact ⟨fun h ↦ funext fun i ↦ Int.cast_injective (congrFun h i), fun h ↦ by rw [h]; rfl⟩
  apply Complex.ofReal_injective
  have hint_re : ((∫ θ : UnitAddTorus (Fin k), ∏ j : Fin n,
      (1 - 2 * p + 2 * p * (UnitAddTorus.mFourier (col j) θ).re) : ℝ) : ℂ) =
    ∫ θ : UnitAddTorus (Fin k), ((∏ j : Fin n,
      (1 - 2 * p + 2 * p * (UnitAddTorus.mFourier (col j) θ).re) : ℝ) : ℂ) :=
    integral_ofReal.symm
  change _ = ((∫ θ : UnitAddTorus (Fin k), ∏ j : Fin n,
    (1 - 2 * p + 2 * p * (UnitAddTorus.mFourier (col j) θ).re) : ℝ) : ℂ)
  rw [hint_re]
  have hsum_c : ((∑ b : Fin n → Option Bool,
      if (fun j ↦ (optToInt (b (σ.symm j)) : ℚ)) ∈ (V : Set (Fin n → ℚ)) then
        ∏ j : Fin n, optWt p (b j) else 0 : ℝ) : ℂ) =
      ∑ b : Fin n → Option Bool, ∫ θ : UnitAddTorus (Fin k),
        (∏ j : Fin n, (optWt p (b j) : ℂ)) *
          UnitAddTorus.mFourier (∑ j : Fin n, optToInt (b j) • col j) θ := by
    push_cast; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, ← L_mulVec_eq_sum L, integral_mFourier_eq_ite]
    simp only [← hcond b]; split_ifs <;> simp
  have hint : ∀ b : Fin n → Option Bool, Integrable (fun θ : UnitAddTorus (Fin k) ↦
      (∏ j : Fin n, (optWt p (b j) : ℂ)) *
        UnitAddTorus.mFourier (∑ j : Fin n, optToInt (b j) • col j) θ) := fun b ↦ by
    have h1 := integrable_mFourier_mul 0 (∑ j : Fin n, optToInt (b j) • col j)
    simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul] at h1
    exact h1.const_mul _
  rw [hsum_c, ← integral_univ_sum _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only; simp_rw [mFourier_sum_zsmul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j (a : Option Bool) ↦
    (optWt p a : ℂ) * UnitAddTorus.mFourier (optToInt a • col j) θ]
  push_cast; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_bool,
    show optToInt none • col j = 0 by simp [optToInt],
    show optToInt (some true) • col j = col j by simp [optToInt],
    show optToInt (some false) • col j = -col j by simp [optToInt],
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one, UnitAddTorus.mFourier_neg]
  simp only [optWt]; push_cast
  rw [show (p : ℂ) * UnitAddTorus.mFourier (col j) θ +
      (p : ℂ) * starRingEnd ℂ (UnitAddTorus.mFourier (col j) θ) =
      (p : ℂ) * (UnitAddTorus.mFourier (col j) θ +
        starRingEnd ℂ (UnitAddTorus.mFourier (col j) θ)) by ring, Complex.add_conj]
  push_cast; ring

end FourierInversion

end Papers.arxiv_2510_12933
