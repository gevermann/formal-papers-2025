module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.Rings
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Block Determinants and Catalytic Embeddings

This module formalizes Section 4 (`sec:dets`: Silvester's block determinant theorem `thm:detblock`
and Corollary `cor:detrel`) and Section 5 (`sec:catemb`: catalytic embeddings, Propositions
`prop:cyclocatemb1` and `prop:cyclocatemb2`, and Corollary `cor:detblock16`) of Linh Dinh &
Neil J. Ross, *Contributions to the Theory of Clifford-Cyclotomic Circuits* (`arXiv:2508.14674`).

## Main definitions

* `Papers.arxiv_2508_14674.unitaryMatrices`: the set `U_d(R)` of `d × d` unitary matrices with
  entries in a subring `R ≤ ℂ`.
* `Papers.arxiv_2508_14674.vecKron`: Kronecker product `u ⊗ c` of finite complex vectors.
* `Papers.arxiv_2508_14674.CatalyticEmbedding`: an `m`-dimensional catalytic embedding
  `(φ, c) : 𝒰 → 𝒱`.
* `Papers.arxiv_2508_14674.phiK`, `catalystC`, `LambdaK`: the `2^k → 2^{k-1}` catalytic
  embedding `(φ_k, c_k)`.
* `Papers.arxiv_2508_14674.psiK`, `catalystD`, `GammaK`: the `3·2^k → 3·2^{k-1}` catalytic
  embedding `(ψ_k, d_k)`.

## Main results

* `thm_detblock`: Theorem 4.1 (Silvester, `thm:detblock`).
* `cor_detrel`: Corollary 4.2 (`cor:detrel`).
* `prop_cyclocatemb1`: Proposition 5.1 (`prop:cyclocatemb1`).
* `cor_detblock16`: Corollary 5.2 (`cor:detblock16`).
* `prop_cyclocatemb2`: Proposition 5.4 (`prop:cyclocatemb2`).
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix
open scoped Kronecker

/-! ### Section 4 (`sec:dets`): Silvester's block determinant theorem and Corollary `cor:detrel` -/

/-- Section 4, Theorem `thm:detblock` (Silvester): let `R` be a commutative ring, let `R'` be a
commutative subring of `M_m(R)`, and let `M ∈ M_{m'}(R')`. Then the determinant of the opened
`m'm × m'm` block matrix over `R` equals `det_R (det_{R'} M)`. -/
theorem thm_detblock {R : Type*} [CommRing R] {m m' : ℕ}
    (R' : Subring (Matrix (Fin m) (Fin m) R))
    (hcomm : ∀ A B : R', A * B = B * A)
    (M : Matrix (Fin m') (Fin m') R') :
    let _ : CommRing R' := { (inferInstance : Ring R') with mul_comm := hcomm }
    ((M.map R'.subtype).comp (Fin m') (Fin m') (Fin m) (Fin m) R).det =
      ((M.det : R') : Matrix (Fin m) (Fin m) R).det := by
  let _ : CommRing R' := { (inferInstance : Ring R') with mul_comm := hcomm }
  exact (Matrix.det_det (M := M) R'.subtype).symm

/-- Section 4, Corollary `cor:detrel`: let `R` and `R'` be commutative rings, let
`φ : R' →+* M_m(R)` be a ring homomorphism, and let `M ∈ M_{m'}(R')`. Then
`det_R (φ(M)) = det_R (φ(det_{R'}(M)))`. -/
theorem cor_detrel {R R' : Type*} [CommRing R] [CommRing R'] {m m' : ℕ}
    (φ : R' →+* Matrix (Fin m) (Fin m) R) (M : Matrix (Fin m') (Fin m') R') :
    ((M.map φ).comp (Fin m') (Fin m') (Fin m) (Fin m) R).det = (φ M.det).det :=
  (Matrix.det_det (M := M) φ).symm

/-- Flattened `Fin (m' * m)` variant of `cor_detrel` reindexed via `finProdFinEquiv`. -/
theorem cor_detrel_fin {R R' : Type*} [CommRing R] [CommRing R'] {m m' : ℕ}
    (φ : R' →+* Matrix (Fin m) (Fin m) R) (M : Matrix (Fin m') (Fin m') R') :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((M.map φ).comp (Fin m') (Fin m') (Fin m) (Fin m) R)).det = (φ M.det).det := by
  rw [Matrix.det_reindex_self, cor_detrel]

/-! ### Section 3/5 carriers: `U_d(R)` and catalytic embeddings -/

/-- The collection `U_d(R)` of `d × d` unitary matrices with entries in a subring `R ≤ ℂ`. -/
def unitaryMatrices (R : Subring ℂ) (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {U | U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ ∀ i j, U i j ∈ R}

/-- Membership characterization for `unitaryMatrices R d`. -/
theorem mem_unitaryMatrices_iff {R : Subring ℂ} {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} :
    U ∈ unitaryMatrices R d ↔ U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ ∀ i j, U i j ∈ R := by
  rfl

/-- A complex vector `c : Fin m → ℂ` is a unit vector iff `∑ i, star (c i) * c i = 1`. -/
def IsUnitVec {m : ℕ} (c : Fin m → ℂ) : Prop :=
  ∑ i : Fin m, star (c i) * c i = 1

/-- Unfolding lemma for `IsUnitVec`. -/
theorem isUnitVec_iff {m : ℕ} {c : Fin m → ℂ} :
    IsUnitVec c ↔ ∑ i : Fin m, star (c i) * c i = 1 := by
  rfl

/-- Kronecker product `u ⊗ c` of `u : Fin d → ℂ` and `c : Fin m → ℂ`, indexed by `Fin (d * m)`
via `finProdFinEquiv`. -/
def vecKron {d m : ℕ} (u : Fin d → ℂ) (c : Fin m → ℂ) : Fin (d * m) → ℂ :=
  fun idx => u (finProdFinEquiv.symm idx).1 * c (finProdFinEquiv.symm idx).2

/-- Entry formula for `vecKron u c`. -/
theorem vecKron_apply {d m : ℕ} (u : Fin d → ℂ) (c : Fin m → ℂ) (idx : Fin (d * m)) :
    vecKron u c idx = u (finProdFinEquiv.symm idx).1 * c (finProdFinEquiv.symm idx).2 := by
  rfl

/-- Action of a reindexed Kronecker product `(A ⊗ₖ B)` on `vecKron u c`. -/
theorem reindex_kronecker_mulVec_vecKron {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (u : Fin d → ℂ) (c : Fin m → ℂ) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) *ᵥ vecKron u c =
      vecKron (A *ᵥ u) (B *ᵥ c) := by
  ext idx
  have h1 := congrFun (Matrix.kronecker_mulVec_mul A B u c) (finProdFinEquiv.symm idx)
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    vecKron] at h1 ⊢
  rw [← h1]
  symm
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
  simp

/-- Section 5: an `m`-dimensional catalytic embedding `(φ, c) : 𝒰 → 𝒱` between dimension-indexed
families of unitary matrices (lines 598–609). -/
structure CatalyticEmbedding (m : ℕ)
    (𝒰 𝒱 : ∀ d : ℕ, Set (Matrix (Fin d) (Fin d) ℂ)) where
  /-- The dimension-scaling matrix map `φ : U_d → V_{d * m}`. -/
  toFun : ∀ {d : ℕ}, Matrix (Fin d) (Fin d) ℂ → Matrix (Fin (d * m)) (Fin (d * m)) ℂ
  /-- The catalyst unit vector `c ∈ ℂ^m`. -/
  catalyst : Fin m → ℂ
  /-- `c` is a unit vector. -/
  catalyst_unit : IsUnitVec catalyst
  /-- `φ` maps `𝒰 d` into `𝒱 (d * m)`. -/
  maps_mem : ∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}, U ∈ 𝒰 d → toFun U ∈ 𝒱 (d * m)
  /-- Catalytic equation: `φ(U)(u ⊗ c) = (Uu) ⊗ c` for all `u ∈ ℂ^d`. -/
  catalytic_eq : ∀ {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}, U ∈ 𝒰 d →
    ∀ u : Fin d → ℂ, toFun U *ᵥ vecKron u catalyst = vecKron (U *ᵥ u) catalyst

/-- Helper for casting membership across `Matrix.reindex (finCongr h)`. -/
private theorem reindex_finCongr_mem {𝒱 : ∀ d : ℕ, Set (Matrix (Fin d) (Fin d) ℂ)}
    {n₁ n₂ : ℕ} (h : n₁ = n₂) {M : Matrix (Fin n₁) (Fin n₁) ℂ} (hM : M ∈ 𝒱 n₁) :
    Matrix.reindex (finCongr h) (finCongr h) M ∈ 𝒱 n₂ := by
  subst h
  simpa using hM

/-- Helper: value of `finProdFinEquiv (i, j)` in `ℕ`. -/
private theorem finProdFinEquiv_val {a b : ℕ} (p : Fin a × Fin b) :
    (finProdFinEquiv p).val = p.1.val * b + p.2.val := by
  simp [finProdFinEquiv, mul_comm, add_comm]

/-- Identity `1`-dimensional catalytic embedding `(id, 1) : 𝒰 → 𝒰` (Section 5, lines 618–620). -/
def CatalyticEmbedding.id (𝒰 : ∀ d : ℕ, Set (Matrix (Fin d) (Fin d) ℂ)) :
    CatalyticEmbedding 1 𝒰 𝒰 where
  toFun {d} U := Matrix.reindex (finCongr (mul_one d).symm) (finCongr (mul_one d).symm) U
  catalyst := fun _ => 1
  catalyst_unit := by simp [IsUnitVec]
  maps_mem {d} _ hU := reindex_finCongr_mem (mul_one d).symm hU
  catalytic_eq {d} U _ u := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, vecKron,
      mul_one]
    have hfin : ∀ j : Fin (d * 1), (finProdFinEquiv.symm j).1 = finCongr (mul_one d) j := by
      intro j
      ext
      have h1 := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
      rw [finProdFinEquiv_val, mul_one,
        show (finProdFinEquiv.symm j).2.val = 0 from congrArg Fin.val (Fin.eq_zero _),
        add_zero] at h1
      exact h1
    rw [hfin idx]
    refine Fintype.sum_equiv (finCongr (mul_one d)) _ _ fun j => ?_
    rw [hfin j]
    simp

/-- Composition of an `m`-dimensional catalytic embedding `𝒰 → 𝒱` and an `m'`-dimensional
catalytic embedding `𝒱 → 𝒲` (Section 5, lines 612–617). -/
def CatalyticEmbedding.comp {m m' : ℕ}
    {𝒰 𝒱 𝒲 : ∀ d : ℕ, Set (Matrix (Fin d) (Fin d) ℂ)}
    (e₂ : CatalyticEmbedding m' 𝒱 𝒲) (e₁ : CatalyticEmbedding m 𝒰 𝒱) :
    CatalyticEmbedding (m * m') 𝒰 𝒲 where
  toFun {d} U :=
    Matrix.reindex (finCongr (mul_assoc d m m')) (finCongr (mul_assoc d m m'))
      (e₂.toFun (e₁.toFun U))
  catalyst := vecKron e₁.catalyst e₂.catalyst
  catalyst_unit := by
    unfold IsUnitVec vecKron
    rw [Fintype.sum_equiv finProdFinEquiv.symm
      (fun idx => star (e₁.catalyst (finProdFinEquiv.symm idx).1 *
        e₂.catalyst (finProdFinEquiv.symm idx).2) *
        (e₁.catalyst (finProdFinEquiv.symm idx).1 *
        e₂.catalyst (finProdFinEquiv.symm idx).2))
      (fun p => star (e₁.catalyst p.1 * e₂.catalyst p.2) *
        (e₁.catalyst p.1 * e₂.catalyst p.2)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hmul : ∀ i j, star (e₁.catalyst i * e₂.catalyst j) * (e₁.catalyst i * e₂.catalyst j) =
        (star (e₁.catalyst i) * e₁.catalyst i) * (star (e₂.catalyst j) * e₂.catalyst j) := by
      intro i j; rw [star_mul]; ring
    have hu₂ : ∑ j, star (e₂.catalyst j) * e₂.catalyst j = 1 := e₂.catalyst_unit
    simp_rw [hmul, ← Finset.mul_sum, hu₂, mul_one]
    exact e₁.catalyst_unit
  maps_mem {d} _ hU := reindex_finCongr_mem (mul_assoc d m m') (e₂.maps_mem (e₁.maps_mem hU))
  catalytic_eq {d} U hU u := by
    have hstep := e₂.catalytic_eq (e₁.maps_mem hU) (vecKron u e₁.catalyst)
    rw [e₁.catalytic_eq hU u] at hstep
    have hassoc_vec : ∀ (w : Fin d → ℂ) (idx : Fin (d * (m * m'))),
        vecKron (vecKron w e₁.catalyst) e₂.catalyst ((finCongr (mul_assoc d m m')).symm idx) =
        vecKron w (vecKron e₁.catalyst e₂.catalyst) idx := by
      intro w idx
      simp only [vecKron]
      have hidx : ∀ (a b c : ℕ) (x : Fin (a * (b * c))),
          let p := finProdFinEquiv.symm x
          let q := finProdFinEquiv.symm p.2
          let y : Fin ((a * b) * c) := (finCongr (mul_assoc a b c)).symm x
          let r := finProdFinEquiv.symm y
          let s := finProdFinEquiv.symm r.1
          s.1 = p.1 ∧ s.2 = q.1 ∧ r.2 = q.2 := by
        intro a b c x
        dsimp only
        set p := finProdFinEquiv.symm x
        set q := finProdFinEquiv.symm p.2
        set r := finProdFinEquiv.symm ((finCongr (mul_assoc a b c)).symm x)
        set s := finProdFinEquiv.symm r.1
        have hx1 : p.1.val * (b * c) + p.2.val = x.val := by
          rw [← finProdFinEquiv_val p]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply x)
        have hx2 : q.1.val * c + q.2.val = p.2.val := by
          rw [← finProdFinEquiv_val q]
          exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply p.2)
        have hy1 : r.1.val * c + r.2.val = x.val := by
          rw [← finProdFinEquiv_val r]
          exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)
        have hy2 : s.1.val * b + s.2.val = r.1.val := by
          rw [← finProdFinEquiv_val s]
          exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply r.1)
        have htot : (s.1.val * b + s.2.val) * c + r.2.val =
            (p.1.val * b + q.1.val) * c + q.2.val := by
          calc (s.1.val * b + s.2.val) * c + r.2.val
              = r.1.val * c + r.2.val := by rw [hy2]
            _ = x.val := hy1
            _ = p.1.val * (b * c) + p.2.val := hx1.symm
            _ = p.1.val * (b * c) + (q.1.val * c + q.2.val) := by rw [hx2]
            _ = (p.1.val * b + q.1.val) * c + q.2.val := by ring
        have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun hc0 => by have := q.2.isLt; omega)
        have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun hb0 => by have := q.1.isLt; omega)
        have hr2 : r.2.val = q.2.val := by
          have hmod := congrArg (· % c) htot
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt r.2.isLt, Nat.mod_eq_of_lt q.2.isLt] at hmod
          exact hmod
        have hdiv : s.1.val * b + s.2.val = p.1.val * b + q.1.val := by
          have hmul : (s.1.val * b + s.2.val) * c = (p.1.val * b + q.1.val) * c := by omega
          exact Nat.eq_of_mul_eq_mul_right hc_pos hmul
        have hs2 : s.2.val = q.1.val := by
          have hmod := congrArg (· % b) hdiv
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt s.2.isLt, Nat.mod_eq_of_lt q.1.isLt] at hmod
          exact hmod
        have hs1 : s.1.val = p.1.val := by
          have hmul : s.1.val * b = p.1.val * b := by omega
          exact Nat.eq_of_mul_eq_mul_right hb_pos hmul
        exact ⟨Fin.ext hs1, Fin.ext hs2, Fin.ext hr2⟩
      obtain ⟨h1, h2, h3⟩ := hidx d m m' idx
      rw [h1, h2, h3, mul_assoc]
    ext idx
    rw [← hassoc_vec (U *ᵥ u) idx, ← congrFun hstep ((finCongr (mul_assoc d m m')).symm idx)]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    refine Fintype.sum_equiv (finCongr (mul_assoc d m m')).symm _ _ fun j => ?_
    rw [hassoc_vec u j]

/-! ### General `2`-dimensional cyclotomic catalytic embedding `ℛ_{2m} → ℛ_m` (`m` even) -/

/-- The `2 × 2` companion matrix `[[0, 1], [ζ_m, 0]]` over `ℂ`. -/
noncomputable def companionMat (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => zeta m
    | 1, 1 => 0

/-- The `2`-dimensional catalyst vector `(1/√2) [1, ζ_{2m}]ᵀ`. -/
noncomputable def cycloCatalyst (m : ℕ) : Fin 2 → ℂ :=
  fun i => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta (2 * m)

/-- `cycloCatalyst m` is a unit vector for `m ≠ 0`. -/
theorem cycloCatalyst_isUnitVec {m : ℕ} (hm0 : m ≠ 0) : IsUnitVec (cycloCatalyst m) := by
  unfold IsUnitVec cycloCatalyst
  rw [Fin.sum_univ_two]
  have h2m : 2 * m ≠ 0 := mul_ne_zero (by norm_num) hm0
  have hinv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar_inv : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp
  have hzz : star (zeta (2 * m)) * zeta (2 * m) = 1 := by
    rw [conj_zeta_eq_inv h2m, inv_mul_cancel₀ (zeta_ne_zero _)]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, mul_one, star_mul, hstar_inv]
  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        star (zeta (2 * m)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * zeta (2 * m))
      = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (1 + star (zeta (2 * m)) * zeta (2 * m)) := by ring
    _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [hinv_sq, hzz]
    _ = 1 := by norm_num

/-- `companionMat m *ᵥ cycloCatalyst m = zeta (2 * m) • cycloCatalyst m`. -/
theorem companionMat_mulVec_cycloCatalyst (m : ℕ) :
    companionMat m *ᵥ cycloCatalyst m = zeta (2 * m) • cycloCatalyst m := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, companionMat, cycloCatalyst]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, companionMat, cycloCatalyst,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      ↓reduceIte, mul_one, zero_mul, add_zero, Fin.mk_one, one_ne_zero]
    rw [← zeta_two_mul_sq m]
    ring

/-- Unique decomposition `u = a + b * ζ_{2m}` for `u ∈ ℛ_{2m}` (`m` even, `m ≠ 0`). -/
private noncomputable def cycloDecomp {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0)
    (u : ringR (2 * m)) : ringR m × ringR m :=
  (ringR_two_mul_existsUnique hm2 hm0 u.2).choose

private theorem cycloDecomp_spec {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) (u : ringR (2 * m)) :
    (u : ℂ) = ((cycloDecomp hm2 hm0 u).1 : ℂ) +
      ((cycloDecomp hm2 hm0 u).2 : ℂ) * zeta (2 * m) :=
  (ringR_two_mul_existsUnique hm2 hm0 u.2).choose_spec.1

private theorem cycloDecomp_unique {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) (u : ringR (2 * m))
    (a b : ringR m) (h : (u : ℂ) = (a : ℂ) + (b : ℂ) * zeta (2 * m)) :
    cycloDecomp hm2 hm0 u = (a, b) :=
  ((ringR_two_mul_existsUnique hm2 hm0 u.2).choose_spec.2 (a, b) h).symm

/-- The scalar ring homomorphism `φ_m : ℛ_{2m} →+* M_2(ℛ_m)` sending `a + b ζ_{2m}` to
`[[a, b], [b ζ_m, a]]` for even `m ≥ 2`. -/
noncomputable def cycloScalarHom {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) :
    ringR (2 * m) →+* Matrix (Fin 2) (Fin 2) (ringR m) :=
  let zm : ringR m := ⟨zeta m, zeta_mem_ringR m⟩
  let toMat (u : ringR (2 * m)) : Matrix (Fin 2) (Fin 2) (ringR m) :=
    Matrix.of fun i j =>
      match i, j with
      | 0, 0 => (cycloDecomp hm2 hm0 u).1
      | 0, 1 => (cycloDecomp hm2 hm0 u).2
      | 1, 0 => (cycloDecomp hm2 hm0 u).2 * zm
      | 1, 1 => (cycloDecomp hm2 hm0 u).1
  { toFun := toMat
    map_one' := by
      have hd : cycloDecomp hm2 hm0 1 = (1, 0) := cycloDecomp_unique hm2 hm0 1 1 0 (by simp)
      ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, hd]
    map_zero' := by
      have hd : cycloDecomp hm2 hm0 0 = (0, 0) := cycloDecomp_unique hm2 hm0 0 0 0 (by simp)
      ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, hd]
    map_add' := fun u v => by
      have hd : cycloDecomp hm2 hm0 (u + v) =
          ((cycloDecomp hm2 hm0 u).1 + (cycloDecomp hm2 hm0 v).1,
           (cycloDecomp hm2 hm0 u).2 + (cycloDecomp hm2 hm0 v).2) := by
        apply cycloDecomp_unique
        have hu := cycloDecomp_spec hm2 hm0 u
        have hv := cycloDecomp_spec hm2 hm0 v
        change (u : ℂ) + (v : ℂ) =
          (((cycloDecomp hm2 hm0 u).1 : ℂ) + ((cycloDecomp hm2 hm0 v).1 : ℂ)) +
          (((cycloDecomp hm2 hm0 u).2 : ℂ) + ((cycloDecomp hm2 hm0 v).2 : ℂ)) * zeta (2 * m)
        rw [hu, hv]; ring
      ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, hd, add_mul]
    map_mul' := fun u v => by
      have hd : cycloDecomp hm2 hm0 (u * v) =
          ((cycloDecomp hm2 hm0 u).1 * (cycloDecomp hm2 hm0 v).1 +
            (cycloDecomp hm2 hm0 u).2 * (cycloDecomp hm2 hm0 v).2 * zm,
           (cycloDecomp hm2 hm0 u).1 * (cycloDecomp hm2 hm0 v).2 +
            (cycloDecomp hm2 hm0 u).2 * (cycloDecomp hm2 hm0 v).1) := by
        apply cycloDecomp_unique
        have hu := cycloDecomp_spec hm2 hm0 u
        have hv := cycloDecomp_spec hm2 hm0 v
        change (u : ℂ) * (v : ℂ) =
          (((cycloDecomp hm2 hm0 u).1 : ℂ) * ((cycloDecomp hm2 hm0 v).1 : ℂ) +
            ((cycloDecomp hm2 hm0 u).2 : ℂ) * ((cycloDecomp hm2 hm0 v).2 : ℂ) * zeta m) +
          (((cycloDecomp hm2 hm0 u).1 : ℂ) * ((cycloDecomp hm2 hm0 v).2 : ℂ) +
            ((cycloDecomp hm2 hm0 u).2 : ℂ) * ((cycloDecomp hm2 hm0 v).1 : ℂ)) * zeta (2 * m)
        rw [hu, hv, ← zeta_two_mul_sq m]
        ring
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toMat, hd, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }

/-- Explicit formula for `cycloScalarHom` on `a + b * ζ_{2m}` (`a, b ∈ ℛ_m`). -/
theorem cycloScalarHom_apply_add_mul {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0)
    (a b : ringR m) :
    cycloScalarHom hm2 hm0
        ⟨(a : ℂ) + (b : ℂ) * zeta (2 * m),
          add_mem (ringR_le_of_dvd (dvd_mul_left m 2) (mul_ne_zero (by norm_num) hm0) a.2)
            (mul_mem (ringR_le_of_dvd (dvd_mul_left m 2) (mul_ne_zero (by norm_num) hm0) b.2)
              (zeta_mem_ringR (2 * m)))⟩ =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => b * ⟨zeta m, zeta_mem_ringR m⟩
        | 1, 1 => a := by
  have huniq : cycloDecomp hm2 hm0
      ⟨(a : ℂ) + (b : ℂ) * zeta (2 * m),
        add_mem (ringR_le_of_dvd (dvd_mul_left m 2) (mul_ne_zero (by norm_num) hm0) a.2)
          (mul_mem (ringR_le_of_dvd (dvd_mul_left m 2) (mul_ne_zero (by norm_num) hm0) b.2)
            (zeta_mem_ringR (2 * m)))⟩ = (a, b) :=
    cycloDecomp_unique hm2 hm0 _ a b rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cycloScalarHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
      huniq]

/-- Complex-valued scalar map extending `cycloScalarHom` to all of `ℂ` (defaulting to `0` off
`ℛ_{2m}`). -/
noncomputable def cycloScalarMat {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) (u : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact if hu : u ∈ ringR (2 * m) then
    (cycloScalarHom hm2 hm0 ⟨u, hu⟩).map Subtype.val
  else 0

/-- Entrywise matrix lifting `M_d(ℛ_{2m}) → M_{2d}(ℛ_m)` (Equation `eq:phik`). -/
noncomputable def cycloLiftMat {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((M.map (cycloScalarMat hm2 hm0)).comp (Fin d) (Fin d) (Fin 2) (Fin 2) ℂ)

/-- Decomposition formula: if `M = A + B * ζ_{2m}` with `A, B ∈ M_d(ℛ_m)`, then
`cycloLiftMat hm2 hm0 M = reindex (A ⊗ₖ 1 + B ⊗ₖ companionMat m)`. -/
theorem cycloLiftMat_eq_kronecker {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ i j, M i j ∈ ringR (2 * m)) :
    ∃ A B : Matrix (Fin d) (Fin d) ℂ,
      (∀ i j, A i j ∈ ringR m) ∧ (∀ i j, B i j ∈ ringR m) ∧
      M = A + zeta (2 * m) • B ∧
      cycloLiftMat hm2 hm0 M =
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + B ⊗ₖ companionMat m) := by
  let p (i j : Fin d) : ringR m × ringR m :=
    (ringR_two_mul_existsUnique hm2 hm0 (hM i j)).choose
  have hp : ∀ i j, M i j = ((p i j).1 : ℂ) + ((p i j).2 : ℂ) * zeta (2 * m) :=
    fun i j => (ringR_two_mul_existsUnique hm2 hm0 (hM i j)).choose_spec.1
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => ((p i j).1 : ℂ)
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => ((p i j).2 : ℂ)
  refine ⟨A, B, fun i j => (p i j).1.2, fun i j => (p i j).2.2, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A, B, Matrix.of_apply]
    rw [hp i j, mul_comm]
  · ext idx₁ idx₂
    rcases hq₁ : finProdFinEquiv.symm idx₁ with ⟨i₁, r₁⟩
    rcases hq₂ : finProdFinEquiv.symm idx₂ with ⟨i₂, r₂⟩
    have hMat : cycloScalarHom hm2 hm0 ⟨M i₁ i₂, hM i₁ i₂⟩ =
        Matrix.of fun r s =>
          match r, s with
          | 0, 0 => (p i₁ i₂).1
          | 0, 1 => (p i₁ i₂).2
          | 1, 0 => (p i₁ i₂).2 * ⟨zeta m, zeta_mem_ringR m⟩
          | 1, 1 => (p i₁ i₂).1 := by
      have heq : (⟨M i₁ i₂, hM i₁ i₂⟩ : ringR (2 * m)) =
          ⟨((p i₁ i₂).1 : ℂ) + ((p i₁ i₂).2 : ℂ) * zeta (2 * m),
            add_mem (ringR_le_of_dvd (dvd_mul_left m 2) (mul_ne_zero (by norm_num) hm0)
              (p i₁ i₂).1.2)
              (mul_mem (ringR_le_of_dvd (dvd_mul_left m 2) (mul_ne_zero (by norm_num) hm0)
                (p i₁ i₂).2.2) (zeta_mem_ringR (2 * m)))⟩ := Subtype.ext (hp i₁ i₂)
      rw [heq]
      exact cycloScalarHom_apply_add_mul hm2 hm0 (p i₁ i₂).1 (p i₁ i₂).2
    simp only [cycloLiftMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.comp_apply,
      Matrix.map_apply, hq₁, hq₂, cycloScalarMat, hM, ↓reduceDIte, hMat, Matrix.add_apply,
      Matrix.kroneckerMap_apply, A, B, Matrix.of_apply]
    fin_cases r₁ <;> fin_cases r₂ <;> simp [companionMat]

/-- `cycloScalarHom` commutes with complex conjugation / conjugate transpose. -/
theorem cycloScalarMat_star {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0)
    {u : ℂ} (hu : u ∈ ringR (2 * m)) :
    cycloScalarMat hm2 hm0 (star u) = (cycloScalarMat hm2 hm0 u)ᴴ := by
  have h2m : 2 * m ≠ 0 := mul_ne_zero (by norm_num) hm0
  have hsu : star u ∈ ringR (2 * m) := star_mem_ringR h2m hu
  rcases (ringR_two_mul_existsUnique hm2 hm0 hu).exists with ⟨⟨a, b⟩, hab⟩
  let a' : ringR m := ⟨star (a : ℂ), star_mem_ringR hm0 a.2⟩
  let b' : ringR m :=
    ⟨star (b : ℂ) * star (zeta m),
      mul_mem (star_mem_ringR hm0 b.2) (star_mem_ringR hm0 (zeta_mem_ringR m))⟩
  have hstar_eq : star u = (a' : ℂ) + (b' : ℂ) * zeta (2 * m) := by
    rw [hab, star_add, star_mul]
    have hinv : star (zeta (2 * m)) = star (zeta m) * zeta (2 * m) := by
      rw [conj_zeta_eq_inv h2m, conj_zeta_eq_inv hm0, ← zeta_two_mul_sq m]
      have hz : zeta (2 * m) ≠ 0 := zeta_ne_zero (2 * m)
      field_simp [hz]
    rw [hinv]
    change star (a : ℂ) + star (zeta m) * zeta (2 * m) * star (b : ℂ) =
      star (a : ℂ) + star (b : ℂ) * star (zeta m) * zeta (2 * m)
    ring
  have h1 : cycloScalarMat hm2 hm0 u = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => (a : ℂ)
      | 0, 1 => (b : ℂ)
      | 1, 0 => (b : ℂ) * zeta m
      | 1, 1 => (a : ℂ) := by
    simp only [cycloScalarMat, hu, ↓reduceDIte]
    have heq : (⟨u, hu⟩ : ringR (2 * m)) =
        ⟨(a : ℂ) + (b : ℂ) * zeta (2 * m), by rw [← hab]; exact hu⟩ := Subtype.ext hab
    rw [heq, cycloScalarHom_apply_add_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : cycloScalarMat hm2 hm0 (star u) = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => (a' : ℂ)
      | 0, 1 => (b' : ℂ)
      | 1, 0 => (b' : ℂ) * zeta m
      | 1, 1 => (a' : ℂ) := by
    simp only [cycloScalarMat, hsu, ↓reduceDIte]
    have heq : (⟨star u, hsu⟩ : ringR (2 * m)) =
        ⟨(a' : ℂ) + (b' : ℂ) * zeta (2 * m), by rw [← hstar_eq]; exact hsu⟩ := Subtype.ext hstar_eq
    rw [heq, cycloScalarHom_apply_add_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1, h2]
  have hzm : (starRingEnd ℂ) (zeta m) * zeta m = 1 := by
    rw [← RCLike.star_def, conj_zeta_eq_inv hm0, inv_mul_cancel₀ (zeta_ne_zero m)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a', b', Matrix.conjTranspose_apply, star_mul, mul_assoc, hzm]
  ring

/-- `cycloLiftMat` is multiplicative on matrices over `ℛ_{2m}`. -/
theorem cycloLiftMat_mul {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) {d : ℕ}
    {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, M i j ∈ ringR (2 * m)) (hN : ∀ i j, N i j ∈ ringR (2 * m)) :
    cycloLiftMat hm2 hm0 (M * N) = cycloLiftMat hm2 hm0 M * cycloLiftMat hm2 hm0 N := by
  have hMN : ∀ i j, (M * N) i j ∈ ringR (2 * m) := fun i j => by
    rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)
  ext idx₁ idx₂
  simp only [cycloLiftMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fintype.sum_equiv finProdFinEquiv.symm
    (fun k => ((M.map (cycloScalarMat hm2 hm0)).comp (Fin d) (Fin d) (Fin 2) (Fin 2) ℂ)
        (finProdFinEquiv.symm idx₁) (finProdFinEquiv.symm k) *
      ((N.map (cycloScalarMat hm2 hm0)).comp (Fin d) (Fin d) (Fin 2) (Fin 2) ℂ)
        (finProdFinEquiv.symm k) (finProdFinEquiv.symm idx₂))
    (fun k => ((M.map (cycloScalarMat hm2 hm0)).comp (Fin d) (Fin d) (Fin 2) (Fin 2) ℂ)
        (finProdFinEquiv.symm idx₁) k *
      ((N.map (cycloScalarMat hm2 hm0)).comp (Fin d) (Fin d) (Fin 2) (Fin 2) ℂ)
        k (finProdFinEquiv.symm idx₂))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.comp_apply, Matrix.map_apply, cycloScalarMat, hM, hN, hMN, ↓reduceDIte]
  have hsum : (⟨(M * N) (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1,
      hMN _ _⟩ : ringR (2 * m)) =
      ∑ k : Fin d, (⟨M (finProdFinEquiv.symm idx₁).1 k, hM _ k⟩ : ringR (2 * m)) *
        ⟨N k (finProdFinEquiv.symm idx₂).1, hN k _⟩ := by
    apply Subtype.ext
    simp [Matrix.mul_apply]
  rw [hsum, map_sum]
  simp only [map_mul, Matrix.sum_apply, Matrix.mul_apply]
  push_cast
  rfl

/-- `cycloLiftMat` maps `1` to `1`. -/
theorem cycloLiftMat_one {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) (d : ℕ) :
    cycloLiftMat hm2 hm0 (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext idx₁ idx₂
  rcases hq₁ : finProdFinEquiv.symm idx₁ with ⟨i₁, r₁⟩
  rcases hq₂ : finProdFinEquiv.symm idx₂ with ⟨i₂, r₂⟩
  simp only [cycloLiftMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.comp_apply,
    Matrix.map_apply, hq₁, hq₂, Matrix.one_apply]
  by_cases h1 : i₁ = i₂
  · have hmem1 : (1 : ℂ) ∈ ringR (2 * m) := one_mem _
    simp only [h1, ↓reduceIte, cycloScalarMat, hmem1, ↓reduceDIte]
    have hone : (⟨1, hmem1⟩ : ringR (2 * m)) = 1 := rfl
    rw [hone, map_one]
    have hiff : idx₁ = idx₂ ↔ r₁ = r₂ := by
      constructor
      · intro h; subst h; rw [hq₁] at hq₂; exact congrArg Prod.snd hq₂
      · intro h2
        apply finProdFinEquiv.symm.injective
        rw [hq₁, hq₂, h1, h2]
    rw [if_congr hiff rfl rfl]
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> rfl
  · have hmem0 : (0 : ℂ) ∈ ringR (2 * m) := zero_mem _
    simp only [h1, ↓reduceIte, cycloScalarMat, hmem0, ↓reduceDIte]
    have hzero : (⟨0, hmem0⟩ : ringR (2 * m)) = 0 := rfl
    rw [hzero, map_zero]
    have hne : idx₁ ≠ idx₂ := fun h => by subst h; rw [hq₁] at hq₂; exact h1 (congrArg Prod.fst hq₂)
    simp [hne]

/-- `cycloLiftMat` commutes with conjugate transpose on matrices over `ℛ_{2m}`. -/
theorem cycloLiftMat_conjTranspose {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : ∀ i j, M i j ∈ ringR (2 * m)) :
    cycloLiftMat hm2 hm0 Mᴴ = (cycloLiftMat hm2 hm0 M)ᴴ := by
  ext idx₁ idx₂
  simp only [cycloLiftMat, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.comp_apply, Matrix.map_apply]
  have hst := congrFun (congrFun (cycloScalarMat_star hm2 hm0 (hM (finProdFinEquiv.symm idx₂).1
    (finProdFinEquiv.symm idx₁).1)) (finProdFinEquiv.symm idx₁).2) (finProdFinEquiv.symm idx₂).2
  simpa [Matrix.conjTranspose_apply] using hst

/-- General `2`-dimensional catalytic embedding `U(ℛ_{2m}) → U(ℛ_m)` for any even `m ≥ 2`. -/
noncomputable def cycloCatalytic {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) :
    CatalyticEmbedding 2 (unitaryMatrices (ringR (2 * m))) (unitaryMatrices (ringR m)) where
  toFun := cycloLiftMat hm2 hm0
  catalyst := cycloCatalyst m
  catalyst_unit := cycloCatalyst_isUnitVec hm0
  maps_mem {d} U hU := by
    rcases hU with ⟨hU_unit, hU_mem⟩
    have h2m : 2 * m ≠ 0 := mul_ne_zero (by norm_num) hm0
    have hUstar_mem : ∀ i j, Uᴴ i j ∈ ringR (2 * m) := fun i j => by
      simpa [Matrix.conjTranspose_apply] using star_mem_ringR h2m (hU_mem j i)
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      rw [star_eq_conjTranspose, ← cycloLiftMat_conjTranspose hm2 hm0 hU_mem,
        ← cycloLiftMat_mul hm2 hm0 hU_mem hUstar_mem]
      have hmul : U * Uᴴ = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU_unit)
      rw [hmul, cycloLiftMat_one]
    · intro idx₁ idx₂
      simp only [cycloLiftMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.comp_apply,
        Matrix.map_apply, cycloScalarMat, hU_mem, ↓reduceDIte]
      exact (cycloScalarHom hm2 hm0 ⟨U (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1,
        hU_mem _ _⟩ (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2).2
  catalytic_eq {d} U hU u := by
    rcases cycloLiftMat_eq_kronecker hm2 hm0 U hU.2 with ⟨A, B, _, _, hM, hLift⟩
    have hreindex_add : ∀ X Y : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ,
        Matrix.reindex finProdFinEquiv finProdFinEquiv (X + Y) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv X +
        Matrix.reindex finProdFinEquiv finProdFinEquiv Y := fun _ _ => rfl
    rw [hLift, hreindex_add, Matrix.add_mulVec, reindex_kronecker_mulVec_vecKron,
      reindex_kronecker_mulVec_vecKron, Matrix.one_mulVec, companionMat_mulVec_cycloCatalyst]
    ext idx
    simp only [Pi.add_apply, vecKron, Pi.smul_apply, smul_eq_mul, hM, Matrix.add_mulVec,
      Matrix.smul_mulVec]
    ring

/-! ### Section 5 specific embeddings: `(φ_k, c_k)` and `(ψ_k, d_k)` -/

/-- Helper: `2 ∣ 2 ^ (k - 1)` for `k ≥ 2`. -/
theorem two_dvd_two_pow_pred {k : ℕ} (hk : 2 ≤ k) : 2 ∣ 2 ^ (k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  exact dvd_pow_self 2 (by omega)

/-- Helper: `2 * 2 ^ (k - 1) = 2 ^ k` for `k ≥ 2`. -/
theorem two_mul_two_pow_pred {k : ℕ} (hk : 2 ≤ k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
  have : k = (k - 1) + 1 := by omega
  conv_rhs => rw [this, pow_succ']

/-- Helper: `2 ∣ 3 * 2 ^ (k - 1)` for `k ≥ 2`. -/
theorem two_dvd_three_mul_two_pow_pred {k : ℕ} (hk : 2 ≤ k) : 2 ∣ 3 * 2 ^ (k - 1) :=
  dvd_mul_of_dvd_right (two_dvd_two_pow_pred hk) 3

/-- Helper: `2 * (3 * 2 ^ (k - 1)) = 3 * 2 ^ k` for `k ≥ 2`. -/
private theorem two_mul_three_mul_two_pow_pred {k : ℕ} (hk : 2 ≤ k) :
    2 * (3 * 2 ^ (k - 1)) = 3 * 2 ^ k := by
  rw [← mul_assoc, mul_comm 2 3, mul_assoc, two_mul_two_pow_pred hk]

/-- The matrix `Λ_k = [[0, 1], [ζ_{2^{k-1}}, 0]]` (Section 5, line 626). -/
noncomputable def LambdaK (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  companionMat (2 ^ (k - 1))

/-- The catalyst vector `c_k = (1/√2)[1, ζ_{2^k}]ᵀ` (Section 5, line 633). -/
noncomputable def catalystC (k : ℕ) : Fin 2 → ℂ :=
  fun i => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta (2 ^ k)

/-- The embedding map `φ_k : M_d(ℛ_{2^k}) → M_{2d}(ℛ_{2^{k-1}})` for `k ≥ 2` (`eq:phik`). -/
noncomputable def phiK (k : ℕ) (hk : 2 ≤ k) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ :=
  cycloLiftMat (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num)) M

/-- Section 5, Proposition `prop:cyclocatemb1`: for `k ≥ 2`, `(φ_k, c_k)` is a `2`-dimensional
catalytic embedding from `U(ℛ_{2^k})` to `U(ℛ_{2^{k-1}})`. -/
noncomputable def prop_cyclocatemb1 (k : ℕ) (hk : 2 ≤ k) :
    CatalyticEmbedding 2 (unitaryMatrices (ringR (2 ^ k)))
      (unitaryMatrices (ringR (2 ^ (k - 1)))) := by
  have heq : 2 * 2 ^ (k - 1) = 2 ^ k := two_mul_two_pow_pred hk
  have hc : cycloCatalyst (2 ^ (k - 1)) = catalystC k := by
    ext i; simp [cycloCatalyst, catalystC, heq]
  exact
    { toFun := phiK k hk
      catalyst := catalystC k
      catalyst_unit := hc ▸ (cycloCatalytic (two_dvd_two_pow_pred hk)
        (pow_ne_zero _ (by norm_num))).catalyst_unit
      maps_mem := fun hU =>
        (cycloCatalytic (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num))).maps_mem
          (heq.symm ▸ hU)
      catalytic_eq := fun hU u => by
        rw [← hc]
        exact (cycloCatalytic (two_dvd_two_pow_pred hk)
          (pow_ne_zero _ (by norm_num))).catalytic_eq (heq.symm ▸ hU) u }

/-- The underlying matrix map of `prop_cyclocatemb1 k hk` is `phiK k hk`. -/
theorem prop_cyclocatemb1_toFun (k : ℕ) (hk : 2 ≤ k) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) :
    (prop_cyclocatemb1 k hk).toFun M = phiK k hk M := by rfl

/-- The catalyst vector of `prop_cyclocatemb1 k hk` is `catalystC k`. -/
theorem prop_cyclocatemb1_catalyst (k : ℕ) (hk : 2 ≤ k) (i : Fin 2) :
    (prop_cyclocatemb1 k hk).catalyst i =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta (2 ^ k) := by rfl

/-- Section 5, Corollary `cor:detblock16`: for `k ≥ 2` and `U ∈ U_n(ℛ_{2^k})`,
`det_{ℛ_{2^{k-1}}}(φ_k(U)) = det_{ℛ_{2^{k-1}}}(φ_k(det_{ℛ_{2^k}}(U)))`. -/
theorem cor_detblock16 {k n : ℕ} (hk : 2 ≤ k) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryMatrices (ringR (2 ^ k)) n) :
    (phiK k hk U).det =
      (cycloScalarMat (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num)) U.det).det := by
  have heq : 2 * 2 ^ (k - 1) = 2 ^ k := two_mul_two_pow_pred hk
  have hU_mem : ∀ i j, U i j ∈ ringR (2 * 2 ^ (k - 1)) := fun i j => heq.symm ▸ hU.2 i j
  let Usub : Matrix (Fin n) (Fin n) (ringR (2 * 2 ^ (k - 1))) :=
    Matrix.of fun i j => ⟨U i j, hU_mem i j⟩
  have hdet_sub : (Usub.det : ℂ) = U.det := by
    have hmap : Usub.map (ringR (2 * 2 ^ (k - 1))).subtype = U := by
      ext i j; rfl
    exact (RingHom.map_det (ringR (2 * 2 ^ (k - 1))).subtype Usub).trans
      (congrArg Matrix.det hmap)
  have hdet_mem : U.det ∈ ringR (2 * 2 ^ (k - 1)) := hdet_sub ▸ Usub.det.2
  have hphi_sub := cor_detrel_fin (cycloScalarHom (two_dvd_two_pow_pred hk)
    (pow_ne_zero _ (by norm_num))) Usub
  have hmap_lhs := congrArg (ringR (2 ^ (k - 1))).subtype hphi_sub
  rw [RingHom.map_det, RingHom.map_det] at hmap_lhs
  have hL : (Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((Usub.map (cycloScalarHom (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num)))).comp
        (Fin n) (Fin n) (Fin 2) (Fin 2) (ringR (2 ^ (k - 1))))).map
        (ringR (2 ^ (k - 1))).subtype = phiK k hk U := by
    ext idx₁ idx₂
    simp [phiK, cycloLiftMat, cycloScalarMat, Usub, hU_mem]
  have hR : ((cycloScalarHom (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num))) Usub.det).map
      (ringR (2 ^ (k - 1))).subtype =
      cycloScalarMat (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num)) U.det := by
    have hEqSub : Usub.det = ⟨U.det, hdet_mem⟩ := Subtype.ext hdet_sub
    ext i j
    simp [cycloScalarMat, hdet_mem, hEqSub]
  change ((Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((Usub.map (cycloScalarHom (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num)))).comp
        (Fin n) (Fin n) (Fin 2) (Fin 2) (ringR (2 ^ (k - 1))))).map
        (ringR (2 ^ (k - 1))).subtype).det =
    (((cycloScalarHom (two_dvd_two_pow_pred hk) (pow_ne_zero _ (by norm_num))) Usub.det).map
      (ringR (2 ^ (k - 1))).subtype).det at hmap_lhs
  rw [hL, hR] at hmap_lhs
  exact hmap_lhs

/-- `phiK k hk` applied to `1` has determinant `1`, and `cycloScalarMat ... 1` is `1`. -/
theorem cycloScalarMat_one {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0) :
    cycloScalarMat hm2 hm0 1 = 1 := by
  have h1 : (1 : ℂ) ∈ ringR (2 * m) := one_mem _
  simp only [cycloScalarMat, h1, ↓reduceDIte]
  have hone : (⟨1, h1⟩ : ringR (2 * m)) = 1 := rfl
  rw [hone, map_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The matrix `Γ_k = [[0, 1], [ζ_{3·2^{k-1}}, 0]]` (Section 5, line 721). -/
noncomputable def GammaK (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  companionMat (3 * 2 ^ (k - 1))

/-- The catalyst vector `d_k = (1/√2)[1, ζ_{3·2^k}]ᵀ` (Section 5, line 728). -/
noncomputable def catalystD (k : ℕ) : Fin 2 → ℂ :=
  fun i => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta (3 * 2 ^ k)

/-- The embedding map `ψ_k : M_d(ℛ_{3·2^k}) → M_{2d}(ℛ_{3·2^{k-1}})` for `k ≥ 2` (line 736). -/
noncomputable def psiK (k : ℕ) (hk : 2 ≤ k) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ :=
  cycloLiftMat (two_dvd_three_mul_two_pow_pred hk)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) M

/-- Section 5, Proposition `prop:cyclocatemb2`: for `k ≥ 2`, `(ψ_k, d_k)` is a `2`-dimensional
catalytic embedding from `U(ℛ_{3·2^k})` to `U(ℛ_{3·2^{k-1}})`. -/
noncomputable def prop_cyclocatemb2 (k : ℕ) (hk : 2 ≤ k) :
    CatalyticEmbedding 2 (unitaryMatrices (ringR (3 * 2 ^ k)))
      (unitaryMatrices (ringR (3 * 2 ^ (k - 1)))) := by
  have heq : 2 * (3 * 2 ^ (k - 1)) = 3 * 2 ^ k := two_mul_three_mul_two_pow_pred hk
  have hc : cycloCatalyst (3 * 2 ^ (k - 1)) = catalystD k := by
    ext i; simp [cycloCatalyst, catalystD, heq]
  have hne : 3 * 2 ^ (k - 1) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  exact
    { toFun := psiK k hk
      catalyst := catalystD k
      catalyst_unit := hc ▸ (cycloCatalytic (two_dvd_three_mul_two_pow_pred hk) hne).catalyst_unit
      maps_mem := fun hU =>
        (cycloCatalytic (two_dvd_three_mul_two_pow_pred hk) hne).maps_mem (heq.symm ▸ hU)
      catalytic_eq := fun hU u => by
        rw [← hc]
        exact (cycloCatalytic (two_dvd_three_mul_two_pow_pred hk) hne).catalytic_eq
          (heq.symm ▸ hU) u }

/-- The catalyst vector of `prop_cyclocatemb2 k hk` is `catalystD k`. -/
theorem prop_cyclocatemb2_catalyst (k : ℕ) (hk : 2 ≤ k) (i : Fin 2) :
    (prop_cyclocatemb2 k hk).catalyst i =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta (3 * 2 ^ k) := by rfl

end Papers.arxiv_2508_14674

end
