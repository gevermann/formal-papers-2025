module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.BarnesWallMinimal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fidelity Amplification and Lattice Approximations for `|H⟩^{⊗ n}`

This module formalizes Section 5 (`main.tex:688-783`) and the corresponding theorems and
corollaries from Section 1 (`main.tex:242-257`):
- `ketBra` and `relError`: relative error `Tr[(I - |ψ⟩⟨ψ|)|ψ'⟩⟨ψ'|] / Tr[|ψ⟩⟨ψ||ψ'⟩⟨ψ'|]`
  (`main.tex:695-700`), equal to `(1 - F(ψ, ψ')) / F(ψ, ψ')` for unit states.
- `obs_clifford_preserves_relError`: Clifford invariance of relative error, exact rank, and
  approximate rank (`main.tex:703-705`).
- `lem_fid_amp`: single-step fidelity amplification halving relative error while at most doubling
  stabilizer rank (`main.tex:707-709`).
- `thm_error_amp`: iterated fidelity amplification achieving rank `≤ 2 α k` and relative error
  `≤ ε / α` (`main.tex:244-246, 736-738`).
- `cor_decomp_compose` and `cor_bravyi_gosset_recovery`: composition of approximate decompositions
  and recovery of the `O(2^{0.23 n})`-rank approximate decomposition for `|H⟩^{⊗ n}`
  (`main.tex:252-256, 741-750`).
- `evenHadamardMask_mapsTo_barnesWallLattice`, `evenHadamardIter_avg_norm_sq`, and
  `lem_lattice_approx_ketHPow`: Section 5.1 even-Hadamard Barnes–Wall lattice approximations with
  exact expected squared norm formula and `O(2^{0.23 n})` constant-relative-error lattice vector
  approximations (`main.tex:752-783`).
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset

private theorem sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← e.sum_comp, Fintype.sum_bool, add_comm]
  rfl

private def singleEmb {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩

/-! ### Relative Error and Trace Representation (`main.tex:695-705`) -/

/-- The rank-1 outer product `|u⟩⟨v|` as a matrix on `Fin n → Bool`. -/
noncomputable def ketBra {n : ℕ} (u v : Qubits n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ u.ofLp x * star (v.ofLp y)

theorem trace_ketBra_mul_ketBra {n : ℕ} (ψ ψ' : Qubits n) :
    (ketBra ψ ψ * ketBra ψ' ψ').trace = (pureFidelity ψ ψ' : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, ketBra, Matrix.of_apply]
  have hfac : (∑ x, ∑ y, ψ.ofLp x * star (ψ.ofLp y) * (ψ'.ofLp y * star (ψ'.ofLp x))) =
      (∑ x, star (ψ'.ofLp x) * ψ.ofLp x) * (∑ y, star (ψ.ofLp y) * ψ'.ofLp y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfac]
  have h1 : (∑ y, star (ψ.ofLp y) * ψ'.ofLp y) = inner ℂ ψ ψ' := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun y _ ↦ mul_comm (star (ψ.ofLp y)) (ψ'.ofLp y)
  have h2 : (∑ x, star (ψ'.ofLp x) * ψ.ofLp x) = star (inner ℂ ψ ψ') := by
    rw [Complex.star_def, inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ mul_comm (star (ψ'.ofLp x)) (ψ.ofLp x)
  rw [h1, h2, Complex.star_def, Complex.conj_mul', pureFidelity_eq, Complex.ofReal_pow]

theorem trace_one_sub_ketBra_mul_ketBra {n : ℕ} (ψ ψ' : Qubits n) :
    ((1 - ketBra ψ ψ) * ketBra ψ' ψ').trace = ((‖ψ'‖ ^ 2 - pureFidelity ψ ψ' : ℝ) : ℂ) := by
  rw [sub_mul, one_mul, Matrix.trace_sub, trace_ketBra_mul_ketBra]
  have htr : (ketBra ψ' ψ').trace = ((‖ψ'‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.diag, ketBra, Matrix.of_apply, Complex.star_def, Complex.mul_conj',
      Complex.ofReal_pow]
  rw [htr, Complex.ofReal_sub]

/-- Relative error of `|ψ'⟩` with respect to pure state `|ψ⟩` (`main.tex:695-700`):
`Tr[(I - |ψ⟩⟨ψ|)|ψ'⟩⟨ψ'|] / Tr[|ψ⟩⟨ψ||ψ'⟩⟨ψ'|] = (‖ψ'‖² - |⟨ψ|ψ'⟩|²) / |⟨ψ|ψ'⟩|²`. -/
noncomputable def relError {n : ℕ} (ψ ψ' : Qubits n) : ℝ :=
  (‖ψ'‖ ^ 2 - pureFidelity ψ ψ') / pureFidelity ψ ψ'

theorem relError_eq_trace {n : ℕ} (ψ ψ' : Qubits n) :
    (relError ψ ψ' : ℂ) =
      ((1 - ketBra ψ ψ) * ketBra ψ' ψ').trace / (ketBra ψ ψ * ketBra ψ' ψ').trace := by
  rw [relError, trace_one_sub_ketBra_mul_ketBra, trace_ketBra_mul_ketBra, Complex.ofReal_div]

theorem relError_eq_one_sub_fidelity_div {n : ℕ} {ψ ψ' : Qubits n} (hψ' : ‖ψ'‖ = 1) :
    relError ψ ψ' = (1 - pureFidelity ψ ψ') / pureFidelity ψ ψ' := by
  rw [relError, hψ', one_pow]

theorem relError_nonneg {n : ℕ} {ψ ψ' : Qubits n} (hψ : ‖ψ‖ = 1) :
    0 ≤ relError ψ ψ' := by
  rw [relError]
  have hle : pureFidelity ψ ψ' ≤ ‖ψ'‖ ^ 2 := by
    rw [pureFidelity_eq]
    calc ‖inner ℂ ψ ψ'‖ ^ 2 ≤ (‖ψ‖ * ‖ψ'‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ψ ψ') 2
      _ = ‖ψ'‖ ^ 2 := by rw [hψ, one_mul]
  exact div_nonneg (sub_nonneg.mpr hle) (pureFidelity_nonneg ψ ψ')

theorem relError_smul_right {n : ℕ} {ψ ψ' : Qubits n} {c : ℂ} (hc : c ≠ 0) :
    relError ψ (c • ψ') = relError ψ ψ' := by
  rw [relError, relError, norm_smul, mul_pow, pureFidelity_eq, pureFidelity_eq, inner_smul_right,
    norm_mul, mul_pow, ← mul_sub]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  exact mul_div_mul_left _ _ hc2

theorem relError_unitaryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ ψ' : Qubits n) :
    relError (unitaryEquiv U ψ) (unitaryEquiv U ψ') = relError ψ ψ' := by
  simp only [relError, pureFidelity_eq, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_map]

/-- Observation (`main.tex:703-705`): any Clifford operator preserves both stabilizer rank and
relative error (as well as approximate stabilizer rank for unit states). -/
theorem obs_clifford_preserves_relError {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (ψ' : Qubits n) {δ : ℝ} (hδ : 0 ≤ δ) :
    stabilizerRank (unitaryEquiv C ψ') = stabilizerRank ψ' ∧
      relError (unitaryEquiv C ψ) (unitaryEquiv C ψ') = relError ψ ψ' ∧
      approxStabilizerRank δ (unitaryEquiv C ψ) = approxStabilizerRank δ ψ := by
  refine ⟨stabilizerRank_clifford hC ψ', relError_unitaryEquiv C ψ ψ', ?_⟩
  have hle (D : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hD : D ∈ cliffordGroup n)
      {u : Qubits n} (hu : ‖u‖ = 1) :
      approxStabilizerRank δ (unitaryEquiv D u) ≤ approxStabilizerRank δ u := by
    obtain ⟨σ, hσ, hrk, hdist⟩ := exists_witness_of_approxStabilizerRank hδ hu
    have h1 : approxStabilizerRank δ (unitaryEquiv D u) ≤ stabilizerRank (unitaryEquiv D σ) := by
      refine approxStabilizerRank_le_of_witness (by rwa [(unitaryEquiv D).norm_map]) ?_
      rwa [← map_sub, (unitaryEquiv D).norm_map]
    rwa [stabilizerRank_clifford hD, hrk] at h1
  refine le_antisymm (hle C hC hψ) ?_
  have h2 := hle C⁻¹ ((cliffordGroup n).inv_mem hC) (by rwa [(unitaryEquiv C).norm_map])
  rwa [← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one] at h2

theorem tensorPower_ketHPow (m n : ℕ) :
    tensorPower (ketHPow m) n = ketHPow (m * n) := by
  ext x
  rw [tensorPower_apply, ketHPow_eq_tensorPow1, ketHPow_eq_tensorPow1]
  simp only [tensorPow1_apply]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type_right]

theorem relError_tensorPower {m : ℕ} {ψ ψ' : Qubits m} (hψ' : ‖ψ'‖ = 1)
    (hinner : inner ℂ ψ ψ' ≠ 0) (n : ℕ) :
    relError (tensorPower ψ n) (tensorPower ψ' n) = (1 + relError ψ ψ') ^ n - 1 := by
  have hFne : pureFidelity ψ ψ' ≠ 0 := by
    rw [pureFidelity_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hinner)
  have h1 : 1 + relError ψ ψ' = (pureFidelity ψ ψ')⁻¹ := by
    rw [relError_eq_one_sub_fidelity_div hψ']
    field_simp [hFne]
    ring
  have hfid_pow : pureFidelity (tensorPower ψ n) (tensorPower ψ' n) = pureFidelity ψ ψ' ^ n := by
    rw [pureFidelity_eq, pureFidelity_eq, inner_tensorPower, norm_pow, ← pow_mul, mul_comm n 2,
      pow_mul]
  have hFn_ne : pureFidelity ψ ψ' ^ n ≠ 0 := pow_ne_zero n hFne
  rw [relError_eq_one_sub_fidelity_div (by rw [norm_tensorPower, hψ', one_pow]), hfid_pow, h1,
    inv_pow]
  field_simp [hFn_ne]

/-! ### The `{|H⟩, |H^⊥⟩}^{⊗ n}` Basis and Hadamard Mask Unitaries -/

/-- Single-qubit basis element: `false ↦ |H⟩`, `true ↦ |H^⊥⟩`. -/
noncomputable def ketHBasisBit (b : Bool) : Qubits 1 :=
  if b then ketHPerp else ketH

/-- Product orthonormal basis `{|H⟩, |H^⊥⟩}^{⊗ n}` of `Qubits n`. -/
noncomputable def ketHBasis (n : ℕ) (x : Fin n → Bool) : Qubits n :=
  WithLp.toLp 2 fun y ↦ ∏ i : Fin n, (ketHBasisBit (x i)).ofLp (fun _ ↦ y i)

theorem ketHBasis_false (n : ℕ) : ketHBasis n (fun _ ↦ false) = ketHPow n := by
  ext y
  rw [ketHPow_eq_tensorPow1, tensorPow1_apply]
  rfl

private theorem orthonormal_ketHBasis (n : ℕ) : Orthonormal ℂ (ketHBasis n) := by
  rw [orthonormal_iff_ite]
  intro x z
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hprod : (∑ y : Fin n → Bool,
      (ketHBasis n z).ofLp y * star ((ketHBasis n x).ofLp y)) =
      ∏ i : Fin n, inner ℂ (ketHBasisBit (x i)) (ketHBasisBit (z i)) := by
    have hterm (y : Fin n → Bool) :
        (ketHBasis n z).ofLp y * star ((ketHBasis n x).ofLp y) =
          ∏ i : Fin n, (ketHBasisBit (z i)).ofLp (fun _ ↦ y i) *
            star ((ketHBasisBit (x i)).ofLp (fun _ ↦ y i)) := by
      simp only [ketHBasis, WithLp.ofLp_toLp]
      change (∏ i, _) * (starRingEnd ℂ) (∏ i, _) = _
      rw [map_prod, ← Finset.prod_mul_distrib]
      rfl
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    rw [(Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
      (ketHBasisBit (z i)).ofLp (fun _ ↦ b) *
        star ((ketHBasisBit (x i)).ofLp (fun _ ↦ b))).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin1_bool]
    simp [add_comm]
  change (∑ y : Fin n → Bool, (ketHBasis n z).ofLp y * star ((ketHBasis n x).ofLp y)) = _
  rw [hprod]
  by_cases hxz : x = z
  · subst hxz
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases x i <;> simp [ketHBasisBit, inner_self_eq_norm_sq_to_K, norm_ketH, norm_ketHPerp]
  · rw [ite_eq_right hxz]
    have hex : ∃ i : Fin n, x i ≠ z i := by
      by_contra h; push Not at h; exact hxz (funext h)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hxi : x i <;> cases hzi : z i
    · exact absurd (hxi.trans hzi.symm) hi
    · simp [ketHBasisBit, inner_ketH_ketHPerp]
    · dsimp only [ketHBasisBit]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← inner_conj_symm, inner_ketH_ketHPerp, map_zero]
    · exact absurd (hxi.trans hzi.symm) hi

/-- Tensor product of `H` on qubits in `S` and `I` off `S` (`main.tex:723, 756`). -/
noncomputable def hadamardMask (n : ℕ) (S : Finset (Fin n)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  S.val.toList.foldr (fun j U ↦ place (singleEmb j) gateH * U) 1

private theorem hadamardMask_mem_cliffordGroup {n : ℕ} (S : Finset (Fin n)) :
    hadamardMask n S ∈ cliffordGroup n := by
  unfold hadamardMask
  induction S.val.toList with
  | nil => exact (cliffordGroup n).one_mem
  | cons j l ih =>
    exact (cliffordGroup n).mul_mem (place_gateH_mem_cliffordGroup _) ih

private theorem place_gateH_ketHBasis {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    unitaryEquiv (place (singleEmb j) gateH) (ketHBasis n x) =
      (if x j then (-1 : ℂ) else 1) • ketHBasis n x := by
  ext y
  rw [unitaryEquiv_place_gateH, PiLp.smul_apply, smul_eq_mul]
  have hsj : singleEmb j 0 = j := rfl
  rw [hsj]
  let rest : ℂ := ∏ i ∈ Finset.univ.erase j, (ketHBasisBit (x i)).ofLp (fun _ ↦ y i)
  have hsplit (b : Bool) :
      (ketHBasis n x).ofLp (Function.update y j b) =
        (ketHBasisBit (x j)).ofLp (fun _ ↦ b) * rest := by
    simp only [ketHBasis, WithLp.ofLp_toLp,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hy_split : (ketHBasis n x).ofLp y = (ketHBasisBit (x j)).ofLp (fun _ ↦ y j) * rest := by
    simpa [Function.update_eq_self] using hsplit (y j)
  rw [hsplit false, hsplit true, hy_split]
  have h1q : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((ketHBasisBit (x j)).ofLp (fun _ ↦ false) +
        (if y j then (-1 : ℂ) else 1) * (ketHBasisBit (x j)).ofLp (fun _ ↦ true)) =
      (if x j then (-1 : ℂ) else 1) * (ketHBasisBit (x j)).ofLp (fun _ ↦ y j) := by
    have hH := congrArg (fun q : Qubits 1 ↦ q.ofLp (fun _ ↦ y j))
      (show unitaryEquiv gateH (ketHBasisBit (x j)) =
          (if x j then (-1 : ℂ) else 1) • ketHBasisBit (x j) by
        cases x j
        · simp [ketHBasisBit, gateH_ketH]
        · simp [ketHBasisBit, gateH_ketHPerp])
    rw [unitaryEquiv_apply, mulVec, dotProduct, sum_fin1_bool, PiLp.smul_apply, smul_eq_mul] at hH
    rw [← hH]
    cases hyj : y j <;> simp [gateH_apply] <;> ring
  linear_combination rest * h1q

private theorem hadamardMask_ketHBasis {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    unitaryEquiv (hadamardMask n S) (ketHBasis n x) =
      (∏ j ∈ S, if x j then (-1 : ℂ) else 1) • ketHBasis n x := by
  have hprod : (∏ j ∈ S, if x j then (-1 : ℂ) else 1) =
      (S.val.toList.map fun j ↦ if x j then (-1 : ℂ) else 1).prod := by
    conv_lhs =>
      rw [Finset.prod_eq_multiset_prod, ← Multiset.coe_toList S.val, Multiset.map_coe,
        Multiset.prod_coe]
  rw [hprod]
  unfold hadamardMask
  induction S.val.toList with
  | nil => simp [unitaryEquiv_one]
  | cons j l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [unitaryEquiv_mul, ih, map_smul, place_gateH_ketHBasis, smul_smul, mul_comm]

private theorem hadamardMask_ketHPow {n : ℕ} (S : Finset (Fin n)) :
    unitaryEquiv (hadamardMask n S) (ketHPow n) = ketHPow n := by
  rw [← ketHBasis_false, hadamardMask_ketHBasis]
  simp

private theorem parseval_ketHBasis {n : ℕ} (φ : Qubits n) :
    ‖φ‖ ^ 2 = ∑ x : Fin n → Bool, ‖inner ℂ (ketHBasis n x) φ‖ ^ 2 := by
  have hon := orthonormal_ketHBasis n
  have hli : LinearIndependent ℂ (ketHBasis n) := hon.linearIndependent
  let v : Module.Basis (Fin n → Bool) ℂ (Qubits n) :=
    Module.Basis.mk hli (by
      have hcard : Module.finrank ℂ (Qubits n) = Fintype.card (Fin n → Bool) := by
        rw [finrank_euclideanSpace]
      exact (hli.span_eq_top_of_card_eq_finrank hcard.symm).ge)
  have hv_eq : (v : (Fin n → Bool) → Qubits n) = ketHBasis n :=
    funext fun x ↦ Module.Basis.mk_apply hli _ x
  let b : OrthonormalBasis (Fin n → Bool) ℂ (Qubits n) :=
    v.toOrthonormalBasis (by rwa [hv_eq])
  have h := b.sum_sq_norm_inner_right φ
  have hb_eq : (b : (Fin n → Bool) → Qubits n) = ketHBasis n := by
    dsimp only [b]; rw [Module.Basis.coe_toOrthonormalBasis, hv_eq]
  simpa [hb_eq] using h.symm

private theorem sign_sum_eq_zero {n : ℕ} {x : Fin n → Bool} (hx : x ≠ fun _ ↦ false) :
    ∑ S : Finset (Fin n), (∏ j ∈ S, if x j then (-1 : ℝ) else 1) = 0 := by
  have hex : ∃ j : Fin n, x j = true := by
    by_contra h; push Not at h
    exact hx (funext fun j ↦ Bool.eq_false_iff.mpr (h j))
  rcases hex with ⟨j₀, hj₀⟩
  let f : Finset (Fin n) → Finset (Fin n) := fun S ↦ symmDiff S {j₀}
  have hf_inv : Function.Involutive f := fun S ↦ by
    simp [f, symmDiff_symmDiff_cancel_right]
  have hf_sign : ∀ S : Finset (Fin n),
      (∏ j ∈ f S, if x j then (-1 : ℝ) else 1) =
        -(∏ j ∈ S, if x j then (-1 : ℝ) else 1) := by
    intro S
    by_cases hj : j₀ ∈ S
    · have hfeq : f S = S.erase j₀ := by
        ext a
        simp only [f, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases ha : a = j₀
        · subst ha; simp [hj]
        · simp [ha]
      rw [hfeq, ← Finset.mul_prod_erase S _ hj, hj₀]
      simp
    · have hfeq : f S = insert j₀ S := by
        ext a
        simp only [f, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases ha : a = j₀
        · subst ha; simp [hj]
        · simp [ha]
      rw [hfeq, Finset.prod_insert hj, hj₀]
      simp
  have hsum : (∑ S : Finset (Fin n), ∏ j ∈ S, if x j then (-1 : ℝ) else 1) =
      ∑ S : Finset (Fin n), ∏ j ∈ f S, if x j then (-1 : ℝ) else 1 :=
    (Equiv.sum_comp (hf_inv.toPerm f) _).symm
  have hneg : (∑ S : Finset (Fin n), ∏ j ∈ f S, if x j then (-1 : ℝ) else 1) =
      -(∑ S : Finset (Fin n), ∏ j ∈ S, if x j then (-1 : ℝ) else 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ hf_sign S
  linarith

/-! ### Single-Step and Iterated Fidelity Amplification (`main.tex:707-750`) -/

/-- Lemma `lem_fid_amp` (`main.tex:707-709`): any rank-`k` decomposition of `|H⟩^{⊗ n}` with
relative error `≤ ε` yields a rank-`≤ 2k` decomposition with relative error `≤ ε / 2`. -/
theorem lem_fid_amp {n k : ℕ} {ε : ℝ} {ψ' : Qubits n}
    (hinner : inner ℂ (ketHPow n) ψ' ≠ 0) (hrank : stabilizerRank ψ' ≤ k)
    (herr : relError (ketHPow n) ψ' ≤ ε) :
    ∃ ψ'' : Qubits n, inner ℂ (ketHPow n) ψ'' ≠ 0 ∧
      stabilizerRank ψ'' ≤ 2 * k ∧ relError (ketHPow n) ψ'' ≤ ε / 2 := by
  let c : ℂ := (inner ℂ (ketHPow n) ψ')⁻¹
  have hc : c ≠ 0 := inv_ne_zero hinner
  let ψ₁ : Qubits n := c • ψ'
  have hψ₁_inner : inner ℂ (ketHPow n) ψ₁ = 1 := by
    rw [inner_smul_right, inv_mul_cancel₀ hinner]
  have hψ₁_rank : stabilizerRank ψ₁ ≤ k := by
    rwa [stabilizerRank_smul hc]
  let φ : Qubits n := ψ₁ - ketHPow n
  have hφ_orth : inner ℂ (ketHPow n) φ = 0 := by
    rw [inner_sub_right, hψ₁_inner, inner_self_eq_norm_sq_to_K, norm_ketHPow]
    simp
  have hφ_norm_sq : ‖φ‖ ^ 2 = relError (ketHPow n) ψ' := by
    have hrel1 : relError (ketHPow n) ψ₁ = relError (ketHPow n) ψ' :=
      relError_smul_right hc
    rw [← hrel1, relError, pureFidelity_eq, hψ₁_inner, norm_one, one_pow, div_one]
    have hpyth : ‖ψ₁‖ ^ 2 = ‖ketHPow n‖ ^ 2 + ‖φ‖ ^ 2 := by
      have heq : ψ₁ = ketHPow n + φ := by simp [φ]
      rw [heq]
      have h := norm_add_sq (𝕜 := ℂ) (ketHPow n) φ
      simpa [hφ_orth] using h
    rw [hpyth, norm_ketHPow, one_pow]
    ring
  let avg (S : Finset (Fin n)) : Qubits n :=
    ((2 : ℂ)⁻¹) • (ψ₁ + unitaryEquiv (hadamardMask n S) ψ₁)
  let errVec (S : Finset (Fin n)) : Qubits n :=
    ((2 : ℂ)⁻¹) • (φ + unitaryEquiv (hadamardMask n S) φ)
  have havg_eq (S : Finset (Fin n)) : avg S = ketHPow n + errVec S := by
    have hψ₁_split : ψ₁ = ketHPow n + φ := by simp [φ]
    dsimp only [avg, errVec]
    rw [hψ₁_split, map_add, hadamardMask_ketHPow]
    module
  have herrVec_orth (S : Finset (Fin n)) : inner ℂ (ketHPow n) (errVec S) = 0 := by
    dsimp only [errVec]
    rw [inner_smul_right, inner_add_right, hφ_orth, zero_add]
    have h2 : inner ℂ (ketHPow n) (unitaryEquiv (hadamardMask n S) φ) = 0 := by
      have hfix := hadamardMask_ketHPow S
      calc inner ℂ (ketHPow n) (unitaryEquiv (hadamardMask n S) φ)
          = inner ℂ (unitaryEquiv (hadamardMask n S) (ketHPow n))
              (unitaryEquiv (hadamardMask n S) φ) := by rw [hfix]
        _ = inner ℂ (ketHPow n) φ := LinearIsometryEquiv.inner_map_map _ _ _
        _ = 0 := hφ_orth
    rw [h2, mul_zero]
  have havg_inner (S : Finset (Fin n)) : inner ℂ (ketHPow n) (avg S) = 1 := by
    rw [havg_eq, inner_add_right, herrVec_orth, add_zero, inner_self_eq_norm_sq_to_K, norm_ketHPow]
    simp
  have havg_rel (S : Finset (Fin n)) : relError (ketHPow n) (avg S) = ‖errVec S‖ ^ 2 := by
    rw [relError, pureFidelity_eq, havg_inner, norm_one, one_pow, div_one, havg_eq]
    have h := norm_add_sq (𝕜 := ℂ) (ketHPow n) (errVec S)
    have hpyth : ‖ketHPow n + errVec S‖ ^ 2 = 1 + ‖errVec S‖ ^ 2 := by
      simpa [herrVec_orth, norm_ketHPow] using h
    linarith
  have havg_rank (S : Finset (Fin n)) : stabilizerRank (avg S) ≤ 2 * k := by
    dsimp only [avg]
    rw [stabilizerRank_smul (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))]
    calc stabilizerRank (ψ₁ + unitaryEquiv (hadamardMask n S) ψ₁)
        ≤ stabilizerRank ψ₁ + stabilizerRank (unitaryEquiv (hadamardMask n S) ψ₁) :=
          stabilizerRank_add_le _ _
      _ = stabilizerRank ψ₁ + stabilizerRank ψ₁ := by
          rw [stabilizerRank_clifford (hadamardMask_mem_cliffordGroup S)]
      _ ≤ 2 * k := by omega
  have herr_sum : ∑ S : Finset (Fin n), ‖errVec S‖ ^ 2 =
      ((Fintype.card (Finset (Fin n)) : ℝ) / 2) * ‖φ‖ ^ 2 := by
    have hpt (S : Finset (Fin n)) (x : Fin n → Bool) :
        ‖inner ℂ (ketHBasis n x) (errVec S)‖ ^ 2 =
          ((1 + ∏ j ∈ S, if x j then (-1 : ℝ) else 1) / 2) *
            ‖inner ℂ (ketHBasis n x) φ‖ ^ 2 := by
      let σ : ℝ := ∏ j ∈ S, if x j then (-1 : ℝ) else 1
      have hσ_sq : σ ^ 2 = 1 := by
        dsimp only [σ]
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun j _ ↦ by cases x j <;> norm_num
      have hinner_H : inner ℂ (ketHBasis n x) (unitaryEquiv (hadamardMask n S) φ) =
          (σ : ℂ) * inner ℂ (ketHBasis n x) φ := by
        have hself : unitaryEquiv (hadamardMask n S)⁻¹ (ketHBasis n x) =
            (σ : ℂ) • ketHBasis n x := by
          have h1 := hadamardMask_ketHBasis S x
          have hσc : (∏ j ∈ S, if x j then (-1 : ℂ) else 1) = (σ : ℂ) := by
            dsimp only [σ]; push_cast
            refine Finset.prod_congr rfl fun j _ ↦ by cases x j <;> simp
          rw [hσc] at h1
          have h2 := congrArg (unitaryEquiv (hadamardMask n S)⁻¹) h1
          rw [← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one, map_smul] at h2
          have hσ_ne : (σ : ℂ) ≠ 0 := by
            intro h0; have : σ = 0 := Complex.ofReal_eq_zero.mp h0
            rw [this] at hσ_sq; norm_num at hσ_sq
          have h3 := congrArg (fun q : Qubits n ↦ (σ : ℂ) • q) h2.symm
          rw [smul_smul, ← Complex.ofReal_mul, ← sq, hσ_sq, Complex.ofReal_one, one_smul] at h3
          exact h3
        calc inner ℂ (ketHBasis n x) (unitaryEquiv (hadamardMask n S) φ)
            = inner ℂ (unitaryEquiv (hadamardMask n S)⁻¹ (ketHBasis n x))
                (unitaryEquiv (hadamardMask n S)⁻¹ (unitaryEquiv (hadamardMask n S) φ)) :=
              (LinearIsometryEquiv.inner_map_map _ _ _).symm
          _ = inner ℂ ((σ : ℂ) • ketHBasis n x) φ := by
              rw [hself, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]
          _ = (σ : ℂ) * inner ℂ (ketHBasis n x) φ := by
              rw [inner_smul_left, Complex.conj_ofReal]
      have hcalc : inner ℂ (ketHBasis n x) (errVec S) =
          (((1 + σ) / 2 : ℝ) : ℂ) * inner ℂ (ketHBasis n x) φ := by
        dsimp only [errVec]
        rw [inner_smul_right, inner_add_right, hinner_H]
        push_cast; ring
      rw [hcalc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      congr 1
      nlinarith [hσ_sq]
    calc ∑ S : Finset (Fin n), ‖errVec S‖ ^ 2
        = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, ‖inner ℂ (ketHBasis n x) (errVec S)‖ ^ 2 :=
          Finset.sum_congr rfl fun S _ ↦ parseval_ketHBasis (errVec S)
      _ = ∑ x : Fin n → Bool, ∑ S : Finset (Fin n), ‖inner ℂ (ketHBasis n x) (errVec S)‖ ^ 2 :=
          Finset.sum_comm
      _ = ∑ x : Fin n → Bool, ((Fintype.card (Finset (Fin n)) : ℝ) / 2) *
            ‖inner ℂ (ketHBasis n x) φ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x = fun _ ↦ false
          · subst hx
            have h0 : inner ℂ (ketHBasis n (fun _ ↦ false)) φ = 0 := by
              rw [ketHBasis_false]; exact hφ_orth
            simp [hpt, h0]
          · simp_rw [hpt, ← Finset.sum_mul]
            congr 1
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one, sign_sum_eq_zero hx, add_zero]
      _ = ((Fintype.card (Finset (Fin n)) : ℝ) / 2) * ‖φ‖ ^ 2 := by
          rw [← Finset.mul_sum, parseval_ketHBasis]
  have hex : ∃ S : Finset (Fin n), ‖errVec S‖ ^ 2 ≤ ‖φ‖ ^ 2 / 2 := by
    by_contra h
    push Not at h
    have hlt : ∑ _S : Finset (Fin n), (‖φ‖ ^ 2 / 2) < ∑ S : Finset (Fin n), ‖errVec S‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun S _ ↦ h S
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, herr_sum] at hlt
    linarith
  rcases hex with ⟨S, hS⟩
  refine ⟨avg S, by rw [havg_inner]; exact one_ne_zero, havg_rank S, ?_⟩
  rw [havg_rel]
  linarith [hS, herr, hφ_norm_sq]

private theorem lem_fid_amp_iter {n k : ℕ} {ε : ℝ} {ψ' : Qubits n}
    (hinner : inner ℂ (ketHPow n) ψ' ≠ 0) (hrank : stabilizerRank ψ' ≤ k)
    (herr : relError (ketHPow n) ψ' ≤ ε) (t : ℕ) :
    ∃ ψ'' : Qubits n, inner ℂ (ketHPow n) ψ'' ≠ 0 ∧
      stabilizerRank ψ'' ≤ 2 ^ t * k ∧ relError (ketHPow n) ψ'' ≤ ε / (2 : ℝ) ^ t := by
  induction t generalizing k ε ψ' with
  | zero =>
    refine ⟨ψ', hinner, by simpa using hrank, by simpa using herr⟩
  | succ t ih =>
    obtain ⟨ψ₁, h1_in, h1_rk, h1_err⟩ := lem_fid_amp hinner hrank herr
    obtain ⟨ψ₂, h2_in, h2_rk, h2_err⟩ := ih h1_in h1_rk h1_err
    refine ⟨ψ₂, h2_in, ?_, ?_⟩
    · calc stabilizerRank ψ₂ ≤ 2 ^ t * (2 * k) := h2_rk
        _ = 2 ^ (t + 1) * k := by ring
    · calc relError (ketHPow n) ψ₂ ≤ (ε / 2) / (2 : ℝ) ^ t := h2_err
        _ = ε / (2 : ℝ) ^ (t + 1) := by rw [div_div, pow_succ']

/-- Theorem `thm_error_amp` (`main.tex:244-246, 736-738`): given a rank-`k` stabilizer
decomposition of `|H⟩^{⊗ n}` with relative error `≤ ε`, for any amplification factor `α ≥ 1`
there exists a stabilizer decomposition with rank `≤ 2 α k` and relative error `≤ ε / α`. -/
theorem thm_error_amp {n k : ℕ} {ε α : ℝ} {ψ' : Qubits n}
    (hα : 1 ≤ α) (hinner : inner ℂ (ketHPow n) ψ' ≠ 0)
    (hrank : stabilizerRank ψ' ≤ k) (herr : relError (ketHPow n) ψ' ≤ ε) :
    ∃ ψ'' : Qubits n, inner ℂ (ketHPow n) ψ'' ≠ 0 ∧
      (stabilizerRank ψ'' : ℝ) ≤ 2 * α * k ∧ relError (ketHPow n) ψ'' ≤ ε / α := by
  have hα_pos : 0 < α := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 α := Real.logb_nonneg (by norm_num) hα
  let t : ℕ := Nat.floor (Real.logb 2 α) + 1
  have ht_gt : Real.logb 2 α < (t : ℝ) := by
    dsimp only [t]; push_cast; exact Nat.lt_floor_add_one _
  have ht_le : (t : ℝ) ≤ Real.logb 2 α + 1 := by
    dsimp only [t]; push_cast
    linarith [Nat.floor_le hlog_nonneg]
  have h2t_ge : α ≤ (2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast]
    calc α = (2 : ℝ) ^ (Real.logb 2 α) := (Real.rpow_logb (by norm_num) (by norm_num) hα_pos).symm
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_gt.le
  have h2t_le : (2 : ℝ) ^ t ≤ 2 * α := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (t : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 α + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
      _ = (2 : ℝ) ^ (Real.logb 2 α) * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = 2 * α := by rw [Real.rpow_logb (by norm_num) (by norm_num) hα_pos, mul_comm]
  obtain ⟨ψ'', h_in, h_rk, h_err⟩ := lem_fid_amp_iter hinner hrank herr t
  have hε_nonneg : 0 ≤ ε := (relError_nonneg (norm_ketHPow n)).trans herr
  refine ⟨ψ'', h_in, ?_, ?_⟩
  · calc (stabilizerRank ψ'' : ℝ) ≤ ((2 ^ t * k : ℕ) : ℝ) := Nat.cast_le.mpr h_rk
      _ = (2 : ℝ) ^ t * (k : ℝ) := by push_cast; ring
      _ ≤ (2 * α) * (k : ℝ) := mul_le_mul_of_nonneg_right h2t_le (Nat.cast_nonneg k)
      _ = 2 * α * (k : ℝ) := by ring
  · exact h_err.trans (div_le_div_of_nonneg_left hε_nonneg hα_pos h2t_ge)

/-- Corollary `cor_decomp_compose` (`main.tex:252-254, 741-743`): composing a `δ`-relative-error
rank-`k` stabilizer decomposition of `|H⟩^{⊗ m}` `n` times and applying fidelity amplification
yields a constant-relative-error (`≤ ε₀`) stabilizer decomposition of `|H⟩^{⊗ mn}` with rank
`O((k(1+δ))^n)` (explicitly `≤ max 1 (2 / ε₀) * (k * (1 + δ))^n`). -/
theorem cor_decomp_compose {m n k : ℕ} {δ ε₀ : ℝ} {φ : Qubits m}
    (hφ : ‖φ‖ = 1) (hinner : inner ℂ (ketHPow m) φ ≠ 0)
    (hrank : stabilizerRank φ ≤ k) (hδ : relError (ketHPow m) φ ≤ δ) (hε₀ : 0 < ε₀) :
    ∃ ψ : Qubits (m * n), inner ℂ (ketHPow (m * n)) ψ ≠ 0 ∧
      relError (ketHPow (m * n)) ψ ≤ ε₀ ∧
      (stabilizerRank ψ : ℝ) ≤ max 1 (2 / ε₀) * ((k : ℝ) * (1 + δ)) ^ n := by
  have hδ_nonneg : 0 ≤ δ := (relError_nonneg (norm_ketHPow m)).trans hδ
  have h1δ_ge1 : 1 ≤ 1 + δ := by linarith
  let φn : Qubits (m * n) := tensorPower φ n
  have hφn_inner : inner ℂ (ketHPow (m * n)) φn ≠ 0 := by
    rw [← tensorPower_ketHPow, inner_tensorPower]
    exact pow_ne_zero n hinner
  have hφn_rank : stabilizerRank φn ≤ k ^ n :=
    (stabilizerRank_tensorPower_le φ n).trans (Nat.pow_le_pow_left hrank n)
  have hφn_err : relError (ketHPow (m * n)) φn ≤ (1 + δ) ^ n - 1 := by
    rw [← tensorPower_ketHPow, relError_tensorPower hφ hinner n]
    have h1 : 1 + relError (ketHPow m) φ ≤ 1 + δ := by linarith
    have h2 : (1 + relError (ketHPow m) φ) ^ n ≤ (1 + δ) ^ n :=
      pow_le_pow_left₀ (by linarith [relError_nonneg (norm_ketHPow m) (ψ' := φ)]) h1 n
    linarith
  by_cases hsmall : ((1 + δ) ^ n - 1) / ε₀ ≤ 1
  · refine ⟨φn, hφn_inner, hφn_err.trans ((div_le_one hε₀).mp hsmall), ?_⟩
    have hkn : (k : ℝ) ^ n ≤ ((k : ℝ) * (1 + δ)) ^ n := by
      rw [mul_pow]
      exact le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg k) n) (one_le_pow₀ h1δ_ge1)
    calc (stabilizerRank φn : ℝ) ≤ ((k ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hφn_rank
      _ = (k : ℝ) ^ n := by push_cast; rfl
      _ ≤ 1 * ((k : ℝ) * (1 + δ)) ^ n := by rw [one_mul]; exact hkn
      _ ≤ max 1 (2 / ε₀) * ((k : ℝ) * (1 + δ)) ^ n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hsmall
    let α : ℝ := ((1 + δ) ^ n - 1) / ε₀
    obtain ⟨ψ, h_in, h_rk, h_err⟩ := thm_error_amp hsmall.le hφn_inner hφn_rank hφn_err
    refine ⟨ψ, h_in, ?_, ?_⟩
    · have hdiv : ((1 + δ) ^ n - 1) / α = ε₀ := by
        dsimp only [α]
        have hpos : 0 < (1 + δ) ^ n - 1 := by
          have := (one_lt_div hε₀).mp hsmall; linarith
        field_simp [hε₀.ne', hpos.ne']
      rwa [hdiv] at h_err
    · calc (stabilizerRank ψ : ℝ) ≤ 2 * α * ((k ^ n : ℕ) : ℝ) := h_rk
        _ = (2 / ε₀) * ((1 + δ) ^ n - 1) * (k : ℝ) ^ n := by
            dsimp only [α]; push_cast; ring
        _ ≤ (2 / ε₀) * (1 + δ) ^ n * (k : ℝ) ^ n := by
            have : (1 + δ) ^ n - 1 ≤ (1 + δ) ^ n := by linarith
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
            have h2_nn : (0 : ℝ) ≤ 2 / ε₀ := by positivity
            nlinarith
        _ = (2 / ε₀) * ((k : ℝ) * (1 + δ)) ^ n := by rw [mul_pow]; ring
        _ ≤ max 1 (2 / ε₀) * ((k : ℝ) * (1 + δ)) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem inv_cos_sq_pi_div_eight_lt :
    (Real.cos (Real.pi / 8) ^ 2)⁻¹ < (2 : ℝ) ^ (0.23 : ℝ) := by
  have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    have hcos := Real.cos_two_mul (Real.pi / 8)
    rw [h2, Real.cos_pi_div_four] at hcos
    linarith
  have hinv_eq : (Real.cos (Real.pi / 8) ^ 2)⁻¹ = 4 - 2 * Real.sqrt 2 := by
    rw [hcos_sq]
    have hpos : (2 + Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpos]
    nlinarith
  have hsqrt2 : (1.4142 : ℝ) < Real.sqrt 2 := by
    have hsq : (1.4142 : ℝ) ^ 2 < 2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hlt1 : (Real.cos (Real.pi / 8) ^ 2)⁻¹ < (1.1716 : ℝ) := by
    rw [hinv_eq]; linarith
  have hlt2 : (1.1716 : ℝ) < (2 : ℝ) ^ (0.23 : ℝ) := by
    have hpow : (1.1716 : ℝ) ^ 100 < (2 : ℝ) ^ 23 := by norm_num
    have h2 : ((2 : ℝ) ^ (0.23 : ℝ)) ^ 100 = (2 : ℝ) ^ 23 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h2] at hpow
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 100
    linarith
  exact hlt1.trans hlt2

/-- Applying Corollary `cor_decomp_compose` to `|0⟩` retrieves the `O(2^{0.23 n})`-rank
constant-relative-error stabilizer decomposition of `|H⟩^{⊗ n}` (`main.tex:256, 750`). -/
theorem cor_bravyi_gosset_recovery (n : ℕ) :
    ∃ ψ : Qubits n, inner ℂ (ketHPow n) ψ ≠ 0 ∧
      relError (ketHPow n) ψ ≤ 1 ∧
      (stabilizerRank ψ : ℝ) ≤ 2 * (2 : ℝ) ^ ((0.23 : ℝ) * n) := by
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hinner0 : inner ℂ (ketHPow 1) (ketZero 1) = (Real.cos (Real.pi / 8) : ℂ) := by
    rw [ketZero_eq_ket, inner_ket_right, ketHPow_eq_tensorPow1, tensorPow1_apply]
    simp [ketH_apply, Complex.conj_ofReal]
  have hinner0_ne : inner ℂ (ketHPow 1) (ketZero 1) ≠ 0 := by
    rw [hinner0]; exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hrank0 : stabilizerRank (ketZero 1) ≤ 1 := by
    rw [stabilizerRank_eq_one_of_isStabilizerState (isStabilizerState_ketZero 1)]
  let δ : ℝ := (Real.cos (Real.pi / 8) ^ 2)⁻¹ - 1
  have hrel0 : relError (ketHPow 1) (ketZero 1) = δ := by
    rw [relError_eq_one_sub_fidelity_div (norm_ketZero 1), pureFidelity_eq, hinner0,
      Complex.norm_real, Real.norm_of_nonneg hcos_pos.le]
    dsimp only [δ]
    field_simp [(sq_pos_of_pos hcos_pos).ne']
  obtain ⟨ψ₁, hin, herr, hrk⟩ :=
    cor_decomp_compose (m := 1) (n := n) (k := 1) (δ := δ) (ε₀ := 1)
      (norm_ketZero 1) hinner0_ne hrank0 hrel0.le one_pos
  have hmax : max (1 : ℝ) (2 / 1) = 2 := by norm_num
  have h1δ : 1 + δ = (Real.cos (Real.pi / 8) ^ 2)⁻¹ := by dsimp only [δ]; ring
  rw [hmax, Nat.cast_one, one_mul (1 + δ), h1δ] at hrk
  have hpow : ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n ≤ (2 : ℝ) ^ ((0.23 : ℝ) * n) := by
    calc ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n
        ≤ ((2 : ℝ) ^ (0.23 : ℝ)) ^ n :=
          pow_le_pow_left₀ (by positivity) inv_cos_sq_pi_div_eight_lt.le n
      _ = (2 : ℝ) ^ ((0.23 : ℝ) * n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hrk' : (stabilizerRank ψ₁ : ℝ) ≤ 2 * (2 : ℝ) ^ ((0.23 : ℝ) * n) := by linarith
  clear hrk
  revert ψ₁ hin herr hrk'
  rw [one_mul]
  intro ψ₁ hin herr hrk'
  exact ⟨ψ₁, hin, herr, hrk'⟩

/-! ### Section 5.1: Barnes–Wall Lattice Approximations (`main.tex:752-783`) -/

/-- Any tensor product of an even number of `H` gates and `I` gates maps `BW_n` to itself
(`main.tex:756`). -/
theorem evenHadamardMask_mapsTo_barnesWallLattice {n : ℕ} {S : Finset (Fin n)}
    (hS : Even S.card) {v : Qubits n} (hv : v ∈ barnesWallLattice n) :
    unitaryEquiv (hadamardMask n S) v ∈ barnesWallLattice n := by
  have hH_eq : ∀ j : Fin n,
      (place (singleEmb j) gateH : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (((1 + Complex.I) / (Real.sqrt 2 : ℂ)) : ℂ) •
          (place (singleEmb j) gateHTilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    intro j
    ext y x
    rw [place_apply, Matrix.smul_apply, smul_eq_mul, place_apply]
    split_ifs with h
    · rw [gateH_apply, gateHTilde_apply]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      rw [Complex.ofReal_inv]
      change (if y j && x j then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹ =
        (1 + Complex.I) / (Real.sqrt 2 : ℂ) *
          ((if y j && x j then (-1 : ℂ) else 1) * (1 + Complex.I)⁻¹)
      cases y j <;> cases x j <;> simp <;> field_simp [one_add_I_ne_zero, hsq2]
    · simp
  have hmul : ∀ l : List (Fin n),
      ∃ U ∈ bwCliffordGroup n,
        ((l.foldr (fun j M ↦ place (singleEmb j) gateH * M) 1 :
            Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          (((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ l.length) • (U : Matrix _ _ ℂ) := by
    intro l
    induction l with
    | nil =>
      refine ⟨1, (bwCliffordGroup n).one_mem, ?_⟩
      simp
    | cons j l ih =>
      rcases ih with ⟨U, hU, hUeq⟩
      refine ⟨place (singleEmb j) gateHTilde * U,
        (bwCliffordGroup n).mul_mem (place_gateHTilde_mem_bwCliffordGroup _) hU, ?_⟩
      simp only [List.foldr_cons, List.length_cons, Submonoid.coe_mul, hH_eq j, hUeq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_comm]
  rcases hmul S.val.toList with ⟨U, hU, hUeq⟩
  have hlen : S.val.toList.length = S.card := Multiset.length_toList S.val
  rcases hS with ⟨m, hm⟩
  have hlen2 : S.val.toList.length = 2 * m := by omega
  have hphase : (((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ S.val.toList.length) =
      ((⟨0, 1⟩ : GaussianInt) ^ m : GaussianInt) := by
    rw [hlen2, pow_mul]
    have hsq : ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ 2 = Complex.I := by
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      rw [div_pow, hsq2]
      apply Complex.ext <;> simp [sq]
    rw [hsq]
    have hI : (Complex.I : ℂ) = ((⟨0, 1⟩ : GaussianInt) : ℂ) := by
      rw [GaussianInt.toComplex_def']; simp
    rw [hI]
    clear hm hlen2
    induction m with
    | zero => simp
    | succ k ihk => rw [pow_succ, pow_succ, GaussianInt.toComplex_mul, ihk]
  have hvec : unitaryEquiv (hadamardMask n S) v =
      (((⟨0, 1⟩ : GaussianInt) ^ m : GaussianInt) : ℂ) • unitaryEquiv U v := by
    ext y
    rw [unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul, unitaryEquiv_apply]
    unfold hadamardMask
    rw [hUeq, hphase, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hvec]
  exact gaussianInt_smul_mem_barnesWallLattice _ (bwCliffordGroup_mapsTo_barnesWallLattice hU hv)

/-- Subtype of even-cardinality subsets of `Fin n`. -/
abbrev EvenSubset (n : ℕ) := { S : Finset (Fin n) // Even S.card }

/-- `T`-step randomized even-Hadamard lattice iteration starting from `|0⟩^{⊗ n}`
(`main.tex:756-783`). -/
noncomputable def evenHadamardIter {n : ℕ} :
    ∀ {T : ℕ}, (Fin T → EvenSubset n) → Qubits n
  | 0, _ => ketZero n
  | _ + 1, seq =>
      let prev := evenHadamardIter (fun i ↦ seq i.castSucc)
      prev + unitaryEquiv (hadamardMask n (seq (Fin.last _)).1) prev

/-- Every iterate of the even-Hadamard procedure lies in the Barnes–Wall lattice `BW_n`
(`main.tex:756`). -/
theorem evenHadamardIter_mem_barnesWallLattice {n T : ℕ} (seq : Fin T → EvenSubset n) :
    evenHadamardIter seq ∈ barnesWallLattice n := by
  induction T with
  | zero =>
    simpa [evenHadamardIter, ketZero_eq_ket] using ket_mem_barnesWallLattice (fun _ : Fin n ↦ false)
  | succ T ih =>
    have hprev := ih (fun i ↦ seq i.castSucc)
    exact (barnesWallLattice n).add_mem hprev
      (evenHadamardMask_mapsTo_barnesWallLattice (seq (Fin.last T)).2 hprev)

private theorem even_sign_sum_eq_zero {n : ℕ} {x : Fin n → Bool}
    (hx0 : x ≠ fun _ ↦ false) (hx1 : x ≠ fun _ ↦ true) :
    ∑ S : EvenSubset n, (∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) = 0 := by
  have hex1 : ∃ j₁ : Fin n, x j₁ = true := by
    by_contra h; push Not at h
    exact hx0 (funext fun j ↦ Bool.eq_false_iff.mpr (h j))
  have hex0 : ∃ j₂ : Fin n, x j₂ = false := by
    by_contra h; push Not at h
    refine hx1 (funext fun j ↦ ?_)
    cases hxj : x j
    · exact absurd hxj (h j)
    · rfl
  rcases hex1 with ⟨j₁, hj₁⟩
  rcases hex0 with ⟨j₂, hj₂⟩
  have hne : j₁ ≠ j₂ := fun h ↦ by rw [h, hj₂] at hj₁; simp at hj₁
  let pair : Finset (Fin n) := {j₁, j₂}
  have hpair_card : pair.card = 2 := Finset.card_pair hne
  have hsymm_even : ∀ S : Finset (Fin n), Even S.card → Even (symmDiff S pair).card := by
    intro S hS
    have hcard : (symmDiff S pair).card + 2 * (S ∩ pair).card = S.card + pair.card := by
      have hu : (symmDiff S pair).card = (S \ pair).card + (pair \ S).card :=
        Finset.card_union_of_disjoint disjoint_sdiff_sdiff
      have h1 := Finset.card_sdiff_add_card_inter S pair
      have h2 := Finset.card_sdiff_add_card_inter pair S
      rw [Finset.inter_comm] at h2
      omega
    rw [hpair_card] at hcard
    rcases hS with ⟨m, hm⟩
    refine ⟨m + 1 - (S ∩ pair).card, ?_⟩
    omega
  let f : EvenSubset n → EvenSubset n := fun S ↦ ⟨symmDiff S.1 pair, hsymm_even S.1 S.2⟩
  have hf_inv : Function.Involutive f :=
    fun S ↦ Subtype.ext (symmDiff_symmDiff_cancel_right pair S.1)
  have hf_sign : ∀ S : EvenSubset n,
      (∏ j ∈ (f S).1, if x j then (-1 : ℝ) else 1) =
        -(∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) := by
    intro S
    have hmul (A B : Finset (Fin n)) :
        (∏ j ∈ symmDiff A B, if x j then (-1 : ℝ) else 1) =
          (∏ j ∈ A, if x j then (-1 : ℝ) else 1) *
            (∏ j ∈ B, if x j then (-1 : ℝ) else 1) := by
      have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
      have hunion : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
      rw [hunion, Finset.prod_union hdisj]
      have hA : (∏ j ∈ A, if x j then (-1 : ℝ) else 1) =
          (∏ j ∈ A \ B, if x j then (-1 : ℝ) else 1) *
            (∏ j ∈ A ∩ B, if x j then (-1 : ℝ) else 1) := by
        rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
      have hB : (∏ j ∈ B, if x j then (-1 : ℝ) else 1) =
          (∏ j ∈ B \ A, if x j then (-1 : ℝ) else 1) *
            (∏ j ∈ A ∩ B, if x j then (-1 : ℝ) else 1) := by
        rw [← Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A),
          Finset.inter_comm, Finset.sdiff_union_inter]
      have hsq : (∏ j ∈ A ∩ B, if x j then (-1 : ℝ) else 1) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun j _ ↦ by cases x j <;> norm_num
      rw [hA, hB]
      calc (∏ j ∈ A \ B, if x j then (-1 : ℝ) else 1) *
              (∏ j ∈ B \ A, if x j then (-1 : ℝ) else 1)
          = (∏ j ∈ A \ B, if x j then (-1 : ℝ) else 1) *
              (∏ j ∈ B \ A, if x j then (-1 : ℝ) else 1) *
              (∏ j ∈ A ∩ B, if x j then (-1 : ℝ) else 1) ^ 2 := by rw [hsq, mul_one]
        _ = _ := by ring
    rw [hmul]
    have hpair_prod : (∏ j ∈ pair, if x j then (-1 : ℝ) else 1) = -1 := by
      simp [pair, Finset.prod_pair hne, hj₁, hj₂]
    rw [hpair_prod, mul_neg_one]
  have hsum : (∑ S : EvenSubset n, ∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) =
      ∑ S : EvenSubset n, ∏ j ∈ (f S).1, if x j then (-1 : ℝ) else 1 :=
    (Equiv.sum_comp (hf_inv.toPerm f) _).symm
  have hneg : (∑ S : EvenSubset n, ∏ j ∈ (f S).1, if x j then (-1 : ℝ) else 1) =
      -(∑ S : EvenSubset n, ∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ hf_sign S
  linarith

private theorem inner_ketHBasis_evenHadamardIter {n T : ℕ} (seq : Fin T → EvenSubset n)
    (x : Fin n → Bool) :
    inner ℂ (ketHBasis n x) (evenHadamardIter seq) =
      (∏ t : Fin T, (1 + ∏ j ∈ (seq t).1, if x j then (-1 : ℂ) else 1)) *
        inner ℂ (ketHBasis n x) (ketZero n) := by
  induction T with
  | zero => simp [evenHadamardIter]
  | succ T ih =>
    simp only [evenHadamardIter, inner_add_right]
    have hstep : inner ℂ (ketHBasis n x)
        (unitaryEquiv (hadamardMask n (seq (Fin.last T)).1)
          (evenHadamardIter (fun i ↦ seq i.castSucc))) =
        (∏ j ∈ (seq (Fin.last T)).1, if x j then (-1 : ℂ) else 1) *
          inner ℂ (ketHBasis n x) (evenHadamardIter (fun i ↦ seq i.castSucc)) := by
      let σ : ℝ := ∏ j ∈ (seq (Fin.last T)).1, if x j then (-1 : ℝ) else 1
      have hσ_sq : σ ^ 2 = 1 := by
        dsimp only [σ]; rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun j _ ↦ by cases x j <;> norm_num
      have hσc : (∏ j ∈ (seq (Fin.last T)).1, if x j then (-1 : ℂ) else 1) = (σ : ℂ) := by
        dsimp only [σ]; push_cast
        refine Finset.prod_congr rfl fun j _ ↦ by cases x j <;> simp
      have hinv : unitaryEquiv (hadamardMask n (seq (Fin.last T)).1)⁻¹ (ketHBasis n x) =
          (σ : ℂ) • ketHBasis n x := by
        have h1 := hadamardMask_ketHBasis (seq (Fin.last T)).1 x
        rw [hσc] at h1
        have h2 := congrArg (unitaryEquiv (hadamardMask n (seq (Fin.last T)).1)⁻¹) h1
        rw [← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one, map_smul] at h2
        have h3 := congrArg (fun q : Qubits n ↦ (σ : ℂ) • q) h2.symm
        rw [smul_smul, ← Complex.ofReal_mul, ← sq, hσ_sq, Complex.ofReal_one, one_smul] at h3
        exact h3
      calc inner ℂ (ketHBasis n x)
              (unitaryEquiv (hadamardMask n (seq (Fin.last T)).1)
                (evenHadamardIter (fun i ↦ seq i.castSucc)))
          = inner ℂ (unitaryEquiv (hadamardMask n (seq (Fin.last T)).1)⁻¹ (ketHBasis n x))
              (evenHadamardIter (fun i ↦ seq i.castSucc)) := by
            rw [← LinearIsometryEquiv.inner_map_map
              (unitaryEquiv (hadamardMask n (seq (Fin.last T)).1)⁻¹),
              ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]
        _ = (σ : ℂ) * inner ℂ (ketHBasis n x) (evenHadamardIter (fun i ↦ seq i.castSucc)) := by
            rw [hinv, inner_smul_left, Complex.conj_ofReal]
        _ = _ := by rw [hσc]
    rw [hstep, ih (fun i ↦ seq i.castSucc), Fin.prod_univ_castSucc]
    ring

theorem inner_ketHPow_evenHadamardIter {n T : ℕ} (seq : Fin T → EvenSubset n) :
    ‖inner ℂ (ketHPow n) (evenHadamardIter seq)‖ ^ 2 =
      (4 : ℝ) ^ T * Real.cos (Real.pi / 8) ^ (2 * n) := by
  rw [← ketHBasis_false, inner_ketHBasis_evenHadamardIter]
  have h1 :
      (∏ t : Fin T, (1 + ∏ j ∈ (seq t).1, if (fun _ : Fin n ↦ false) j then (-1 : ℂ) else 1)) =
      (2 : ℂ) ^ T := by
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have h0 : inner ℂ (ketHBasis n (fun _ ↦ false)) (ketZero n) =
      ((Real.cos (Real.pi / 8) ^ n : ℝ) : ℂ) := by
    rw [ketHBasis_false, ketZero_eq_ket, inner_ket_right, ketHPow_eq_tensorPow1, tensorPow1_apply]
    simp only [ketH_apply, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Complex.ofReal_pow]
    rw [Complex.star_def, map_pow, Complex.conj_ofReal]
  rw [h1, h0, norm_mul, mul_pow, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have h4 : ((2 : ℝ) ^ T) ^ 2 = (4 : ℝ) ^ T := by
    rw [← pow_mul, mul_comm T 2, pow_mul]; norm_num
  have hcos : |Real.cos (Real.pi / 8) ^ n| ^ 2 = Real.cos (Real.pi / 8) ^ (2 * n) := by
    rw [sq_abs, ← pow_mul, mul_comm n 2]
  rw [h4, hcos]

/-- Exact average squared norm of the `T`-step even-Hadamard Barnes–Wall lattice vector
for `n ≥ 1` (`main.tex:764-783`):
`𝔼[‖v_T‖²] = 4^T (cos^{2n}(π/8) + sin^{2n}(π/8)) + 2^T (1 - cos^{2n}(π/8) - sin^{2n}(π/8))`. -/
theorem evenHadamardIter_avg_norm_sq (n T : ℕ) (hn : 1 ≤ n) :
    (∑ seq : Fin T → EvenSubset n, ‖evenHadamardIter seq‖ ^ 2) /
        (Fintype.card (Fin T → EvenSubset n) : ℝ) =
      (4 : ℝ) ^ T * (Real.cos (Real.pi / 8) ^ (2 * n) + Real.sin (Real.pi / 8) ^ (2 * n)) +
        (2 : ℝ) ^ T *
          (1 - Real.cos (Real.pi / 8) ^ (2 * n) - Real.sin (Real.pi / 8) ^ (2 * n)) := by
  have : Nonempty (EvenSubset n) := ⟨⟨∅, by simp⟩⟩
  let M : ℝ := Fintype.card (EvenSubset n)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Fintype.card (Fin T → EvenSubset n) : ℝ) = M ^ T := by
    simp [M, Fintype.card_fin]
  rw [hcard, div_eq_iff (pow_ne_zero T hM_pos.ne')]
  have hinner_sq (seq : Fin T → EvenSubset n) (x : Fin n → Bool) :
      ‖inner ℂ (ketHBasis n x) (evenHadamardIter seq)‖ ^ 2 =
        (∏ t : Fin T, (1 + ∏ j ∈ (seq t).1, if x j then (-1 : ℝ) else 1) ^ 2) *
          ‖inner ℂ (ketHBasis n x) (ketZero n)‖ ^ 2 := by
    rw [inner_ketHBasis_evenHadamardIter, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hre : (1 + ∏ j ∈ (seq t).1, if x j then (-1 : ℂ) else 1) =
        ((1 + ∏ j ∈ (seq t).1, if x j then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ by cases x j <;> simp
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_seq (x : Fin n → Bool) :
      (∑ seq : Fin T → EvenSubset n,
          ∏ t : Fin T, (1 + ∏ j ∈ (seq t).1, if x j then (-1 : ℝ) else 1) ^ 2) =
        (if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then (4 : ℝ) ^ T else (2 : ℝ) ^ T) *
          M ^ T := by
    rw [(Fintype.prod_sum fun (_ : Fin T) (S : EvenSubset n) ↦
      (1 + ∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) ^ 2).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    split_ifs with hx
    · rw [← mul_pow]
      congr 1
      have hterm (S : EvenSubset n) :
          (1 + ∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) ^ 2 = 4 := by
        rcases hx with rfl | rfl
        · simp; norm_num
        · rcases S.2 with ⟨m, hm⟩
          have hp : (∏ _j ∈ S.1, (-1 : ℝ)) = 1 := by
            rw [Finset.prod_const, hm, ← two_mul, pow_mul]; norm_num
          simp [hp]; norm_num
      simp [hterm, M, mul_comm]
    · push Not at hx
      rw [← mul_pow]
      congr 1
      have hterm (S : EvenSubset n) :
          (1 + ∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) ^ 2 =
            2 + 2 * (∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) := by
        have hsq : (∏ j ∈ S.1, if x j then (-1 : ℝ) else 1) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun j _ ↦ by cases x j <;> norm_num
        linarith [sq (1 + ∏ j ∈ S.1, if x j then (-1 : ℝ) else 1)]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, even_sign_sum_eq_zero hx.1 hx.2, mul_zero, add_zero]
      dsimp only [M]; ring
  have h0_val : ‖inner ℂ (ketHBasis n (fun _ ↦ false)) (ketZero n)‖ ^ 2 =
      Real.cos (Real.pi / 8) ^ (2 * n) := by
    rw [ketHBasis_false, ketZero_eq_ket, inner_ket_right, ketHPow_eq_tensorPow1, tensorPow1_apply]
    simp only [ketH_apply, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
      mul_comm n 2, pow_mul, sq_abs, ← pow_mul, mul_comm 2 n]
  have h1_val : ‖inner ℂ (ketHBasis n (fun _ ↦ true)) (ketZero n)‖ ^ 2 =
      Real.sin (Real.pi / 8) ^ (2 * n) := by
    rw [ketZero_eq_ket, inner_ket_right]
    simp only [ketHBasis, ketHBasisBit, ↓reduceIte, WithLp.ofLp_toLp, ketHPerp_apply,
      Bool.false_eq_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
      mul_comm n 2, pow_mul, sq_abs, ← pow_mul, mul_comm 2 n]
  have htot : ∑ x : Fin n → Bool, ‖inner ℂ (ketHBasis n x) (ketZero n)‖ ^ 2 = 1 := by
    rw [← parseval_ketHBasis, norm_ketZero, one_pow]
  calc ∑ seq : Fin T → EvenSubset n, ‖evenHadamardIter seq‖ ^ 2
      = ∑ seq : Fin T → EvenSubset n, ∑ x : Fin n → Bool,
          ‖inner ℂ (ketHBasis n x) (evenHadamardIter seq)‖ ^ 2 :=
        Finset.sum_congr rfl fun seq _ ↦ parseval_ketHBasis _
    _ = ∑ x : Fin n → Bool, ∑ seq : Fin T → EvenSubset n,
          ‖inner ℂ (ketHBasis n x) (evenHadamardIter seq)‖ ^ 2 := Finset.sum_comm
    _ = ∑ x : Fin n → Bool,
          (if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then (4 : ℝ) ^ T else (2 : ℝ) ^ T) *
            M ^ T * ‖inner ℂ (ketHBasis n x) (ketZero n)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [hinner_sq, ← Finset.sum_mul, hsum_seq]
    _ = ((4 : ℝ) ^ T * (Real.cos (Real.pi / 8) ^ (2 * n) + Real.sin (Real.pi / 8) ^ (2 * n)) +
          (2 : ℝ) ^ T *
            (1 - Real.cos (Real.pi / 8) ^ (2 * n) - Real.sin (Real.pi / 8) ^ (2 * n))) *
          M ^ T := by
        cases n with
        | zero => omega
        | succ n =>
          have hne01 : (fun _ : Fin (n + 1) ↦ false) ≠ (fun _ : Fin (n + 1) ↦ true) := fun h ↦ by
            have := congrFun h 0; simp at this
          have hsplit : ∀ f : (Fin (n + 1) → Bool) → ℝ,
              ∑ x : Fin (n + 1) → Bool,
                (if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then (4 : ℝ) ^ T else (2 : ℝ) ^ T) *
                  M ^ T * f x =
              ((4 : ℝ) ^ T - (2 : ℝ) ^ T) * M ^ T * (f (fun _ ↦ false) + f (fun _ ↦ true)) +
                (2 : ℝ) ^ T * M ^ T * ∑ x, f x := by
            intro f
            have hite (x : Fin (n + 1) → Bool) :
                (if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then (4 : ℝ) ^ T else (2 : ℝ) ^ T) *
                  M ^ T * f x =
                (if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then
                    ((4 : ℝ) ^ T - (2 : ℝ) ^ T) * M ^ T * f x else 0) +
                  (2 : ℝ) ^ T * M ^ T * f x := by
              split_ifs <;> ring
            simp_rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            rw [← Finset.sum_filter]
            have hfilt : (Finset.univ.filter fun x : Fin (n + 1) → Bool ↦
                x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)) =
                {fun _ ↦ false, fun _ ↦ true} := by
              ext x; simp
            rw [hfilt, Finset.sum_pair hne01]
            ring
          rw [hsplit, h0_val, h1_val, htot]
          ring

/-- Lemma (`main.tex:764-766`, Section 5.1): specializing the even-Hadamard lattice amplification
to `T = ⌈n · log₂(sec²(π/8))⌉` iterations produces a Barnes–Wall lattice vector `v ∈ BW_n` with
squared length `‖v‖² ≤ 10 · 2^{0.23 n}` and constant relative error `≤ 2` with respect to
`|H⟩^{⊗ n}` (and average squared length `≤ 10 · 2^{0.23 n}`). -/
theorem lem_lattice_approx_ketHPow (n : ℕ) (hn : 1 ≤ n) :
    let T : ℕ := Nat.ceil ((n : ℝ) * Real.logb 2 (Real.cos (Real.pi / 8) ^ 2)⁻¹)
    (∑ seq : Fin T → EvenSubset n, ‖evenHadamardIter seq‖ ^ 2) /
        (Fintype.card (Fin T → EvenSubset n) : ℝ) ≤
        10 * (2 : ℝ) ^ ((0.23 : ℝ) * n) ∧
      ∃ v ∈ barnesWallLattice n, inner ℂ (ketHPow n) v ≠ 0 ∧
        ‖v‖ ^ 2 ≤ 10 * (2 : ℝ) ^ ((0.23 : ℝ) * n) ∧
        relError (ketHPow n) v ≤ 2 := by
  intro T
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsin_le_cos : Real.sin (Real.pi / 8) ≤ Real.cos (Real.pi / 8) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcos_lt1 : Real.cos (Real.pi / 8) < 1 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 8)
    have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    nlinarith [sq_pos_of_pos hsin_pos]
  have hsec_gt1 : 1 < (Real.cos (Real.pi / 8) ^ 2)⁻¹ :=
    one_lt_inv_iff₀.mpr ⟨sq_pos_of_pos hcos_pos, by nlinarith⟩
  have hlog_nonneg : 0 ≤ (n : ℝ) * Real.logb 2 (Real.cos (Real.pi / 8) ^ 2)⁻¹ :=
    mul_nonneg (Nat.cast_nonneg n) (Real.logb_nonneg (by norm_num) hsec_gt1.le)
  have hT_ge : (n : ℝ) * Real.logb 2 (Real.cos (Real.pi / 8) ^ 2)⁻¹ ≤ (T : ℝ) := by
    dsimp only [T]; exact Nat.le_ceil _
  have hT_lt : (T : ℝ) < (n : ℝ) * Real.logb 2 (Real.cos (Real.pi / 8) ^ 2)⁻¹ + 1 := by
    dsimp only [T]; exact Nat.ceil_lt_add_one hlog_nonneg
  have hbase_rpow : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Real.cos (Real.pi / 8) ^ 2)⁻¹) =
      ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
  have h2T_ge : ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n ≤ (2 : ℝ) ^ T := by
    rw [← Real.rpow_natCast (2 : ℝ) T, ← hbase_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hT_ge
  have h2T_le : (2 : ℝ) ^ T ≤ 2 * ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (T : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Real.cos (Real.pi / 8) ^ 2)⁻¹ + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hT_lt.le
      _ = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Real.cos (Real.pi / 8) ^ 2)⁻¹) * 2 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = 2 * ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n := by rw [hbase_rpow, mul_comm]
  have h2T_prod_ge : 1 ≤ (2 : ℝ) ^ T * Real.cos (Real.pi / 8) ^ (2 * n) := by
    have hmul := mul_le_mul_of_nonneg_right h2T_ge (pow_nonneg hcos_pos.le (2 * n))
    have hinv_cancel : ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n * Real.cos (Real.pi / 8) ^ (2 * n) =
        1 := by
      rw [inv_pow, pow_mul, inv_mul_cancel₀ (pow_ne_zero n (sq_pos_of_pos hcos_pos).ne')]
    rwa [hinv_cancel] at hmul
  have h2T_prod_le : (2 : ℝ) ^ T * Real.cos (Real.pi / 8) ^ (2 * n) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2T_le (pow_nonneg hcos_pos.le (2 * n))
    have hinv_cancel : 2 * ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n * Real.cos (Real.pi / 8) ^ (2 * n) =
        2 := by
      rw [mul_assoc, inv_pow, pow_mul, inv_mul_cancel₀ (pow_ne_zero n (sq_pos_of_pos hcos_pos).ne'),
        mul_one]
    rwa [hinv_cancel] at hmul
  have hsin_pow_le : Real.sin (Real.pi / 8) ^ (2 * n) ≤ Real.cos (Real.pi / 8) ^ (2 * n) :=
    pow_le_pow_left₀ hsin_nonneg hsin_le_cos (2 * n)
  have h2T_023 : (2 : ℝ) ^ T ≤ 2 * (2 : ℝ) ^ ((0.23 : ℝ) * n) := by
    calc (2 : ℝ) ^ T ≤ 2 * ((Real.cos (Real.pi / 8) ^ 2)⁻¹) ^ n := h2T_le
      _ ≤ 2 * ((2 : ℝ) ^ (0.23 : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) inv_cos_sq_pi_div_eight_lt.le n) zero_le_two
      _ = 2 * (2 : ℝ) ^ ((0.23 : ℝ) * n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h4eq : (4 : ℝ) ^ T = (2 : ℝ) ^ T * (2 : ℝ) ^ T := by
    rw [← mul_pow]; norm_num
  have havg_eq := evenHadamardIter_avg_norm_sq n T hn
  have havg_le_10 :
      (∑ seq : Fin T → EvenSubset n, ‖evenHadamardIter seq‖ ^ 2) /
          (Fintype.card (Fin T → EvenSubset n) : ℝ) ≤
        10 * (2 : ℝ) ^ ((0.23 : ℝ) * n) := by
    rw [havg_eq]
    have hterm1 : (4 : ℝ) ^ T *
        (Real.cos (Real.pi / 8) ^ (2 * n) + Real.sin (Real.pi / 8) ^ (2 * n)) ≤
        4 * (2 : ℝ) ^ T := by
      rw [h4eq]
      have hsum : Real.cos (Real.pi / 8) ^ (2 * n) + Real.sin (Real.pi / 8) ^ (2 * n) ≤
          2 * Real.cos (Real.pi / 8) ^ (2 * n) := by linarith
      have h1 : (2 : ℝ) ^ T * (2 : ℝ) ^ T *
          (Real.cos (Real.pi / 8) ^ (2 * n) + Real.sin (Real.pi / 8) ^ (2 * n)) ≤
          (2 : ℝ) ^ T * (2 * ((2 : ℝ) ^ T * Real.cos (Real.pi / 8) ^ (2 * n))) := by
        nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) T]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) T]
    have hterm2 : (2 : ℝ) ^ T *
        (1 - Real.cos (Real.pi / 8) ^ (2 * n) - Real.sin (Real.pi / 8) ^ (2 * n)) ≤
        (2 : ℝ) ^ T := by
      have hle1 : 1 - Real.cos (Real.pi / 8) ^ (2 * n) - Real.sin (Real.pi / 8) ^ (2 * n) ≤ 1 := by
        linarith [pow_nonneg hcos_pos.le (2 * n), pow_nonneg hsin_nonneg (2 * n)]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) T]
    linarith
  have : Nonempty (EvenSubset n) := ⟨⟨∅, by simp⟩⟩
  have hex : ∃ seq : Fin T → EvenSubset n,
      ‖evenHadamardIter seq‖ ^ 2 ≤
        (∑ s : Fin T → EvenSubset n, ‖evenHadamardIter s‖ ^ 2) /
          (Fintype.card (Fin T → EvenSubset n) : ℝ) := by
    by_contra h
    push Not at h
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin T → EvenSubset n) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ h s
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'] at hlt
    exact lt_irrefl _ hlt
  rcases hex with ⟨seq, hseq⟩
  refine ⟨havg_le_10, evenHadamardIter seq, evenHadamardIter_mem_barnesWallLattice seq, ?_,
    hseq.trans havg_le_10, ?_⟩
  · have hpos : 0 < ‖inner ℂ (ketHPow n) (evenHadamardIter seq)‖ ^ 2 := by
      rw [inner_ketHPow_evenHadamardIter]
      positivity
    exact norm_ne_zero_iff.mp
      (fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos)
  · rw [relError, pureFidelity_eq, inner_ketHPow_evenHadamardIter]
    have hden_pos : 0 < (4 : ℝ) ^ T * Real.cos (Real.pi / 8) ^ (2 * n) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hnum_le : ‖evenHadamardIter seq‖ ^ 2 ≤
        3 * ((4 : ℝ) ^ T * Real.cos (Real.pi / 8) ^ (2 * n)) := by
      have h1 := hseq.trans_eq havg_eq
      have h2T_le_4T : (2 : ℝ) ^ T ≤ (4 : ℝ) ^ T * Real.cos (Real.pi / 8) ^ (2 * n) := by
        rw [h4eq, mul_assoc]
        exact le_mul_of_one_le_right (pow_nonneg zero_le_two T) h2T_prod_ge
      have hle1 : 1 - Real.cos (Real.pi / 8) ^ (2 * n) - Real.sin (Real.pi / 8) ^ (2 * n) ≤ 1 := by
        linarith [pow_nonneg hcos_pos.le (2 * n), pow_nonneg hsin_nonneg (2 * n)]
      have h4_nn : (0 : ℝ) ≤ (4 : ℝ) ^ T := by positivity
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ T := by positivity
      nlinarith
    linarith

end Papers.arxiv_2503_04101

end
