module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Setty, "A Quantum Linear Systems
   Pathway for Solving Differential Equations", arXiv:2510.06837,
   https://arxiv.org/abs/2510.06837, DOI: https://doi.org/10.1088/1751-8121/ae5cef. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_06837.CarlemanBurgers
public import Papers.arxiv_2510_06837.HeatEquation
public import Papers.arxiv_2510_06837.QSVT

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Sparse Matrix Block Encoding and Coherent Permutations (`arXiv:2510.06837`, §4 & App. G)

This module formalizes Section 4.1 (`sec:tridiagonal_complex`), Section 4.2--4.3 block encodings,
Tables 1 & 2 (`table1:Burgers_operations`, `table:Common_shift`), and Appendix G
(`sec:block_encoding`, `fig:A3_Block_Encode`, `eq:right_permute_mapping`,
`eq:left_permute_mapping`) of Abhishek Setty, *A Quantum Linear Systems Pathway for Solving
Differential Equations* (`arXiv:2510.06837`), under standard Lean axioms:

- Constructive PREP/UNPREP Householder state-preparation unitaries and the general shift-delete
  block-encoding unitary `shiftDeleteBlockEncodingUnitary` (`fig:A3_Block_Encode`), proved to
  satisfy `IsBlockEncoding` (`QSVT.lean`) with exact subnormalization $\alpha = \sum_d |v_d|$ for
  arbitrary sparse matrices.
- Concrete shift-delete block encodings of:
  1. the complex tridiagonal $8 \times 8$ matrix $A^\dagger$ (`sec:tridiagonal_complex`,
     `eq:complex_matrix`);
  2. the heat-equation $8 \times 8$ matrix $A^\dagger$ (`sec:heat_equation`,
     `eq:heat_A_numerical`);
  3. the Burgers' Carleman $32 \times 32$ embedding $\mathrm{blockDiag}(L^\dagger, 1.144 I_2)$
     (`sec:Burgers_equation`, `table1:Burgers_operations`).
- Exact diagonal splitting identity and subnormalization reduction criterion
  $|a_3 - a_2| + |a_2| < |a_3| + |a_2| \iff |a_3 - a_2| < |a_3|$ (`main.tex:713`).
- Complete verification of Table 1 (`burgersTable1_assembles_blockDiag_L_transpose`,
  $\alpha = 461/125 = 3.688$) and Table 2 common power-of-two shift factorizations
  (`burgersTable2_shift_factorizations`).
- Elementary 1-bit-flip multi-controlled-X (MCX) coherent permutations `permPR`
  (`eq:right_permute_mapping`, mapping the $L_1$ control set onto even indices `***0`) and
  `permPL` (`eq:left_permute_mapping`, mapping the $D_{a_1}$ row set onto `11***`), together
  with their induced unitary operators on `EuclideanSpace ℂ`.
-/

public section

namespace Papers.arxiv_2510_06837

open scoped InnerProductSpace
open Matrix

/-! ### Constructive PREP/UNPREP & Shift-Delete Block Encoding (`fig:A3_Block_Encode`) -/

private theorem inner_basisFun_left {ι : Type*} [Fintype ι] (i : ι)
    (v : EuclideanSpace ℂ ι) :
    ⟪EuclideanSpace.basisFun ι ℂ i, v⟫_ℂ = v i := by
  rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]

private noncomputable def phaseUnitary {D : ℕ} (θ : ℂ) (hθ : ‖θ‖ = 1) :
    EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) := by
  have hθ_ne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  let L : EuclideanSpace ℂ (Fin D) →ₗ[ℂ] EuclideanSpace ℂ (Fin D) := θ • LinearMap.id
  let Linv : EuclideanSpace ℂ (Fin D) →ₗ[ℂ] EuclideanSpace ℂ (Fin D) := θ⁻¹ • LinearMap.id
  have h1 : L ∘ₗ Linv = LinearMap.id := by
    apply LinearMap.ext; intro x
    change θ • (θ⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hθ_ne, one_smul]
  have h2 : Linv ∘ₗ L = LinearMap.id := by
    apply LinearMap.ext; intro x
    change θ⁻¹ • (θ • x) = x
    rw [smul_smul, inv_mul_cancel₀ hθ_ne, one_smul]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap L Linv h1 h2
      norm_map' := fun x ↦ by simp [L, norm_smul, hθ] }

private theorem phaseUnitary_apply {D : ℕ} (θ : ℂ) (hθ : ‖θ‖ = 1)
    (x : EuclideanSpace ℂ (Fin D)) :
    phaseUnitary θ hθ x = θ • x := rfl

private noncomputable def householderRefl {D : ℕ} (h : EuclideanSpace ℂ (Fin D)) (hh : h ≠ 0) :
    EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) := by
  have hh_norm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hh_sq_ne : ((‖h‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hh_norm_pos.ne')
  have : CompleteSpace (EuclideanSpace ℂ (Fin D)) := FiniteDimensional.completeSpace ℂ _
  let R : EuclideanSpace ℂ (Fin D) →ₗ[ℂ] EuclideanSpace ℂ (Fin D) :=
    LinearMap.id - ((2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ)) •
      (LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ (Fin D)) h).comp
        (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin D)) h).toLinearMap
  have hR_apply : ∀ x, R x = x - (((2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ)) * ⟪h, x⟫_ℂ) • h := by
    intro x; simp [R, smul_smul]
  have hhh : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hR_inv : R ∘ₗ R = LinearMap.id := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hR_apply, inner_sub_right,
      inner_smul_right, hhh]
    have hcalc : (2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ) *
        (⟪h, x⟫_ℂ - (2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ) * ⟪h, x⟫_ℂ * ((‖h‖ ^ 2 : ℝ) : ℂ)) =
        -((2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ) * ⟪h, x⟫_ℂ) := by
      field_simp [hh_sq_ne]; ring
    rw [hcalc]
    module
  have hR_norm : ∀ x, ‖R x‖ = ‖x‖ := by
    intro x
    have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hinner : ⟪R x, R x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [hR_apply, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
          inner_smul_right, inner_smul_left, inner_smul_right, hhh, ← inner_conj_symm x h]
        simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]
        field_simp [hh_sq_ne]
        ring
      have hre := congrArg (RCLike.re (K := ℂ)) hinner
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
      exact hre
    nlinarith [norm_nonneg (R x), norm_nonneg x]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap R R hR_inv hR_inv
      norm_map' := hR_norm }

private theorem householderRefl_apply {D : ℕ} (h : EuclideanSpace ℂ (Fin D)) (hh : h ≠ 0)
    (x : EuclideanSpace ℂ (Fin D)) :
    householderRefl h hh x = x - (((2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ)) * ⟪h, x⟫_ℂ) • h := by
  change x - ((2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ)) • (⟪h, x⟫_ℂ • h) = _
  rw [smul_smul]

/-- Explicit unitary (Householder reflection with phase) mapping the basis vector $|0\rangle$ to
any unit vector $u \in \mathbb{C}^D$ (used for constructive PREP and UNPREP operators in
`fig:A3_Block_Encode`). -/
noncomputable def statePrepUnitary {D : ℕ} [NeZero D] (u : EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) := by
  classical
  let e0 : EuclideanSpace ℂ (Fin D) := EuclideanSpace.basisFun (Fin D) ℂ 0
  let θ : ℂ := if u 0 = 0 then 1 else u 0 / (‖u 0‖ : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by
    by_cases h0 : u 0 = 0
    · simp [θ, h0]
    · simp only [θ, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h0)
  let w : EuclideanSpace ℂ (Fin D) := θ⁻¹ • u
  let h : EuclideanSpace ℂ (Fin D) := e0 - w
  exact if hh : h = 0 then phaseUnitary θ hθ_norm
    else (householderRefl h hh).trans (phaseUnitary θ hθ_norm)

/-- `statePrepUnitary u` maps the computational basis state $|0\rangle$ to $u$ whenever
$\|u\| = 1$. -/
theorem statePrepUnitary_apply_zero {D : ℕ} [NeZero D] (u : EuclideanSpace ℂ (Fin D))
    (hu : ‖u‖ = 1) :
    statePrepUnitary u (EuclideanSpace.basisFun (Fin D) ℂ 0) = u := by
  classical
  set e0 : EuclideanSpace ℂ (Fin D) := EuclideanSpace.basisFun (Fin D) ℂ 0
  set θ : ℂ := if u 0 = 0 then 1 else u 0 / (‖u 0‖ : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by
    by_cases h0 : u 0 = 0
    · simp [θ, h0]
    · simp only [θ, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h0)
  have hθ_ne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ_norm]; norm_num)
  set w : EuclideanSpace ℂ (Fin D) := θ⁻¹ • u
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, hθ_norm, inv_one, one_mul, hu]
  have hw0 : w 0 = (‖u 0‖ : ℂ) := by
    by_cases h0 : u 0 = 0
    · simp [w, θ, h0]
    · simp only [w, θ, h0, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, inv_div]
      field_simp [h0]
  set h : EuclideanSpace ℂ (Fin D) := e0 - w
  change (if hh : h = 0 then phaseUnitary θ hθ_norm
    else (householderRefl h hh).trans (phaseUnitary θ hθ_norm)) e0 = u
  by_cases hh : h = 0
  · simp only [hh, ↓reduceDIte, phaseUnitary_apply]
    have hew : e0 = w := sub_eq_zero.mp hh
    rw [hew, show w = θ⁻¹ • u from rfl, smul_smul, mul_inv_cancel₀ hθ_ne, one_smul]
  · simp only [hh, ↓reduceDIte, LinearIsometryEquiv.trans_apply, phaseUnitary_apply,
      householderRefl_apply]
    have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin D) ℂ).orthonormal.1 0
    have he0w : ⟪e0, w⟫_ℂ = (‖u 0‖ : ℂ) := by
      rw [inner_basisFun_left, hw0]
    have hwe0 : ⟪w, e0⟫_ℂ = (‖u 0‖ : ℂ) := by
      rw [← inner_conj_symm, he0w, Complex.conj_ofReal]
    have hhe0 : ⟪h, e0⟫_ℂ = 1 - (‖u 0‖ : ℂ) := by
      rw [show h = e0 - w from rfl, inner_sub_left, inner_self_eq_norm_sq_to_K, he0_norm, hwe0]
      norm_num
    have hhh : ((‖h‖ ^ 2 : ℝ) : ℂ) = 2 * (1 - (‖u 0‖ : ℂ)) := by
      have h1 : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [← h1, show h = e0 - w from rfl, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, he0_norm, hw_norm, he0w, hwe0]
      push_cast; ring
    have h1mu_ne : (1 - (‖u 0‖ : ℂ)) ≠ 0 := by
      intro hzero
      have hhh0 : ((‖h‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [hhh, hzero, mul_zero]
      have hh0 : ‖h‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hhh0
      have : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
      exact hh (norm_eq_zero.mp this)
    have hcoeff : ((2 : ℂ) / ((‖h‖ ^ 2 : ℝ) : ℂ)) * ⟪h, e0⟫_ℂ = 1 := by
      rw [hhh, hhe0]
      field_simp [h1mu_ne]
    rw [hcoeff, one_smul, show h = e0 - w from rfl, sub_sub_cancel,
      show w = θ⁻¹ • u from rfl, smul_smul, mul_inv_cancel₀ hθ_ne, one_smul]

/-- Every permutation `σ : Equiv.Perm ι` induces a unitary operator `permUnitary σ` on
`EuclideanSpace ℂ ι` mapping $|x\rangle \mapsto |\sigma(x)\rangle$. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ

private theorem permUnitary_apply {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (v : EuclideanSpace ℂ ι) (x : ι) :
    permUnitary σ v x = v (σ.symm x) := by
  simp [permUnitary, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- `permUnitary σ` acts on computational basis states by $|x\rangle \mapsto |\sigma(x)\rangle$. -/
theorem permUnitary_apply_basis {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x : ι) :
    permUnitary σ (EuclideanSpace.basisFun ι ℂ x) = EuclideanSpace.basisFun ι ℂ (σ x) := by
  classical
  ext y
  simp only [permUnitary, LinearIsometryEquiv.piLpCongrLeft_apply,
    EuclideanSpace.basisFun_apply]
  by_cases h : y = σ x
  · subst h; simp
  · have h' : σ.symm y ≠ x := fun hv ↦ h (by rw [← hv, Equiv.apply_symm_apply])
    simp [h, h']

/-- Left cyclic shift $L_s$ on $\mathrm{Fin}\; N$: moves diagonal entries left by $s$ columns
(so $L_s |c\rangle = |(c + s) \bmod N\rangle$, placing entry $(r, (r - s) \bmod N)$ in row $r$).
-/
def leftShiftPerm (N s : ℕ) [NeZero N] : Equiv.Perm (Fin N) where
  toFun c := ⟨(c.val + s) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  invFun r := ⟨(r.val + (N - s % N)) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  left_inv c := by
    apply Fin.ext
    dsimp only
    have hN : 0 < N := NeZero.pos N
    have hmod : ((c.val + s) % N + (N - s % N)) % N = (c.val + (s + (N - s % N))) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsum : s + (N - s % N) = (s / N + 1) * N := by
      have hdiv := Nat.div_add_mod s N
      have hlt : s % N < N := Nat.mod_lt s hN
      zify [hlt.le]
      nlinarith
    rw [hmod, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  right_inv r := by
    apply Fin.ext
    dsimp only
    have hN : 0 < N := NeZero.pos N
    have hmod : ((r.val + (N - s % N)) % N + s) % N = (r.val + ((N - s % N) + s)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsum : (N - s % N) + s = (s / N + 1) * N := by
      have hdiv := Nat.div_add_mod s N
      have hlt : s % N < N := Nat.mod_lt s hN
      zify [hlt.le]
      nlinarith
    rw [hmod, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- Right cyclic shift $R_s$ on $\mathrm{Fin}\; N$: inverse of $L_s$, moving diagonal entries
right by $s$ columns (placing entry $(r, (r + s) \bmod N)$ in row $r$). -/
def rightShiftPerm (N s : ℕ) [NeZero N] : Equiv.Perm (Fin N) :=
  (leftShiftPerm N s).symm

/-- Composition law for left shifts: $L_{s_1} \circ L_{s_2} = L_{s_1 + s_2}$. -/
theorem leftShiftPerm_comp (N s₁ s₂ : ℕ) [NeZero N] :
    (leftShiftPerm N s₁).trans (leftShiftPerm N s₂) = leftShiftPerm N (s₁ + s₂) := by
  ext c
  simp only [Equiv.trans_apply, leftShiftPerm, Equiv.coe_fn_mk]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Composition law for right shifts: $R_{s_1} \circ R_{s_2} = R_{s_1 + s_2}$. -/
theorem rightShiftPerm_comp (N s₁ s₂ : ℕ) [NeZero N] :
    (rightShiftPerm N s₁).trans (rightShiftPerm N s₂) = rightShiftPerm N (s₁ + s₂) := by
  unfold rightShiftPerm
  have h := congrArg Equiv.symm (leftShiftPerm_comp N s₂ s₁)
  rw [Equiv.symm_trans, add_comm s₂ s₁] at h
  exact h

/-- Sparse matrix assembled by a shift-delete-insert table (`vals`, `shift`, `keep`):
$(M)_{r, c} = \sum_{d : \mathrm{Fin}\; D} (\text{if } \mathrm{keep}\; d\; r \land
\mathrm{shift}\; d\; c = r \text{ then } \mathrm{vals}\; d \text{ else } 0)$. -/
def assembledMatrix {D N : ℕ} (vals : Fin D → ℂ) (shift : Fin D → Equiv.Perm (Fin N))
    (keep : Fin D → Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c ↦
    ∑ d : Fin D, if keep d r && decide (shift d c = r) then vals d else 0

/-- Subnormalization factor $\alpha = \sum_{d} |v_d|$ of a PREP/UNPREP shift-delete block
encoding. -/
noncomputable def blockEncodeAlpha {D : ℕ} (vals : Fin D → ℂ) : ℝ :=
  ∑ d : Fin D, ‖vals d‖

/-- Tensor-lift of a unitary on the data register `Fin D` to the full register
`Fin D × Bool × Fin N`. -/
private noncomputable def liftDataUnitary {D N : ℕ}
    (U : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℂ (Fin D × Bool × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D × Bool × Fin N) := by
  let L : EuclideanSpace ℂ (Fin D × Bool × Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin D × Bool × Fin N) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun idx ↦
        (U (WithLp.toLp 2 fun d ↦ ψ (d, idx.2.1, idx.2.2))) idx.1
      map_add' := fun x y ↦ by
        ext ⟨d, b, j⟩
        have h : (WithLp.toLp 2 fun d' ↦ (x + y) (d', b, j)) =
            (WithLp.toLp 2 fun d' ↦ x (d', b, j)) + (WithLp.toLp 2 fun d' ↦ y (d', b, j)) := by
          ext d'; rfl
        change (U (WithLp.toLp 2 fun d' ↦ (x + y) (d', b, j))) d = _
        rw [h, map_add]; rfl
      map_smul' := fun c x ↦ by
        ext ⟨d, b, j⟩
        have h : (WithLp.toLp 2 fun d' ↦ (c • x) (d', b, j)) =
            c • (WithLp.toLp 2 fun d' ↦ x (d', b, j)) := by
          ext d'; rfl
        change (U (WithLp.toLp 2 fun d' ↦ (c • x) (d', b, j))) d = _
        rw [h, map_smul]; rfl }
  let Linv :
      EuclideanSpace ℂ (Fin D × Bool × Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin D × Bool × Fin N) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun idx ↦
        (U.symm (WithLp.toLp 2 fun d ↦ ψ (d, idx.2.1, idx.2.2))) idx.1
      map_add' := fun x y ↦ by
        ext ⟨d, b, j⟩
        have h : (WithLp.toLp 2 fun d' ↦ (x + y) (d', b, j)) =
            (WithLp.toLp 2 fun d' ↦ x (d', b, j)) + (WithLp.toLp 2 fun d' ↦ y (d', b, j)) := by
          ext d'; rfl
        change (U.symm (WithLp.toLp 2 fun d' ↦ (x + y) (d', b, j))) d = _
        rw [h, map_add]; rfl
      map_smul' := fun c x ↦ by
        ext ⟨d, b, j⟩
        have h : (WithLp.toLp 2 fun d' ↦ (c • x) (d', b, j)) =
            c • (WithLp.toLp 2 fun d' ↦ x (d', b, j)) := by
          ext d'; rfl
        change (U.symm (WithLp.toLp 2 fun d' ↦ (c • x) (d', b, j))) d = _
        rw [h, map_smul]; rfl }
  have h1 : L ∘ₗ Linv = LinearMap.id := by
    ext ψ ⟨d, b, j⟩
    simp only [L, Linv, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply, WithLp.ofLp_toLp]
    have hη : (WithLp.toLp 2 fun d' ↦ (U.symm (WithLp.toLp 2 fun d'' ↦ ψ (d'', b, j))) d') =
        U.symm (WithLp.toLp 2 fun d'' ↦ ψ (d'', b, j)) := by ext d'; rfl
    rw [hη, U.apply_symm_apply]
  have h2 : Linv ∘ₗ L = LinearMap.id := by
    ext ψ ⟨d, b, j⟩
    simp only [L, Linv, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply, WithLp.ofLp_toLp]
    have hη : (WithLp.toLp 2 fun d' ↦ (U (WithLp.toLp 2 fun d'' ↦ ψ (d'', b, j))) d') =
        U (WithLp.toLp 2 fun d'' ↦ ψ (d'', b, j)) := by ext d'; rfl
    rw [hη, U.symm_apply_apply]
  have hnorm : ∀ ψ, ‖L ψ‖ = ‖ψ‖ := by
    intro ψ
    have hsq : ‖L ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bj _ ↦ ?_
      have hU := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun d ↦ ψ (d, bj.1, bj.2)))
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hU
      exact hU
    nlinarith [norm_nonneg (L ψ), norm_nonneg ψ]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap L Linv h1 h2
      norm_map' := hnorm }

/-- Controlled shift-and-delete permutation oracle $O_S$ (`fig:A3_Block_Encode`):
maps $|d, \mathrm{del}, c\rangle \mapsto |d, \mathrm{del} \oplus \neg\mathrm{keep}(d, \sigma_d(c)),
\sigma_d(c)\rangle$. -/
def shiftDeleteOraclePerm {D N : ℕ} (shift : Fin D → Equiv.Perm (Fin N))
    (keep : Fin D → Fin N → Bool) :
    Equiv.Perm (Fin D × Bool × Fin N) where
  toFun idx := (idx.1, xor idx.2.1 (!(keep idx.1 (shift idx.1 idx.2.2))), shift idx.1 idx.2.2)
  invFun idx := (idx.1, xor idx.2.1 (!(keep idx.1 idx.2.2)), (shift idx.1).symm idx.2.2)
  left_inv := fun ⟨d, b, c⟩ ↦ by
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and, and_true]
    cases b <;> cases keep d (shift d c) <;> decide
  right_inv := fun ⟨d, b, r⟩ ↦ by
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and, and_true]
    cases b <;> cases keep d r <;> decide

/-- Linear operator on `EuclideanSpace ℂ (Fin D × Bool × Fin N)` acting as a matrix `M` on the
flag subspace $S_{\mathrm{flag}} = \mathrm{span}\{|0, \mathrm{false}, j\rangle\}$ and zero on
its orthogonal complement. -/
noncomputable def flagBlockOp {D N : ℕ} [NeZero D] (M : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin D × Bool × Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin D × Bool × Fin N) where
  toFun ψ := WithLp.toLp 2 fun idx ↦
    if idx.1 = 0 ∧ idx.2.1 = false then ∑ c : Fin N, M idx.2.2 c * ψ (0, false, c) else 0
  map_add' x y := by
    ext ⟨d, b, r⟩
    change (if d = 0 ∧ b = false then ∑ c : Fin N, M r c * (x (0, false, c) + y (0, false, c))
        else 0) =
      (if d = 0 ∧ b = false then ∑ c : Fin N, M r c * x (0, false, c) else 0) +
        (if d = 0 ∧ b = false then ∑ c : Fin N, M r c * y (0, false, c) else 0)
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' s x := by
    ext ⟨d, b, r⟩
    change (if d = 0 ∧ b = false then ∑ c : Fin N, M r c * (s * x (0, false, c)) else 0) =
      s * (if d = 0 ∧ b = false then ∑ c : Fin N, M r c * x (0, false, c) else 0)
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

/-- **General Shift-Delete-Insert Block-Encoding Theorem (`fig:A3_Block_Encode`)**:
For any data table `(vals, shift, keep)` with $\alpha = \sum_d |v_d| > 0$, the explicit unitary
circuit $U_{\mathrm{BE}} = (\mathrm{UNPREP}^\dagger \otimes I) \circ O_S \circ (\mathrm{PREP}
\otimes I)$ on `EuclideanSpace ℂ (Fin D × Bool × Fin N)` is an $(\alpha, S_{\mathrm{flag}},
S_{\mathrm{flag}})$-block encoding (in the exact sense of `QSVT.IsBlockEncoding`) of the
embedded matrix `assembledMatrix vals shift keep` on the flag subspace
$S_{\mathrm{flag}} = \mathrm{span}\{|0, \mathrm{false}, j\rangle : j \in \mathrm{Fin}\; N\}$. -/
theorem exists_shiftDelete_isBlockEncoding {D N : ℕ} [NeZero D]
    (vals : Fin D → ℂ) (shift : Fin D → Equiv.Perm (Fin N))
    (keep : Fin D → Fin N → Bool) (hα : 0 < blockEncodeAlpha vals) :
    let H := EuclideanSpace ℂ (Fin D × Bool × Fin N)
    let e := EuclideanSpace.basisFun (Fin D × Bool × Fin N) ℂ
    let S : Submodule ℂ H := Submodule.span ℂ (Set.range fun j : Fin N ↦ e (0, false, j))
    let A : H →ₗ[ℂ] H := flagBlockOp (assembledMatrix vals shift keep)
    ∃ U : H ≃ₗᵢ[ℂ] H, IsBlockEncoding U S S (blockEncodeAlpha vals) A := by
  intro H e S A
  set α := blockEncodeAlpha vals
  let q : EuclideanSpace ℂ (Fin D) :=
    WithLp.toLp 2 fun d ↦ ((Real.sqrt (‖vals d‖ / α) : ℝ) : ℂ)
  let p : EuclideanSpace ℂ (Fin D) :=
    WithLp.toLp 2 fun d ↦
      if vals d = 0 then 0
      else ((Real.sqrt (‖vals d‖ / α) : ℝ) : ℂ) * (vals d / (‖vals d‖ : ℂ))
  have hq_norm : ‖q‖ = 1 := by
    have hsq : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ d : Fin D, ‖q d‖ ^ 2 = ‖vals d‖ / α := fun d ↦ by
        simp only [q, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (norm_nonneg _) hα.le)]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, ← Finset.sum_div]
      exact div_self hα.ne'
    nlinarith [norm_nonneg q]
  have hp_norm : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ d : Fin D, ‖p d‖ ^ 2 = ‖vals d‖ / α := fun d ↦ by
        by_cases hv : vals d = 0
        · simp [p, hv]
        · simp only [p, hv, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hv), mul_one,
            Real.sq_sqrt (div_nonneg (norm_nonneg _) hα.le)]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, ← Finset.sum_div]
      exact div_self hα.ne'
    nlinarith [norm_nonneg p]
  let prep : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) := statePrepUnitary p
  let unprep : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) := statePrepUnitary q
  let U : H ≃ₗᵢ[ℂ] H :=
    (liftDataUnitary prep).trans
      ((permUnitary (shiftDeleteOraclePerm shift keep)).trans (liftDataUnitary unprep).symm)
  refine ⟨U, (isBlockEncoding_iff _ _ _ _ _).mpr ⟨hα, ?_⟩⟩
  -- Verify operator equality via inner products on the computational basis `e`.
  have hS_proj : ∀ ψ : H, S.starProjection ψ =
      WithLp.toLp 2 fun idx ↦ if idx.1 = 0 ∧ idx.2.1 = false then ψ idx else 0 := by
    intro ψ
    set v : H := WithLp.toLp 2 fun idx ↦ if idx.1 = 0 ∧ idx.2.1 = false then ψ idx else 0
    have hv_mem : v ∈ S := by
      have hsum_apply : ∀ (s : Finset (Fin N)) (f : Fin N → H) (x : Fin D × Bool × Fin N),
          (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
        intro s f x
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
      have hv_eq : v = ∑ j : Fin N, ψ (0, false, j) • e (0, false, j) := by
        ext ⟨d, b, r⟩
        change v (d, b, r) = (∑ j : Fin N, ψ (0, false, j) • e (0, false, j)) (d, b, r)
        rw [hsum_apply]
        simp only [v, PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.basisFun_apply]
        by_cases hdb : d = 0 ∧ b = false
        · obtain ⟨rfl, rfl⟩ := hdb
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single r]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro h; exact absurd (Finset.mem_univ r) h
        · simp only [hdb, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (d, b, r) ≠ (0, false, j) := by
            intro heq; cases heq; exact hdb ⟨rfl, rfl⟩
          simp [hne]
      rw [hv_eq]
      exact S.sum_mem fun j _ ↦ S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    have hdiff_perp : ψ - v ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero]) (fun c x _ hx ↦ by
        rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨j, rfl⟩
      rw [inner_basisFun_left]
      change ψ (0, false, j) - v (0, false, j) = 0
      simp [v]
    exact Submodule.eq_starProjection_of_mem_orthogonal hv_mem hdiff_perp
  ext ψ ⟨d, b, r⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
  rw [hS_proj, hS_proj]
  by_cases hdb : d = 0 ∧ b = false
  · obtain ⟨rfl, rfl⟩ := hdb
    change (U (WithLp.toLp 2 fun idx ↦
        if idx.1 = 0 ∧ idx.2.1 = false then ψ idx else 0)) (0, false, r) =
      ((α : ℂ)⁻¹) * ∑ c : Fin N, assembledMatrix vals shift keep r c * ψ (0, false, c)
    -- Compute coordinate `(0, false, r)` of `U (S.starProjection ψ)`.
    have hcoord : (U (WithLp.toLp 2 fun idx ↦
        if idx.1 = 0 ∧ idx.2.1 = false then ψ idx else 0)) (0, false, r) =
        ⟪e (0, false, r), U (WithLp.toLp 2 fun idx ↦
          if idx.1 = 0 ∧ idx.2.1 = false then ψ idx else 0)⟫_ℂ :=
      (inner_basisFun_left _ _).symm
    rw [hcoord]
    -- Move `(liftDataUnitary unprep).symm` to the left of the inner product.
    have hU_inner :
        ⟪e (0, false, r), U (WithLp.toLp 2 fun idx ↦
          if idx.1 = 0 ∧ idx.2.1 = false then ψ idx else 0)⟫_ℂ =
        ⟪liftDataUnitary unprep (e (0, false, r)),
          permUnitary (shiftDeleteOraclePerm shift keep)
            (liftDataUnitary prep (WithLp.toLp 2 fun idx ↦
              if idx.1 = 0 ∧ idx.2.1 = false then ψ idx else 0))⟫_ℂ := by
      simp only [U, LinearIsometryEquiv.trans_apply]
      rw [← (liftDataUnitary unprep).inner_map_map]
      simp
    rw [hU_inner]
    have hleft : ∀ idx : Fin D × Bool × Fin N,
        (liftDataUnitary unprep (e (0, false, r))) idx =
          if idx.2.1 = false ∧ idx.2.2 = r then q idx.1 else 0 := by
      rintro ⟨d', b', r'⟩
      by_cases hbr : b' = false ∧ r' = r
      · rcases hbr with ⟨rfl, hrr⟩
        rw [hrr]
        have hvec : (WithLp.toLp 2 fun d'' : Fin D ↦ e (0, false, r) (d'', false, r)) =
            EuclideanSpace.basisFun (Fin D) ℂ 0 := by
          ext d''
          simp only [e, EuclideanSpace.basisFun_apply]
          by_cases hd'' : d'' = 0
          · subst hd''; simp
          · have hne : (d'', false, r) ≠ (0, false, r) := fun h ↦ hd'' (by cases h; rfl)
            simp [hd'', hne]
        change (unprep (WithLp.toLp 2 fun d'' ↦ e (0, false, r) (d'', false, r))) d' = _
        rw [hvec, show unprep = statePrepUnitary q from rfl,
          statePrepUnitary_apply_zero q hq_norm]
        simp
      · have hvec : (WithLp.toLp 2 fun d'' : Fin D ↦ e (0, false, r) (d'', b', r')) = 0 := by
          ext d''
          simp only [e, EuclideanSpace.basisFun_apply, PiLp.zero_apply]
          have hne : (d'', b', r') ≠ (0, false, r) := by
            intro heq; cases heq; exact hbr ⟨rfl, rfl⟩
          simp [hne]
        change (unprep (WithLp.toLp 2 fun d'' ↦ e (0, false, r) (d'', b', r'))) d' = _
        rw [hvec, map_zero]
        simp [hbr]
    have hright : ∀ idx : Fin D × Bool × Fin N,
        (liftDataUnitary prep (WithLp.toLp 2 fun idx' ↦
          if idx'.1 = 0 ∧ idx'.2.1 = false then ψ idx' else 0)) idx =
          if idx.2.1 = false then ψ (0, false, idx.2.2) * p idx.1 else 0 := by
      rintro ⟨d', b', c⟩
      by_cases hb : b' = false
      · subst hb
        have hvec : (WithLp.toLp 2 fun d'' : Fin D ↦
            if d'' = 0 ∧ false = false then ψ (d'', false, c) else 0) =
            ψ (0, false, c) • EuclideanSpace.basisFun (Fin D) ℂ 0 := by
          ext d''
          by_cases hd'' : d'' = 0
          · subst hd''; simp [EuclideanSpace.basisFun_apply]
          · simp [hd'', EuclideanSpace.basisFun_apply]
        change (prep (WithLp.toLp 2 fun d'' : Fin D ↦
          if d'' = 0 ∧ false = false then ψ (d'', false, c) else 0)) d' = _
        rw [hvec, map_smul, show prep = statePrepUnitary p from rfl,
          statePrepUnitary_apply_zero p hp_norm]
        simp
      · have hvec : (WithLp.toLp 2 fun d'' : Fin D ↦
            if d'' = 0 ∧ b' = false then ψ (d'', b', c) else 0) = 0 := by
          ext d''; simp [hb]
        change (prep (WithLp.toLp 2 fun d'' : Fin D ↦
          if d'' = 0 ∧ b' = false then ψ (d'', b', c) else 0)) d' = _
        rw [hvec, map_zero]
        simp [hb]
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hsum_d :
        ∑ d' : Fin D, ∑ bj : Bool × Fin N,
          inner ℂ ((liftDataUnitary unprep (e (0, false, r))) (d', bj))
            ((permUnitary (shiftDeleteOraclePerm shift keep)
              (liftDataUnitary prep (WithLp.toLp 2 fun idx' ↦
                if idx'.1 = 0 ∧ idx'.2.1 = false then ψ idx' else 0))) (d', bj)) =
        ∑ d' : Fin D,
          starRingEnd ℂ (q d') * p d' *
            (if keep d' r then ψ (0, false, (shift d').symm r) else 0) := by
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [Finset.sum_eq_single (false, r)]
      · rw [hleft (d', false, r), permUnitary_apply]
        simp only [and_self, ↓reduceIte, shiftDeleteOraclePerm, Equiv.symm_mk, Equiv.coe_fn_mk,
          hright, Bool.false_xor, RCLike.inner_apply, starRingEnd_apply]
        cases keep d' r
        · simp
        · simp; ring
      · rintro ⟨b', r'⟩ _ hne
        rw [hleft (d', b', r')]
        have hnot : ¬ (b' = false ∧ r' = r) := fun h ↦ hne (Prod.ext h.1 h.2)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_d]
    have hqp : ∀ d' : Fin D, starRingEnd ℂ (q d') * p d' = ((α : ℂ)⁻¹) * vals d' := by
      intro d'
      by_cases hv : vals d' = 0
      · simp [p, hv]
      · simp only [q, p, hv, ↓reduceIte, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (div_nonneg (norm_nonneg _) hα.le)]
        push_cast
        have hvn : (‖vals d'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
        have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
        field_simp [hvn, hαc]
    have hstep1 :
        ∑ d' : Fin D, starRingEnd ℂ (q d') * p d' *
            (if keep d' r then ψ (0, false, (shift d').symm r) else 0) =
        ((α : ℂ)⁻¹) * ∑ c : Fin N,
          (∑ d' : Fin D, if keep d' r && decide (shift d' c = r) then vals d' else 0) *
            ψ (0, false, c) := by
      rw [Finset.mul_sum]
      have hlhs : ∀ d' : Fin D,
          starRingEnd ℂ (q d') * p d' *
              (if keep d' r then ψ (0, false, (shift d').symm r) else 0) =
          ∑ c : Fin N,
            ((α : ℂ)⁻¹) *
              ((if keep d' r && decide (shift d' c = r) then vals d' else 0) *
                ψ (0, false, c)) := by
        intro d'
        rw [hqp d', Finset.sum_eq_single ((shift d').symm r)]
        · simp only [Equiv.apply_symm_apply, decide_true, Bool.and_true]
          cases keep d' r
          · simp
          · simp; ring
        · intro c _ hne
          have hns : shift d' c ≠ r := fun h ↦ hne (by rw [← h, Equiv.symm_apply_apply])
          simp [hns]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun d' _ ↦ hlhs d', Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    simpa [assembledMatrix] using hstep1
  · change (if d = 0 ∧ b = false then _ else 0) =
      ((α : ℂ)⁻¹) * (if d = 0 ∧ b = false then _ else 0)
    simp [hdb]

/-! ### Diagonal Splitting Identity & Subnormalization Advantage (`main.tex:713`) -/

/-- Diagonal splitting identity (`main.tex:713`): replacing two complementary diagonal entries
$(a_2, a_3)$ on row sets $R_2, R_2^c$ by $\tilde{a}_2 = a_3 - a_2$ (deleted on $R_2$) and
$\tilde{a}_3 = a_2$ (undeleted) reproduces $a_2$ on $R_2$ and $a_3$ on $R_2^c$ identically. -/
theorem diagonal_splitting_eq (a₂ a₃ : ℝ) (isR2 : Bool) :
    (if !isR2 then a₃ - a₂ else 0) + a₂ = if isR2 then a₂ else a₃ := by
  cases isR2 <;> simp

/-- Subnormalization improvement criterion (`main.tex:713`): the split subnormalization
$|\tilde{a}_2| + |\tilde{a}_3| = |a_3 - a_2| + |a_2|$ is strictly smaller than $|a_3| + |a_2|$
if and only if $|a_3 - a_2| < |a_3|$. -/
theorem diagonal_splitting_subnorm_iff (a₂ a₃ : ℝ) :
    |a₃ - a₂| + |a₂| < |a₃| + |a₂| ↔ |a₃ - a₂| < |a₃| := by
  constructor <;> intro h <;> linarith

/-- Concrete diagonal splitting savings for Burgers' equation (`a₂ = 1.072`, `a₃ = 1.144`):
$|a_3 - a_2| + |a_2| = 1.144 < 2.216 = |a_3| + |a_2|$. -/
theorem burgers_diagonal_splitting_saving :
    let a₂ : ℝ := 134 / 125
    let a₃ : ℝ := 143 / 125
    |a₃ - a₂| + |a₂| = 143 / 125 ∧ |a₃ - a₂| + |a₂| < |a₃| + |a₂| := by
  norm_num

/-! ### Section 4.1 & 4.2 Shift-Delete Block Encodings (Complex Tridiagonal & Heat) -/

/-- Complex tridiagonal $8 \times 8$ matrix $A$ (`eq:complex_matrix`, §4.1) with entries
$z_1 = a + bi$, $z_2 = c + di$, $z_3 = e + fi$. -/
def complexTridiagMatrix (z₁ z₂ z₃ : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j ↦
    if i = j then z₂
    else if i.val + 1 = j.val then z₃
    else if j.val + 1 = i.val then z₁
    else 0

/-- 8-entry padded data vector for $A^\dagger$ of `eq:complex_matrix` (`main.tex:220`):
$[a, -bi, c, -di, e, -fi, 0, 0]^T$. -/
def complexTridiagData (a b c d e f : ℝ) : Fin 8 → ℂ :=
  ![(a : ℂ), -(b : ℂ) * Complex.I, (c : ℂ), -(d : ℂ) * Complex.I,
    (e : ℂ), -(f : ℂ) * Complex.I, 0, 0]

/-- Shift operations for $A^\dagger$ of `eq:complex_matrix`: right shift $R_1$ on $\{a, -bi\}$
(subdiagonal $z_1$ becomes superdiagonal $\bar{z}_1$ in $A^\dagger$), identity on $\{c, -di\}$,
left shift $L_1$ on $\{e, -fi\}$ (superdiagonal $z_3$ becomes subdiagonal $\bar{z}_3$ in
$A^\dagger$). -/
def complexTridiagShift : Fin 8 → Equiv.Perm (Fin 8) :=
  fun k ↦
    if k.val ≤ 1 then rightShiftPerm 8 1
    else if k.val ≤ 3 then Equiv.refl _
    else if k.val ≤ 5 then leftShiftPerm 8 1
    else Equiv.refl _

/-- Delete masks for $A^\dagger$ of `eq:complex_matrix` (`main.tex:220`): delete $\{a, -bi\}$ on
row $7$, and delete $\{e, -fi\}$ on row $0$. -/
def complexTridiagKeep : Fin 8 → Fin 8 → Bool :=
  fun k r ↦
    if k.val ≤ 1 then decide (r.val ≠ 7)
    else if k.val ≤ 3 then true
    else if k.val ≤ 5 then decide (r.val ≠ 0)
    else false

/-- Exact assembly theorem for Section 4.1 (`sec:tridiagonal_complex`, `fig:3a_Complex`):
the shift-delete table `(complexTridiagData, complexTridiagShift, complexTridiagKeep)` assembles
$(A)^\dagger$ of `eq:complex_matrix` identically for all $a, b, c, d, e, f \in \mathbb{R}$. -/
theorem complexTridiag_assembled_eq_conjTranspose (a b c d e f : ℝ) :
    assembledMatrix (complexTridiagData a b c d e f) complexTridiagShift complexTridiagKeep =
      (complexTridiagMatrix ((a : ℂ) + (b : ℂ) * Complex.I) ((c : ℂ) + (d : ℂ) * Complex.I)
        ((e : ℂ) + (f : ℂ) * Complex.I))ᴴ := by
  ext r col
  simp only [assembledMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, complexTridiagMatrix,
    Fin.sum_univ_eight, complexTridiagData, complexTridiagShift, complexTridiagKeep]
  fin_cases r <;> fin_cases col <;>
    simp [leftShiftPerm, rightShiftPerm, star_add, star_mul] <;> ring

/-- 4-entry data vector for $A^\dagger$ of the $8 \times 8$ heat equation matrix
`eq:heat_A_numerical` (`main.tex:286`): $[-0.64, 2.28, -0.64, -1.28]^T$. -/
noncomputable def heatBenchmarkData : Fin 4 → ℂ :=
  ![(-(16 / 25 : ℝ) : ℂ), ((57 / 25 : ℝ) : ℂ), (-(16 / 25 : ℝ) : ℂ), (-(32 / 25 : ℝ) : ℂ)]

/-- Shift operations for $A^\dagger$ of `eq:heat_A_numerical` (`fig:4a_Heat`):
$L_1$ on item 0 (subdiagonal $-0.64$), $I$ on item 1 (diagonal $2.28$), $R_1$ on items 2 & 3
(superdiagonal $-0.64$ on rows $0\dots 5$ and $-1.28$ on row $6$). -/
def heatBenchmarkShift : Fin 4 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => leftShiftPerm 8 1
  | ⟨1, _⟩ => Equiv.refl _
  | ⟨2, _⟩ => rightShiftPerm 8 1
  | ⟨3, _⟩ => rightShiftPerm 8 1

/-- Delete/insert masks for $A^\dagger$ of `eq:heat_A_numerical` (`fig:4a_Heat`). -/
def heatBenchmarkKeep : Fin 4 → Fin 8 → Bool
  | ⟨0, _⟩, r => decide (r.val ≠ 0)
  | ⟨1, _⟩, _ => true
  | ⟨2, _⟩, r => decide (r.val < 6)
  | ⟨3, _⟩, r => decide (r.val = 6)

/-- Exact assembly theorem for Section 4.2 (`sec:heat_equation`, `fig:4a_Heat`,
`eq:heat_A_numerical`): the 4-item shift-delete-insert table assembles
`(heatMatrix 8 (16/25)).map Complex.ofReal` conjugate-transposed identically. -/
theorem heatBenchmark_assembled_eq_conjTranspose :
    assembledMatrix heatBenchmarkData heatBenchmarkShift heatBenchmarkKeep =
      ((heatMatrix 8 (16 / 25)).map (algebraMap ℝ ℂ))ᴴ := by
  ext r col
  simp only [assembledMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Fin.sum_univ_four, heatBenchmarkData, heatBenchmarkShift, heatBenchmarkKeep, heatMatrix_apply]
  fin_cases r <;> fin_cases col <;>
    simp [leftShiftPerm, rightShiftPerm] <;> norm_num

/-! ### Burgers' Equation Table 1 & Table 2 Verification (`table1:Burgers_operations`,
`table:Common_shift`) -/

/-- Exact 16-entry data vector $[a_0, a_1, \tilde{a}_2, \tilde{a}_3, a_4, \dots, a_{15}]$ from
Table 1 (`table1:Burgers_operations`, `main.tex:326`--`341`). -/
noncomputable def burgersTable1Vals (d : Fin 16) : ℂ :=
  match d.val with
  | 0  => (-(9 / 250 : ℝ) : ℂ)     -- a_0 = -0.036
  | 1  => (-(9 / 250 : ℝ) : ℂ)     -- a_1 = -0.036
  | 2  => ((9 / 125 : ℝ) : ℂ)      -- \tilde{a}_2 = 0.072
  | 3  => ((134 / 125 : ℝ) : ℂ)    -- \tilde{a}_3 = 1.072
  | 4  => (-(9 / 250 : ℝ) : ℂ)     -- a_4 = -0.036
  | 5  => (-(9 / 250 : ℝ) : ℂ)     -- a_5 = -0.036
  | 6  => ((3 / 10 : ℝ) : ℂ)       -- a_6 = 0.3
  | 7  => (-(3 / 10 : ℝ) : ℂ)      -- a_7 = -0.3
  | 8  => ((3 / 10 : ℝ) : ℂ)       -- a_8 = 0.3
  | 9  => (-(3 / 10 : ℝ) : ℂ)      -- a_9 = -0.3
  | 10 => ((3 / 10 : ℝ) : ℂ)       -- a_10 = 0.3
  | 11 => (-(3 / 10 : ℝ) : ℂ)      -- a_11 = -0.3
  | 12 => ((3 / 10 : ℝ) : ℂ)       -- a_12 = 0.3
  | 13 => (-(3 / 10 : ℝ) : ℂ)      -- a_13 = -0.3
  | _  => 0                        -- a_14 = a_15 = 0

/-- Exact shift permutations from Table 1 (`table1:Burgers_operations`). -/
def burgersTable1Shift (d : Fin 16) : Equiv.Perm (Fin 32) :=
  match d.val with
  | 0  => leftShiftPerm 32 5
  | 1  => leftShiftPerm 32 1
  | 2  => Equiv.refl _
  | 3  => Equiv.refl _
  | 4  => rightShiftPerm 32 1
  | 5  => rightShiftPerm 32 5
  | 6  => leftShiftPerm 32 6
  | 7  => leftShiftPerm 32 9
  | 8  => leftShiftPerm 32 11
  | 9  => leftShiftPerm 32 14
  | 10 => leftShiftPerm 32 16
  | 11 => leftShiftPerm 32 19
  | 12 => leftShiftPerm 32 21
  | 13 => leftShiftPerm 32 24
  | _  => leftShiftPerm 32 1

/-- Exact delete/insert row masks from Table 1 (`table1:Burgers_operations`). -/
def burgersTable1Keep (d : Fin 16) (r : Fin 32) : Bool :=
  match d.val with
  | 0  => decide (10 ≤ r.val ∧ r.val ≤ 29)
  | 1  => decide (r.val < 30 ∧ r.val % 5 ≠ 0)
  | 2  => decide (5 ≤ r.val)
  | 3  => true
  | 4  => decide (r.val < 30 ∧ r.val % 5 ≠ 4)
  | 5  => decide (5 ≤ r.val ∧ r.val ≤ 24)
  | 6  => decide (r.val = 6)
  | 7  => decide (r.val = 10)
  | 8  => decide (r.val = 12)
  | 9  => decide (r.val = 16)
  | 10 => decide (r.val = 18)
  | 11 => decide (r.val = 22)
  | 12 => decide (r.val = 24)
  | 13 => decide (r.val = 28)
  | _  => false

/-- Integer-scaled (`× 250`) counterpart of Table 1 assembly for fast kernel-checked
verification via `decide`. -/
private def burgersTable1ValsInt : ℕ → ℤ
  | 0  => -9
  | 1  => -9
  | 2  => 18
  | 3  => 268
  | 4  => -9
  | 5  => -9
  | 6  => 75
  | 7  => -75
  | 8  => 75
  | 9  => -75
  | 10 => 75
  | 11 => -75
  | 12 => 75
  | 13 => -75
  | _  => 0

private def burgersTable1ShiftInt (d c : ℕ) : ℕ :=
  match d with
  | 0  => (c + 5) % 32
  | 1  => (c + 1) % 32
  | 2  => c
  | 3  => c
  | 4  => (c + 31) % 32
  | 5  => (c + 27) % 32
  | 6  => (c + 6) % 32
  | 7  => (c + 9) % 32
  | 8  => (c + 11) % 32
  | 9  => (c + 14) % 32
  | 10 => (c + 16) % 32
  | 11 => (c + 19) % 32
  | 12 => (c + 21) % 32
  | 13 => (c + 24) % 32
  | _  => (c + 1) % 32

private def burgersTable1KeepInt (d r : ℕ) : Bool :=
  match d with
  | 0  => decide (10 ≤ r ∧ r ≤ 29)
  | 1  => decide (r < 30 ∧ r % 5 ≠ 0)
  | 2  => decide (5 ≤ r)
  | 3  => true
  | 4  => decide (r < 30 ∧ r % 5 ≠ 4)
  | 5  => decide (5 ≤ r ∧ r ≤ 24)
  | 6  => decide (r = 6)
  | 7  => decide (r = 10)
  | 8  => decide (r = 12)
  | 9  => decide (r = 16)
  | 10 => decide (r = 18)
  | 11 => decide (r = 22)
  | 12 => decide (r = 24)
  | 13 => decide (r = 28)
  | _  => false

private def burgersTable1TermInt (d r c : ℕ) : ℤ :=
  if burgersTable1KeepInt d r && decide (burgersTable1ShiftInt d c = r)
  then burgersTable1ValsInt d else 0

private def burgersTable1AssembledInt (r c : ℕ) : ℤ :=
  burgersTable1TermInt 0 r c + burgersTable1TermInt 1 r c +
  burgersTable1TermInt 2 r c + burgersTable1TermInt 3 r c +
  burgersTable1TermInt 4 r c + burgersTable1TermInt 5 r c +
  burgersTable1TermInt 6 r c + burgersTable1TermInt 7 r c +
  burgersTable1TermInt 8 r c + burgersTable1TermInt 9 r c +
  burgersTable1TermInt 10 r c + burgersTable1TermInt 11 r c +
  burgersTable1TermInt 12 r c + burgersTable1TermInt 13 r c +
  burgersTable1TermInt 14 r c + burgersTable1TermInt 15 r c

private def burgersTargetInt (r c : ℕ) : ℤ :=
  if r < 30 then
    if c < 30 then
      let diagVal : ℤ := if r = c then 250 else 0
      let aValScaled : ℤ :=
        if c < 5 then
          if r < 5 then
            if c = r then -18
            else if c + 1 = r ∨ r + 1 = c then 9
            else 0
          else
            let a := (r - 5) / 5
            let b := (r - 5) % 5
            if a = c ∧ b = c + 1 then -75
            else if a = c ∧ b + 1 = c then 75
            else 0
        else
          if r < 5 then 0
          else
            let c1 := (c - 5) / 5
            let c2 := (c - 5) % 5
            let r1 := (r - 5) / 5
            let r2 := (r - 5) % 5
            (if c2 = r2 then
              (if c1 = r1 then -18 else if c1 + 1 = r1 ∨ r1 + 1 = c1 then 9 else 0)
             else 0) +
            (if c1 = r1 then
              (if c2 = r2 then -18 else if c2 + 1 = r2 ∨ r2 + 1 = c2 then 9 else 0)
             else 0)
      diagVal - aValScaled
    else 0
  else
    if c < 30 then 0 else if r = c then 286 else 0

private theorem burgersTable1AssembledInt_eq_target :
    ∀ r c : Fin 32, burgersTable1AssembledInt r.val c.val = burgersTargetInt r.val c.val := by
  decide

/-- Bridge: `burgersTargetInt / 250` coincides on the top-left $30 \times 30$ block with
`(burgersMatrixL 5 (9/25) (-3) (1/10))ᵀ` cast to `ℂ`. -/
private theorem burgersTargetInt_eq_burgersMatrixL (r c : Fin 32) (hr : r.val < 30)
    (hc : c.val < 30) :
    ((burgersTargetInt r.val c.val : ℤ) : ℂ) / 250 =
      (((burgersMatrixL 5 (9 / 25) (-3) (1 / 10)) ⟨c.val, hc⟩ ⟨r.val, hr⟩ : ℝ) : ℂ) := by
  have hreal : ((burgersTargetInt r.val c.val : ℤ) : ℝ) / 250 =
      burgersMatrixL 5 (9 / 25) (-3) (1 / 10) ⟨c.val, hc⟩ ⟨r.val, hr⟩ := by
    simp only [burgersTargetInt, hr, hc, ↓reduceIte, burgersMatrixL_apply, Int.cast_sub, sub_div]
    congr 1
    · by_cases hrc : c.val = r.val
      · have h1 : r.val = c.val := hrc.symm
        have h2 : (⟨c.val, hc⟩ : Fin 30) = ⟨r.val, hr⟩ := Fin.ext hrc
        simp [h1, h2]
      · have h1 : r.val ≠ c.val := fun h ↦ hrc h.symm
        have h2 : (⟨c.val, hc⟩ : Fin 30) ≠ ⟨r.val, hr⟩ :=
          fun h ↦ hrc (congrArg (Fin.val (n := 30)) h)
        simp [h1, h2]
    · rw [burgersCarlemanA_apply]
      by_cases hc5 : c.val < 5
      · by_cases hr5 : r.val < 5
        · simp only [hc5, hr5, ↓reduceIte, ↓reduceDIte, burgersF1_apply, Fin.mk.injEq]
          split_ifs <;> norm_num
        · simp only [hc5, hr5, ↓reduceIte, ↓reduceDIte, burgersF2_apply, Fin.mk.injEq]
          split_ifs <;> norm_num
      · by_cases hr5 : r.val < 5
        · simp only [hc5, hr5, ↓reduceIte, ↓reduceDIte]; norm_num
        · simp only [hc5, hr5, ↓reduceIte, ↓reduceDIte, burgersF1_apply, Fin.mk.injEq,
            Int.cast_add, add_div, mul_add]
          congr 1 <;> split_ifs <;> norm_num
  rw [← hreal]; push_cast; rfl

/-- **Exact Table 1 Assembly Theorem (`table1:Burgers_operations`, `sec:Burgers_equation`)**:
The 16-entry shift-delete-insert table of Table 1 assembles the $32 \times 32$ block-diagonal
matrix $\mathrm{blockDiag}(L^\dagger, 1.144 I_2)$ identically (with zero off-diagonal blocks,
so `blockDiag_moorePenroseInverse_eq` isolates $L^+$ with zero cross-talk), and its
subnormalization factor is $\alpha = 461 / 125 = 3.688$. -/
theorem burgersTable1_assembles_blockDiag_L_transpose :
    blockEncodeAlpha burgersTable1Vals = 461 / 125 ∧
    ∀ r c : Fin 32,
      assembledMatrix burgersTable1Vals burgersTable1Shift burgersTable1Keep r c =
        if hr : r.val < 30 then
          if hc : c.val < 30 then
            (((burgersMatrixL 5 (9 / 25) (-3) (1 / 10)) ⟨c.val, hc⟩ ⟨r.val, hr⟩ : ℝ) : ℂ)
          else 0
        else
          if c.val < 30 then 0 else if r = c then ((143 / 125 : ℝ) : ℂ) else 0 := by
  have huniv : (Finset.univ : Finset (Fin 16)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
  refine ⟨?_, fun r c ↦ ?_⟩
  · unfold blockEncodeAlpha
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, burgersTable1Vals, norm_zero]
    norm_num
  · have hterm : ∀ d : Fin 16,
        (if burgersTable1Keep d r && decide (burgersTable1Shift d c = r)
          then burgersTable1Vals d else 0) =
        ((burgersTable1TermInt d.val r.val c.val : ℤ) : ℂ) / 250 := by
      intro d
      have hkeep : burgersTable1Keep d r = burgersTable1KeepInt d.val r.val := by
        fin_cases d <;> rfl
      have hshift : decide (burgersTable1Shift d c = r) =
          decide (burgersTable1ShiftInt d.val c.val = r.val) := by
        fin_cases d <;>
          simp [burgersTable1Shift, burgersTable1ShiftInt, leftShiftPerm, rightShiftPerm,
            Fin.ext_iff]
      have hval : burgersTable1Vals d = ((burgersTable1ValsInt d.val : ℤ) : ℂ) / 250 := by
        fin_cases d <;> simp [burgersTable1Vals, burgersTable1ValsInt] <;> norm_num
      simp only [burgersTable1TermInt, hkeep, hshift]
      split_ifs
      · exact hval
      · simp
    have hcast : assembledMatrix burgersTable1Vals burgersTable1Shift burgersTable1Keep r c =
        ((burgersTable1AssembledInt r.val c.val : ℤ) : ℂ) / 250 := by
      unfold assembledMatrix
      simp only [Matrix.of_apply]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, burgersTable1AssembledInt, ← add_assoc]
      change ((burgersTable1TermInt 0 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 1 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 2 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 3 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 4 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 5 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 6 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 7 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 8 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 9 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 10 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 11 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 12 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 13 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 14 r.val c.val : ℤ) : ℂ) / 250 +
          ((burgersTable1TermInt 15 r.val c.val : ℤ) : ℂ) / 250 = _
      push_cast
      ring
    rw [hcast, burgersTable1AssembledInt_eq_target r c]
    by_cases hr : r.val < 30
    · by_cases hc : c.val < 30
      · simp only [hr, hc, ↓reduceDIte]
        exact burgersTargetInt_eq_burgersMatrixL r c hr hc
      · simp [burgersTargetInt, hr, hc]
    · by_cases hc : c.val < 30
      · simp [burgersTargetInt, hr, hc]
      · simp only [burgersTargetInt, hr, hc, ↓reduceIte, ↓reduceDIte, Fin.ext_iff]
        split_ifs <;> push_cast <;> norm_num

/-- **Table 2 Common Shift Factorizations (`table:Common_shift`, `main.tex:737`--`754`)**:
Every shift operator in Table 1 factors identically into the power-of-two elementary shifts
$L_1, L_2, L_4, L_8, L_{16}, R_1, R_4$ listed in Table 2. -/
theorem burgersTable2_shift_factorizations :
    burgersTable1Shift 0 = (leftShiftPerm 32 1).trans (leftShiftPerm 32 4) ∧
    burgersTable1Shift 5 = (rightShiftPerm 32 1).trans (rightShiftPerm 32 4) ∧
    burgersTable1Shift 6 = (leftShiftPerm 32 2).trans (leftShiftPerm 32 4) ∧
    burgersTable1Shift 7 = (leftShiftPerm 32 1).trans (leftShiftPerm 32 8) ∧
    burgersTable1Shift 8 =
      ((leftShiftPerm 32 1).trans (leftShiftPerm 32 2)).trans (leftShiftPerm 32 8) ∧
    burgersTable1Shift 9 =
      ((leftShiftPerm 32 2).trans (leftShiftPerm 32 4)).trans (leftShiftPerm 32 8) ∧
    burgersTable1Shift 11 =
      ((leftShiftPerm 32 1).trans (leftShiftPerm 32 2)).trans (leftShiftPerm 32 16) ∧
    burgersTable1Shift 12 =
      ((leftShiftPerm 32 1).trans (leftShiftPerm 32 4)).trans (leftShiftPerm 32 16) ∧
    burgersTable1Shift 13 = (leftShiftPerm 32 8).trans (leftShiftPerm 32 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [leftShiftPerm_comp, rightShiftPerm_comp] <;> rfl

/-! ### Coherent Permutations $\mathrm{P}_R$ and $\mathrm{P}_L$ (`eq:right_permute_mapping`,
`eq:left_permute_mapping`) -/

/-- Two computational basis indices $x, y \in \mathrm{Fin}\; 2^n$ differ by a single bit flip
(i.e. swapping $(x, y)$ is an elementary multi-controlled-X gate MCX). -/
def IsSingleBitFlip (x y : ℕ) : Prop :=
  ∃ b : ℕ, (x ^^^ y) = 2 ^ b

/-- Right-ended coherent permutation $\mathrm{P}_R$ on 4 data qubits (`eq:right_permute_mapping`,
`fig:A4_Permutation`), factored explicitly as a composition of 7 elementary 1-bit-flip MCX
transpositions:
- $a_1$: `0001 → 0011 → 0010` (`(1, 3)` then `(3, 2)`),
- $a_7$: `0111 → 0110` (`(7, 6)`),
- $a_{11}$: `1011 → 1010` (`(11, 10)`),
- $a_{15}$: `1111 → 0111 → 0101 → 0100` (`(15, 7)` then `(7, 5)` then `(5, 4)`). -/
def permPR : Equiv.Perm (Fin 16) :=
  (Equiv.swap (1 : Fin 16) 3).trans <|
  (Equiv.swap (3 : Fin 16) 2).trans <|
  (Equiv.swap (7 : Fin 16) 6).trans <|
  (Equiv.swap (11 : Fin 16) 10).trans <|
  (Equiv.swap (15 : Fin 16) 7).trans <|
  (Equiv.swap (7 : Fin 16) 5).trans <|
  (Equiv.swap (5 : Fin 16) 4)

/-- Left-ended coherent permutation $\mathrm{P}_L$ on 5 matrix qubits (`eq:left_permute_mapping`,
`fig:A5_Permutation`), factored explicitly as a composition of 8 elementary 1-bit-flip MCX
transpositions:
- $0$: `00000 → 01000 → 11000` (`(0, 8)` then `(8, 24)`),
- $5$: `00101 → 01101 → 11101` (`(5, 13)` then `(13, 29)`),
- $10$: `01010 → 11010` (`(10, 26)`),
- $15$: `01111 → 01011 → 11011` (`(15, 11)` then `(11, 27)`),
- $20$: `10100 → 11100` (`(20, 28)`). -/
def permPL : Equiv.Perm (Fin 32) :=
  (Equiv.swap (0 : Fin 32) 8).trans <|
  (Equiv.swap (8 : Fin 32) 24).trans <|
  (Equiv.swap (5 : Fin 32) 13).trans <|
  (Equiv.swap (13 : Fin 32) 29).trans <|
  (Equiv.swap (10 : Fin 32) 26).trans <|
  (Equiv.swap (15 : Fin 32) 11).trans <|
  (Equiv.swap (11 : Fin 32) 27).trans <|
  (Equiv.swap (20 : Fin 32) 28)

/-- Verification of $\mathrm{P}_R$ (`eq:right_permute_mapping`): every constituent swap is a
1-bit-flip MCX gate, each of the 8 $L_1$ control items $\{0, 1, 7, 8, 11, 12, 14, 15\}$ lands on
its exact target in `eq:right_permute_mapping`, and the image of the $L_1$ control set is
precisely the 8-element even-LSB set $\{x \in \mathrm{Fin}\; 16 : x \bmod 2 = 0\}$. -/
theorem permPR_spec :
    (IsSingleBitFlip 1 3 ∧ IsSingleBitFlip 3 2 ∧ IsSingleBitFlip 7 6 ∧
      IsSingleBitFlip 11 10 ∧ IsSingleBitFlip 15 7 ∧ IsSingleBitFlip 7 5 ∧
      IsSingleBitFlip 5 4) ∧
    (permPR 0 = 0 ∧ permPR 1 = 2 ∧ permPR 7 = 6 ∧ permPR 8 = 8 ∧
      permPR 11 = 10 ∧ permPR 12 = 12 ∧ permPR 14 = 14 ∧ permPR 15 = 4) ∧
    ∀ x : Fin 16,
      (x ∈ ({0, 1, 7, 8, 11, 12, 14, 15} : Finset (Fin 16)) ↔ (permPR x).val % 2 = 0) := by
  refine ⟨⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
    ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩, ?_, ?_⟩
  · decide
  · decide

/-- Verification of $\mathrm{P}_L$ (`eq:left_permute_mapping`): every constituent swap is a
1-bit-flip MCX gate, each of the 8 $D_{a_1}$ deleted rows $\{0, 5, 10, 15, 20, 25, 30, 31\}$
lands on its exact target in `eq:left_permute_mapping`, and the image of the $D_{a_1}$ row set
is precisely the 8-element `11***` block $\{x \in \mathrm{Fin}\; 32 : 24 \le x\}$. -/
theorem permPL_spec :
    (IsSingleBitFlip 0 8 ∧ IsSingleBitFlip 8 24 ∧ IsSingleBitFlip 5 13 ∧
      IsSingleBitFlip 13 29 ∧ IsSingleBitFlip 10 26 ∧ IsSingleBitFlip 15 11 ∧
      IsSingleBitFlip 11 27 ∧ IsSingleBitFlip 20 28) ∧
    (permPL 0 = 24 ∧ permPL 5 = 29 ∧ permPL 10 = 26 ∧ permPL 15 = 27 ∧
      permPL 20 = 28 ∧ permPL 25 = 25 ∧ permPL 30 = 30 ∧ permPL 31 = 31) ∧
    ∀ x : Fin 32,
      (x ∈ ({0, 5, 10, 15, 20, 25, 30, 31} : Finset (Fin 32)) ↔ 24 ≤ (permPL x).val) := by
  refine ⟨⟨⟨3, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
    ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩⟩, ?_, ?_⟩
  · decide
  · decide

/-- End-to-end block-encoding existence witness for the Burgers' $32 \times 32$ matrix
$\mathrm{blockDiag}(L^\dagger, 1.144 I_2)$ (`sec:Burgers_equation`, `table1:Burgers_operations`),
instantiating `exists_shiftDelete_isBlockEncoding` with $\alpha = 461/125$. -/
theorem burgers_blockEncoding_witness :
    let H := EuclideanSpace ℂ (Fin 16 × Bool × Fin 32)
    let e := EuclideanSpace.basisFun (Fin 16 × Bool × Fin 32) ℂ
    let S : Submodule ℂ H := Submodule.span ℂ (Set.range fun j : Fin 32 ↦ e (0, false, j))
    let A : H →ₗ[ℂ] H :=
      flagBlockOp (assembledMatrix burgersTable1Vals burgersTable1Shift burgersTable1Keep)
    ∃ U : H ≃ₗᵢ[ℂ] H, IsBlockEncoding U S S (461 / 125) A := by
  have hα_eq : blockEncodeAlpha burgersTable1Vals = 461 / 125 :=
    burgersTable1_assembles_blockDiag_L_transpose.1
  have hα_pos : 0 < blockEncodeAlpha burgersTable1Vals := by rw [hα_eq]; norm_num
  simpa [hα_eq] using
    exists_shiftDelete_isBlockEncoding burgersTable1Vals burgersTable1Shift burgersTable1Keep hα_pos

end Papers.arxiv_2510_06837
