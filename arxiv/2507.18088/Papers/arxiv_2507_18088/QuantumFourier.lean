module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekang Kwon, Jeong San Kim, "An
   Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem",
   arXiv:2507.18088, https://arxiv.org/abs/2507.18088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2507_18088.Defs
import CslibFrontier.Foundations.Analysis.Fourier.ZModMultiples
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Transform and Coset States over Finite Abelian Groups

This module formalizes Section 2.2 (`sec:QFT`) of Sekang Kwon and Jeong San Kim,
*An Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem*
(`arXiv:2507.18088`), building directly on `Cslib.Quantum.qft`
(`CslibFrontier.Foundations.Quantum.Fourier`), `Cslib.Quantum.ket`
(`CslibFrontier.Foundations.Quantum.Measurement`), and `ZMod.sum_dvd_val_stdAddChar_mul`
(`CslibFrontier.Foundations.Analysis.Fourier.ZModMultiples`):

- Eqs. `\eqref{QFT_cyclic}`–`\eqref{QFT}`: the finite abelian QFT
  `F_G = F_{N_1} ⊗ ... ⊗ F_{N_k}` (`abelianQFT`), its unitarity, exact generalized-inner-product
  characterization `F_G(x, y) = |G|^{-1/2} ω_M^{x · y}`, and the involution property
  `F_G^2 |x⟩ = |-x⟩`.
- Eq. `\eqref{coset_state}`: the uniform coset state `|r + H⟩` (`cosetState`) for any subgroup
  `H ≤ G`, its unit norm, coset invariance, and explicit coordinate-subgroup expansion.
- Eq. `\eqref{geo1}`: the cyclic geometric character sum (`geom_sum_cyclic`).
- Eqs. `\eqref{QFT_coset2}`–`\eqref{QFT_coset3}`: the exact action of `F_G` on any coset state
  `F_G |r + H⟩ = √(|H| / |G|) ∑_{t ∈ H⊥} ω_M^{r · t} |t⟩` (`abelianQFT_cosetState`) and its
  coordinate-subgroup specialization (`abelianQFT_cosetState_coordSubgroup`).
-/

public section

namespace Papers.arxiv_2507_18088

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Equations (8)–(9): Quantum Fourier Transform over `G = ⨁ ℤ_{N_j}` -/

private noncomputable def abelianQFTMatrix {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    Matrix (CyclicProd k N) (CyclicProd k N) ℂ :=
  Matrix.of fun x y ↦ ∏ j : Fin k, (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (x j) (y j)

private theorem abelianQFTMatrix_mul_star {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    abelianQFTMatrix N * star (abelianQFTMatrix N) = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm :
      ∀ z : CyclicProd k N,
        abelianQFTMatrix N x z * star (abelianQFTMatrix N) z y =
          ∏ j : Fin k,
            ((qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (x j) (z j) *
              star (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (z j) (y j)) := fun z ↦ by
    simp only [abelianQFTMatrix, Matrix.of_apply, Matrix.star_apply, star_prod,
      Finset.prod_mul_distrib]
  have hprod_sum :
      (∑ z : CyclicProd k N,
        ∏ j : Fin k,
          ((qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (x j) (z j) *
            star (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (z j) (y j))) =
      ∏ j : Fin k,
        ∑ z : ZMod (N j),
          (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (x j) z *
            star (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) z (y j) :=
    (Fintype.prod_sum (fun j z ↦
      (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (x j) z *
        star (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) z (y j))).symm
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, hprod_sum]
  have hfactor : ∀ j : Fin k,
      (∑ z : ZMod (N j),
        (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (x j) z *
          star (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) z (y j)) =
      if x j = y j then 1 else 0 := fun j ↦ by
    have hU := Matrix.mem_unitaryGroup_iff.mp (qft (N j)).2
    have hxy := congrFun (congrFun hU (x j)) (y j)
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hxy
  rw [Finset.prod_congr rfl fun j _ ↦ hfactor j]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    have hex : ∃ j : Fin k, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- **Quantum Fourier Transform over a finite abelian group** `G = ⨁_{j=1}^k ℤ_{N_j}`
(Eqs. (8)–(9) of `arXiv:2507.18088`): the tensor product `F_{N_1} ⊗ ... ⊗ F_{N_k}` of the cyclic
QFTs `Cslib.Quantum.qft (N j)`. -/
noncomputable def abelianQFT {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    unitaryGroup (CyclicProd k N) ℂ :=
  ⟨abelianQFTMatrix N, Matrix.mem_unitaryGroup_iff.mpr (abelianQFTMatrix_mul_star N)⟩

/-- Entry formula for `abelianQFT N` as the tensor product of cyclic QFTs `Cslib.Quantum.qft`
(Eq. (9) of `arXiv:2507.18088`). -/
theorem abelianQFT_apply {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] (x y : CyclicProd k N) :
    (abelianQFT N : Matrix (CyclicProd k N) (CyclicProd k N) ℂ) x y =
      ∏ j : Fin k,
        (qft (N j) : Matrix (ZMod (N j)) (ZMod (N j)) ℂ) (x j) (y j) := by
  rfl

/-- Entries of `abelianQFT N` in terms of the generalized inner product `x · y` and
`ZMod.stdAddChar`: `F_G(x, y) = |G|^{-1/2} ω_M^{x · y}`. -/
theorem abelianQFT_apply_eq_stdAddChar {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y : CyclicProd k N) :
    (abelianQFT N : Matrix (CyclicProd k N) (CyclicProd k N) ℂ) x y =
      (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) *
        ZMod.stdAddChar (genInnerProd N x y) := by
  rw [abelianQFT_apply, stdAddChar_genInnerProd_eq_prod]
  simp only [qft_apply, Finset.prod_mul_distrib]
  congr 1
  rw [card_cyclicProd N, Nat.cast_prod, Real.sqrt_prod _ (fun j _ ↦ Nat.cast_nonneg (N j)),
    ← Complex.ofReal_prod, Finset.prod_inv_distrib]

/-- Explicit exponential form of `abelianQFT N`:
`F_G(x, y) = exp(2πi (x · y) / M) / √|G|`. -/
theorem abelianQFT_apply_eq_exp {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y : CyclicProd k N) :
    (abelianQFT N : Matrix (CyclicProd k N) (CyclicProd k N) ℂ) x y =
      Complex.exp (2 * π * Complex.I * (genInnerProd N x y).val / groupLCM N) /
        Real.sqrt (Fintype.card (CyclicProd k N)) := by
  rw [abelianQFT_apply_eq_stdAddChar, ZMod.stdAddChar_apply]
  have hv : genInnerProd N x y = ((genInnerProd N x y).val : ZMod (groupLCM N)) :=
    (ZMod.natCast_zmod_val _).symm
  conv_lhs => rw [hv, ZMod.toCircle_natCast]
  rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
  congr 2

/-- Action of `abelianQFT N` on a computational basis state `|x⟩`:
`F_G |x⟩ = |G|^{-1/2} ∑_y ω_M^{x · y} |y⟩`. -/
theorem abelianQFT_ket {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] (x : CyclicProd k N) :
    unitaryEquiv (abelianQFT N) (ket x) =
      ∑ y : CyclicProd k N,
        ((((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) *
          ZMod.stdAddChar (genInnerProd N x y)) • ket y := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_ite_eq]
  rw [abelianQFT_apply_eq_stdAddChar, genInnerProd_comm]

/-- Action of `abelianQFT N` on `|0⟩`: uniform superposition over all of `G`. -/
theorem abelianQFT_ket_zero {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    unitaryEquiv (abelianQFT N) (ket (0 : CyclicProd k N)) =
      ∑ x : CyclicProd k N,
        (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) • ket x := by
  rw [abelianQFT_ket]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- Squaring `abelianQFT N` gives the negation permutation matrix: `(F_G^2)_{x, y} = δ_{x, -y}`. -/
theorem abelianQFT_mul_self_apply {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y : CyclicProd k N) :
    ((abelianQFT N : Matrix (CyclicProd k N) (CyclicProd k N) ℂ) *
      (abelianQFT N : Matrix (CyclicProd k N) (CyclicProd k N) ℂ)) x y =
      if x = -y then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : CyclicProd k N,
      (abelianQFT N : Matrix _ _ ℂ) x z * (abelianQFT N : Matrix _ _ ℂ) z y =
        (Fintype.card (CyclicProd k N) : ℂ)⁻¹ * ZMod.stdAddChar (genInnerProd N z (x + y)) := by
    intro z
    rw [abelianQFT_apply_eq_stdAddChar, abelianQFT_apply_eq_stdAddChar, mul_mul_mul_comm,
      sqrt_inv_mul_sqrt_inv, ← AddChar.map_add_eq_mul, genInnerProd_comm N x z,
      ← genInnerProd_add_right]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.mul_sum,
    sum_stdAddChar_genInnerProd_univ]
  have hcard : (Fintype.card (CyclicProd k N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (x + y = 0) ↔ x = -y := add_eq_zero_iff_eq_neg
  rw [if_congr heq rfl rfl]
  split_ifs
  · exact inv_mul_cancel₀ hcard
  · exact mul_zero _

/-- Applying `abelianQFT N` twice negates computational basis states: `F_G^2 |x⟩ = |-x⟩`. -/
theorem abelianQFT_mul_self_ket {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x : CyclicProd k N) :
    unitaryEquiv (abelianQFT N * abelianQFT N) (ket x) = ket (-x) := by
  ext y
  rw [unitaryEquiv_apply, Submonoid.coe_mul, mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact abelianQFT_mul_self_apply N y x

/-! ### Equations (10)–(13): Coset States and Their Quantum Fourier Transform -/

/-- **Coset state** `|r + H⟩ = |H|^{-1/2} ∑_{h ∈ H} |r + h⟩` (Eq. (10) of `arXiv:2507.18088`),
defined for any subgroup `H ≤ G`. -/
noncomputable def cosetState {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] (r : CyclicProd k N) :
    EuclideanSpace ℂ (CyclicProd k N) :=
  WithLp.toLp 2 fun x ↦ if x - r ∈ H then (((Real.sqrt (Fintype.card H))⁻¹ : ℝ) : ℂ) else 0

/-- Coordinate formula for `cosetState`. -/
@[simp]
theorem cosetState_apply {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] (r x : CyclicProd k N) :
    (cosetState N H r).ofLp x =
      if x - r ∈ H then (((Real.sqrt (Fintype.card H))⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- Expansion of `cosetState` as a uniform sum over `H`:
`|r + H⟩ = |H|^{-1/2} ∑_{h ∈ H} |r + h⟩`. -/
theorem cosetState_eq_sum {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] (r : CyclicProd k N) :
    cosetState N H r =
      (((Real.sqrt (Fintype.card H))⁻¹ : ℝ) : ℂ) • ∑ h : H, ket (r + h.1) := by
  ext x
  rw [cosetState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  simp only [ket_apply]
  by_cases hx : x - r ∈ H
  · rw [ite_eq_left hx]
    have hsum : (∑ h : H, (if x = r + h.1 then (1 : ℂ) else 0)) = 1 := by
      rw [Finset.sum_eq_single (⟨x - r, hx⟩ : H)]
      · simp
      · intro h _ hh
        refine ite_eq_right fun heq ↦ hh (Subtype.ext ?_)
        change h.1 = x - r
        rw [heq, add_sub_cancel_left]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, mul_one]
  · rw [ite_eq_right hx]
    have hsum : (∑ h : H, (if x = r + h.1 then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun h _ ↦ ite_eq_right fun heq ↦ hx ?_
      rw [heq, add_sub_cancel_left]
      exact h.2
    rw [hsum, mul_zero]

/-- Every coset state `|r + H⟩` is a unit vector: `‖|r + H⟩‖ = 1`. -/
theorem norm_cosetState {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] (r : CyclicProd k N) :
    ‖cosetState N H r‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : CyclicProd k N,
      ‖(cosetState N H r).ofLp x‖ ^ 2 =
        if x - r ∈ H then (Fintype.card H : ℝ)⁻¹ else 0 := fun x ↦ by
    rw [cosetState_apply]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : #(Finset.univ.filter fun x : CyclicProd k N ↦ x - r ∈ H) = Fintype.card H := by
    rw [Fintype.card_subtype]
    refine Finset.card_equiv (Equiv.subRight r) fun x ↦ ?_
    simp
  rw [hcard]
  have hpos : (Fintype.card H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩).ne'
  exact mul_inv_cancel₀ hpos

/-- `cosetState N H r` depends only on the coset `r + H`. -/
theorem cosetState_eq_of_sub_mem {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] {r₁ r₂ : CyclicProd k N}
    (h : r₁ - r₂ ∈ H) :
    cosetState N H r₁ = cosetState N H r₂ := by
  ext x
  simp only [cosetState_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro hx
    have : x - r₂ = (x - r₁) + (r₁ - r₂) := by abel
    rw [this]
    exact H.add_mem hx h
  · intro hx
    have : x - r₁ = (x - r₂) - (r₁ - r₂) := by abel
    rw [this]
    exact H.sub_mem hx h

/-- **Equation (10) (`coset_state`) of `arXiv:2507.18088`**: explicit coordinate-tuple expansion
of `|r + H⟩` for `H = ⨁_{j=1}^k ⟨h_j⟩` with `h_j ∣ N_j`. -/
theorem cosetState_coordSubgroup_eq_sum {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) (r : CyclicProd k N) :
    cosetState N (coordSubgroup N h) r =
      (((Real.sqrt (Fintype.card (coordSubgroup N h)))⁻¹ : ℝ) : ℂ) •
        ∑ q : ∀ j : Fin k, Fin (N j / h j),
          ket (fun j ↦ r j + (((q j).val * h j : ℕ) : ZMod (N j))) := by
  rw [cosetState_eq_sum]
  congr 1
  have hhpos : ∀ j, 0 < h j := fun j ↦
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne (N j) (Nat.eq_zero_of_zero_dvd (h0 ▸ hh j))
  let e : (∀ j : Fin k, Fin (N j / h j)) ≃ coordSubgroup N h :=
    { toFun := fun q ↦ ⟨fun j ↦ (((q j).val * h j : ℕ) : ZMod (N j)),
        (mem_coordSubgroup_iff_dvd_val N h hh _).mpr fun j ↦ by
          have hlt : (q j).val * h j < N j :=
            (Nat.lt_div_iff_mul_lt_of_dvd (hhpos j).ne' (hh j)).mp (q j).2
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left _ _⟩
      invFun := fun x j ↦
        ⟨(x.1 j).val / h j, Nat.div_lt_div_of_lt_of_dvd (hh j) (ZMod.val_lt (x.1 j))⟩
      left_inv := fun q ↦ by
        ext j
        have hlt : (q j).val * h j < N j :=
          (Nat.lt_div_iff_mul_lt_of_dvd (hhpos j).ne' (hh j)).mp (q j).2
        change ((((q j).val * h j : ℕ) : ZMod (N j)).val) / h j = (q j).val
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ (hhpos j)]
      right_inv := fun x ↦ by
        apply Subtype.ext
        ext j
        have hdvd := (mem_coordSubgroup_iff_dvd_val N h hh x.1).mp x.2 j
        change (((x.1 j).val / h j * h j : ℕ) : ZMod (N j)) = x.1 j
        rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val] }
  exact (Fintype.sum_equiv e _ _ fun q ↦ rfl).symm

/-- **Equation (11) (`geo1`) of `arXiv:2507.18088`**: geometric character sum over a cyclic
subgroup `⟨h⟩ ≤ ℤ_N` for `h ∣ N`:
`∑_{q = 0}^{N / h - 1} ω_N^{q h l} = N / h` if `(N / h) ∣ l.val`, and `0` otherwise. -/
theorem geom_sum_cyclic {N h : ℕ} [NeZero N] (hh : h ∣ N) (l : ZMod N) :
    ∑ q ∈ Finset.range (N / h), ZMod.stdAddChar (((q * h : ℕ) : ZMod N) * l) =
      if N / h ∣ l.val then ((N / h : ℕ) : ℂ) else 0 := by
  have hhpos : 0 < h :=
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ hh))
  rw [← ZMod.sum_dvd_val_stdAddChar_mul hh l, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q ↦ ((q * h : ℕ) : ZMod N)) (fun x ↦ x.val / h) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : q * h < N := (Nat.lt_div_iff_mul_lt_of_dvd hhpos.ne' hh).mp hq
    rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_left _ _
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_range]
    exact Nat.div_lt_div_of_lt_of_dvd hh (ZMod.val_lt x)
  · intro q hq
    simp only [Finset.mem_range] at hq
    have hlt : q * h < N := (Nat.lt_div_iff_mul_lt_of_dvd hhpos.ne' hh).mp hq
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hhpos]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Nat.div_mul_cancel hx, ZMod.natCast_zmod_val]
  · intro _ _
    rfl

/-- **Equation (13) (`QFT_coset3`) of `arXiv:2507.18088` (generalized to any subgroup `H ≤ G`)**:
applying `F_G` to `|r + H⟩` yields the phase-weighted uniform superposition over `H⊥`:
`F_G |r + H⟩ = √(|H| / |G|) ∑_{t ∈ H⊥} ω_M^{r · t} |t⟩`. -/
theorem abelianQFT_cosetState {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] (r : CyclicProd k N) :
    unitaryEquiv (abelianQFT N) (cosetState N H r) =
      ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) •
        ∑ t : orthogonalSubgroup N H,
          ZMod.stdAddChar (genInnerProd N r t.1) • ket t.1 := by
  ext y
  rw [cosetState_eq_sum, map_smul, map_sum, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_apply]
  have hterm : ∀ h : H,
      (unitaryEquiv (abelianQFT N) (ket (r + h.1))).ofLp y =
        (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) *
          ZMod.stdAddChar (genInnerProd N r y) *
          ZMod.stdAddChar (genInnerProd N y h.1) := fun h ↦ by
    rw [abelianQFT_ket, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [genInnerProd_add_left, AddChar.map_add_eq_mul, genInnerProd_comm N h.1 y, mul_assoc]
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h, ← Finset.mul_sum,
    sum_stdAddChar_genInnerProd_subgroup]
  have hrhs_sum :
      (∑ t : orthogonalSubgroup N H,
        (ZMod.stdAddChar (genInnerProd N r t.1) • ket t.1).ofLp y) =
      if y ∈ orthogonalSubgroup N H then ZMod.stdAddChar (genInnerProd N r y) else 0 := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hy : y ∈ orthogonalSubgroup N H
    · rw [ite_eq_left hy, Finset.sum_eq_single (⟨y, hy⟩ : orthogonalSubgroup N H)]
      · simp
      · intro t _ ht
        exact ite_eq_right fun heq ↦ ht (Subtype.ext heq.symm)
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hy]
      exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun (heq : y = t.1) ↦ hy (heq ▸ t.2)
  rw [hrhs_sum]
  split_ifs with hy
  · have hHpos : (0 : ℝ) < Fintype.card H :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩)
    have hcoeff :
        (((Real.sqrt (Fintype.card H))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) *
            ZMod.stdAddChar (genInnerProd N r y) * (Fintype.card H : ℂ)) =
        ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) *
          ZMod.stdAddChar (genInnerProd N r y) := by
      have hreal :
          (Real.sqrt (Fintype.card H))⁻¹ * (Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ *
            (Fintype.card H : ℝ) =
          Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv]
        have hsq : Real.sqrt (Fintype.card H) * Real.sqrt (Fintype.card H) = Fintype.card H :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hsqrt_ne : Real.sqrt (Fintype.card H) ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
        calc (Real.sqrt (Fintype.card H))⁻¹ * (Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ *
              (Fintype.card H : ℝ)
            = ((Real.sqrt (Fintype.card H))⁻¹ *
                (Real.sqrt (Fintype.card H) * Real.sqrt (Fintype.card H))) *
                (Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ := by
              rw [hsq]; ring
          _ = Real.sqrt (Fintype.card H) * (Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
      calc (((Real.sqrt (Fintype.card H))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) *
              ZMod.stdAddChar (genInnerProd N r y) * (Fintype.card H : ℂ))
          = ((((Real.sqrt (Fintype.card H))⁻¹ * (Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ *
              (Fintype.card H : ℝ)) : ℝ) : ℂ) * ZMod.stdAddChar (genInnerProd N r y) := by
            push_cast; ring
        _ = ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) *
              ZMod.stdAddChar (genInnerProd N r y) := by
            rw [hreal]
    exact hcoeff
  · simp

/-- **Equation (12) (`QFT_coset2`) of `arXiv:2507.18088`**: coordinate-tuple specialization of
`abelianQFT_cosetState` to `H = ⨁_{j=1}^k ⟨h_j⟩` with `h_j ∣ N_j`. -/
theorem abelianQFT_cosetState_coordSubgroup {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) (r : CyclicProd k N) :
    unitaryEquiv (abelianQFT N) (cosetState N (coordSubgroup N h) r) =
      ((Real.sqrt ((Fintype.card (coordSubgroup N h) : ℝ) /
        Fintype.card (CyclicProd k N)) : ℝ) : ℂ) •
        ∑ t : ∀ j : Fin k, Fin (h j),
          (∏ j : Fin k,
            ZMod.stdAddChar (r j * (((t j).val * (N j / h j) : ℕ) : ZMod (N j)))) •
            ket (fun j : Fin k ↦ (((t j).val * (N j / h j) : ℕ) : ZMod (N j))) := by
  rw [abelianQFT_cosetState]
  congr 1
  have hhpos : ∀ j, 0 < h j := fun j ↦
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne (N j) (Nat.eq_zero_of_zero_dvd (h0 ▸ hh j))
  have hdpos : ∀ j, 0 < N j / h j := fun j ↦
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos (N j)) (hh j)) (hhpos j)
  let e : (∀ j : Fin k, Fin (h j)) ≃ orthogonalSubgroup N (coordSubgroup N h) :=
    { toFun := fun t ↦ ⟨fun j ↦ (((t j).val * (N j / h j) : ℕ) : ZMod (N j)),
        (mem_orthogonalSubgroup_coordSubgroup_iff N h hh _).mpr fun j ↦ by
          have hlt : (t j).val * (N j / h j) < N j := by
            calc (t j).val * (N j / h j) < h j * (N j / h j) :=
                  Nat.mul_lt_mul_of_pos_right (t j).2 (hdpos j)
              _ = N j := Nat.mul_div_cancel' (hh j)
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left _ _⟩
      invFun := fun x j ↦
        ⟨(x.1 j).val / (N j / h j), by
          rw [Nat.div_lt_iff_lt_mul (hdpos j), Nat.mul_div_cancel' (hh j)]
          exact ZMod.val_lt (x.1 j)⟩
      left_inv := fun t ↦ by
        ext j
        have hlt : (t j).val * (N j / h j) < N j := by
          calc (t j).val * (N j / h j) < h j * (N j / h j) :=
                Nat.mul_lt_mul_of_pos_right (t j).2 (hdpos j)
            _ = N j := Nat.mul_div_cancel' (hh j)
        change ((((t j).val * (N j / h j) : ℕ) : ZMod (N j)).val) / (N j / h j) = (t j).val
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ (hdpos j)]
      right_inv := fun x ↦ by
        apply Subtype.ext
        ext j
        have hdvd := (mem_orthogonalSubgroup_coordSubgroup_iff N h hh x.1).mp x.2 j
        change (((x.1 j).val / (N j / h j) * (N j / h j) : ℕ) : ZMod (N j)) = x.1 j
        rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val] }
  refine (Fintype.sum_equiv e _ _ fun t ↦ ?_).symm
  simp only [e, Equiv.coe_fn_mk, stdAddChar_genInnerProd_eq_prod]

end Papers.arxiv_2507_18088
