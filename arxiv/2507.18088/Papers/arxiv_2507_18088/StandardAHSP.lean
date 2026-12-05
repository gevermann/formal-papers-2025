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

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Register
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2507_18088.QuantumFourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Quantum Algorithm for the Abelian Hidden Subgroup Problem

This module formalizes Section 3 (`sec:stan`, Eqs. `\eqref{U_f}`–`\eqref{stan:outcome}`) of
Sekang Kwon and Jeong San Kim, *An Initialization-free Quantum Algorithm for General Abelian
Hidden Subgroup Problem* (`arXiv:2507.18088`), building directly on `Cslib.Quantum.{ket, prodState,
onFirst, unitaryEquiv, measure, condState, postMeasure}` and
`Cslib.Probability.PMF.uniformOfFinset`.

All results are proved for an arbitrary subgroup `H ≤ G = ⨁_{j=1}^k ℤ_{N_j}` (strictly
generalizing Eq. `\eqref{decompsH}`):

- `abelianAddOracle` (Eq. `\eqref{U_f}`): the quantum oracle `U_f |x⟩|y⟩ = |x⟩|y + f(x)⟩`.
- `standardInit`, `standardState1`, `standardState2`, `standardState3` (Eqs. `\eqref{stan:initial}`–
  `\eqref{stan:QFT2}`): the four stages of the standard AHSP circuit and their coset/Fourier
  expansions (`standardState2_eq_coset_sum`, `standardState3_eq_sum`).
- `standardMeasureProb_eq` (Eq. `\eqref{stan:prob}`) and `standardMeasure_eq_uniform`: measuring
  register `A` yields the exact uniform distribution over `H⊥`, with probability `|H| / |G|` on
  each `τ ∈ H⊥` and `0` otherwise.
- `standardPostMeasure_eq` (Eq. `\eqref{stan:outcome}`) and `standardPostMeasure_ne_smul_ket_zero`:
  after obtaining `t ∈ H⊥`, the auxiliary register `B` collapses to
  `√(|H| / |G|) ∑_{r ∈ R} ω_M^{r · t} |f(r)⟩`, which differs from `|0⟩_B` (even up to global phase)
  whenever `H ≠ ⊤`.
-/

public section

namespace Papers.arxiv_2507_18088

open Matrix Finset Cslib.Quantum

/-! ### Equation (14): Quantum Oracle `U_f` -/

/-- **Quantum oracle** `U_f |x⟩_A |y⟩_B = |x⟩_A |y + f(x)⟩_B` (Eq. (14) / `\eqref{U_f}` of
`arXiv:2507.18088`), defined for any additive group `Y` as the shear permutation unitary on
`CyclicProd k N × Y` (generalizing `Cslib.Quantum.addOracle`). -/
noncomputable def abelianAddOracle {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y) :
    unitaryGroup (CyclicProd k N × Y) ℂ :=
  let σ : Equiv.Perm (CyclicProd k N × Y) :=
    Equiv.prodShear (Equiv.refl _) fun x ↦ Equiv.addRight (f x)
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
      ← permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩

/-- Action of `abelianAddOracle f` on computational basis states:
`U_f |x, y⟩ = |x, y + f(x)⟩` (Eq. `\eqref{U_f}`). -/
theorem unitaryEquiv_abelianAddOracle_ket {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y)
    (x : CyclicProd k N) (y : Y) :
    unitaryEquiv (abelianAddOracle f) (ket (x, y)) = ket (x, y + f x) := by
  ext ⟨x', y'⟩
  rw [unitaryEquiv_apply, abelianAddOracle, permMatrix_mulVec]
  simp only [Function.comp_apply, ket_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.prodShear_apply,
    Equiv.refl_apply, Equiv.coe_addRight, Prod.mk.injEq]

/-- Matrix entries of `abelianAddOracle f`:
`(U_f)_{(x', y'), (x, y)} = 1` iff `x' = x` and `y' = y + f x`, else `0`. -/
theorem abelianAddOracle_apply {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y)
    (p q : CyclicProd k N × Y) :
    (abelianAddOracle f : Matrix (CyclicProd k N × Y) (CyclicProd k N × Y) ℂ) p q =
      if p = (q.1, q.2 + f q.1) then 1 else 0 := by
  have h := congrArg (fun v : EuclideanSpace ℂ (CyclicProd k N × Y) ↦ v.ofLp p)
    (unitaryEquiv_abelianAddOracle_ket f q.1 q.2)
  rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] at h
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

/-! ### Equations (15)–(17): Stages of the Standard AHSP Circuit -/

/-- Initial state `|ψ_0⟩_{AB} = |0⟩_A |0⟩_B` (Eq. `\eqref{stan:initial}`). -/
noncomputable def standardInit {k : ℕ} (N : Fin k → ℕ) (Y : Type*)
    [AddGroup Y] [DecidableEq Y] : EuclideanSpace ℂ (CyclicProd k N × Y) :=
  ket ((0 : CyclicProd k N), (0 : Y))

/-- State `|ψ_1⟩_{AB} = (F_G ⊗ I_B) |ψ_0⟩_{AB}` (Eq. `\eqref{stan:QFT}`). -/
noncomputable def standardState1 {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] (Y : Type*)
    [AddGroup Y] [Fintype Y] [DecidableEq Y] : EuclideanSpace ℂ (CyclicProd k N × Y) :=
  unitaryEquiv (onFirst (abelianQFT N)) (standardInit N Y)

/-- State `|ψ_2⟩_{AB} = U_f |ψ_1⟩_{AB}` (Eq. `\eqref{stan:U_f}`). -/
noncomputable def standardState2 {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y) :
    EuclideanSpace ℂ (CyclicProd k N × Y) :=
  unitaryEquiv (abelianAddOracle f) (standardState1 N Y)

/-- Final pre-measurement state `|ψ_3⟩_{AB} = (F_G ⊗ I_B) |ψ_2⟩_{AB}`
(Eq. `\eqref{stan:QFT2}`). -/
noncomputable def standardState3 {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y) :
    EuclideanSpace ℂ (CyclicProd k N × Y) :=
  unitaryEquiv (onFirst (abelianQFT N)) (standardState2 f)

/-- Combined single-round unitary `(F_G ⊗ I_B) U_f (F_G ⊗ I_B)` of the standard AHSP algorithm
(uses `1` oracle query and `2` QFTs `F_G`). -/
noncomputable def standardAhspUnitary {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y) :
    unitaryGroup (CyclicProd k N × Y) ℂ :=
  onFirst (abelianQFT N) * abelianAddOracle f * onFirst (abelianQFT N)

/-- `standardState3 f` equals `standardAhspUnitary f` applied to `|0, 0⟩`. -/
theorem standardState3_eq_unitary {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y) :
    standardState3 f = unitaryEquiv (standardAhspUnitary f) (standardInit N Y) := by
  simp [standardState3, standardState2, standardState1, standardAhspUnitary, unitaryEquiv_mul]

/-- `standardState3 f` is a unit vector: `‖|ψ_3⟩‖ = 1`. -/
theorem norm_standardState3 {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y) :
    ‖standardState3 f‖ = 1 := by
  rw [standardState3, standardState2, standardState1, standardInit,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    norm_ket]

/-- Helper: `(U ⊗ I_B)` acts on a product state `ψ ⊗ φ` as `(U ψ) ⊗ φ`. -/
theorem unitaryEquiv_onFirst_prodState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    unitaryEquiv (onFirst (κ := κ) U) (prodState ψ φ) = prodState (unitaryEquiv U ψ) φ := by
  ext ⟨i, k⟩
  rw [unitaryEquiv_apply, coe_onFirst, kronecker_mulVec_prodState, prodState_apply,
    unitaryEquiv_apply, Matrix.one_mulVec]

/-- **Equation `\eqref{stan:QFT}`**: `|ψ_1⟩_{AB} = |G|^{-1/2} ∑_{x ∈ G} |x⟩_A |0⟩_B`. -/
theorem standardState1_eq {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] (Y : Type*)
    [AddGroup Y] [Fintype Y] [DecidableEq Y] :
    standardState1 N Y =
      ∑ x : CyclicProd k N,
        (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) • ket (x, (0 : Y)) := by
  rw [standardState1, standardInit, ← prodState_ket, unitaryEquiv_onFirst_prodState,
    abelianQFT_ket_zero]
  ext ⟨x, y⟩
  rw [prodState_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, Prod.mk.injEq, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_and]

/-- **Equation `\eqref{stan:U_f}`**: `|ψ_2⟩_{AB} = |G|^{-1/2} ∑_{x ∈ G} |x⟩_A |f(x)⟩_B`. -/
theorem standardState2_eq {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (f : CyclicProd k N → Y) :
    standardState2 f =
      ∑ x : CyclicProd k N,
        (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) • ket (x, f x) := by
  rw [standardState2, standardState1_eq, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, unitaryEquiv_abelianAddOracle_ket, zero_add]

/-- Canonical bijection splitting `G` into cosets `(q : G ⧸ H) × (h : H)` along any choice of
coset representatives `rep : (G ⧸ H) → G` with `∀ q, (rep q : G ⧸ H) = q`. -/
def cosetSplitEquiv {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (rep : (G ⧸ H) → G) (hrep : ∀ q, (rep q : G ⧸ H) = q) :
    (G ⧸ H) × H ≃ G where
  toFun p := rep p.1 + p.2.1
  invFun x :=
    ⟨(x : G ⧸ H), ⟨x - rep (x : G ⧸ H), by
      have hq : (rep (x : G ⧸ H) : G ⧸ H) = (x : G ⧸ H) := hrep (x : G ⧸ H)
      rw [QuotientAddGroup.eq] at hq
      simpa [sub_eq_add_neg, add_comm] using hq⟩⟩
  left_inv p := by
    rcases p with ⟨q, ⟨h, hh⟩⟩
    have hq : ((rep q + h : G) : G ⧸ H) = q := by
      have h1 : ((rep q + h : G) : G ⧸ H) = (rep q : G ⧸ H) := by
        rw [QuotientAddGroup.eq]
        simpa using H.neg_mem hh
      rw [h1, hrep q]
    ext
    · exact hq
    · change (rep q + h) - rep ((rep q + h : G) : G ⧸ H) = h
      rw [hq, add_sub_cancel_left]
  right_inv x := by
    change rep (x : G ⧸ H) + (x - rep (x : G ⧸ H)) = x
    abel

/-- Application formula for `cosetSplitEquiv`. -/
@[simp]
theorem cosetSplitEquiv_apply {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (rep : (G ⧸ H) → G) (hrep : ∀ q, (rep q : G ⧸ H) = q) (p : (G ⧸ H) × H) :
    cosetSplitEquiv H rep hrep p = rep p.1 + p.2.1 := by
  rfl

/-- **Equation `\eqref{stan:U_f_coset}`** (generalized to any subgroup `H ≤ G` and any coset
representative section `rep : (G ⧸ H) → G`):
`|ψ_2⟩_{AB} = √(|H| / |G|) ∑_{r ∈ R} |r + H⟩_A |f(r)⟩_B`. -/
theorem standardState2_eq_coset_sum {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    [DecidablePred (· ∈ H)] {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q) :
    standardState2 f =
      ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) •
        ∑ q : CyclicProd k N ⧸ H, prodState (cosetState N H (rep q)) (ket (f (rep q))) := by
  rw [standardState2_eq]
  have hsum :
      (∑ x : CyclicProd k N,
        (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) • ket (x, f x)) =
      ∑ q : CyclicProd k N ⧸ H, ∑ h : H,
        (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) •
          ket (rep q + h.1, f (rep q)) := by
    rw [← Fintype.sum_prod_type',
      ← Fintype.sum_equiv (cosetSplitEquiv H rep hrep)
        (fun p ↦ (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) •
          ket (rep p.1 + p.2.1, f (rep p.1)))
        (fun x ↦ (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) • ket (x, f x))]
    intro ⟨q, h⟩
    simp [cosetSplitEquiv, hf.map_add_of_mem (rep q) h.2]
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [cosetState_eq_sum, prodState_smul_left, smul_smul, ← Finset.smul_sum]
  have hcoeff :
      ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card H))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) := by
    have hHpos : (0 : ℝ) < Fintype.card H :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩)
    have hreal :
        Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) *
          (Real.sqrt (Fintype.card H))⁻¹ =
        (Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv, mul_right_comm,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hHpos).ne', one_mul]
    exact_mod_cast hreal
  rw [hcoeff]
  congr 1
  ext ⟨x, y⟩
  rw [prodState_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← prodState_ket, prodState_apply]

/-- **Equation `\eqref{stan:QFT2}`** (generalized to any subgroup `H ≤ G`):
`|ψ_3⟩_{AB} = (|H| / |G|) ∑_{r ∈ R} ∑_{t ∈ H⊥} ω_M^{r · t} |t⟩_A |f(r)⟩_B`. -/
theorem standardState3_eq_sum {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    [DecidablePred (· ∈ H)] {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q) :
    standardState3 f =
      ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)) •
        ∑ q : CyclicProd k N ⧸ H, ∑ t : orthogonalSubgroup N H,
          ZMod.stdAddChar (genInnerProd N (rep q) t.1) • ket (t.1, f (rep q)) := by
  rw [standardState3, standardState2_eq_coset_sum H hf rep hrep, map_smul, map_sum]
  have hterm : ∀ q : CyclicProd k N ⧸ H,
      unitaryEquiv (onFirst (abelianQFT N)) (prodState (cosetState N H (rep q)) (ket (f (rep q)))) =
        ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) •
          ∑ t : orthogonalSubgroup N H,
            ZMod.stdAddChar (genInnerProd N (rep q) t.1) • ket (t.1, f (rep q)) := fun q ↦ by
    rw [unitaryEquiv_onFirst_prodState, abelianQFT_cosetState, prodState_smul_left]
    congr 1
    ext ⟨x, y⟩
    rw [prodState_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← prodState_ket, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
      prodState_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.smul_sum, smul_smul]
  congr 1
  have hreal :
      Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) *
        Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) =
      (Fintype.card H : ℝ) / Fintype.card (CyclicProd k N) :=
    Real.mul_self_sqrt (by positivity)
  rw [← Complex.ofReal_mul, hreal, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast]

/-! ### Equations (17)–(18): Measurement Distribution and Post-Measurement Auxiliary State -/

/-- Exact conditional state of register `B` after measuring outcome `τ` on register `A`
of `|ψ_3⟩_{AB}`. -/
theorem standardCondState_eq {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    [DecidablePred (· ∈ H)] {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q) (τ : CyclicProd k N) :
    condState τ (standardState3 f) =
      if τ ∈ orthogonalSubgroup N H then
        ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)) •
          ∑ q : CyclicProd k N ⧸ H,
            ZMod.stdAddChar (genInnerProd N (rep q) τ) • ket (f (rep q))
      else 0 := by
  rw [standardState3_eq_sum H hf rep hrep]
  ext y
  rw [condState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  have hinner : ∀ q : CyclicProd k N ⧸ H,
      (∑ t : orthogonalSubgroup N H,
        ZMod.stdAddChar (genInnerProd N (rep q) t.1) • ket (t.1, f (rep q))).ofLp (τ, y) =
      if τ ∈ orthogonalSubgroup N H then
        (ZMod.stdAddChar (genInnerProd N (rep q) τ) • ket (f (rep q))).ofLp y
      else 0 := fun q ↦ by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, Prod.mk.injEq, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hτ : τ ∈ orthogonalSubgroup N H
    · rw [ite_eq_left hτ, Finset.sum_eq_single (⟨τ, hτ⟩ : orthogonalSubgroup N H)]
      · simp
      · intro t _ ht
        exact ite_eq_right fun hpair ↦ ht (Subtype.ext hpair.1.symm)
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hτ]
      refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun hpair ↦ hτ ?_
      have : τ = t.1 := hpair.1
      exact this ▸ t.2
  rw [Finset.sum_congr rfl fun q _ ↦ hinner q]
  by_cases hτ : τ ∈ orthogonalSubgroup N H
  · simp [hτ]
  · simp [hτ]

/-- **Equation `\eqref{stan:prob}`**: measuring register `A` of `|ψ_3⟩_{AB}` yields outcome `τ`
with probability `|H| / |G|` when `τ ∈ H⊥` and `0` otherwise. -/
theorem standardMeasureProb_eq {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    [DecidablePred (· ∈ H)] {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f)
    (τ : CyclicProd k N) :
    ‖condState τ (standardState3 f)‖ ^ 2 =
      if τ ∈ orthogonalSubgroup N H then
        (Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)
      else 0 := by
  let rep : (CyclicProd k N ⧸ H) → CyclicProd k N := Quotient.out
  have hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q := Quotient.out_eq
  rw [standardCondState_eq H hf rep hrep τ]
  split_ifs with hτ
  · rw [norm_smul, mul_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_pow]
    have hnorm_sum :
        ‖∑ q : CyclicProd k N ⧸ H,
            ZMod.stdAddChar (genInnerProd N (rep q) τ) • ket (f (rep q))‖ ^ 2 =
          (Fintype.card (CyclicProd k N ⧸ H) : ℝ) := by
      have hinj : Function.Injective (fun q : CyclicProd k N ⧸ H ↦ f (rep q)) := fun q₁ q₂ hq ↦ by
        have := (hf.eq_iff (rep q₁) (rep q₂)).mp hq
        rwa [hrep q₁, hrep q₂] at this
      rw [EuclideanSpace.norm_sq_eq]
      have hentry : ∀ y : Y,
          ‖(∑ q : CyclicProd k N ⧸ H,
              ZMod.stdAddChar (genInnerProd N (rep q) τ) • ket (f (rep q))).ofLp y‖ ^ 2 =
            if ∃ q : CyclicProd k N ⧸ H, f (rep q) = y then 1 else 0 := fun y ↦ by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        by_cases hy : ∃ q : CyclicProd k N ⧸ H, f (rep q) = y
        · obtain ⟨q₀, hq₀⟩ := hy
          rw [ite_eq_left ⟨q₀, hq₀⟩, Finset.sum_eq_single q₀]
          · rw [ite_eq_left hq₀.symm, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]
          · intro q _ hq
            exact ite_eq_right fun heq ↦ hq (hinj (heq.symm.trans hq₀.symm))
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [ite_eq_right hy]
          have h0 : (∑ q : CyclicProd k N ⧸ H,
              if y = f (rep q) then (ZMod.stdAddChar (genInnerProd N (rep q) τ) : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun heq ↦ hy ⟨q, heq.symm⟩
          rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [Finset.sum_congr rfl fun y _ ↦ hentry y, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard :
          #(Finset.univ.filter fun y : Y ↦ ∃ q : CyclicProd k N ⧸ H, f (rep q) = y) =
            Fintype.card (CyclicProd k N ⧸ H) := by
        have himg :
            (Finset.univ.filter fun y : Y ↦ ∃ q : CyclicProd k N ⧸ H, f (rep q) = y) =
              Finset.univ.image (fun q : CyclicProd k N ⧸ H ↦ f (rep q)) := by
          ext y
          simp
        rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
      rw [hcard]
    rw [hnorm_sum]
    have hlag :
        (Fintype.card (CyclicProd k N ⧸ H) : ℝ) * (Fintype.card H : ℝ) =
          (Fintype.card (CyclicProd k N) : ℝ) := by
      have hN := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      simp only [Nat.card_eq_fintype_card] at hN
      exact_mod_cast hN.symm
    have hGne : (Fintype.card (CyclicProd k N) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hHne : (Fintype.card H : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩).ne'
    have hquot :
        (Fintype.card (CyclicProd k N ⧸ H) : ℝ) =
          (Fintype.card (CyclicProd k N) : ℝ) / (Fintype.card H : ℝ) := by
      rw [eq_div_iff hHne]
      exact hlag
    rw [hquot]
    field_simp
  · simp

/-- **Exact measurement distribution of the standard AHSP algorithm**: measuring register `A` of
`|ψ_3⟩_{AB}` produces the uniform distribution over `H⊥`. -/
theorem standardMeasure_eq_uniform {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    [DecidablePred (· ∈ H)] {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f) :
    (measure (standardState3 f) (norm_standardState3 f)).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter (· ∈ orthogonalSubgroup N H))
        (Finset.filter_nonempty_iff.mpr
          ⟨0, Finset.mem_univ _, (orthogonalSubgroup N H).zero_mem⟩) := by
  ext τ
  rw [measure_map_fst_apply, standardMeasureProb_eq H hf τ,
    Cslib.Probability.PMF.uniformOfFinset_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hτ
  · have hcard := card_mul_card_orthogonalSubgroup N H
    have hHpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩
    have hGpos : 0 < Fintype.card (CyclicProd k N) := Fintype.card_pos
    have hOpos : 0 < Fintype.card (orthogonalSubgroup N H) :=
      Fintype.card_pos_iff.mpr ⟨⟨0, (orthogonalSubgroup N H).zero_mem⟩⟩
    have hratio :
        (Fintype.card H : ℝ) / Fintype.card (CyclicProd k N) =
          (Fintype.card (orthogonalSubgroup N H) : ℝ)⁻¹ := by
      have hC : (Fintype.card H : ℝ) * (Fintype.card (orthogonalSubgroup N H) : ℝ) =
          (Fintype.card (CyclicProd k N) : ℝ) := by exact_mod_cast hcard
      rw [div_eq_iff (Nat.cast_ne_zero.mpr hGpos.ne'), ← hC, mul_comm (Fintype.card H : ℝ),
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hOpos.ne'), one_mul]
    rw [hratio, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hOpos), ENNReal.ofReal_natCast,
      ← Fintype.card_subtype]
  · exact ENNReal.ofReal_zero

/-- **Equation (18) (`stan:outcome`)**: upon measuring `t ∈ H⊥` on register `A` of `|ψ_3⟩_{AB}`,
the post-measurement state of auxiliary register `B` is
`√(|H| / |G|) ∑_{r ∈ R} ω_M^{r · t} |f(r)⟩_B`. -/
theorem standardPostMeasure_eq {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    [DecidablePred (· ∈ H)] {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q) {t : CyclicProd k N}
    (ht : t ∈ orthogonalSubgroup N H) :
    postMeasure t (standardState3 f) =
      ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) •
        ∑ q : CyclicProd k N ⧸ H,
          ZMod.stdAddChar (genInnerProd N (rep q) t) • ket (f (rep q)) := by
  have hnorm :
      ‖condState t (standardState3 f)‖ =
        Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) := by
    have hsq := standardMeasureProb_eq H hf t
    rw [ite_eq_left ht] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [postMeasure_def, hnorm, standardCondState_eq H hf rep hrep t, ite_eq_left ht, smul_smul]
  congr 1
  have hHpos : (0 : ℝ) < Fintype.card H :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩)
  have hGpos : (0 : ℝ) < Fintype.card (CyclicProd k N) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < (Fintype.card H : ℝ) / Fintype.card (CyclicProd k N) := div_pos hHpos hGpos
  have hreal :
      (Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)))⁻¹ *
        ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) =
      Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) := by
    set s := Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N))
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (Fintype.card H : ℝ) / Fintype.card (CyclicProd k N) = s * s :=
      (Real.mul_self_sqrt hpos.le).symm
    rw [hsq, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, hreal]

/-- Whenever `H ≠ ⊤`, the standard AHSP post-measurement state of auxiliary register `B` is never
equal to `|0⟩_B` (even up to a global phase `c ∈ ℂ`), explaining why standard AHSP requires
re-initializing register `B` in every round (lines 280–286 of `arXiv:2507.18088`). -/
theorem standardPostMeasure_ne_smul_ket_zero {k : ℕ} {N : Fin k → ℕ} [∀ j, NeZero (N j)] {Y : Type*}
    [AddGroup Y] [Fintype Y] [DecidableEq Y] (H : AddSubgroup (CyclicProd k N))
    {f : CyclicProd k N → Y} (hf : HidesAddSubgroup H f)
    (hproper : H ≠ ⊤) {t : CyclicProd k N} (ht : t ∈ orthogonalSubgroup N H) (c : ℂ) :
    postMeasure t (standardState3 f) ≠ c • ket (0 : Y) := by
  classical
  let rep : (CyclicProd k N ⧸ H) → CyclicProd k N := Quotient.out
  have hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q := Quotient.out_eq
  intro heq
  rw [standardPostMeasure_eq H hf rep hrep ht] at heq
  have hex : ∃ x : CyclicProd k N, x ∉ H := by
    by_contra hall
    push Not at hall
    exact hproper (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x, hx⟩ := hex
  have hq_ne : ((0 : CyclicProd k N) : CyclicProd k N ⧸ H) ≠ (x : CyclicProd k N ⧸ H) := by
    intro h0x
    rw [QuotientAddGroup.eq] at h0x
    exact hx (by simpa using h0x)
  have hf_ne : f (rep ((0 : CyclicProd k N) : CyclicProd k N ⧸ H)) ≠
      f (rep (x : CyclicProd k N ⧸ H)) := by
    intro hfeq
    have := (hf.eq_iff _ _).mp hfeq
    rw [hrep, hrep] at this
    exact hq_ne this
  have hnz_q : ∃ q : CyclicProd k N ⧸ H, f (rep q) ≠ 0 := by
    by_cases h0 : f (rep ((0 : CyclicProd k N) : CyclicProd k N ⧸ H)) = 0
    · exact ⟨(x : CyclicProd k N ⧸ H), fun hx0 ↦ hf_ne (h0.trans hx0.symm)⟩
    · exact ⟨((0 : CyclicProd k N) : CyclicProd k N ⧸ H), h0⟩
  obtain ⟨q₀, hq₀⟩ := hnz_q
  have hinj : Function.Injective (fun q : CyclicProd k N ⧸ H ↦ f (rep q)) := fun q₁ q₂ hq ↦ by
    have := (hf.eq_iff (rep q₁) (rep q₂)).mp hq
    rwa [hrep q₁, hrep q₂] at this
  have hamp := congrArg (fun v : EuclideanSpace ℂ Y ↦ v.ofLp (f (rep q₀))) heq
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, ket_apply, ite_eq_right hq₀, mul_zero] at hamp
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at hamp
  rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ ite_eq_right fun hfeq ↦ hq (hinj hfeq.symm))
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem), ite_eq_left rfl] at hamp
  have hsqrt_ne :
      ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) ≠ 0 := by
    have hHpos : (0 : ℝ) < Fintype.card H :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩)
    have hGpos : (0 : ℝ) < Fintype.card (CyclicProd k N) := Nat.cast_pos.mpr Fintype.card_pos
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hHpos hGpos)).ne'
  have hchar_ne : (ZMod.stdAddChar (genInnerProd N (rep q₀) t) : ℂ) ≠ 0 := by
    intro h0
    have hnorm1 : ‖(ZMod.stdAddChar (genInnerProd N (rep q₀) t) : ℂ)‖ = 1 := by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [h0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  exact mul_ne_zero hsqrt_ne hchar_ne hamp

end Papers.arxiv_2507_18088
