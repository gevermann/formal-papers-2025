module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Polimeni, Raphael Seidel, "End-to-end
   compilable implementation of quantum elliptic curve logarithm in Qrisp", arXiv:2501.10228,
   https://arxiv.org/abs/2501.10228. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Register
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shor's Algorithm for the Elliptic Curve Discrete Logarithm Problem (`arXiv:2501.10228`, §3)

Formalizes Section 3 ("Description of the algorithm", `main.tex:275-340`, Eqs. (6)–(12)) and the
two-step in-place controlled scalar-multiplication-addition decomposition with arbitrary ancilla
initialization `P₀` from the Qrisp listing (`main.tex:176-206`).

Built directly on `CslibFrontier`'s canonical quantum foundations (`Cslib.Quantum.qft`,
`Cslib.Quantum.ket`, `Cslib.Quantum.onFirst`, `Cslib.Quantum.unitaryEquiv`,
`Cslib.Quantum.measure`, `Cslib.Quantum.condState`, and `Cslib.Probability.PMF.uniformOfFinset`),
stated for any finite additive abelian group `A` (in particular an elliptic curve `E(𝔽_p)`).

## Main definitions

* `Papers.arxiv_2501_10228.dlogZMod`: the unique discrete logarithm `l ∈ ZMod (addOrderOf G)`
  with `l.val • G = P`.
* `Papers.arxiv_2501_10228.dlogFunInt`, `Papers.arxiv_2501_10228.dlogFun`: the doubly
  periodic function `f(x₁, x₂) = x₁ • G - x₂ • P` (`main.tex:288`).
* `Papers.arxiv_2501_10228.qft2`: the two-register quantum Fourier transform `F_r ⊗ F_r`.
* `Papers.arxiv_2501_10228.addOracle2`, `Papers.arxiv_2501_10228.ctrlMultAdd₁`,
  `Papers.arxiv_2501_10228.ctrlMultSub₂`: reversible additive oracles on `(ZMod r × ZMod r) × A`.
* `Papers.arxiv_2501_10228.shorSuperposState`, `Papers.arxiv_2501_10228.shorOracleState`,
  `Papers.arxiv_2501_10228.shorFinalState`: the three quantum states of Eqs. (8)–(10).
* `Papers.arxiv_2501_10228.shorJointOutcome`,
  `Papers.arxiv_2501_10228.shorRegisterOutcome`: the full 3-register and marginal 2-register
  measurement distributions.

## Main results

* `Papers.arxiv_2501_10228.existsUnique_dlog_Icc`: existence and uniqueness of `l ∈ {1, ..., r}`
  with `l • G = P` (`main.tex:277`).
* `Papers.arxiv_2501_10228.dlogFun_eq_sub_mul`, `Papers.arxiv_2501_10228.dlogFun_periodic`,
  `Papers.arxiv_2501_10228.dlogFun_eq_nsmul_iff`: Eqs. (6)–(7) and fiber characterization
  (`main.tex:288, 294, 330`).
* `Papers.arxiv_2501_10228.shorFinalState_eq_sum`,
  `Papers.arxiv_2501_10228.shorFinalState_apply`,
  `Papers.arxiv_2501_10228.shorFinalState_dlogFun_apply_eq_sum_x2`,
  `Papers.arxiv_2501_10228.shorFinalState_dlogFun_apply_eval`: exact derivation of Eqs. (10)–(12)
  and constructive/destructive interference (`main.tex:317-338`).
* `Papers.arxiv_2501_10228.shorJointOutcome_eq_uniformOfFinset`,
  `Papers.arxiv_2501_10228.shorRegisterOutcome_eq_uniformOfFinset`,
  `Papers.arxiv_2501_10228.shorRegisterOutcome_indep_ancilla`: uniform measurement distribution
  over `r²` triples (marginal over `r` pairs), independent of the ancilla initialization `P₀`.
* `Papers.arxiv_2501_10228.shorRegisterOutcome_recover_isUnit`: exact direct recovery
  probability `φ(r) / r` for any subgroup order `r`.
* `Papers.arxiv_2501_10228.shorRegisterOutcome_recover_prime` and
  `Papers.arxiv_2501_10228.totient_div_eq_one_sub_inv_iff_prime`: direct recovery
  `l = -y₂ y₁⁻¹ mod r` succeeds for all `y₁ ≠ 0` with exact probability `1 - 1 / r` iff `r` is
  prime (`main.tex:339`).
-/

public section

namespace Papers.arxiv_2501_10228

open Finset Matrix Cslib.Quantum
open scoped Kronecker Real ENNReal

/-! ### Discrete logarithm and modular scalar arithmetic -/

section DiscreteLog

variable {A : Type*} [AddCommGroup A]

private theorem nsmul_mod_addOrderOf (G : A) (n : ℕ) : (n % addOrderOf G) • G = n • G := by
  conv_rhs => rw [← Nat.div_add_mod n (addOrderOf G)]
  rw [add_nsmul, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero, zero_add]

private theorem zsmul_eq_mod_toNat_nsmul [Finite A] (G : A) (k : ℤ) :
    ((k % (addOrderOf G : ℤ)).toNat) • G = k • G := by
  have hr : 0 < addOrderOf G := (isOfFinAddOrder_of_finite G).addOrderOf_pos
  have hrZ : (0 : ℤ) < (addOrderOf G : ℤ) := Nat.cast_pos.mpr hr
  have hnonneg : 0 ≤ k % (addOrderOf G : ℤ) := Int.emod_nonneg k hrZ.ne'
  have hcast : (((k % (addOrderOf G : ℤ)).toNat : ℕ) : ℤ) = k % (addOrderOf G : ℤ) :=
    Int.toNat_of_nonneg hnonneg
  rw [← natCast_zsmul, hcast]
  conv_rhs => rw [← Int.mul_ediv_add_emod k (addOrderOf G : ℤ)]
  rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero,
    zero_add]

/-- Existence and uniqueness of the discrete logarithm in `{1, ..., r}` (`main.tex:277`):
for any element `G` of a finite additive abelian group and `P ∈ ⟨G⟩`, there is a unique
`l ∈ {1, ..., addOrderOf G}` such that `l • G = P`. -/
theorem existsUnique_dlog_Icc [Finite A] {G P : A} (hP : P ∈ AddSubgroup.zmultiples G) :
    ∃! l : ℕ, l ∈ Set.Icc 1 (addOrderOf G) ∧ l • G = P := by
  have hr : 0 < addOrderOf G := (isOfFinAddOrder_of_finite G).addOrderOf_pos
  obtain ⟨k, rfl⟩ := hP
  let m : ℕ := (k % (addOrderOf G : ℤ)).toNat
  have hm_lt : m < addOrderOf G := by
    have hrZ : (0 : ℤ) < (addOrderOf G : ℤ) := Nat.cast_pos.mpr hr
    have hlt : k % (addOrderOf G : ℤ) < (addOrderOf G : ℤ) := Int.emod_lt_of_pos k hrZ
    omega
  have hm_eq : m • G = k • G := zsmul_eq_mod_toNat_nsmul G k
  have hex : ∃ l : ℕ, l ∈ Set.Icc 1 (addOrderOf G) ∧ l • G = k • G := by
    by_cases hm0 : m = 0
    · refine ⟨addOrderOf G, ⟨hr, le_rfl⟩, ?_⟩
      rw [addOrderOf_nsmul_eq_zero, ← hm_eq, hm0, zero_nsmul]
    · exact ⟨m, ⟨Nat.pos_of_ne_zero hm0, hm_lt.le⟩, hm_eq⟩
  obtain ⟨l₀, hl₀⟩ := hex
  refine ⟨l₀, hl₀, fun l hl ↦ ?_⟩
  have hmod : l ≡ l₀ [MOD addOrderOf G] :=
    nsmul_eq_nsmul_iff_modEq.mp (hl.2.trans hl₀.2.symm)
  rcases hl.1 with ⟨hl1, hlr⟩
  rcases hl₀.1 with ⟨hl₀1, hl₀r⟩
  change l % addOrderOf G = l₀ % addOrderOf G at hmod
  by_cases h1 : l = addOrderOf G
  · subst h1
    rw [Nat.mod_self] at hmod
    have hmod0 : l₀ % addOrderOf G = 0 := hmod.symm
    by_contra hne
    have hlt : l₀ < addOrderOf G := lt_of_le_of_ne hl₀r (Ne.symm hne)
    rw [Nat.mod_eq_of_lt hlt] at hmod0
    omega
  · have hlt : l < addOrderOf G := lt_of_le_of_ne hlr h1
    rw [Nat.mod_eq_of_lt hlt] at hmod
    by_cases h2 : l₀ = addOrderOf G
    · subst h2
      rw [Nat.mod_self] at hmod
      omega
    · have hlt₀ : l₀ < addOrderOf G := lt_of_le_of_ne hl₀r h2
      rw [Nat.mod_eq_of_lt hlt₀] at hmod
      exact hmod

/-- Existence and uniqueness of the discrete logarithm in `ZMod (addOrderOf G)` (`main.tex:277`). -/
theorem existsUnique_dlog_zmod [Finite A] {G P : A} (hP : P ∈ AddSubgroup.zmultiples G) :
    ∃! l : ZMod (addOrderOf G), l.val • G = P := by
  have hr : 0 < addOrderOf G := (isOfFinAddOrder_of_finite G).addOrderOf_pos
  have : NeZero (addOrderOf G) := ⟨hr.ne'⟩
  obtain ⟨l₀, ⟨_, hl₀_eq⟩, _⟩ := existsUnique_dlog_Icc hP
  refine ⟨(l₀ : ZMod (addOrderOf G)), ?_, fun l hl ↦ ?_⟩
  · dsimp only
    rw [ZMod.val_natCast, nsmul_mod_addOrderOf, hl₀_eq]
  · dsimp only at hl
    have hmod : l.val ≡ ((l₀ : ZMod (addOrderOf G)).val) [MOD addOrderOf G] := by
      apply nsmul_eq_nsmul_iff_modEq.mp
      rw [hl, ZMod.val_natCast, nsmul_mod_addOrderOf, hl₀_eq]
    change l.val % addOrderOf G = (l₀ : ZMod (addOrderOf G)).val % addOrderOf G at hmod
    rw [Nat.mod_eq_of_lt (ZMod.val_lt l),
      Nat.mod_eq_of_lt (ZMod.val_lt (l₀ : ZMod (addOrderOf G)))] at hmod
    exact ZMod.val_injective (addOrderOf G) hmod

/-- The unique discrete logarithm `l ∈ ZMod (addOrderOf G)` satisfying `l.val • G = P`. -/
noncomputable def dlogZMod [Finite A] {G P : A} (hP : P ∈ AddSubgroup.zmultiples G) :
    ZMod (addOrderOf G) :=
  (existsUnique_dlog_zmod hP).choose

/-- Defining property of `dlogZMod hP`: `(dlogZMod hP).val • G = P`. -/
theorem dlogZMod_spec [Finite A] {G P : A} (hP : P ∈ AddSubgroup.zmultiples G) :
    (dlogZMod hP).val • G = P :=
  (existsUnique_dlog_zmod hP).choose_spec.1

/-- Uniqueness of `dlogZMod hP`: any `l : ZMod (addOrderOf G)` with `l.val • G = P` equals
`dlogZMod hP`. -/
theorem dlogZMod_unique [Finite A] {G P : A} (hP : P ∈ AddSubgroup.zmultiples G)
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) : l = dlogZMod hP :=
  (existsUnique_dlog_zmod hP).choose_spec.2 l hl

private theorem zmod_nsmul_eq_iff [Finite A] (G : A) (a b : ZMod (addOrderOf G)) :
    a.val • G = b.val • G ↔ a = b := by
  have hr : 0 < addOrderOf G := (isOfFinAddOrder_of_finite G).addOrderOf_pos
  have : NeZero (addOrderOf G) := ⟨hr.ne'⟩
  constructor
  · intro h
    have hmod : a.val ≡ b.val [MOD addOrderOf G] := nsmul_eq_nsmul_iff_modEq.mp h
    change a.val % addOrderOf G = b.val % addOrderOf G at hmod
    rw [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at hmod
    exact ZMod.val_injective (addOrderOf G) hmod
  · rintro rfl
    rfl

private theorem zmod_add_nsmul [Finite A] (G : A) (a b : ZMod (addOrderOf G)) :
    (a + b).val • G = a.val • G + b.val • G := by
  have : NeZero (addOrderOf G) := ⟨(isOfFinAddOrder_of_finite G).addOrderOf_pos.ne'⟩
  rw [ZMod.val_add, nsmul_mod_addOrderOf, add_nsmul]

private theorem zmod_neg_nsmul [Finite A] (G : A) (a : ZMod (addOrderOf G)) :
    (-a).val • G = -(a.val • G) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← zmod_add_nsmul, neg_add_cancel, ZMod.val_zero, zero_nsmul]

private theorem zmod_sub_nsmul [Finite A] (G : A) (a b : ZMod (addOrderOf G)) :
    (a - b).val • G = a.val • G - b.val • G := by
  rw [sub_eq_add_neg, zmod_add_nsmul, zmod_neg_nsmul, ← sub_eq_add_neg]

private theorem zmod_mul_nsmul [Finite A] (G : A) (a b : ZMod (addOrderOf G)) :
    (a * b).val • G = a.val • (b.val • G) := by
  have : NeZero (addOrderOf G) := ⟨(isOfFinAddOrder_of_finite G).addOrderOf_pos.ne'⟩
  rw [ZMod.val_mul, nsmul_mod_addOrderOf, mul_nsmul']

/-! ### Doubly periodic ECDLP oracle function (Eqs. (6)–(7), `main.tex:287-295`) -/

/-- Integer-domain doubly periodic function `f(x₁, x₂) = x₁ G - x₂ P` (`main.tex:288`). -/
def dlogFunInt (G P : A) (x₁ x₂ : ℤ) : A :=
  x₁ • G - x₂ • P

/-- Equation (6) over `ℤ` (`main.tex:288`): if `P = l • G`, then
`f(x₁, x₂) = (x₁ - x₂ l) • G`. -/
theorem dlogFunInt_eq_sub_mul {G P : A} {l : ℤ} (hl : l • G = P) (x₁ x₂ : ℤ) :
    dlogFunInt G P x₁ x₂ = (x₁ - x₂ * l) • G := by
  rw [dlogFunInt, ← hl, sub_zsmul, mul_zsmul, sub_eq_add_neg]

/-- Equation (7) over `ℤ` (`main.tex:294`): for all `k : ℤ`,
`f(x₁ + k l, x₂ + k) = f(x₁, x₂)`. -/
theorem dlogFunInt_periodic {G P : A} {l : ℤ} (hl : l • G = P) (x₁ x₂ k : ℤ) :
    dlogFunInt G P (x₁ + k * l) (x₂ + k) = dlogFunInt G P x₁ x₂ := by
  rw [dlogFunInt_eq_sub_mul hl, dlogFunInt_eq_sub_mul hl]
  congr 1
  ring

/-- Register-domain doubly periodic function `f(x₁, x₂) = x₁ G - x₂ P` on `ZMod r × ZMod r`
(`main.tex:288, 309`). -/
def dlogFun (G P : A) (r : ℕ) (x : ZMod r × ZMod r) : A :=
  x.1.val • G - x.2.val • P

/-- Positive-sign register function `f⁺(x₁, x₂) = x₁ G + x₂ P` matching the Qrisp code listing
(`main.tex:196, 200`). -/
def dlogFunAdd (G P : A) (r : ℕ) (x : ZMod r × ZMod r) : A :=
  x.1.val • G + x.2.val • P

/-- Equation (6) on `ZMod r × ZMod r` (`main.tex:288`): when `r = addOrderOf G` and `l.val • G = P`,
`f(x₁, x₂) = (x₁ - x₂ * l).val • G`. -/
theorem dlogFun_eq_sub_mul [Finite A] {G P : A} {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (x₁ x₂ : ZMod (addOrderOf G)) :
    dlogFun G P (addOrderOf G) (x₁, x₂) = (x₁ - x₂ * l).val • G := by
  rw [dlogFun, ← hl, ← zmod_mul_nsmul, ← zmod_sub_nsmul]

/-- Equation (7) on `ZMod r × ZMod r` (`main.tex:294`): for all `k : ZMod r`,
`f(x₁ + k * l, x₂ + k) = f(x₁, x₂)`. -/
theorem dlogFun_periodic [Finite A] {G P : A} {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (x₁ x₂ k : ZMod (addOrderOf G)) :
    dlogFun G P (addOrderOf G) (x₁ + k * l, x₂ + k) = dlogFun G P (addOrderOf G) (x₁, x₂) := by
  rw [dlogFun_eq_sub_mul hl, dlogFun_eq_sub_mul hl]
  congr 2
  ring

/-- Fiber characterization (`main.tex:330`): `f(x₁, x₂) = k • G` holds if and only if
`x₁ = k + x₂ * l` in `ZMod r`. -/
theorem dlogFun_eq_nsmul_iff [Finite A] {G P : A} {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (x₁ x₂ k : ZMod (addOrderOf G)) :
    dlogFun G P (addOrderOf G) (x₁, x₂) = k.val • G ↔ x₁ = k + x₂ * l := by
  rw [dlogFun_eq_sub_mul hl, zmod_nsmul_eq_iff, sub_eq_iff_eq_add]

/-- Every value of `dlogFun G P (addOrderOf G)` lies in the cyclic subgroup `⟨G⟩`. -/
theorem dlogFun_mem_zmultiples [Finite A] {G P : A} {l : ZMod (addOrderOf G)}
    (hl : l.val • G = P) (x : ZMod (addOrderOf G) × ZMod (addOrderOf G)) :
    dlogFun G P (addOrderOf G) x ∈ AddSubgroup.zmultiples G := by
  rcases x with ⟨x₁, x₂⟩
  rw [dlogFun_eq_sub_mul hl]
  exact ⟨((x₁ - x₂ * l).val : ℤ), by simp⟩

end DiscreteLog

/-! ### Two-register QFT, reversible oracles, and Shor's ECDLP quantum circuit -/

section QuantumCircuit

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Two-register quantum Fourier transform `F_r ⊗ F_r` on `ZMod r × ZMod r`, built as the
Kronecker product of `Cslib.Quantum.qft r` with itself. -/
noncomputable def qft2 (r : ℕ) [NeZero r] : unitaryGroup (ZMod r × ZMod r) ℂ :=
  ⟨(qft r : Matrix (ZMod r) (ZMod r) ℂ) ⊗ₖ (qft r : Matrix (ZMod r) (ZMod r) ℂ),
    kronecker_mem_unitary (qft r).2 (qft r).2⟩

/-- Matrix entries of `qft2 r` in terms of `ZMod.stdAddChar`:
`(F_r ⊗ F_r)((y₁, y₂), (x₁, x₂)) = r⁻¹ * stdAddChar (y₁ * x₁ + y₂ * x₂)`. -/
theorem qft2_apply {r : ℕ} [NeZero r] (y x : ZMod r × ZMod r) :
    (qft2 r : Matrix (ZMod r × ZMod r) (ZMod r × ZMod r) ℂ) y x =
      (r : ℂ)⁻¹ * ZMod.stdAddChar (y.1 * x.1 + y.2 * x.2) := by
  change (qft r : Matrix _ _ ℂ) y.1 x.1 * (qft r : Matrix _ _ ℂ) y.2 x.2 = _
  rw [qft_apply, qft_apply, AddChar.map_add_eq_mul, mul_mul_mul_comm, sqrt_inv_mul_sqrt_inv]

/-- Exponential entry formula for `qft2 r` (`main.tex:317`):
`(F_r ⊗ F_r)((y₁, y₂), (x₁, x₂)) = exp(2πi (x₁ y₁ + x₂ y₂) / r) / r`. -/
theorem qft2_apply_eq_exp {r : ℕ} [NeZero r] (y x : ZMod r × ZMod r) :
    (qft2 r : Matrix (ZMod r × ZMod r) (ZMod r × ZMod r) ℂ) y x =
      Complex.exp (2 * π * Complex.I * (x.1.val * y.1.val + x.2.val * y.2.val) / r) / r := by
  rw [qft2_apply]
  have hcast : y.1 * x.1 + y.2 * x.2 =
      (((x.1.val * y.1.val + x.2.val * y.2.val : ℕ) : ℤ) : ZMod r) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  push_cast
  ring

/-- Reversible additive oracle `|x₁, x₂, s⟩ ↦ |x₁, x₂, s + f(x₁, x₂)⟩` on
`(ZMod r × ZMod r) × A`. -/
noncomputable def addOracle2 {r : ℕ} [NeZero r] [AddGroup A] (f : ZMod r × ZMod r → A) :
    unitaryGroup ((ZMod r × ZMod r) × A) ℂ :=
  let σ : Equiv.Perm ((ZMod r × ZMod r) × A) :=
    Equiv.prodShear (Equiv.refl _) fun x ↦ Equiv.addRight (f x)
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- Action of `addOracle2 f` on computational basis states. -/
theorem unitaryEquiv_addOracle2_ket {r : ℕ} [NeZero r] [AddGroup A] (f : ZMod r × ZMod r → A)
    (x : ZMod r × ZMod r) (s : A) :
    unitaryEquiv (addOracle2 f) (ket (x, s)) = ket (x, s + f x) := by
  ext ⟨y, t⟩
  rw [unitaryEquiv_apply, addOracle2, permMatrix_mulVec]
  simp only [Function.comp_apply, ket_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.prodShear_apply,
    Equiv.refl_apply, Equiv.coe_addRight, Prod.mk.injEq]

/-- First in-place controlled scalar-multiplication-addition unitary
`|x₁, x₂, s⟩ ↦ |x₁, x₂, s + x₁ • G⟩` (`main.tex:195-196`). -/
noncomputable def ctrlMultAdd₁ [AddGroup A] (G : A) (r : ℕ) [NeZero r] :
    unitaryGroup ((ZMod r × ZMod r) × A) ℂ :=
  addOracle2 (fun x : ZMod r × ZMod r ↦ x.1.val • G)

/-- Second in-place controlled scalar-multiplication-subtraction unitary
`|x₁, x₂, s⟩ ↦ |x₁, x₂, s - x₂ • P⟩` (`main.tex:199`). -/
noncomputable def ctrlMultSub₂ [AddGroup A] (P : A) (r : ℕ) [NeZero r] :
    unitaryGroup ((ZMod r × ZMod r) × A) ℂ :=
  addOracle2 (fun x : ZMod r × ZMod r ↦ -(x.2.val • P))

/-- The ECDLP oracle `addOracle2 (dlogFun G P r)` factors as the composition of the two in-place
controlled EC arithmetic steps `ctrlMultAdd₁ G r` followed by `ctrlMultSub₂ P r`
(`main.tex:194-200`). -/
theorem addOracle2_dlogFun_eq_mul [AddCommGroup A] (G P : A) (r : ℕ) [NeZero r] :
    addOracle2 (dlogFun G P r) = ctrlMultSub₂ P r * ctrlMultAdd₁ G r := by
  apply Subtype.ext
  ext ⟨y, t⟩ ⟨x, s⟩
  have hact : ∀ p : (ZMod r × ZMod r) × A,
      unitaryEquiv (addOracle2 (dlogFun G P r)) (ket p) =
        unitaryEquiv (ctrlMultSub₂ P r * ctrlMultAdd₁ G r) (ket p) := by
    rintro ⟨x', s'⟩
    rw [unitaryEquiv_mul, ctrlMultAdd₁, ctrlMultSub₂, unitaryEquiv_addOracle2_ket,
      unitaryEquiv_addOracle2_ket, unitaryEquiv_addOracle2_ket, dlogFun]
    congr 2
    abel
  have h := congrArg (fun v : EuclideanSpace ℂ ((ZMod r × ZMod r) × A) ↦ v.ofLp (y, t))
    (hact (x, s))
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h

/-- Step 1 state (`main.tex:301`, Eq. (8)): uniform superposition over `(x₁, x₂) ∈ (ZMod r)²`
with ancilla register initialized to `P₀`. -/
noncomputable def shorSuperposState (r : ℕ) [NeZero r] (P₀ : A) :
    EuclideanSpace ℂ ((ZMod r × ZMod r) × A) :=
  unitaryEquiv (onFirst (qft2 r)) (ket (((0 : ZMod r), (0 : ZMod r)), P₀))

/-- Expansion of Step 1 state (`main.tex:301`, Eq. (8)):
`shorSuperposState r P₀ = r⁻¹ • ∑_{x₁, x₂} |x₁, x₂, P₀⟩`. -/
theorem shorSuperposState_eq_sum {r : ℕ} [NeZero r] (P₀ : A) :
    shorSuperposState r P₀ =
      ∑ x : ZMod r × ZMod r, (r : ℂ)⁻¹ • ket (x, P₀) := by
  ext ⟨y, s⟩
  rw [shorSuperposState, unitaryEquiv_apply, WithLp.ofLp_sum, mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.sum_apply]
  simp only [onFirst_apply, ket_apply, Prod.mk.injEq, qft2_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_and, mem_univ, ite_true, sum_ite_eq]
  rw [Fintype.sum_eq_single ((0 : ZMod r), (0 : ZMod r)) fun x hx ↦
    sum_eq_zero fun _ _ ↦ ite_eq_right hx]
  simp [eq_comm]

/-- Step 2 state (`main.tex:309`, Eq. (9)): after evaluating the additive oracle `f` into the
ancilla register initialized to `P₀`. -/
noncomputable def shorOracleState [AddGroup A] (r : ℕ) [NeZero r]
    (f : ZMod r × ZMod r → A) (P₀ : A) :
    EuclideanSpace ℂ ((ZMod r × ZMod r) × A) :=
  unitaryEquiv (addOracle2 f) (shorSuperposState r P₀)

/-- Expansion of Step 2 state (`main.tex:309`, Eq. (9)):
`shorOracleState r f P₀ = r⁻¹ • ∑_{x₁, x₂} |x₁, x₂, P₀ + f(x₁, x₂)⟩`. -/
theorem shorOracleState_eq_sum {r : ℕ} [NeZero r] [AddGroup A]
    (f : ZMod r × ZMod r → A) (P₀ : A) :
    shorOracleState r f P₀ =
      ∑ x : ZMod r × ZMod r, (r : ℂ)⁻¹ • ket (x, P₀ + f x) := by
  rw [shorOracleState, shorSuperposState_eq_sum, map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, unitaryEquiv_addOracle2_ket]

/-- Step 3 state (`main.tex:317`, Eq. (10)): applying `F_r ⊗ F_r` to the two input registers after
oracle evaluation. -/
noncomputable def shorFinalState [AddGroup A] (r : ℕ) [NeZero r]
    (f : ZMod r × ZMod r → A) (P₀ : A) :
    EuclideanSpace ℂ ((ZMod r × ZMod r) × A) :=
  unitaryEquiv (onFirst (qft2 r)) (shorOracleState r f P₀)

/-- The final state `shorFinalState r f P₀` is a unit vector. -/
theorem norm_shorFinalState {r : ℕ} [NeZero r] [AddGroup A]
    (f : ZMod r × ZMod r → A) (P₀ : A) :
    ‖shorFinalState r f P₀‖ = 1 := by
  rw [shorFinalState, shorOracleState, shorSuperposState,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, norm_ket]

/-- Amplitude formula (`main.tex:324`, Eq. `\ref{probamp}`): the amplitude of `|y₁, y₂, s⟩` in
`shorFinalState r f P₀` is `r⁻² ∑_{x : P₀ + f(x) = s} stdAddChar (x₁ y₁ + x₂ y₂)`. -/
theorem shorFinalState_apply {r : ℕ} [NeZero r] [AddGroup A] (f : ZMod r × ZMod r → A) (P₀ : A)
    (y : ZMod r × ZMod r) (s : A) :
    (shorFinalState r f P₀).ofLp (y, s) =
      ((r : ℂ) ^ 2)⁻¹ * ∑ x : ZMod r × ZMod r,
        if P₀ + f x = s then ZMod.stdAddChar (x.1 * y.1 + x.2 * y.2) else 0 := by
  rw [shorFinalState, shorOracleState_eq_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply, mulVec,
    dotProduct, Fintype.sum_prod_type]
  simp only [onFirst_apply, ket_apply, Prod.mk.injEq, qft2_apply, mul_ite, mul_one, mul_zero,
    ite_and]
  rw [Fintype.sum_eq_single x fun x' hx' ↦ sum_eq_zero fun _ _ ↦ ite_eq_right hx']
  rw [Fintype.sum_eq_single (P₀ + f x) fun t ht ↦ by simp [ht]]
  by_cases hs : P₀ + f x = s
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hs.symm, ite_eq_left hs]
    have hmul : y.1 * x.1 + y.2 * x.2 = x.1 * y.1 + x.2 * y.2 := by ring
    rw [hmul, sq, mul_inv]
    ring
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hs), ite_eq_right hs, mul_zero]

/-- Equation (10) (`main.tex:317`): full quadruple-sum expansion of `shorFinalState r f P₀` with
explicit complex exponentials `exp(2πi (x₁ y₁ + x₂ y₂) / r) / r²`. -/
theorem shorFinalState_eq_sum {r : ℕ} [NeZero r] [AddGroup A]
    (f : ZMod r × ZMod r → A) (P₀ : A) :
    shorFinalState r f P₀ =
      ∑ y : ZMod r × ZMod r, ∑ x : ZMod r × ZMod r,
        (((r : ℂ) ^ 2)⁻¹ *
          Complex.exp (2 * π * Complex.I * (x.1.val * y.1.val + x.2.val * y.2.val) / r)) •
          ket (y, P₀ + f x) := by
  ext ⟨y₀, s₀⟩
  rw [shorFinalState_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
    Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_and]
  rw [Fintype.sum_eq_single y₀ fun y hy ↦
    sum_eq_zero fun _ _ ↦ ite_eq_right (Ne.symm hy), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [ite_eq_left rfl]
  by_cases hs : P₀ + f x = s₀
  · rw [ite_eq_left hs, ite_eq_left hs.symm]
    congr 1
    have hcast : x.1 * y₀.1 + x.2 * y₀.2 =
        (((x.1.val * y₀.1.val + x.2.val * y₀.2.val : ℕ) : ℤ) : ZMod r) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [hcast, ZMod.stdAddChar_coe]
    push_cast
    rfl
  · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs), mul_zero]

end QuantumCircuit

/-! ### Support sets and cardinality lemmas -/

section Supports

/-- Support set of `shorJointOutcome G P P₀`: the `r²` triples `(y₁, -l y₁, P₀ + k G)`. -/
noncomputable def shorJointSupport {A : Type*} [AddCommGroup A] [DecidableEq A]
    (G P₀ : A) [NeZero (addOrderOf G)] (l : ZMod (addOrderOf G)) :
    Finset ((ZMod (addOrderOf G) × ZMod (addOrderOf G)) × A) :=
  Finset.univ.image fun p : ZMod (addOrderOf G) × ZMod (addOrderOf G) ↦
    ((p.1, -(l * p.1)), P₀ + p.2.val • G)

/-- `shorJointSupport G P₀ l` is nonempty. -/
theorem shorJointSupport_nonempty {A : Type*} [AddCommGroup A] [DecidableEq A]
    (G P₀ : A) [NeZero (addOrderOf G)] (l : ZMod (addOrderOf G)) :
    (shorJointSupport G P₀ l).Nonempty :=
  Finset.univ_nonempty.image _

/-- Support set of `shorRegisterOutcome G P P₀`: the `r` pairs `(y₁, -l y₁)`. -/
def shorRegisterSupport (r : ℕ) [NeZero r] (l : ZMod r) : Finset (ZMod r × ZMod r) :=
  Finset.univ.image fun y₁ : ZMod r ↦ (y₁, -(l * y₁))

/-- `shorRegisterSupport r l` is nonempty. -/
theorem shorRegisterSupport_nonempty (r : ℕ) [NeZero r] (l : ZMod r) :
    (shorRegisterSupport r l).Nonempty :=
  Finset.univ_nonempty.image _

/-- Semantic membership characterization of `shorRegisterSupport r l`:
`(y₁, y₂) ∈ shorRegisterSupport r l ↔ y₂ + l * y₁ = 0`. -/
theorem mem_shorRegisterSupport_iff {r : ℕ} [NeZero r] {l : ZMod r} {y : ZMod r × ZMod r} :
    y ∈ shorRegisterSupport r l ↔ y.2 + l * y.1 = 0 := by
  rcases y with ⟨y₁, y₂⟩
  simp only [shorRegisterSupport, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact neg_add_cancel _
  · intro h
    exact ⟨y₁, rfl, (eq_neg_of_add_eq_zero_left h).symm⟩

/-- Cardinality of `shorJointSupport` is `r²` (`main.tex:339`). -/
theorem card_shorJointSupport {A : Type*} [AddCommGroup A] [Finite A] [DecidableEq A]
    (G P₀ : A) [NeZero (addOrderOf G)] (l : ZMod (addOrderOf G)) :
    (shorJointSupport G P₀ l).card = addOrderOf G ^ 2 := by
  rw [shorJointSupport, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  · intro p q hpq
    simp only [Prod.mk.injEq, add_right_inj] at hpq
    exact Prod.ext hpq.1.1 ((zmod_nsmul_eq_iff G p.2 q.2).mp hpq.2)

/-- Cardinality of `shorRegisterSupport` is `r` (`main.tex:339`). -/
theorem card_shorRegisterSupport (r : ℕ) [NeZero r] (l : ZMod r) :
    (shorRegisterSupport r l).card = r := by
  rw [shorRegisterSupport, Finset.card_image_of_injective]
  · rw [Finset.card_univ, ZMod.card]
  · intro a b hab
    exact (Prod.mk.inj hab).1

/-- Number of distinct `y₂` values in the measurement support `{(y₁, -l y₁) | y₁ ∈ ZMod r}`:
`y₂` takes `r / gcd(r, l.val)` distinct values (which equals `r` iff `l` is coprime to `r`). -/
theorem card_supported_y2_eq (r : ℕ) [NeZero r] (l : ZMod r) :
    ((shorRegisterSupport r l).image Prod.snd).card = r / Nat.gcd r l.val := by
  have himg : (shorRegisterSupport r l).image Prod.snd =
      Finset.univ.image (fun y₁ : ZMod r ↦ -(l * y₁)) := by
    rw [shorRegisterSupport, Finset.image_image]
    rfl
  rw [himg]
  have hcard_eq : (Finset.univ.image (fun y₁ : ZMod r ↦ -(l * y₁))).card =
      Nat.card (AddSubgroup.zmultiples (-l)) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun y hy ↦ ⟨y, ?_⟩) ?_ ?_ ?_
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(y₁.val : ℤ), by simp [mul_comm]⟩
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · rintro ⟨y, hy⟩ _
      obtain ⟨k, rfl⟩ := hy
      refine ⟨-(l * (k : ZMod r)), Finset.mem_image.mpr ⟨(k : ZMod r), Finset.mem_univ _, rfl⟩,
        Subtype.ext ?_⟩
      simp [mul_comm]
  rw [hcard_eq, Nat.card_zmultiples, addOrderOf_neg]
  by_cases hl0 : l.val = 0
  · have hlz : l = 0 := by
      rw [← ZMod.natCast_zmod_val l, hl0, Nat.cast_zero]
    rw [hl0, hlz, addOrderOf_zero, Nat.gcd_zero_right, Nat.div_self (NeZero.pos r)]
  · conv_lhs => rw [← ZMod.natCast_zmod_val l]
    exact ZMod.addOrderOf_coe' r hl0

end Supports

/-! ### Amplitude evaluation, interference, and measurement distributions (`main.tex:330-339`) -/

section ShorAnalysis

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Amplitudes vanish outside the shifted cyclic subgroup `P₀ + ⟨G⟩`. -/
theorem shorFinalState_dlogFun_apply_not_mem (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (y : ZMod (addOrderOf G) × ZMod (addOrderOf G)) {s : A}
    (hs : s - P₀ ∉ AddSubgroup.zmultiples G) :
    (shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀).ofLp (y, s) = 0 := by
  rw [shorFinalState_apply]
  suffices h : ∑ x : ZMod (addOrderOf G) × ZMod (addOrderOf G),
      (if P₀ + dlogFun G P (addOrderOf G) x = s
        then ZMod.stdAddChar (x.1 * y.1 + x.2 * y.2) else 0) = 0 by
    rw [h, mul_zero]
  refine sum_eq_zero fun x _ ↦ ite_eq_right fun hEq ↦ hs ?_
  have hsub : s - P₀ = dlogFun G P (addOrderOf G) x := by
    rw [← hEq, add_sub_cancel_left]
  rw [hsub]
  exact dlogFun_mem_zmultiples hl x

/-- Equation (12) in character form (`main.tex:334`): substituting `x₁ = k + x₂ l mod r` reduces
the amplitude of `|y₁, y₂, P₀ + k G⟩` to a single sum over `x₂ : ZMod r`. -/
theorem shorFinalState_dlogFun_apply_eq_sum_x2 (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (y₁ y₂ k : ZMod (addOrderOf G)) :
    (shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀).ofLp
        ((y₁, y₂), P₀ + k.val • G) =
      ((addOrderOf G : ℂ) ^ 2)⁻¹ *
        ∑ x₂ : ZMod (addOrderOf G), ZMod.stdAddChar (k * y₁ + (y₂ + l * y₁) * x₂) := by
  rw [shorFinalState_apply, Fintype.sum_prod_type_right]
  congr 1
  refine sum_congr rfl fun x₂ _ ↦ ?_
  have hiff : ∀ x₁ : ZMod (addOrderOf G),
      P₀ + dlogFun G P (addOrderOf G) (x₁, x₂) = P₀ + k.val • G ↔ x₁ = k + x₂ * l := fun x₁ ↦ by
    rw [add_right_inj, dlogFun_eq_nsmul_iff hl]
  simp_rw [hiff, sum_ite_eq', mem_univ, ite_true]
  congr 1
  ring

/-- Equation (12) in explicit complex exponential form (`main.tex:334`). -/
theorem shorFinalState_dlogFun_apply_eq_sum_x2_exp (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (y₁ y₂ k : ZMod (addOrderOf G)) :
    (shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀).ofLp
        ((y₁, y₂), P₀ + k.val • G) =
      ((addOrderOf G : ℂ) ^ 2)⁻¹ *
        ∑ x₂ : ZMod (addOrderOf G),
          Complex.exp (2 * π * Complex.I *
            (k.val * y₁.val + (y₂ + l * y₁).val * x₂.val) / addOrderOf G) := by
  rw [shorFinalState_dlogFun_apply_eq_sum_x2 G P P₀ hl]
  congr 1
  refine sum_congr rfl fun x₂ _ ↦ ?_
  have hcast : k * y₁ + (y₂ + l * y₁) * x₂ =
      (((k.val * y₁.val + (y₂ + l * y₁).val * x₂.val : ℕ) : ℤ) : ZMod (addOrderOf G)) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  push_cast
  rfl

/-- Exact constructive and destructive interference (`main.tex:337-338`):
the amplitude of `|y₁, y₂, P₀ + k G⟩` equals `r⁻¹ * stdAddChar (k * y₁)` when `y₂ + l y₁ = 0`
in `ZMod r`, and vanishes identically otherwise. -/
theorem shorFinalState_dlogFun_apply_eval (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (y₁ y₂ k : ZMod (addOrderOf G)) :
    (shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀).ofLp
        ((y₁, y₂), P₀ + k.val • G) =
      if y₂ + l * y₁ = 0
        then (addOrderOf G : ℂ)⁻¹ * ZMod.stdAddChar (k * y₁)
        else 0 := by
  rw [shorFinalState_dlogFun_apply_eq_sum_x2 G P P₀ hl]
  have hfactor : ∑ x₂ : ZMod (addOrderOf G), ZMod.stdAddChar (k * y₁ + (y₂ + l * y₁) * x₂) =
      ZMod.stdAddChar (k * y₁) *
        ∑ x₂ : ZMod (addOrderOf G), ZMod.stdAddChar (x₂ * (y₂ + l * y₁)) := by
    rw [mul_sum]
    refine sum_congr rfl fun x₂ _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, mul_comm x₂]
  rw [hfactor, AddChar.sum_mulShift (y₂ + l * y₁) (ZMod.isPrimitive_stdAddChar (addOrderOf G)),
    ZMod.card]
  have hr : (addOrderOf G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (addOrderOf G))
  split_ifs with hrel
  · field_simp
  · simp

/-- Exact squared modulus (joint measurement probability, `main.tex:339`):
each state `|y₁, y₂, P₀ + k G⟩` with `y₂ + l y₁ = 0` has probability `1 / r²`, and all other
states have probability `0`. -/
theorem norm_shorFinalState_dlogFun_apply_sq (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (y₁ y₂ k : ZMod (addOrderOf G)) :
    ‖(shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀).ofLp
        ((y₁, y₂), P₀ + k.val • G)‖ ^ 2 =
      if y₂ + l * y₁ = 0 then ((addOrderOf G : ℝ) ^ 2)⁻¹ else 0 := by
  rw [shorFinalState_dlogFun_apply_eval G P P₀ hl]
  split_ifs
  · rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, norm_inv,
      Complex.norm_natCast, inv_pow]
  · simp

/-- Joint computational-basis measurement distribution of all three registers of Shor's ECDLP
circuit. -/
noncomputable def shorJointOutcome (G P P₀ : A) [NeZero (addOrderOf G)] :
    PMF ((ZMod (addOrderOf G) × ZMod (addOrderOf G)) × A) :=
  measure (shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀)
    (norm_shorFinalState _ P₀)

/-- Marginal measurement distribution of the two QFT registers `(y₁, y₂)` in Shor's ECDLP
circuit. -/
noncomputable def shorRegisterOutcome (G P P₀ : A) [NeZero (addOrderOf G)] :
    PMF (ZMod (addOrderOf G) × ZMod (addOrderOf G)) :=
  (shorJointOutcome G P P₀).map Prod.fst

/-- Joint measurement distribution (`main.tex:339`): measuring all three registers yields a
uniform distribution over the `r²` outcomes `{(y₁, -l y₁, P₀ + k G) | y₁, k ∈ ZMod r}`, each with
probability `1 / r²`. -/
theorem shorJointOutcome_eq_uniformOfFinset (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) :
    shorJointOutcome G P P₀ =
      Cslib.Probability.PMF.uniformOfFinset (shorJointSupport G P₀ l)
        (shorJointSupport_nonempty G P₀ l) := by
  ext ⟨⟨y₁, y₂⟩, s⟩
  rw [shorJointOutcome, measure_apply, Cslib.Probability.PMF.uniformOfFinset_apply,
    card_shorJointSupport]
  by_cases hmem : ((y₁, y₂), s) ∈ shorJointSupport G P₀ l
  · rw [ite_eq_left hmem]
    simp only [shorJointSupport, mem_image, mem_univ, true_and, Prod.mk.injEq] at hmem
    obtain ⟨⟨a, k⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩ := hmem
    have hrpos : (0 : ℝ) < (addOrderOf G : ℝ) ^ 2 := by
      have : (0 : ℝ) < addOrderOf G := Nat.cast_pos.mpr (NeZero.pos (addOrderOf G))
      positivity
    rw [norm_shorFinalState_dlogFun_apply_sq G P P₀ hl, ite_eq_left (neg_add_cancel _),
      ENNReal.ofReal_inv_of_pos hrpos]
    norm_cast
  · rw [ite_eq_right hmem]
    by_cases hs : s - P₀ ∈ AddSubgroup.zmultiples G
    · obtain ⟨k, hk⟩ := existsUnique_dlog_zmod hs
      have hsEq : s = P₀ + k.val • G := eq_add_of_sub_eq' hk.1.symm
      rw [hsEq, norm_shorFinalState_dlogFun_apply_sq G P P₀ hl]
      have hne : y₂ + l * y₁ ≠ 0 := by
        intro hzero
        apply hmem
        simp only [shorJointSupport, mem_image, mem_univ, true_and]
        exact ⟨(y₁, k), by rw [hsEq, eq_neg_of_add_eq_zero_left hzero]⟩
      rw [ite_eq_right hne, ENNReal.ofReal_zero]
    · rw [shorFinalState_dlogFun_apply_not_mem G P P₀ hl (y₁, y₂) hs]
      simp

/-- Marginal measurement distribution on the two QFT registers `(y₁, y₂)` (`main.tex:339`):
each pair `(y₁, -l y₁)` is observed with uniform probability `1 / r`, and all other pairs have
probability `0`. -/
theorem shorRegisterOutcome_apply (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P)
    (y₁ y₂ : ZMod (addOrderOf G)) :
    shorRegisterOutcome G P P₀ (y₁, y₂) =
      if y₂ + l * y₁ = 0 then (addOrderOf G : ENNReal)⁻¹ else 0 := by
  rw [shorRegisterOutcome, shorJointOutcome, measure_map_fst_apply, EuclideanSpace.norm_sq_eq]
  simp only [condState_apply]
  let S : Finset A := Finset.univ.image fun k : ZMod (addOrderOf G) ↦ P₀ + k.val • G
  have hsum : ∑ s : A,
      ‖(shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀).ofLp ((y₁, y₂), s)‖ ^ 2 =
      ∑ s ∈ S,
        ‖(shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀).ofLp
          ((y₁, y₂), s)‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_
    have hnot : s - P₀ ∉ AddSubgroup.zmultiples G := by
      intro hmem
      apply hs
      obtain ⟨k, hk⟩ := existsUnique_dlog_zmod hmem
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (eq_add_of_sub_eq' hk.1.symm).symm⟩
    rw [shorFinalState_dlogFun_apply_not_mem G P P₀ hl (y₁, y₂) hnot]
    simp
  rw [hsum, Finset.sum_image]
  · simp_rw [norm_shorFinalState_dlogFun_apply_sq G P P₀ hl]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hrpos : (0 : ℝ) < addOrderOf G := Nat.cast_pos.mpr (NeZero.pos (addOrderOf G))
    split_ifs with hrel
    · have hval : (addOrderOf G : ℝ) * ((addOrderOf G : ℝ) ^ 2)⁻¹ = (addOrderOf G : ℝ)⁻¹ := by
        field_simp
      rw [hval, ENNReal.ofReal_inv_of_pos hrpos, ENNReal.ofReal_natCast]
    · simp
  · intro a _ b _ hab
    exact (zmod_nsmul_eq_iff G a b).mp (add_left_cancel hab)

/-- The marginal distribution on `(y₁, y₂)` is uniform over `shorRegisterSupport r l`. -/
theorem shorRegisterOutcome_eq_uniformOfFinset (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) :
    shorRegisterOutcome G P P₀ =
      Cslib.Probability.PMF.uniformOfFinset (shorRegisterSupport (addOrderOf G) l)
        (shorRegisterSupport_nonempty (addOrderOf G) l) := by
  ext ⟨y₁, y₂⟩
  rw [shorRegisterOutcome_apply G P P₀ hl, Cslib.Probability.PMF.uniformOfFinset_apply,
    card_shorRegisterSupport]
  have hmem : (y₁, y₂) ∈ shorRegisterSupport (addOrderOf G) l ↔ y₂ + l * y₁ = 0 :=
    mem_shorRegisterSupport_iff
  by_cases h : y₂ + l * y₁ = 0
  · rw [ite_eq_left h, ite_eq_left (hmem.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hmem.mp h)]

/-- Ancilla-shift invariance (`main.tex:177, 342, 363`): initializing the elliptic-curve register
to any point `P₀ ∈ A` produces the exact same marginal measurement distribution on `(y₁, y₂)` as
initializing it to `O`. -/
theorem shorRegisterOutcome_indep_ancilla (G P P₀ : A) [NeZero (addOrderOf G)]
    (hP : P ∈ AddSubgroup.zmultiples G) :
    shorRegisterOutcome G P P₀ = shorRegisterOutcome G P 0 := by
  have hl := dlogZMod_spec hP
  rw [shorRegisterOutcome_eq_uniformOfFinset G P P₀ hl,
    shorRegisterOutcome_eq_uniformOfFinset G P 0 hl]

/-! ### Classical post-processing and exact recovery probabilities (`main.tex:339`) -/

/-- Classical recovery formula (`main.tex:339`): whenever `y₂ + l y₁ = 0` in `ZMod r` and `y₁` is
invertible (`IsUnit y₁`), `-y₂ * y₁⁻¹ = l` in `ZMod r`. -/
theorem recoverDlog_of_isUnit {r : ℕ} {l y₁ y₂ : ZMod r}
    (hrel : y₂ + l * y₁ = 0) (hu : IsUnit y₁) :
    -y₂ * y₁⁻¹ = l := by
  have hy₂ : -y₂ = l * y₁ := (eq_neg_of_add_eq_zero_right hrel).symm
  rw [hy₂, mul_assoc, ZMod.mul_inv_of_unit y₁ hu, mul_one]

/-- Exact direct recovery probability for general subgroup order `r = addOrderOf G`:
the probability that the measured registers `(y₁, y₂)` satisfy `IsUnit y₁` and directly recover
`l = -y₂ * y₁⁻¹` in `ZMod r` is `φ(r) / r`. -/
theorem shorRegisterOutcome_recover_isUnit (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) :
    (shorRegisterOutcome G P P₀).toOuterMeasure
        {y | IsUnit y.1 ∧ -y.2 * y.1⁻¹ = l} =
      (Nat.totient (addOrderOf G) : ENNReal) * (addOrderOf G : ENNReal)⁻¹ := by
  classical
  rw [shorRegisterOutcome_eq_uniformOfFinset G P P₀ hl,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset, card_shorRegisterSupport]
  congr 2
  simp_rw [Set.mem_ofPred_eq]
  have hcard :
      ((shorRegisterSupport (addOrderOf G) l).filter
          (fun y ↦ IsUnit y.1 ∧ -y.2 * y.1⁻¹ = l)).card =
        (Finset.univ.filter (fun y₁ : ZMod (addOrderOf G) ↦ IsUnit y₁)).card := by
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy.2.1
    · intro a ha b hb hab
      simp only [mem_filter, shorRegisterSupport, mem_image, mem_univ, true_and] at ha hb
      obtain ⟨a₁, rfl⟩ := ha.1
      obtain ⟨b₁, rfl⟩ := hb.1
      simp only at hab
      subst hab
      rfl
    · intro y₁ hy₁
      simp only [mem_filter, mem_univ, true_and] at hy₁
      refine ⟨(y₁, -(l * y₁)), ?_, rfl⟩
      simp only [mem_filter, shorRegisterSupport, mem_image, mem_univ, true_and]
      refine ⟨⟨y₁, rfl⟩, hy₁, recoverDlog_of_isUnit (neg_add_cancel _) hy₁⟩
  rw [hcard]
  have hunits : (Finset.univ.filter (fun y₁ : ZMod (addOrderOf G) ↦ IsUnit y₁)).card =
      Fintype.card (ZMod (addOrderOf G))ˣ := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun y₁ hy₁ ↦ (Finset.mem_filter.mp hy₁).2.unit) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have := congrArg Units.val hab
      simpa using this
    · intro u _
      exact ⟨(u : ZMod (addOrderOf G)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
        by ext; rfl⟩
  rw [hunits, ZMod.card_units_eq_totient]

/-- Real-valued version of `shorRegisterOutcome_recover_isUnit`: direct recovery via
`l = -y₂ y₁⁻¹ mod r` succeeds with exact probability `φ(r) / r`. -/
theorem shorRegisterOutcome_recover_isUnit_toReal (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) :
    ((shorRegisterOutcome G P P₀).toOuterMeasure
        {y | IsUnit y.1 ∧ -y.2 * y.1⁻¹ = l}).toReal =
      (Nat.totient (addOrderOf G) : ℝ) / (addOrderOf G : ℝ) := by
  rw [shorRegisterOutcome_recover_isUnit G P P₀ hl, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Probability of measuring `y₁ ≠ 0` (`main.tex:339`): for any `r = addOrderOf G ≥ 1`,
`Pr[y₁ ≠ 0] = (r - 1) / r = 1 - 1 / r`. -/
theorem shorRegisterOutcome_nonzero_fst (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) :
    (shorRegisterOutcome G P P₀).toOuterMeasure {y | y.1 ≠ 0} =
      ((addOrderOf G - 1 : ℕ) : ENNReal) * (addOrderOf G : ENNReal)⁻¹ := by
  classical
  rw [shorRegisterOutcome_eq_uniformOfFinset G P P₀ hl,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset, card_shorRegisterSupport]
  congr 2
  simp_rw [Set.mem_ofPred_eq]
  have hcard :
      ((shorRegisterSupport (addOrderOf G) l).filter (fun y ↦ y.1 ≠ 0)).card =
        (Finset.univ.filter (fun y₁ : ZMod (addOrderOf G) ↦ y₁ ≠ 0)).card := by
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy.2
    · intro a ha b hb hab
      simp only [mem_filter, shorRegisterSupport, mem_image, mem_univ, true_and] at ha hb
      obtain ⟨a₁, rfl⟩ := ha.1
      obtain ⟨b₁, rfl⟩ := hb.1
      simp only at hab
      subst hab
      rfl
    · intro y₁ hy₁
      simp only [mem_filter, mem_univ, true_and] at hy₁
      exact ⟨(y₁, -(l * y₁)), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (mem_univ _), hy₁⟩,
        rfl⟩
  rw [hcard, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]

/-- Prime-order recovery theorem (sharp form of `main.tex:339`): when `r = addOrderOf G` is
prime, every measurement outcome `(y₁, y₂)` with `y₁ ≠ 0` has invertible `y₁` in `ZMod r`,
recovers `l = -y₂ * y₁⁻¹`, and succeeds with exact probability `1 - 1 / r`. -/
theorem shorRegisterOutcome_recover_prime (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) (hprime : Nat.Prime (addOrderOf G)) :
    ((shorRegisterOutcome G P P₀).toOuterMeasure
        {y | y.1 ≠ 0 ∧ IsUnit y.1 ∧ -y.2 * y.1⁻¹ = l}).toReal =
      1 - (addOrderOf G : ℝ)⁻¹ := by
  have : Fact (Nat.Prime (addOrderOf G)) := ⟨hprime⟩
  have hset : {y : ZMod (addOrderOf G) × ZMod (addOrderOf G) |
      y.1 ≠ 0 ∧ IsUnit y.1 ∧ -y.2 * y.1⁻¹ = l} =
      {y | IsUnit y.1 ∧ -y.2 * y.1⁻¹ = l} := by
    ext y
    simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero]
    tauto
  rw [hset, shorRegisterOutcome_recover_isUnit_toReal G P P₀ hl, Nat.totient_prime hprime]
  have hrpos : 1 ≤ addOrderOf G := hprime.one_lt.le
  have hrne : (addOrderOf G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  rw [Nat.cast_sub hrpos, Nat.cast_one]
  field_simp

/-- Characterization of when `φ(r) / r = 1 - 1 / r`: for `r > 1`, direct recovery via
`l = -y₂ y₁⁻¹ mod r` achieves probability `1 - 1 / r` if and only if `r` is prime, and is
strictly smaller whenever `r` is composite. -/
theorem totient_div_eq_one_sub_inv_iff_prime {r : ℕ} (hr : 1 < r) :
    ((Nat.totient r : ℝ) / r = 1 - (r : ℝ)⁻¹ ↔ Nat.Prime r) ∧
      (¬ Nat.Prime r → (Nat.totient r : ℝ) / r < 1 - (r : ℝ)⁻¹) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (lt_trans zero_lt_one hr)
  have hsub : (1 : ℝ) - (r : ℝ)⁻¹ = ((r - 1 : ℕ) : ℝ) / r := by
    rw [Nat.cast_sub hr.le, Nat.cast_one]
    field_simp
  rw [hsub]
  have hiff : (Nat.totient r : ℝ) / r = ((r - 1 : ℕ) : ℝ) / r ↔ Nat.Prime r := by
    rw [div_left_inj₀ hrpos.ne', Nat.cast_inj, Nat.totient_eq_iff_prime (lt_trans zero_lt_one hr)]
  refine ⟨hiff, fun hnp ↦ ?_⟩
  have hle : Nat.totient r ≤ r - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt r hr)
  have hne : Nat.totient r ≠ r - 1 := mt (Nat.totient_eq_iff_prime (lt_trans zero_lt_one hr)).mp hnp
  have hlt : Nat.totient r < r - 1 := lt_of_le_of_ne hle hne
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hrpos

/-- Positive-sign Qrisp variant (`main.tex:196, 200`): using `f⁺(x₁, x₂) = x₁ G + x₂ P` instead
of `x₁ G - x₂ P` changes the constructive-interference condition to `y₂ - l y₁ = 0` and recovers
`l = y₂ * y₁⁻¹` with the exact same probability `φ(r) / r`. -/
theorem shorRegisterOutcome_add_sign (G P P₀ : A) [NeZero (addOrderOf G)]
    {l : ZMod (addOrderOf G)} (hl : l.val • G = P) :
    (measure (shorFinalState (addOrderOf G) (dlogFunAdd G P (addOrderOf G)) P₀)
        (norm_shorFinalState _ P₀)).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.image fun y₁ : ZMod (addOrderOf G) ↦ (y₁, l * y₁))
        (Finset.univ_nonempty.image _) := by
  have hfun : dlogFunAdd G P (addOrderOf G) = dlogFun G (-P) (addOrderOf G) := by
    ext ⟨x₁, x₂⟩
    simp [dlogFunAdd, dlogFun, smul_neg]
  have hneg : (-l).val • G = -P := by rw [zmod_neg_nsmul, hl]
  have hmain := shorRegisterOutcome_eq_uniformOfFinset G (-P) P₀ hneg
  change (measure (shorFinalState (addOrderOf G) (dlogFun G (-P) (addOrderOf G)) P₀)
      (norm_shorFinalState _ P₀)).map Prod.fst = _ at hmain
  rw [hfun, hmain]
  congr 1
  simp [shorRegisterSupport, neg_mul]

end ShorAnalysis

end Papers.arxiv_2501_10228
