module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Ternary associator,
   ternary commutator and ternary Lie algebra at cube roots of unity", arXiv:2503.15919,
   https://arxiv.org/abs/2503.15919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15919.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# General Affine Group $GA(1, 5)$ and the Ternary Jacobi-Type Identity

Formalization of the first half of Section 3 of Viktor Abramov, *Ternary associator, ternary
commutator and ternary Lie algebra at cube roots of unity* (`arXiv:2503.15919`):

1. **General affine group $GA(1, 5)$**: realization as the 20-element subgroup of $S_5$ generated
   by $\sigma = (1\,2\,3\,4\,5)$ and $\tau = (2\,4\,5\,3)$, presentation relations
   $\sigma^5 = e$, $\tau^4 = e$, $\tau^{-1}\sigma\tau = \sigma^2$, semidirect product structure
   $\mathbb{F}_5^\times \rtimes \mathbb{F}_5$ with multiplication
   $(a_1, b_1) \cdot (a_2, b_2) = (a_1 a_2, b_1 + a_1 b_2)$, and the 20-element coset table
   $\{\sigma^k \tau^j : 0 \le k \le 4,\, 0 \le j \le 3\}$.
2. **Double ternary $\omega$-commutator sum $\Omega(a_1, a_2, a_3, a_4, a_5)$**: action of
   $GA(1, 5)$ on 5-tuples, the polynomial $\Omega$, and its decomposition via the cyclic-shift
   operator $\circlearrowleft$ into four cyclic orbits of length 5.
3. **Ternary Jacobi-type identity (Theorem 1)**: explicit decomposition of
   $\Omega(a_1, a_2, a_3, a_4, a_5)$ as a linear combination of ternary $\omega$-associators of
   the first (resp. second) kind, proving $\Omega(a_1, a_2, a_3, a_4, a_5) = 0$ for every
   associative ternary algebra of either the first or second kind.

## Main declarations

- `GA15Pair`, `ga15Perm`, `sigmaPerm`, `tauPerm`, `ga15Subgroup`, `ga15EquivPair`: $GA(1, 5)$ as
  a subgroup of `Equiv.Perm (Fin 5)` and its semidirect-product isomorphism with
  $(\mathbb{Z}/5\mathbb{Z})^\times \rtimes \mathbb{Z}/5\mathbb{Z}$.
- `doubleBr`, `permDoubleBr`, `cyclicPermSum5`, `omegaPoly`, `omegaPoly_eq_cyclicSum5`: the
  double ternary $\omega$-commutator sum $\Omega$ and its cyclic decomposition.
- `omegaPoly_eq_sum_ternaryAssocFirst`, `omegaPoly_eq_sum_ternaryAssocSecond`,
  `omegaPoly_eq_zero_of_isAssocFirstKind`, `omegaPoly_eq_zero_of_semiheap`: Theorem 1 for both
  first-kind and second-kind associative ternary algebras.

## Source correspondence

Compiled source `abramov.tex` (`arXiv:2503.15919`):
- Section 3 (`abramov.tex`, lines 237–284, Eqs. (17)–(23), Theorem 1 `\label{theorem: identity}`):
  `GA15Pair`, `ga15Perm`, `sigmaPerm`, `tauPerm`, `ga15Subgroup`, `ga15Subgroup_card`,
  `ga15EquivPair`, `doubleBr`, `permDoubleBr`, `cyclicPermSum5`, `omegaPoly`,
  `omegaPoly_eq_cyclicSum5`, `omegaPoly_eq_sum_ternaryAssocFirst`,
  `omegaPoly_eq_sum_ternaryAssocSecond`, `omegaPoly_eq_zero_of_isAssocFirstKind`,
  `omegaPoly_eq_zero_of_semiheap`.

## Formalization Notes

None for Section 3 (note: in diagram-order permutation composition `(ρ₁ * ρ₂)(x) = ρ₂(ρ₁(x))`
the presentation relation reads `τ * σ * τ⁻¹ = σ^2`, whereas in standard left-acting function
composition `(ρ₁ * ρ₂)(x) = ρ₁(ρ₂(x))` it reads `τ⁻¹ * σ * τ = σ^2`; both are proved).
-/

@[expose] public section

namespace Papers.arxiv_2503_15919

open scoped Ternar

/-! ### 1. The General Affine Group $GA(1, 5) \le S_5$ -/

/-- Canonical equivalence identifying `Fin 5` with `ZMod 5`. -/
def finFiveEquivZMod : Fin 5 ≃ ZMod 5 where
  toFun i := (i.val : ZMod 5)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := by ext; simp
  right_inv x := ZMod.natCast_zmod_val x

/-- Semidirect product carrier `(ZMod 5)ˣ ⋊ ZMod 5` for $GA(1, 5)$ with multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ + a₁ * b₂)` (Eq. (17) of Abramov). -/
@[ext] structure GA15Pair where
  /-- Linear scaling factor `a ∈ (ZMod 5)ˣ`. -/
  scale : (ZMod 5)ˣ
  /-- Translation parameter `b ∈ ZMod 5`. -/
  shift : ZMod 5
  deriving DecidableEq, Fintype

namespace GA15Pair

instance : One GA15Pair := ⟨⟨1, 0⟩⟩

instance : Mul GA15Pair :=
  ⟨fun p q ↦ ⟨p.scale * q.scale, p.shift + p.scale.val * q.shift⟩⟩

instance : Inv GA15Pair :=
  ⟨fun p ↦ ⟨p.scale⁻¹, -(p.scale⁻¹.val * p.shift)⟩⟩

@[simp] theorem one_scale : (1 : GA15Pair).scale = 1 := rfl
@[simp] theorem one_shift : (1 : GA15Pair).shift = 0 := rfl
@[simp] theorem mul_scale (p q : GA15Pair) : (p * q).scale = p.scale * q.scale := rfl
@[simp] theorem mul_shift (p q : GA15Pair) :
    (p * q).shift = p.shift + p.scale.val * q.shift := rfl
@[simp] theorem inv_scale (p : GA15Pair) : p⁻¹.scale = p.scale⁻¹ := rfl
@[simp] theorem inv_shift (p : GA15Pair) : p⁻¹.shift = -(p.scale⁻¹.val * p.shift) := rfl

instance : Group GA15Pair where
  mul_assoc p q r := by
    ext <;> simp [mul_assoc, mul_add, add_assoc]
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext
    · simp
    · simp

/-- `GA15Pair` has order `20`. -/
theorem card_eq : Fintype.card GA15Pair = 20 := by decide

end GA15Pair

/-- Affine permutation `x ↦ u * x + b` on `ZMod 5`, realized directly on `Fin 5` via computable
modular arithmetic. -/
def ga15Perm (u : (ZMod 5)ˣ) (b : ZMod 5) : Equiv.Perm (Fin 5) where
  toFun i := ⟨(u.val.val * i.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(u⁻¹.val.val * (i.val + 5 - b.val)) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv i := by
    fin_cases i <;> fin_cases u <;> fin_cases b <;> decide
  right_inv i := by
    fin_cases i <;> fin_cases u <;> fin_cases b <;> decide

/-- The 5-cycle generator `σ = (1 2 3 4 5)` (0-based `(0 1 2 3 4)`, `x ↦ x + 1` on `ZMod 5`). -/
def sigmaPerm : Equiv.Perm (Fin 5) := ga15Perm 1 1

/-- The 4-cycle generator `τ = (2 4 5 3)` (0-based `(1 3 4 2)`, `x ↦ 3 * x` on `ZMod 5`). -/
def tauPerm : Equiv.Perm (Fin 5) :=
  ga15Perm ⟨3, 2, by decide, by decide⟩ 0

/-- `ga15Perm` respects `1`. -/
theorem ga15Perm_one : ga15Perm 1 0 = 1 := by
  ext i; fin_cases i <;> decide

/-- `ga15Perm` respects the semidirect product multiplication (Eq. (17)). -/
theorem ga15Perm_mul (u₁ u₂ : (ZMod 5)ˣ) (b₁ b₂ : ZMod 5) :
    ga15Perm u₁ b₁ * ga15Perm u₂ b₂ = ga15Perm (u₁ * u₂) (b₁ + u₁.val * b₂) := by
  ext i
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases i <;> decide

/-- `ga15Perm` is injective on pairs `(u, b)`. -/
theorem ga15Perm_injective : Function.Injective (fun p : GA15Pair ↦ ga15Perm p.scale p.shift) := by
  rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
  have h0 : ga15Perm u₁ b₁ 0 = ga15Perm u₂ b₂ 0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 : ga15Perm u₁ b₁ 1 = ga15Perm u₂ b₂ 1 := congrFun (congrArg DFunLike.coe h) 1
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    first | rfl | (exfalso; revert h0 h1; decide)

/-- Order of `σ`: `σ ^ 5 = 1`. -/
theorem sigmaPerm_pow_five : sigmaPerm ^ 5 = 1 := by
  ext i; fin_cases i <;> decide

/-- Order of `τ`: `τ ^ 4 = 1`. -/
theorem tauPerm_pow_four : tauPerm ^ 4 = 1 := by
  ext i; fin_cases i <;> decide

/-- Presentation relation in left-acting function composition: `τ⁻¹ * σ * τ = σ ^ 2`. -/
theorem tauPerm_inv_mul_sigmaPerm_mul_tauPerm :
    tauPerm⁻¹ * sigmaPerm * tauPerm = sigmaPerm ^ 2 := by
  ext i; fin_cases i <;> decide

/-- Presentation relation in diagram-order composition: `τ * σ * τ⁻¹ = σ ^ 3`. -/
theorem tauPerm_mul_sigmaPerm_mul_tauPerm_inv :
    tauPerm * sigmaPerm * tauPerm⁻¹ = sigmaPerm ^ 3 := by
  ext i; fin_cases i <;> decide

/-- `GA(1, 5)` realized as the subgroup of `Equiv.Perm (Fin 5)` generated by `σ` and `τ`. -/
def ga15Subgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure ({sigmaPerm, tauPerm} : Set (Equiv.Perm (Fin 5)))

private theorem sigma_pow_mul_tau_pow_mem (j : Fin 5) (k : Fin 4) :
    sigmaPerm ^ j.val * tauPerm ^ k.val ∈ ga15Subgroup :=
  Subgroup.mul_mem _
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

private theorem ga15Perm_eq_coset (u : (ZMod 5)ˣ) (b : ZMod 5) :
    ∃ (j : Fin 5) (k : Fin 4), ga15Perm u b = sigmaPerm ^ j.val * tauPerm ^ k.val := by
  fin_cases u <;> fin_cases b <;> decide

/-- Membership in `ga15Subgroup` is equivalent to being of the form `ga15Perm u b`. -/
theorem mem_ga15Subgroup_iff (ρ : Equiv.Perm (Fin 5)) :
    ρ ∈ ga15Subgroup ↔ ∃ p : GA15Pair, ga15Perm p.scale p.shift = ρ := by
  constructor
  · intro hρ
    induction hρ using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨1, 1⟩, rfl⟩
      · exact ⟨⟨⟨3, 2, by decide, by decide⟩, 0⟩, rfl⟩
    | one => exact ⟨1, ga15Perm_one⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨px, rfl⟩
      rcases ihy with ⟨py, rfl⟩
      exact ⟨px * py, (ga15Perm_mul px.scale py.scale px.shift py.shift).symm⟩
    | inv x _ ihx =>
      rcases ihx with ⟨px, rfl⟩
      refine ⟨px⁻¹, ?_⟩
      apply mul_left_cancel (a := ga15Perm px.scale px.shift)
      rw [mul_inv_cancel, ga15Perm_mul]
      simp [mul_inv_cancel, ga15Perm_one]
  · rintro ⟨⟨u, b⟩, rfl⟩
    rcases ga15Perm_eq_coset u b with ⟨j, k, hjk⟩
    rw [hjk]
    exact sigma_pow_mul_tau_pow_mem j k

/-- Decidable membership instance for `ga15Subgroup`. -/
instance decidableMemGa15Subgroup (ρ : Equiv.Perm (Fin 5)) : Decidable (ρ ∈ ga15Subgroup) :=
  decidable_of_iff _ (mem_ga15Subgroup_iff ρ).symm

/-- Every element of `ga15Subgroup` has the unique normal form `σ ^ j * τ ^ k` for
`(j, k) : Fin 5 × Fin 4` (Eqs. (19)–(22) of Abramov). -/
theorem ga15Subgroup_eq_range_cosets :
    (ga15Subgroup : Set (Equiv.Perm (Fin 5))) =
      Set.range (fun p : Fin 5 × Fin 4 ↦ sigmaPerm ^ p.1.val * tauPerm ^ p.2.val) := by
  ext ρ
  simp only [SetLike.mem_coe, mem_ga15Subgroup_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨u, b⟩, rfl⟩
    rcases ga15Perm_eq_coset u b with ⟨j, k, hjk⟩
    exact ⟨(j, k), hjk.symm⟩
  · rintro ⟨⟨j, k⟩, rfl⟩
    refine ⟨⟨⟨![1, 3, 4, 2] k, ![1, 2, 4, 3] k,
      by fin_cases k <;> decide, by fin_cases k <;> decide⟩, (j.val : ZMod 5)⟩, ?_⟩
    fin_cases j <;> fin_cases k <;> ext i <;> fin_cases i <;> decide

/-- The parameterization `(j, k) ↦ σ ^ j * τ ^ k` on `Fin 5 × Fin 4` is injective. -/
theorem coset_injective :
    Function.Injective (fun p : Fin 5 × Fin 4 ↦ sigmaPerm ^ p.1.val * tauPerm ^ p.2.val) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  have h0 : (sigmaPerm ^ j₁.val * tauPerm ^ k₁.val) 0 =
      (sigmaPerm ^ j₂.val * tauPerm ^ k₂.val) 0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 : (sigmaPerm ^ j₁.val * tauPerm ^ k₁.val) 1 =
      (sigmaPerm ^ j₂.val * tauPerm ^ k₂.val) 1 := congrFun (congrArg DFunLike.coe h) 1
  fin_cases j₁ <;> fin_cases k₁ <;> fin_cases j₂ <;> fin_cases k₂ <;>
    first | rfl | (exfalso; revert h0 h1; decide)

/-- `GA(1, 5)` has order 20. -/
theorem ga15Subgroup_card : Fintype.card ga15Subgroup = 20 := by
  have hbij : Function.Bijective
      (fun p : Fin 5 × Fin 4 ↦ (⟨sigmaPerm ^ p.1.val * tauPerm ^ p.2.val,
        by rw [← SetLike.mem_coe, ga15Subgroup_eq_range_cosets]; exact ⟨p, rfl⟩⟩ :
          ga15Subgroup)) := by
    refine ⟨fun p q h ↦ coset_injective (congrArg Subtype.val h), fun ⟨ρ, hρ⟩ ↦ ?_⟩
    rw [← SetLike.mem_coe, ga15Subgroup_eq_range_cosets] at hρ
    rcases hρ with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Explicit group isomorphism `GA15Pair ≃* ga15Subgroup` identifying $GA(1, 5)$ with the
semidirect product $(\mathbb{Z}/5\mathbb{Z})^\times \rtimes \mathbb{Z}/5\mathbb{Z}$. -/
noncomputable def ga15EquivPair : GA15Pair ≃* ga15Subgroup where
  toFun p := ⟨ga15Perm p.scale p.shift, (mem_ga15Subgroup_iff _).mpr ⟨p, rfl⟩⟩
  invFun ρ := Classical.choose ((mem_ga15Subgroup_iff ρ.1).mp ρ.2)
  left_inv p := ga15Perm_injective (Classical.choose_spec ((mem_ga15Subgroup_iff _).mp
    ((mem_ga15Subgroup_iff _).mpr ⟨p, rfl⟩)))
  right_inv ρ := Subtype.ext (Classical.choose_spec ((mem_ga15Subgroup_iff ρ.1).mp ρ.2))
  map_mul' p q := Subtype.ext (ga15Perm_mul p.scale q.scale p.shift q.shift).symm

/-- The cyclic subgroup `N = ⟨σ⟩` of order 5 is normal in `ga15Subgroup`. -/
def normalCyclicSubgroupN : Subgroup ga15Subgroup :=
  Subgroup.zpowers ⟨sigmaPerm, Subgroup.subset_closure (by simp)⟩

/-- `N = ⟨σ⟩` is a normal subgroup of `ga15Subgroup`. -/
theorem normalCyclicSubgroupN_normal : normalCyclicSubgroupN.Normal where
  conj_mem n hn g := by
    rw [normalCyclicSubgroupN, Subgroup.mem_zpowers_iff] at hn ⊢
    rcases hn with ⟨k, rfl⟩
    let s : ga15Subgroup := ⟨sigmaPerm, Subgroup.subset_closure (by simp)⟩
    change ∃ m : ℤ, s ^ m = g * s ^ k * g⁻¹
    rcases (Set.ext_iff.mp ga15Subgroup_eq_range_cosets g.1).mp g.2 with ⟨⟨j, l⟩, hjl⟩
    have hconj : ∀ (k₀ : Fin 5),
        ∃ m : Fin 5, g * s ^ k₀.val * g⁻¹ = s ^ m.val := by
      intro k₀
      refine ⟨(![1, 3, 4, 2] l) * k₀, Subtype.ext ?_⟩
      change g.1 * sigmaPerm ^ k₀.val * g.1⁻¹ = sigmaPerm ^ (((![1, 3, 4, 2] l) * k₀).val)
      rw [← hjl]
      fin_cases j <;> fin_cases l <;> fin_cases k₀ <;> ext i <;> fin_cases i <;> decide
    have hk_nonneg : 0 ≤ k % 5 := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have hk_lt : k % 5 < 5 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    let r : ℕ := (k % 5).toNat
    have hr_cast : (r : ℤ) = k % 5 := Int.toNat_of_nonneg hk_nonneg
    have hr_lt : r < 5 := by omega
    have hdiv : k = 5 * (k / 5) + (r : ℤ) := by omega
    have h5 : s ^ (5 : ℕ) = 1 := Subtype.ext sigmaPerm_pow_five
    have hmod : s ^ k = s ^ r := by
      calc s ^ k = s ^ (5 * (k / 5) + (r : ℤ)) := by rw [← hdiv]
        _ = (s ^ (5 : ℤ)) ^ (k / 5) * s ^ (r : ℤ) := by rw [zpow_add, zpow_mul]
        _ = ((s ^ (5 : ℕ)) : ga15Subgroup) ^ (k / 5) * s ^ r := by norm_cast
        _ = s ^ r := by rw [h5, one_zpow, one_mul]
    rw [hmod]
    rcases hconj ⟨r, hr_lt⟩ with ⟨m, hm⟩
    exact ⟨m.val, by simpa using hm.symm⟩

/-! ### 2. Double Ternary $\omega$-Commutators and the Polynomial $\Omega$ -/

section OmegaPolynomial

variable {𝒜 : Type*}

/-- Double ternary operation `br (br x₁ x₂ x₃) x₄ x₅` (Eq. (17') of Abramov). -/
def doubleBr (br : 𝒜 → 𝒜 → 𝒜 → 𝒜) (x₁ x₂ x₃ x₄ x₅ : 𝒜) : 𝒜 :=
  br (br x₁ x₂ x₃) x₄ x₅

/-- Definitional expansion of `doubleBr`. -/
theorem doubleBr_def (br : 𝒜 → 𝒜 → 𝒜 → 𝒜) (x₁ x₂ x₃ x₄ x₅ : 𝒜) :
    doubleBr br x₁ x₂ x₃ x₄ x₅ = br (br x₁ x₂ x₃) x₄ x₅ := rfl

/-- Action of a permutation `ρ : Equiv.Perm (Fin 5)` on a 5-tuple `a : Fin 5 → 𝒜` inside a
double ternary operation: `br (br (a (ρ 0)) (a (ρ 1)) (a (ρ 2))) (a (ρ 3)) (a (ρ 4))`. -/
def permDoubleBr (br : 𝒜 → 𝒜 → 𝒜 → 𝒜) (ρ : Equiv.Perm (Fin 5)) (a : Fin 5 → 𝒜) : 𝒜 :=
  doubleBr br (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) (a (ρ 3)) (a (ρ 4))

/-- Definitional expansion of `permDoubleBr`. -/
theorem permDoubleBr_def (br : 𝒜 → 𝒜 → 𝒜 → 𝒜) (ρ : Equiv.Perm (Fin 5)) (a : Fin 5 → 𝒜) :
    permDoubleBr br ρ a = br (br (a (ρ 0)) (a (ρ 1)) (a (ρ 2))) (a (ρ 3)) (a (ρ 4)) := rfl

/-- Cyclic-shift sum `↺` of order 5 acting by powers of `σ = (1 2 3 4 5)` (Eq. (23) of Abramov).
-/
def cyclicPermSum5 [AddCommMonoid 𝒜] (br : 𝒜 → 𝒜 → 𝒜 → 𝒜) (a : Fin 5 → 𝒜) : 𝒜 :=
  ∑ k : Fin 5, permDoubleBr br (sigmaPerm ^ k.val) a

/-- The 20-term $GA(1, 5)$ sum of double ternary $\omega$-commutators (Eq. (18) of Abramov):
`Ω(a₀, a₁, a₂, a₃, a₄) = ∑ ρ ∈ GA(1, 5), [[a (ρ 0), a (ρ 1), a (ρ 2)], a (ρ 3), a (ρ 4)]`. -/
def omegaPoly [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜] (ω : ℂ) (a : Fin 5 → 𝒜) : 𝒜 :=
  ∑ ρ : ga15Subgroup, permDoubleBr (ternaryComm ω) ρ.1 a

/-- Definitional expansion of `omegaPoly`. -/
theorem omegaPoly_def [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜] (ω : ℂ) (a : Fin 5 → 𝒜) :
    omegaPoly ω a = ∑ ρ : ga15Subgroup, permDoubleBr (ternaryComm ω) ρ.1 a := rfl

/-- Cyclic-sum decomposition of `Ω(a₀, a₁, a₂, a₃, a₄)` into the four `τ^j` cosets (Eq. (23) of
Abramov):
`Ω(a) = ↺ ([[a 0, a 1, a 2], a 3, a 4] + [[a 0, a 3, a 1], a 4, a 2]`
`+ [[a 0, a 4, a 3], a 2, a 1] + [[a 0, a 2, a 4], a 1, a 3])`. -/
theorem omegaPoly_eq_cyclicSum5 [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜] (ω : ℂ) (a : Fin 5 → 𝒜) :
    omegaPoly ω a =
      ∑ j : Fin 4, cyclicPermSum5 (ternaryComm ω) (fun i ↦ a ((tauPerm ^ j.val) i)) := by
  unfold omegaPoly cyclicPermSum5
  let hmem : ∀ p : Fin 5 × Fin 4, tauPerm ^ p.2.val * sigmaPerm ^ p.1.val ∈ ga15Subgroup :=
    fun p ↦ Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
  have hinj :
      Function.Injective (fun p : Fin 5 × Fin 4 ↦ tauPerm ^ p.2.val * sigmaPerm ^ p.1.val) := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
    have h0 : (tauPerm ^ j₁.val * sigmaPerm ^ k₁.val) 0 =
        (tauPerm ^ j₂.val * sigmaPerm ^ k₂.val) 0 := congrFun (congrArg DFunLike.coe h) 0
    have h1 : (tauPerm ^ j₁.val * sigmaPerm ^ k₁.val) 1 =
        (tauPerm ^ j₂.val * sigmaPerm ^ k₂.val) 1 := congrFun (congrArg DFunLike.coe h) 1
    fin_cases k₁ <;> fin_cases j₁ <;> fin_cases k₂ <;> fin_cases j₂ <;>
      first | rfl | (exfalso; revert h0 h1; decide)
  have hex :
      ∀ ρ : ga15Subgroup, ∃ p : Fin 5 × Fin 4, tauPerm ^ p.2.val * sigmaPerm ^ p.1.val = ρ.1 := by
    intro ρ
    rcases Set.mem_range.mp ((Set.ext_iff.mp ga15Subgroup_eq_range_cosets ρ.1).mp ρ.2) with
      ⟨⟨m, j⟩, hmj⟩
    refine ⟨((![1, 2, 4, 3] j) * m, j), ?_⟩
    rw [← hmj]
    fin_cases m <;> fin_cases j <;> ext i <;> fin_cases i <;> decide
  let φ : Fin 5 × Fin 4 ≃ ga15Subgroup :=
    { toFun := fun p ↦ ⟨tauPerm ^ p.2.val * sigmaPerm ^ p.1.val, hmem p⟩
      invFun := fun ρ ↦ Classical.choose (hex ρ)
      left_inv := fun p ↦ hinj
        (Classical.choose_spec (hex ⟨tauPerm ^ p.2.val * sigmaPerm ^ p.1.val, hmem p⟩))
      right_inv := fun ρ ↦ Subtype.ext (Classical.choose_spec (hex ρ)) }
  rw [← Equiv.sum_comp φ, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [φ, Equiv.coe_fn_mk, permDoubleBr, doubleBr, Equiv.Perm.mul_apply]

end OmegaPolynomial

/-! ### 3. Theorem 1: $\omega$-Associator Decomposition and Vanishing of $\Omega$ -/

section TheoremOne

/-- `S₃`-orbital weight polynomial assigning `c1`, `cw`, `cs` to permutations of `(i, j, k)`. -/
def s3WeightPoly (c1 cw cs : ℤ) (i j k x y z : Fin 5) : ℤ :=
  if (x, y, z) = (i, j, k) then c1
  else if (x, y, z) = (j, k, i) then cw
  else if (x, y, z) = (k, i, j) then cs
  else if (x, y, z) = (k, j, i) then c1
  else if (x, y, z) = (j, i, k) then cs
  else if (x, y, z) = (i, k, j) then cw
  else 0

/-- Evaluate an integer cyclotomic triple `(c1, cw, cs)` at `1, ω, star ω`. -/
def evalCyclo (ω : ℂ) (c1 cw cs : ℤ) : ℂ :=
  (c1 : ℂ) + (cw : ℂ) * ω + (cs : ℂ) * star ω

private theorem evalCyclo_eq_of_diff_eq {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {c1 cw cs d1 dw ds : ℤ} (h12 : c1 - d1 = cw - dw) (h23 : cw - dw = cs - ds) :
    evalCyclo ω c1 cw cs = evalCyclo ω d1 dw ds := by
  have hdiff : evalCyclo ω c1 cw cs - evalCyclo ω d1 dw ds =
      ((c1 - d1 : ℤ) : ℂ) * (1 + ω + star ω) := by
    unfold evalCyclo
    push_cast
    have h12c : (cw : ℂ) - (dw : ℂ) = (c1 : ℂ) - (d1 : ℂ) := by exact_mod_cast h12.symm
    have h23c : (cs : ℂ) - (ds : ℂ) = (c1 : ℂ) - (d1 : ℂ) := by
      exact_mod_cast (h12.trans h23).symm
    linear_combination ω * h12c + star ω * h23c
  rw [hω.one_add_add_star, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

private theorem evalCyclo_mul_star {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c1 cw cs : ℤ) :
    evalCyclo ω c1 cw cs * star ω = evalCyclo ω cw cs c1 := by
  unfold evalCyclo
  calc ((c1 : ℂ) + (cw : ℂ) * ω + (cs : ℂ) * star ω) * star ω
      = (cw : ℂ) * (ω * star ω) + (cs : ℂ) * star ω ^ 2 + (c1 : ℂ) * star ω := by ring
    _ = (cw : ℂ) + (cs : ℂ) * ω + (c1 : ℂ) * star ω := by
        rw [hω.mul_star, hω.star_sq, mul_one]

private theorem evalCyclo_mul_omega {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c1 cw cs : ℤ) :
    evalCyclo ω c1 cw cs * ω = evalCyclo ω cs c1 cw := by
  unfold evalCyclo
  calc ((c1 : ℂ) + (cw : ℂ) * ω + (cs : ℂ) * star ω) * ω
      = (cs : ℂ) * (star ω * ω) + (c1 : ℂ) * ω + (cw : ℂ) * ω ^ 2 := by ring
    _ = (cs : ℂ) + (c1 : ℂ) * ω + (cw : ℂ) * star ω := by
        rw [hω.star_mul, hω.sq_eq_star, mul_one]

/-- Coset representative `σ^j τ^k` in `GA(1,5)`. -/
def ga15Elem (j : Fin 5) (k : Fin 4) : Equiv.Perm (Fin 5) :=
  sigmaPerm ^ j.val * tauPerm ^ k.val

/-- Direct `Fin 5` affine formula `(3^k * x + j) mod 5` for `σ^j τ^k`, enabling fast kernel
evaluation. -/
def ga15Table (j : Fin 5) (k : Fin 4) (x : Fin 5) : Fin 5 :=
  (![1, 3, 4, 2] k) * x + j

/-- Definitional expansion of `ga15Table`. -/
theorem ga15Table_def (j : Fin 5) (k : Fin 4) (x : Fin 5) :
    ga15Table j k x = (![1, 3, 4, 2] k) * x + j := rfl

theorem ga15Table_eq_ga15Elem :
    ∀ (j : Fin 5) (k : Fin 4) (x : Fin 5), ga15Table j k x = ga15Elem j k x := by
  intro j k x
  fin_cases j <;> fin_cases k <;> fin_cases x <;> decide

private theorem sum_ga15_eq_sum_cosets {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 5) → M) :
    (∑ ρ : ga15Subgroup, f ρ.1) = ∑ j : Fin 5, ∑ k : Fin 4, f (ga15Elem j k) := by
  let φ : Fin 5 × Fin 4 ≃ ga15Subgroup :=
    Equiv.ofBijective
      (fun p : Fin 5 × Fin 4 ↦ (⟨ga15Elem p.1 p.2,
        by rw [← SetLike.mem_coe, ga15Subgroup_eq_range_cosets]; exact ⟨p, rfl⟩⟩ : ga15Subgroup))
      ⟨fun p q h ↦ coset_injective (congrArg Subtype.val h), fun ⟨ρ, hρ⟩ ↦ by
        rw [← SetLike.mem_coe, ga15Subgroup_eq_range_cosets] at hρ
        rcases hρ with ⟨p, rfl⟩
        exact ⟨p, rfl⟩⟩
  rw [← Equiv.sum_comp φ, Fintype.sum_prod_type]
  rfl

/-- Integer triple `(c₁, c_ω, c_{ω̄})` for Table 1 (`(x3, x4) = (ρ 3, ρ 4)`) of Abramov's proof of
Theorem 1 (`abramov.tex`, lines 316–324). -/
def table1Coeff5 (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  (∑ j : Fin 5, ∑ k : Fin 4,
      let ρ := ga15Table j k
      if (x3, x4) = (ρ 3, ρ 4) then
        s3WeightPoly 1 0 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2
      else 0,
   ∑ j : Fin 5, ∑ k : Fin 4,
      let ρ := ga15Table j k
      if (x3, x4) = (ρ 3, ρ 4) then
        s3WeightPoly 0 1 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2
      else 0,
   ∑ j : Fin 5, ∑ k : Fin 4,
      let ρ := ga15Table j k
      if (x3, x4) = (ρ 3, ρ 4) then
        s3WeightPoly 0 0 1 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2
      else 0)

/-- Integer triple `(c₁, c_ω, c_{ω̄})` for Table 2 (`(x3, x4) = (ρ 4, ρ 3)`) of Abramov's proof of
Theorem 1 (`abramov.tex`, lines 329–337). -/
def table2Coeff5 (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  (∑ j : Fin 5, ∑ k : Fin 4,
      let ρ := ga15Table j k
      if (x3, x4) = (ρ 4, ρ 3) then
        s3WeightPoly 1 0 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2
      else 0,
   ∑ j : Fin 5, ∑ k : Fin 4,
      let ρ := ga15Table j k
      if (x3, x4) = (ρ 4, ρ 3) then
        s3WeightPoly 0 1 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2
      else 0,
   ∑ j : Fin 5, ∑ k : Fin 4,
      let ρ := ga15Table j k
      if (x3, x4) = (ρ 4, ρ 3) then
        s3WeightPoly 0 0 1 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2
      else 0)

private def ga15TableNat (j k x : ℕ) : ℕ :=
  ((match k with | 0 => 1 | 1 => 3 | 2 => 4 | _ => 2) * x + j) % 5

private def s3WeightNat (c1 cw cs : ℤ) (i j k x y z : ℕ) : ℤ :=
  if x == i && y == j && z == k then c1
  else if x == j && y == k && z == i then cw
  else if x == k && y == i && z == j then cs
  else if x == k && y == j && z == i then c1
  else if x == j && y == i && z == k then cs
  else if x == i && y == k && z == j then cw
  else 0

private def sum20Nat (f : ℕ → ℕ → ℤ) : ℤ :=
  (f 0 0 + f 0 1 + f 0 2 + f 0 3) +
  (f 1 0 + f 1 1 + f 1 2 + f 1 3) +
  (f 2 0 + f 2 1 + f 2 2 + f 2 3) +
  (f 3 0 + f 3 1 + f 3 2 + f 3 3) +
  (f 4 0 + f 4 1 + f 4 2 + f 4 3)

private def table1Coeff5Fast (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  (sum20Nat fun j k ↦
      if x3.val == ga15TableNat j k 3 && x4.val == ga15TableNat j k 4 then
        s3WeightNat 1 0 0 (ga15TableNat j k 0) (ga15TableNat j k 1) (ga15TableNat j k 2)
          x0.val x1.val x2.val
      else 0,
   sum20Nat fun j k ↦
      if x3.val == ga15TableNat j k 3 && x4.val == ga15TableNat j k 4 then
        s3WeightNat 0 1 0 (ga15TableNat j k 0) (ga15TableNat j k 1) (ga15TableNat j k 2)
          x0.val x1.val x2.val
      else 0,
   sum20Nat fun j k ↦
      if x3.val == ga15TableNat j k 3 && x4.val == ga15TableNat j k 4 then
        s3WeightNat 0 0 1 (ga15TableNat j k 0) (ga15TableNat j k 1) (ga15TableNat j k 2)
          x0.val x1.val x2.val
      else 0)

private def table2Coeff5Fast (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  (sum20Nat fun j k ↦
      if x3.val == ga15TableNat j k 4 && x4.val == ga15TableNat j k 3 then
        s3WeightNat 1 0 0 (ga15TableNat j k 0) (ga15TableNat j k 1) (ga15TableNat j k 2)
          x0.val x1.val x2.val
      else 0,
   sum20Nat fun j k ↦
      if x3.val == ga15TableNat j k 4 && x4.val == ga15TableNat j k 3 then
        s3WeightNat 0 1 0 (ga15TableNat j k 0) (ga15TableNat j k 1) (ga15TableNat j k 2)
          x0.val x1.val x2.val
      else 0,
   sum20Nat fun j k ↦
      if x3.val == ga15TableNat j k 4 && x4.val == ga15TableNat j k 3 then
        s3WeightNat 0 0 1 (ga15TableNat j k 0) (ga15TableNat j k 1) (ga15TableNat j k 2)
          x0.val x1.val x2.val
      else 0)

private theorem ga15Table_val (j : Fin 5) (k : Fin 4) (x : Fin 5) :
    (ga15Table j k x).val = ga15TableNat j.val k.val x.val := by
  fin_cases j <;> fin_cases k <;> fin_cases x <;> decide

private theorem s3WeightPoly_eq_nat (c1 cw cs : ℤ) (i j k x y z : Fin 5) :
    s3WeightPoly c1 cw cs i j k x y z =
      s3WeightNat c1 cw cs i.val j.val k.val x.val y.val z.val := by
  unfold s3WeightPoly s3WeightNat
  simp only [Prod.ext_iff, Fin.ext_iff, beq_iff_eq, Bool.and_eq_true, and_assoc]

private theorem table1Coeff5_eq_fast :
    ∀ x0 x1 x2 x3 x4 : Fin 5, table1Coeff5 x0 x1 x2 x3 x4 = table1Coeff5Fast x0 x1 x2 x3 x4 := by
  have h35 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h45 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have h34 : ((3 : Fin 4) : ℕ) = 3 := rfl
  intro x0 x1 x2 x3 x4
  unfold table1Coeff5 table1Coeff5Fast sum20Nat
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, Prod.ext_iff, Fin.ext_iff, beq_iff_eq,
    Bool.and_eq_true, ga15Table_val, s3WeightPoly_eq_nat, Fin.val_zero, Fin.val_one,
    Fin.val_two, h35, h45, h34, add_assoc]

private theorem table2Coeff5_eq_fast :
    ∀ x0 x1 x2 x3 x4 : Fin 5, table2Coeff5 x0 x1 x2 x3 x4 = table2Coeff5Fast x0 x1 x2 x3 x4 := by
  have h35 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h45 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have h34 : ((3 : Fin 4) : ℕ) = 3 := rfl
  intro x0 x1 x2 x3 x4
  unfold table2Coeff5 table2Coeff5Fast sum20Nat
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, Prod.ext_iff, Fin.ext_iff, beq_iff_eq,
    Bool.and_eq_true, ga15Table_val, s3WeightPoly_eq_nat, Fin.val_zero, Fin.val_one,
    Fin.val_two, h35, h45, h34, add_assoc]

/-- Integer triple `(c₁, c_ω, c_{ω̄})` for Table 1 (`(g 3, g 4) = (ρ 3, ρ 4)`) of Abramov's proof of
Theorem 1 (`abramov.tex`, lines 316–324). -/
def table1CoeffZ (g : Fin 5 → Fin 5) : ℤ × ℤ × ℤ :=
  table1Coeff5 (g 0) (g 1) (g 2) (g 3) (g 4)

/-- Integer triple `(c₁, c_ω, c_{ω̄})` for Table 2 (`(g 3, g 4) = (ρ 4, ρ 3)`) of Abramov's proof of
Theorem 1 (`abramov.tex`, lines 329–337). -/
def table2CoeffZ (g : Fin 5 → Fin 5) : ℤ × ℤ × ℤ :=
  table2Coeff5 (g 0) (g 1) (g 2) (g 3) (g 4)

/-- Scalar cyclotomic coefficient for Table 1 (`(g 3, g 4) = (ρ 3, ρ 4)`). -/
def table1Coeff (ω : ℂ) (g : Fin 5 → Fin 5) : ℂ :=
  let c := table1CoeffZ g
  evalCyclo ω c.1 c.2.1 c.2.2

/-- Scalar cyclotomic coefficient for Table 2 (`(g 3, g 4) = (ρ 4, ρ 3)`). -/
def table2Coeff (ω : ℂ) (g : Fin 5 → Fin 5) : ℂ :=
  let c := table2CoeffZ g
  evalCyclo ω c.1 c.2.1 c.2.2

private theorem ternaryComm_s3_expand {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]
    (ω : ℂ) (a : Fin 5 → 𝒜) (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ternaryComm ω (a i) (a j) (a k) =
      ∑ x : Fin 5, ∑ y : Fin 5, ∑ z : Fin 5,
        evalCyclo ω (s3WeightPoly 1 0 0 i j k x y z)
          (s3WeightPoly 0 1 0 i j k x y z) (s3WeightPoly 0 0 1 i j k x y z) •
          ⁅a x, a y, a z⁆ := by
  have hmain : ∀ x y z : Fin 5,
      evalCyclo ω (s3WeightPoly 1 0 0 i j k x y z)
        (s3WeightPoly 0 1 0 i j k x y z) (s3WeightPoly 0 0 1 i j k x y z) =
      if (x, y, z) = (i, j, k) then 1
      else if (x, y, z) = (j, k, i) then ω
      else if (x, y, z) = (k, i, j) then star ω
      else if (x, y, z) = (k, j, i) then 1
      else if (x, y, z) = (j, i, k) then star ω
      else if (x, y, z) = (i, k, j) then ω
      else 0 := by
    intro x y z
    unfold evalCyclo s3WeightPoly
    split_ifs <;> simp
  simp_rw [hmain]
  have hzero : ∀ x y z : Fin 5,
      (x, y, z) ∉ ({(i, j, k), (j, k, i), (k, i, j), (k, j, i), (j, i, k), (i, k, j)} :
        Finset (Fin 5 × Fin 5 × Fin 5)) →
      (if (x, y, z) = (i, j, k) then (1 : ℂ)
       else if (x, y, z) = (j, k, i) then ω
       else if (x, y, z) = (k, i, j) then star ω
       else if (x, y, z) = (k, j, i) then 1
       else if (x, y, z) = (j, i, k) then star ω
       else if (x, y, z) = (i, k, j) then ω
       else 0) • ⁅a x, a y, a z⁆ = 0 := by
    intro x y z hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    rcases hmem with ⟨h1, h2, h3, h4, h5, h6⟩
    simp [h1, h2, h3, h4, h5, h6]
  simp_rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_subset (Finset.subset_univ
    ({(i, j, k), (j, k, i), (k, i, j), (k, j, i), (j, i, k), (i, k, j)} :
      Finset (Fin 5 × Fin 5 × Fin 5))) (fun t _ ht ↦ hzero t.1 t.2.1 t.2.2 ht)]
  simp [Finset.sum_insert, Finset.sum_singleton, hij, hik, hjk, hij.symm, hik.symm, hjk.symm,
    ternaryComm_def, add_assoc]

private theorem sum_perm_eq_sum_five {M : Type*} [AddCommMonoid M] (f : (Fin 5 → Fin 5) → M)
    (hf : ∀ g : Fin 5 → Fin 5, ¬ Function.Bijective g → f g = 0) :
    (∑ p : Equiv.Perm (Fin 5), f p) =
      ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
        f ![x0, x1, x2, x3, x4] := by
  have hRHS : (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
      f ![x0, x1, x2, x3, x4]) = ∑ g : Fin 5 → Fin 5, f g := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type']
    let toTuple : (Fin 5 → Fin 5) ≃ (((Fin 5 × Fin 5) × Fin 5) × Fin 5) × Fin 5 :=
      { toFun := fun g ↦ ((((g 0, g 1), g 2), g 3), g 4)
        invFun := fun t ↦ ![t.1.1.1.1, t.1.1.1.2, t.1.1.2, t.1.2, t.2]
        left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun t ↦ by rcases t with ⟨⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, x4⟩; rfl }
    rw [← Equiv.sum_comp toTuple]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have : ![g 0, g 1, g 2, g 3, g 4] = g := by ext i; fin_cases i <;> rfl
    simp [toTuple, this]
  rw [hRHS]
  have himg : (∑ p : Equiv.Perm (Fin 5), f p) =
      ∑ g ∈ Finset.univ.image (fun p : Equiv.Perm (Fin 5) ↦ (p : Fin 5 → Fin 5)), f g := by
    rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ DFunLike.ext' h)]
  rw [himg]
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
  apply hf g
  intro hbij
  exact hg (Finset.mem_image.mpr ⟨Equiv.ofBijective g hbij, Finset.mem_univ _,
    Equiv.coe_ofBijective g hbij⟩)

private theorem sum_ga15_five {M : Type*} [AddCommMonoid M]
    (w : ga15Subgroup → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → M) :
    (∑ ρ : ga15Subgroup, ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
      w ρ x0 x1 x2 x3 x4) =
    ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
      ∑ ρ : ga15Subgroup, w ρ x0 x1 x2 x3 x4 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x2 _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x3 _ ↦ ?_
  exact Finset.sum_comm

private theorem s3WeightPoly_eq_zero_of_not_bijective (c1 cw cs : ℤ) (ρ : Equiv.Perm (Fin 5))
    {u v w x y : Fin 5} (hxy : (x, y) = (ρ 3, ρ 4) ∨ (x, y) = (ρ 4, ρ 3))
    (hnb : ¬ Function.Bijective ![u, v, w, x, y]) :
    s3WeightPoly c1 cw cs (ρ 0) (ρ 1) (ρ 2) u v w = 0 := by
  by_contra hne
  have hmem : (u, v, w) ∈ ({(ρ 0, ρ 1, ρ 2), (ρ 1, ρ 2, ρ 0), (ρ 2, ρ 0, ρ 1),
      (ρ 2, ρ 1, ρ 0), (ρ 1, ρ 0, ρ 2), (ρ 0, ρ 2, ρ 1)} :
      Finset (Fin 5 × Fin 5 × Fin 5)) := by
    by_contra hnotin
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotin
    rcases hnotin with ⟨h1, h2, h3, h4, h5, h6⟩
    exact hne (by simp [s3WeightPoly, h1, h2, h3, h4, h5, h6])
  have hbij_of_perm : ∀ q : Equiv.Perm (Fin 5), ![u, v, w, x, y] = ρ ∘ q → False := by
    intro q hq
    exact hnb (hq ▸ ρ.bijective.comp q.bijective)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hxy with hxy | hxy <;> rcases hmem with h | h | h | h | h | h
  · exact hbij_of_perm 1 (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩ (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm ⟨![2, 0, 1, 3, 4], ![1, 2, 0, 3, 4], by decide, by decide⟩ (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm (Equiv.swap 0 2) (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm (Equiv.swap 0 1) (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm (Equiv.swap 1 2) (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm (Equiv.swap 3 4) (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm ⟨![1, 2, 0, 4, 3], ![2, 0, 1, 4, 3], by decide, by decide⟩ (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm ⟨![2, 0, 1, 4, 3], ![1, 2, 0, 4, 3], by decide, by decide⟩ (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm (Equiv.swap 0 2 * Equiv.swap 3 4) (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm (Equiv.swap 0 1 * Equiv.swap 3 4) (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)
  · exact hbij_of_perm (Equiv.swap 1 2 * Equiv.swap 3 4) (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl)

private theorem table1Coeff_eq_zero_of_not_bijective (ω : ℂ) {g : Fin 5 → Fin 5}
    (hg : ¬ Function.Bijective g) : table1Coeff ω g = 0 := by
  have hnb : ¬ Function.Bijective ![g 0, g 1, g 2, g 3, g 4] := by
    have heq : (![g 0, g 1, g 2, g 3, g 4] : Fin 5 → Fin 5) = g := by
      ext i; fin_cases i <;> rfl
    rwa [heq]
  have h1 : (table1CoeffZ g).1 = 0 := by
    dsimp only [table1CoeffZ, table1Coeff5]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1
    · simp only [ga15Table_eq_ga15Elem] at h1 ⊢
      exact s3WeightPoly_eq_zero_of_not_bijective 1 0 0 (ga15Elem j k) (Or.inl h1) hnb
    · rfl
  have hw : (table1CoeffZ g).2.1 = 0 := by
    dsimp only [table1CoeffZ, table1Coeff5]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1
    · simp only [ga15Table_eq_ga15Elem] at h1 ⊢
      exact s3WeightPoly_eq_zero_of_not_bijective 0 1 0 (ga15Elem j k) (Or.inl h1) hnb
    · rfl
  have hs : (table1CoeffZ g).2.2 = 0 := by
    dsimp only [table1CoeffZ, table1Coeff5]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1
    · simp only [ga15Table_eq_ga15Elem] at h1 ⊢
      exact s3WeightPoly_eq_zero_of_not_bijective 0 0 1 (ga15Elem j k) (Or.inl h1) hnb
    · rfl
  dsimp only [table1Coeff]
  rw [h1, hw, hs]
  simp [evalCyclo]

private theorem table2Coeff_eq_zero_of_not_bijective (ω : ℂ) {g : Fin 5 → Fin 5}
    (hg : ¬ Function.Bijective g) : table2Coeff ω g = 0 := by
  have hnb : ¬ Function.Bijective ![g 0, g 1, g 2, g 3, g 4] := by
    have heq : (![g 0, g 1, g 2, g 3, g 4] : Fin 5 → Fin 5) = g := by
      ext i; fin_cases i <;> rfl
    rwa [heq]
  have h1 : (table2CoeffZ g).1 = 0 := by
    dsimp only [table2CoeffZ, table2Coeff5]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1
    · simp only [ga15Table_eq_ga15Elem] at h1 ⊢
      exact s3WeightPoly_eq_zero_of_not_bijective 1 0 0 (ga15Elem j k) (Or.inr h1) hnb
    · rfl
  have hw : (table2CoeffZ g).2.1 = 0 := by
    dsimp only [table2CoeffZ, table2Coeff5]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1
    · simp only [ga15Table_eq_ga15Elem] at h1 ⊢
      exact s3WeightPoly_eq_zero_of_not_bijective 0 1 0 (ga15Elem j k) (Or.inr h1) hnb
    · rfl
  have hs : (table2CoeffZ g).2.2 = 0 := by
    dsimp only [table2CoeffZ, table2Coeff5]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1
    · simp only [ga15Table_eq_ga15Elem] at h1 ⊢
      exact s3WeightPoly_eq_zero_of_not_bijective 0 0 1 (ga15Elem j k) (Or.inr h1) hnb
    · rfl
  dsimp only [table2Coeff]
  rw [h1, hw, hs]
  simp [evalCyclo]

private theorem evalCyclo_if_single (ω : ℂ) {P : Prop} [Decidable P] (a b c : ℤ) :
    (if P then evalCyclo ω a b c else 0) =
      evalCyclo ω (if P then a else 0) (if P then b else 0) (if P then c else 0) := by
  by_cases h : P <;> simp [h, evalCyclo]

private theorem sum_ga15_pair_eq_perm {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (ω : ℂ) (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → 𝒜) :
    (∑ ρ : ga15Subgroup,
      ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
        (if (x3, x4) = (ρ.1 3, ρ.1 4) then
          evalCyclo ω (s3WeightPoly 1 0 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
            (s3WeightPoly 0 1 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
            (s3WeightPoly 0 0 1 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
        else 0) • f x0 x1 x2 x3 x4) =
    ∑ p : Equiv.Perm (Fin 5), table1Coeff ω p • f (p 0) (p 1) (p 2) (p 3) (p 4) := by
  rw [sum_perm_eq_sum_five
    (fun g ↦ table1Coeff ω g • f (g 0) (g 1) (g 2) (g 3) (g 4))
    (fun g hg ↦ by rw [table1Coeff_eq_zero_of_not_bijective ω hg, zero_smul]),
    sum_ga15_five]
  refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
    Finset.sum_congr rfl fun x2 _ ↦ Finset.sum_congr rfl fun x3 _ ↦
    Finset.sum_congr rfl fun x4 _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [sum_ga15_eq_sum_cosets (fun ρ ↦
    if (x3, x4) = (ρ 3, ρ 4) then
      evalCyclo ω (s3WeightPoly 1 0 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2)
        (s3WeightPoly 0 1 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2)
        (s3WeightPoly 0 0 1 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2)
    else 0)]
  simp_rw [← ga15Table_eq_ga15Elem, evalCyclo_if_single]
  unfold table1Coeff table1CoeffZ table1Coeff5
  simp only [evalCyclo, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  rfl

private theorem sum_ga15_pair_rev_eq_perm {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (ω : ℂ) (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → 𝒜) :
    (∑ ρ : ga15Subgroup,
      ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
        (if (x3, x4) = (ρ.1 4, ρ.1 3) then
          evalCyclo ω (s3WeightPoly 1 0 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
            (s3WeightPoly 0 1 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
            (s3WeightPoly 0 0 1 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
        else 0) • f x0 x1 x2 x3 x4) =
    ∑ p : Equiv.Perm (Fin 5), table2Coeff ω p • f (p 0) (p 1) (p 2) (p 3) (p 4) := by
  rw [sum_perm_eq_sum_five
    (fun g ↦ table2Coeff ω g • f (g 0) (g 1) (g 2) (g 3) (g 4))
    (fun g hg ↦ by rw [table2Coeff_eq_zero_of_not_bijective ω hg, zero_smul]),
    sum_ga15_five]
  refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
    Finset.sum_congr rfl fun x2 _ ↦ Finset.sum_congr rfl fun x3 _ ↦
    Finset.sum_congr rfl fun x4 _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [sum_ga15_eq_sum_cosets (fun ρ ↦
    if (x3, x4) = (ρ 4, ρ 3) then
      evalCyclo ω (s3WeightPoly 1 0 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2)
        (s3WeightPoly 0 1 0 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2)
        (s3WeightPoly 0 0 1 (ρ 0) (ρ 1) (ρ 2) x0 x1 x2)
    else 0)]
  simp_rw [← ga15Table_eq_ga15Elem, evalCyclo_if_single]
  unfold table2Coeff table2CoeffZ table2Coeff5
  simp only [evalCyclo, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  rfl

private theorem insert_pair_outer {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (u v : Fin 5) (w : Fin 5 → Fin 5 → Fin 5 → ℂ) (g : Fin 5 → Fin 5 → Fin 5 → 𝒜) :
    (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, w x0 x1 x2 • g x0 x1 x2) =
      ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
        (if (x3, x4) = (u, v) then w x0 x1 x2 else 0) • g x0 x1 x2 := by
  refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
    Finset.sum_congr rfl fun x2 _ ↦ ?_
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_subset (Finset.subset_univ ({(u, v)} : Finset (Fin 5 × Fin 5)))
    (fun t _ ht ↦ by
      simp only [Finset.mem_singleton] at ht
      simp [ht])]
  simp

private theorem omegaPoly_expand_tables {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]
    [TernaryAlgebra 𝒜] {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a : Fin 5 → 𝒜) :
    omegaPoly ω a =
      (∑ p : Equiv.Perm (Fin 5), table1Coeff ω p •
        (⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆ +
         star ω • ⁅a (p 3), ⁅a (p 0), a (p 1), a (p 2)⁆, a (p 4)⁆ +
         ω • ⁅a (p 3), a (p 4), ⁅a (p 0), a (p 1), a (p 2)⁆⁆)) +
      (∑ p : Equiv.Perm (Fin 5), (ω * table2Coeff ω p) •
        (⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆ +
         ω • ⁅a (p 3), ⁅a (p 0), a (p 1), a (p 2)⁆, a (p 4)⁆ +
         star ω • ⁅a (p 3), a (p 4), ⁅a (p 0), a (p 1), a (p 2)⁆⁆)) := by
  have hterm : ∀ ρ : ga15Subgroup,
      permDoubleBr (ternaryComm ω) ρ.1 a =
        ((∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
            (if (x3, x4) = (ρ.1 3, ρ.1 4) then
              evalCyclo ω (s3WeightPoly 1 0 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
                (s3WeightPoly 0 1 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
                (s3WeightPoly 0 0 1 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
            else 0) •
              (⁅⁅a x0, a x1, a x2⁆, a x3, a x4⁆ +
               star ω • ⁅a x3, ⁅a x0, a x1, a x2⁆, a x4⁆ +
               ω • ⁅a x3, a x4, ⁅a x0, a x1, a x2⁆⁆)) +
         ω • (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
            (if (x3, x4) = (ρ.1 4, ρ.1 3) then
              evalCyclo ω (s3WeightPoly 1 0 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
                (s3WeightPoly 0 1 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
                (s3WeightPoly 0 0 1 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
            else 0) •
              (⁅⁅a x0, a x1, a x2⁆, a x3, a x4⁆ +
               ω • ⁅a x3, ⁅a x0, a x1, a x2⁆, a x4⁆ +
               star ω • ⁅a x3, a x4, ⁅a x0, a x1, a x2⁆⁆))) := by
    intro ρ
    have h01 : ρ.1 0 ≠ ρ.1 1 := fun h ↦ absurd (ρ.1.injective h) (by decide)
    have h02 : ρ.1 0 ≠ ρ.1 2 := fun h ↦ absurd (ρ.1.injective h) (by decide)
    have h12 : ρ.1 1 ≠ ρ.1 2 := fun h ↦ absurd (ρ.1.injective h) (by decide)
    unfold permDoubleBr doubleBr
    rw [ternaryComm_s3_expand ω a (ρ.1 0) (ρ.1 1) (ρ.1 2) h01 h02 h12, ternaryComm_def]
    simp only [sum_br, br_sum_mid, br_sum, smul_br, br_smul_mid, br_smul, Finset.smul_sum]
    set w := fun x0 x1 x2 : Fin 5 ↦
      evalCyclo ω (s3WeightPoly 1 0 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
        (s3WeightPoly 0 1 0 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
        (s3WeightPoly 0 0 1 (ρ.1 0) (ρ.1 1) (ρ.1 2) x0 x1 x2)
    have h1 :
        (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
          w x0 x1 x2 • ⁅⁅a x0, a x1, a x2⁆, a (ρ.1 3), a (ρ.1 4)⁆) +
        (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
          star ω • (w x0 x1 x2 • ⁅a (ρ.1 3), ⁅a x0, a x1, a x2⁆, a (ρ.1 4)⁆)) +
        (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
          ω • (w x0 x1 x2 • ⁅a (ρ.1 3), a (ρ.1 4), ⁅a x0, a x1, a x2⁆⁆)) =
        ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
          (if (x3, x4) = (ρ.1 3, ρ.1 4) then w x0 x1 x2 else 0) •
            (⁅⁅a x0, a x1, a x2⁆, a x3, a x4⁆ +
             star ω • ⁅a x3, ⁅a x0, a x1, a x2⁆, a x4⁆ +
             ω • ⁅a x3, a x4, ⁅a x0, a x1, a x2⁆⁆) := by
      have hsub :
          (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
            (if (x3, x4) = (ρ.1 3, ρ.1 4) then w x0 x1 x2 else 0) •
              (⁅⁅a x0, a x1, a x2⁆, a x3, a x4⁆ +
               star ω • ⁅a x3, ⁅a x0, a x1, a x2⁆, a x4⁆ +
               ω • ⁅a x3, a x4, ⁅a x0, a x1, a x2⁆⁆)) =
          ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
            (if (x3, x4) = (ρ.1 3, ρ.1 4) then w x0 x1 x2 else 0) •
              (⁅⁅a x0, a x1, a x2⁆, a (ρ.1 3), a (ρ.1 4)⁆ +
               star ω • ⁅a (ρ.1 3), ⁅a x0, a x1, a x2⁆, a (ρ.1 4)⁆ +
               ω • ⁅a (ρ.1 3), a (ρ.1 4), ⁅a x0, a x1, a x2⁆⁆) := by
        refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
          Finset.sum_congr rfl fun x2 _ ↦ Finset.sum_congr rfl fun x3 _ ↦
          Finset.sum_congr rfl fun x4 _ ↦ ?_
        split_ifs with h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
        · simp
      rw [hsub, ← insert_pair_outer]
      simp only [smul_add, Finset.sum_add_distrib, smul_comm (star ω), smul_comm ω]
    have h2 :
        (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
          ω • (w x0 x1 x2 • ⁅⁅a x0, a x1, a x2⁆, a (ρ.1 4), a (ρ.1 3)⁆)) +
        (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
          star ω • (w x0 x1 x2 • ⁅a (ρ.1 4), ⁅a x0, a x1, a x2⁆, a (ρ.1 3)⁆)) +
        (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
          w x0 x1 x2 • ⁅a (ρ.1 4), a (ρ.1 3), ⁅a x0, a x1, a x2⁆⁆) =
        ω • (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
          (if (x3, x4) = (ρ.1 4, ρ.1 3) then w x0 x1 x2 else 0) •
            (⁅⁅a x0, a x1, a x2⁆, a x3, a x4⁆ +
             ω • ⁅a x3, ⁅a x0, a x1, a x2⁆, a x4⁆ +
             star ω • ⁅a x3, a x4, ⁅a x0, a x1, a x2⁆⁆)) := by
      have hsub :
          (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
            (if (x3, x4) = (ρ.1 4, ρ.1 3) then w x0 x1 x2 else 0) •
              (⁅⁅a x0, a x1, a x2⁆, a x3, a x4⁆ +
               ω • ⁅a x3, ⁅a x0, a x1, a x2⁆, a x4⁆ +
               star ω • ⁅a x3, a x4, ⁅a x0, a x1, a x2⁆⁆)) =
          ∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5, ∑ x3 : Fin 5, ∑ x4 : Fin 5,
            (if (x3, x4) = (ρ.1 4, ρ.1 3) then w x0 x1 x2 else 0) •
              (⁅⁅a x0, a x1, a x2⁆, a (ρ.1 4), a (ρ.1 3)⁆ +
               ω • ⁅a (ρ.1 4), ⁅a x0, a x1, a x2⁆, a (ρ.1 3)⁆ +
               star ω • ⁅a (ρ.1 4), a (ρ.1 3), ⁅a x0, a x1, a x2⁆⁆) := by
        refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
          Finset.sum_congr rfl fun x2 _ ↦ Finset.sum_congr rfl fun x3 _ ↦
          Finset.sum_congr rfl fun x4 _ ↦ ?_
        split_ifs with h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
        · simp
      have hω1 : ∀ z : ℂ, ω * (z * ω) = star ω * z := fun z ↦ by
        calc ω * (z * ω) = ω ^ 2 * z := by ring
          _ = star ω * z := by rw [hω.sq_eq_star]
      have hω2 : ∀ z : ℂ, ω * (z * star ω) = z := fun z ↦ by
        calc ω * (z * star ω) = (ω * star ω) * z := by ring
          _ = z := by rw [hω.mul_star, one_mul]
      rw [hsub, ← insert_pair_outer]
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, hω1, hω2]
    dsimp only [w] at h1 h2
    calc _ = ((∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
              w x0 x1 x2 • ⁅⁅a x0, a x1, a x2⁆, a (ρ.1 3), a (ρ.1 4)⁆) +
            (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
              star ω • (w x0 x1 x2 • ⁅a (ρ.1 3), ⁅a x0, a x1, a x2⁆, a (ρ.1 4)⁆)) +
            (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
              ω • (w x0 x1 x2 • ⁅a (ρ.1 3), a (ρ.1 4), ⁅a x0, a x1, a x2⁆⁆))) +
          ((∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
              ω • (w x0 x1 x2 • ⁅⁅a x0, a x1, a x2⁆, a (ρ.1 4), a (ρ.1 3)⁆)) +
            (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
              star ω • (w x0 x1 x2 • ⁅a (ρ.1 4), ⁅a x0, a x1, a x2⁆, a (ρ.1 3)⁆)) +
            (∑ x0 : Fin 5, ∑ x1 : Fin 5, ∑ x2 : Fin 5,
              w x0 x1 x2 • ⁅a (ρ.1 4), a (ρ.1 3), ⁅a x0, a x1, a x2⁆⁆)) := by module
      _ = _ := by
          rw [h1, h2]
          simp only [Finset.smul_sum]
  unfold omegaPoly
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_ga15_pair_eq_perm,
    sum_ga15_pair_rev_eq_perm, Finset.smul_sum]
  simp only [smul_smul]

/-- Equivalence of cyclotomic coefficient triples modulo `(1, 1, 1)` (corresponding to
`1 + ω + ω̄ = 0`). -/
abbrev cycloTripleEquiv (a b : ℤ × ℤ × ℤ) : Prop :=
  a.1 - b.1 = a.2.1 - b.2.1 ∧ a.2.1 - b.2.1 = a.2.2 - b.2.2

private theorem evalCyclo_eq_of_cycloTripleEquiv {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {a b : ℤ × ℤ × ℤ} (h : cycloTripleEquiv a b) :
    evalCyclo ω a.1 a.2.1 a.2.2 = evalCyclo ω b.1 b.2.1 b.2.2 :=
  evalCyclo_eq_of_diff_eq hω h.1 h.2

/-- Componentwise sum of two integer cyclotomic triples. -/
def addTripleZ (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Multiplication by `ω` on an integer cyclotomic triple:
`(c₁, c_ω, c_{ω̄}) ↦ (c_{ω̄}, c₁, c_ω)`. -/
def rotOmegaZ (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.2, a.1, a.2.1)

/-- Multiplication by `star ω` on an integer cyclotomic triple
`(c₁, c_ω, c_{ω̄}) ↦ (c_ω, c_{ω̄}, c₁)`. -/
def rotStarZ (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1, a.2.2, a.1)

private theorem evalCyclo_addTripleZ (ω : ℂ) (a b : ℤ × ℤ × ℤ) :
    evalCyclo ω (addTripleZ a b).1 (addTripleZ a b).2.1 (addTripleZ a b).2.2 =
      evalCyclo ω a.1 a.2.1 a.2.2 + evalCyclo ω b.1 b.2.1 b.2.2 := by
  unfold evalCyclo addTripleZ
  push_cast
  ring

private theorem evalCyclo_rotOmegaZ {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a : ℤ × ℤ × ℤ) :
    evalCyclo ω (rotOmegaZ a).1 (rotOmegaZ a).2.1 (rotOmegaZ a).2.2 =
      ω * evalCyclo ω a.1 a.2.1 a.2.2 := by
  rw [mul_comm, evalCyclo_mul_omega hω]
  rfl

private theorem evalCyclo_rotStarZ {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a : ℤ × ℤ × ℤ) :
    evalCyclo ω (rotStarZ a).1 (rotStarZ a).2.1 (rotStarZ a).2.2 =
      star ω * evalCyclo ω a.1 a.2.1 a.2.2 := by
  rw [mul_comm, evalCyclo_mul_star hω]
  rfl

/-- Combined cyclotomic triple on the left-nested bracket
`⁅⁅a_{x₀}, a_{x₁}, a_{x₂}⁆, a_{x₃}, a_{x₄}⁆`. -/
def leftCoeff5 (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  addTripleZ (table1Coeff5 x0 x1 x2 x3 x4) (rotOmegaZ (table2Coeff5 x0 x1 x2 x3 x4))

/-- Combined cyclotomic triple on the middle-nested bracket
`⁅a_{x₀}, ⁅a_{x₁}, a_{x₂}, a_{x₃}⁆, a_{x₄}⁆`. -/
def midCoeff5 (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  addTripleZ (rotStarZ (table1Coeff5 x1 x2 x3 x0 x4)) (rotStarZ (table2Coeff5 x1 x2 x3 x0 x4))

/-- Combined cyclotomic triple on the right-nested bracket
`⁅a_{x₀}, a_{x₁}, ⁅a_{x₂}, a_{x₃}, a_{x₄}⁆⁆`. -/
def rightCoeff5 (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  addTripleZ (rotOmegaZ (table1Coeff5 x2 x3 x4 x0 x1)) (table2Coeff5 x2 x3 x4 x0 x1)

/-- Normalized integer cyclotomic triple for `ternaryAssocFirst ω` on `(x₀, x₁, x₂, x₃, x₄)`. -/
def assocCoeff5 (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  let s := addTripleZ
    (addTripleZ (leftCoeff5 x0 x1 x2 x3 x4) (rotOmegaZ (midCoeff5 x0 x1 x2 x3 x4)))
    (rotStarZ (rightCoeff5 x0 x1 x2 x3 x4))
  if s.2.1 < s.1 then (1, 0, 0)
  else if s.2.2 < s.2.1 then (0, 1, 0)
  else (0, 0, 1)

/-- Normalized integer cyclotomic triple for `ternaryAssocFirst (star ω)` on `(x₀, x₁, x₂, x₃, x₄)`.
-/
def assocStarCoeff5 (x0 x1 x2 x3 x4 : Fin 5) : ℤ × ℤ × ℤ :=
  let s := addTripleZ
    (addTripleZ (leftCoeff5 x0 x1 x2 x3 x4) (rotStarZ (midCoeff5 x0 x1 x2 x3 x4)))
    (rotOmegaZ (rightCoeff5 x0 x1 x2 x3 x4))
  if s.2.1 < s.1 then (1, 0, 0)
  else if s.2.2 < s.2.1 then (0, 1, 0)
  else (0, 0, 1)

private def leftCoeffZ (g : Fin 5 → Fin 5) : ℤ × ℤ × ℤ :=
  leftCoeff5 (g 0) (g 1) (g 2) (g 3) (g 4)

private def midCoeffZ (g : Fin 5 → Fin 5) : ℤ × ℤ × ℤ :=
  midCoeff5 (g 0) (g 1) (g 2) (g 3) (g 4)

private def rightCoeffZ (g : Fin 5 → Fin 5) : ℤ × ℤ × ℤ :=
  rightCoeff5 (g 0) (g 1) (g 2) (g 3) (g 4)

/-- Integer triple `(c₁, c_ω, c_{ω̄})` for the `ternaryAssocFirst ω` coefficient on `p ∈ S₅`
(Section 3, Proof of Theorem 1). -/
def assocCoeffZ (g : Fin 5 → Fin 5) : ℤ × ℤ × ℤ :=
  assocCoeff5 (g 0) (g 1) (g 2) (g 3) (g 4)

/-- Integer triple `(c₁, c_ω, c_{ω̄})` for the `ternaryAssocFirst ω̄` coefficient on `p ∈ S₅`
(Section 3, Proof of Theorem 1). -/
def assocStarCoeffZ (g : Fin 5 → Fin 5) : ℤ × ℤ × ℤ :=
  assocStarCoeff5 (g 0) (g 1) (g 2) (g 3) (g 4)

/-- Scalar coefficient of `ternaryAssocFirst ω` in `Ω(a₀, a₁, a₂, a₃, a₄)` on `p ∈ S₅`. -/
def assocCoeff (ω : ℂ) (g : Fin 5 → Fin 5) : ℂ :=
  let c := assocCoeffZ g
  evalCyclo ω c.1 c.2.1 c.2.2

/-- Scalar coefficient of `ternaryAssocFirst ω̄` in `Ω(a₀, a₁, a₂, a₃, a₄)` on `p ∈ S₅`. -/
def assocStarCoeff (ω : ℂ) (g : Fin 5 → Fin 5) : ℂ :=
  let c := assocStarCoeffZ g
  evalCyclo ω c.1 c.2.1 c.2.2

private theorem coeffZ_eq_tuple_all :
    ∀ t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5,
      [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup →
      cycloTripleEquiv (leftCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
        (addTripleZ (assocCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
          (assocStarCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) ∧
      cycloTripleEquiv (midCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
        (addTripleZ (rotStarZ (assocCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
          (rotOmegaZ (assocStarCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))) ∧
      cycloTripleEquiv (rightCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
        (addTripleZ (rotOmegaZ (assocCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
          (rotStarZ (assocStarCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))) := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  dsimp only [assocCoeff5, assocStarCoeff5, leftCoeff5, midCoeff5, rightCoeff5, addTripleZ,
    rotOmegaZ, rotStarZ, cycloTripleEquiv]
  simp only [table1Coeff5_eq_fast, table2Coeff5_eq_fast]
  fin_cases x0 <;> fin_cases x1 <;> decide +revert

private theorem leftCoeffZ_eq_tuple
    (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (ht : [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup) :
    cycloTripleEquiv (leftCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (addTripleZ (assocCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
        (assocStarCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) :=
  (coeffZ_eq_tuple_all t ht).1

private theorem midCoeffZ_eq_tuple
    (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (ht : [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup) :
    cycloTripleEquiv (midCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (addTripleZ (rotStarZ (assocCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
        (rotOmegaZ (assocStarCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))) :=
  (coeffZ_eq_tuple_all t ht).2.1

private theorem rightCoeffZ_eq_tuple
    (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (ht : [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup) :
    cycloTripleEquiv (rightCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (addTripleZ (rotOmegaZ (assocCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
        (rotStarZ (assocStarCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))) :=
  (coeffZ_eq_tuple_all t ht).2.2

private theorem assocCoeffZ_revMid_tuple :
    ∀ t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5,
      [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup →
      cycloTripleEquiv (assocCoeff5 t.1 t.2.2.2.1 t.2.2.1 t.2.1 t.2.2.2.2)
        (assocCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  dsimp only [assocCoeff5, leftCoeff5, midCoeff5, rightCoeff5, addTripleZ, rotOmegaZ, rotStarZ,
    cycloTripleEquiv]
  simp only [table1Coeff5_eq_fast, table2Coeff5_eq_fast]
  fin_cases x0 <;> fin_cases x1 <;> decide +revert

private theorem assocStarCoeffZ_revMid_tuple :
    ∀ t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5,
      [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup →
      cycloTripleEquiv (assocStarCoeff5 t.1 t.2.2.2.1 t.2.2.1 t.2.1 t.2.2.2.2)
        (assocStarCoeff5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  dsimp only [assocStarCoeff5, leftCoeff5, midCoeff5, rightCoeff5, addTripleZ, rotOmegaZ, rotStarZ,
    cycloTripleEquiv]
  simp only [table1Coeff5_eq_fast, table2Coeff5_eq_fast]
  fin_cases x0 <;> fin_cases x1 <;> decide +revert

private theorem perm_list_nodup (p : Equiv.Perm (Fin 5)) :
    [p 0, p 1, p 2, p 3, p 4].Nodup := by
  simp [List.nodup_cons, p.injective.eq_iff]

/-- Explicit decomposition of `Ω(a₀, a₁, a₂, a₃, a₄)` into ternary `ω`-associators of the first
kind (Section 3, Proof of Theorem 1, Tables 1–2). -/
theorem omegaPoly_eq_sum_ternaryAssocFirst {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]
    [TernaryAlgebra 𝒜] {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a : Fin 5 → 𝒜) :
    omegaPoly ω a =
      (∑ p : Equiv.Perm (Fin 5), assocCoeff ω p •
        ternaryAssocFirst ω (a (p 0)) (a (p 1)) (a (p 2)) (a (p 3)) (a (p 4))) +
      (∑ p : Equiv.Perm (Fin 5), assocStarCoeff ω p •
        ternaryAssocFirst (star ω) (a (p 0)) (a (p 1)) (a (p 2)) (a (p 3)) (a (p 4))) := by
  rw [omegaPoly_expand_tables hω]
  let c34 : Equiv.Perm (Fin 5) ≃ Equiv.Perm (Fin 5) :=
    Equiv.mulRight ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩
  let s : Equiv.Perm (Fin 5) ≃ Equiv.Perm (Fin 5) :=
    Equiv.mulRight ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩
  have hmid1 :
      (∑ p : Equiv.Perm (Fin 5), (table1Coeff ω p * star ω) •
        ⁅a (p 3), ⁅a (p 0), a (p 1), a (p 2)⁆, a (p 4)⁆) =
      ∑ p : Equiv.Perm (Fin 5),
        (star ω * table1Coeff ω ![p 1, p 2, p 3, p 0, p 4]) •
          ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆ := by
    rw [← Equiv.sum_comp c34]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h0 : (c34 p) 0 = p 1 := by simp [c34, Equiv.Perm.mul_apply]
    have h1 : (c34 p) 1 = p 2 := by simp [c34, Equiv.Perm.mul_apply]
    have h2 : (c34 p) 2 = p 3 := by simp [c34, Equiv.Perm.mul_apply]
    have h3 : (c34 p) 3 = p 0 := by simp [c34, Equiv.Perm.mul_apply]
    have h4 : (c34 p) 4 = p 4 := by simp [c34, Equiv.Perm.mul_apply]
    have hvec : (c34 p : Fin 5 → Fin 5) = ![p 1, p 2, p 3, p 0, p 4] := by
      ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    rw [h3, h0, h1, h2, h4, mul_comm, hvec]
  have hmid2 :
      (∑ p : Equiv.Perm (Fin 5), (ω * table2Coeff ω p * ω) •
        ⁅a (p 3), ⁅a (p 0), a (p 1), a (p 2)⁆, a (p 4)⁆) =
      ∑ p : Equiv.Perm (Fin 5),
        (star ω * table2Coeff ω ![p 1, p 2, p 3, p 0, p 4]) •
          ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆ := by
    rw [← Equiv.sum_comp c34]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h0 : (c34 p) 0 = p 1 := by simp [c34, Equiv.Perm.mul_apply]
    have h1 : (c34 p) 1 = p 2 := by simp [c34, Equiv.Perm.mul_apply]
    have h2 : (c34 p) 2 = p 3 := by simp [c34, Equiv.Perm.mul_apply]
    have h3 : (c34 p) 3 = p 0 := by simp [c34, Equiv.Perm.mul_apply]
    have h4 : (c34 p) 4 = p 4 := by simp [c34, Equiv.Perm.mul_apply]
    have hvec : (c34 p : Fin 5 → Fin 5) = ![p 1, p 2, p 3, p 0, p 4] := by
      ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    have hω : ω * table2Coeff ω (c34 p) * ω = star ω * table2Coeff ω (c34 p) := by
      calc ω * table2Coeff ω (c34 p) * ω = ω ^ 2 * table2Coeff ω (c34 p) := by ring
        _ = star ω * table2Coeff ω (c34 p) := by rw [hω.sq_eq_star]
    rw [h3, h0, h1, h2, h4, hω, hvec]
  have hright1 :
      (∑ p : Equiv.Perm (Fin 5), (table1Coeff ω p * ω) •
        ⁅a (p 3), a (p 4), ⁅a (p 0), a (p 1), a (p 2)⁆⁆) =
      ∑ p : Equiv.Perm (Fin 5),
        (ω * table1Coeff ω ![p 2, p 3, p 4, p 0, p 1]) •
          ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆ := by
    rw [← Equiv.sum_comp s]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h0 : (s p) 0 = p 2 := by simp [s, Equiv.Perm.mul_apply]
    have h1 : (s p) 1 = p 3 := by simp [s, Equiv.Perm.mul_apply]
    have h2 : (s p) 2 = p 4 := by simp [s, Equiv.Perm.mul_apply]
    have h3 : (s p) 3 = p 0 := by simp [s, Equiv.Perm.mul_apply]
    have h4 : (s p) 4 = p 1 := by simp [s, Equiv.Perm.mul_apply]
    have hvec : (s p : Fin 5 → Fin 5) = ![p 2, p 3, p 4, p 0, p 1] := by
      ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    rw [h3, h4, h0, h1, h2, mul_comm, hvec]
  have hright2 :
      (∑ p : Equiv.Perm (Fin 5), (ω * table2Coeff ω p * star ω) •
        ⁅a (p 3), a (p 4), ⁅a (p 0), a (p 1), a (p 2)⁆⁆) =
      ∑ p : Equiv.Perm (Fin 5),
        table2Coeff ω ![p 2, p 3, p 4, p 0, p 1] •
          ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆ := by
    rw [← Equiv.sum_comp s]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h0 : (s p) 0 = p 2 := by simp [s, Equiv.Perm.mul_apply]
    have h1 : (s p) 1 = p 3 := by simp [s, Equiv.Perm.mul_apply]
    have h2 : (s p) 2 = p 4 := by simp [s, Equiv.Perm.mul_apply]
    have h3 : (s p) 3 = p 0 := by simp [s, Equiv.Perm.mul_apply]
    have h4 : (s p) 4 = p 1 := by simp [s, Equiv.Perm.mul_apply]
    have hvec : (s p : Fin 5 → Fin 5) = ![p 2, p 3, p 4, p 0, p 1] := by
      ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    have hω : ω * table2Coeff ω (s p) * star ω = table2Coeff ω (s p) := by
      calc ω * table2Coeff ω (s p) * star ω = (ω * star ω) * table2Coeff ω (s p) := by ring
        _ = table2Coeff ω (s p) := by rw [hω.mul_star, one_mul]
    rw [h3, h4, h0, h1, h2, hω, hvec]
  have hL : ∀ p : Equiv.Perm (Fin 5),
      table1Coeff ω p + ω * table2Coeff ω p = assocCoeff ω p + assocStarCoeff ω p := by
    intro p
    have h1 : table1Coeff ω p + ω * table2Coeff ω p =
        evalCyclo ω (leftCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).1
          (leftCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).2.1
          (leftCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).2.2 := by
      dsimp only [leftCoeff5, table1Coeff, table2Coeff, table1CoeffZ, table2CoeffZ]
      rw [evalCyclo_addTripleZ, evalCyclo_rotOmegaZ hω]
    have h2 : assocCoeff ω p + assocStarCoeff ω p =
        evalCyclo ω (addTripleZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4))
          (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4))).1
          (addTripleZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4))
          (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4))).2.1
          (addTripleZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4))
          (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4))).2.2 := by
      dsimp only [assocCoeff, assocStarCoeff, assocCoeffZ, assocStarCoeffZ]
      rw [evalCyclo_addTripleZ]
    rw [h1, h2]
    exact evalCyclo_eq_of_cycloTripleEquiv hω
      (leftCoeffZ_eq_tuple (p 0, p 1, p 2, p 3, p 4) (perm_list_nodup p))
  have hM : ∀ p : Equiv.Perm (Fin 5),
      star ω * table1Coeff ω ![p 1, p 2, p 3, p 0, p 4] +
        star ω * table2Coeff ω ![p 1, p 2, p 3, p 0, p 4] =
      assocCoeff ω p * star ω + assocStarCoeff ω p * ω := by
    intro p
    have h1 : star ω * table1Coeff ω ![p 1, p 2, p 3, p 0, p 4] +
        star ω * table2Coeff ω ![p 1, p 2, p 3, p 0, p 4] =
        evalCyclo ω (midCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).1
          (midCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).2.1
          (midCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).2.2 := by
      dsimp only [midCoeff5, table1Coeff, table2Coeff, table1CoeffZ, table2CoeffZ]
      rw [evalCyclo_addTripleZ, evalCyclo_rotStarZ hω, evalCyclo_rotStarZ hω]
      rfl
    have h2 : assocCoeff ω p * star ω + assocStarCoeff ω p * ω =
        evalCyclo ω (addTripleZ (rotStarZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))
          (rotOmegaZ (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))).1
          (addTripleZ (rotStarZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))
          (rotOmegaZ (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))).2.1
          (addTripleZ (rotStarZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))
          (rotOmegaZ (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))).2.2 := by
      dsimp only [assocCoeff, assocStarCoeff, assocCoeffZ, assocStarCoeffZ]
      rw [evalCyclo_addTripleZ, evalCyclo_rotStarZ hω, evalCyclo_rotOmegaZ hω]
      ring
    rw [h1, h2]
    exact evalCyclo_eq_of_cycloTripleEquiv hω
      (midCoeffZ_eq_tuple (p 0, p 1, p 2, p 3, p 4) (perm_list_nodup p))
  have hR : ∀ p : Equiv.Perm (Fin 5),
      ω * table1Coeff ω ![p 2, p 3, p 4, p 0, p 1] +
        table2Coeff ω ![p 2, p 3, p 4, p 0, p 1] =
      assocCoeff ω p * ω + assocStarCoeff ω p * star ω := by
    intro p
    have h1 : ω * table1Coeff ω ![p 2, p 3, p 4, p 0, p 1] +
        table2Coeff ω ![p 2, p 3, p 4, p 0, p 1] =
        evalCyclo ω (rightCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).1
          (rightCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).2.1
          (rightCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)).2.2 := by
      dsimp only [rightCoeff5, table1Coeff, table2Coeff, table1CoeffZ, table2CoeffZ]
      rw [evalCyclo_addTripleZ, evalCyclo_rotOmegaZ hω]
      rfl
    have h2 : assocCoeff ω p * ω + assocStarCoeff ω p * star ω =
        evalCyclo ω (addTripleZ (rotOmegaZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))
          (rotStarZ (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))).1
          (addTripleZ (rotOmegaZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))
          (rotStarZ (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))).2.1
          (addTripleZ (rotOmegaZ (assocCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))
          (rotStarZ (assocStarCoeff5 (p 0) (p 1) (p 2) (p 3) (p 4)))).2.2 := by
      dsimp only [assocCoeff, assocStarCoeff, assocCoeffZ, assocStarCoeffZ]
      rw [evalCyclo_addTripleZ, evalCyclo_rotOmegaZ hω, evalCyclo_rotStarZ hω]
      ring
    rw [h1, h2]
    exact evalCyclo_eq_of_cycloTripleEquiv hω
      (rightCoeffZ_eq_tuple (p 0, p 1, p 2, p 3, p 4) (perm_list_nodup p))
  simp only [smul_add, Finset.sum_add_distrib, smul_smul]
  rw [hmid1, hmid2, hright1, hright2]
  simp only [ternaryAssocFirst_def, star_star, smul_add, Finset.sum_add_distrib, smul_smul]
  have hLsum :
      (∑ p : Equiv.Perm (Fin 5),
        (table1Coeff ω p + ω * table2Coeff ω p) •
          ⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆) =
      ∑ p : Equiv.Perm (Fin 5),
        (assocCoeff ω p + assocStarCoeff ω p) •
          ⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆ :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hL p]
  have hMsum :
      (∑ p : Equiv.Perm (Fin 5),
        (star ω * table1Coeff ω ![p 1, p 2, p 3, p 0, p 4] +
          star ω * table2Coeff ω ![p 1, p 2, p 3, p 0, p 4]) •
          ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆) =
      ∑ p : Equiv.Perm (Fin 5),
        (assocCoeff ω p * star ω + assocStarCoeff ω p * ω) •
          ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆ :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hM p]
  have hRsum :
      (∑ p : Equiv.Perm (Fin 5),
        (ω * table1Coeff ω ![p 2, p 3, p 4, p 0, p 1] +
          table2Coeff ω ![p 2, p 3, p 4, p 0, p 1]) •
          ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆) =
      ∑ p : Equiv.Perm (Fin 5),
        (assocCoeff ω p * ω + assocStarCoeff ω p * star ω) •
          ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆ :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hR p]
  simp only [add_smul, Finset.sum_add_distrib] at hLsum hMsum hRsum
  calc _ = ((∑ p : Equiv.Perm (Fin 5),
              table1Coeff ω p • ⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆) +
            (∑ p : Equiv.Perm (Fin 5),
              (ω * table2Coeff ω p) • ⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆)) +
           ((∑ p : Equiv.Perm (Fin 5),
              (star ω * table1Coeff ω ![p 1, p 2, p 3, p 0, p 4]) •
                ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆) +
            (∑ p : Equiv.Perm (Fin 5),
              (star ω * table2Coeff ω ![p 1, p 2, p 3, p 0, p 4]) •
                ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆)) +
           ((∑ p : Equiv.Perm (Fin 5),
              (ω * table1Coeff ω ![p 2, p 3, p 4, p 0, p 1]) •
                ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆) +
            (∑ p : Equiv.Perm (Fin 5),
              table2Coeff ω ![p 2, p 3, p 4, p 0, p 1] •
                ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆)) := by module
    _ = ((∑ p : Equiv.Perm (Fin 5),
              assocCoeff ω p • ⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆) +
            (∑ p : Equiv.Perm (Fin 5),
              assocStarCoeff ω p • ⁅⁅a (p 0), a (p 1), a (p 2)⁆, a (p 3), a (p 4)⁆)) +
           ((∑ p : Equiv.Perm (Fin 5),
              (assocCoeff ω p * star ω) • ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆) +
            (∑ p : Equiv.Perm (Fin 5),
              (assocStarCoeff ω p * ω) • ⁅a (p 0), ⁅a (p 1), a (p 2), a (p 3)⁆, a (p 4)⁆)) +
           ((∑ p : Equiv.Perm (Fin 5),
              (assocCoeff ω p * ω) • ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆) +
            (∑ p : Equiv.Perm (Fin 5),
              (assocStarCoeff ω p * star ω) •
                ⁅a (p 0), a (p 1), ⁅a (p 2), a (p 3), a (p 4)⁆⁆)) := by
          rw [hLsum, hMsum, hRsum]
    _ = _ := by module

/-- Explicit decomposition of `Ω(a₀, a₁, a₂, a₃, a₄)` into ternary `ω`-associators of the second
kind (Section 3, Proof of Theorem 1, Tables 1–2). -/
theorem omegaPoly_eq_sum_ternaryAssocSecond {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]
    [TernaryAlgebra 𝒜] {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a : Fin 5 → 𝒜) :
    omegaPoly ω a =
      (∑ p : Equiv.Perm (Fin 5), assocCoeff ω p •
        ternaryAssocSecond ω (a (p 0)) (a (p 1)) (a (p 2)) (a (p 3)) (a (p 4))) +
      (∑ p : Equiv.Perm (Fin 5), assocStarCoeff ω p •
        ternaryAssocSecond (star ω) (a (p 0)) (a (p 1)) (a (p 2)) (a (p 3)) (a (p 4))) := by
  rw [omegaPoly_eq_sum_ternaryAssocFirst hω]
  simp only [ternaryAssocFirst_def, ternaryAssocSecond_def, smul_add, Finset.sum_add_distrib]
  let revMid : Equiv.Perm (Fin 5) ≃ Equiv.Perm (Fin 5) :=
    Equiv.mulRight (Equiv.swap (1 : Fin 5) 3)
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
    congr 1
    rw [← Equiv.sum_comp revMid]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 : (revMid p) 1 = p 3 := by simp [revMid, Equiv.Perm.mul_apply]
    have h2 : (revMid p) 2 = p 2 := by
      simp [revMid, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have h3 : (revMid p) 3 = p 1 := by simp [revMid, Equiv.Perm.mul_apply]
    have h0 : (revMid p) 0 = p 0 := by
      simp [revMid, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have h4 : (revMid p) 4 = p 4 := by
      simp [revMid, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have hinv : cycloTripleEquiv (assocCoeffZ (revMid p)) (assocCoeffZ p) := by
      unfold assocCoeffZ
      rw [h0, h1, h2, h3, h4]
      exact assocCoeffZ_revMid_tuple (p 0, p 1, p 2, p 3, p 4) (perm_list_nodup p)
    have hc : assocCoeff ω (revMid p) = assocCoeff ω p := evalCyclo_eq_of_cycloTripleEquiv hω hinv
    rw [hc, h0, h1, h2, h3, h4]
  · congr 1
    congr 1
    rw [← Equiv.sum_comp revMid]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 : (revMid p) 1 = p 3 := by simp [revMid, Equiv.Perm.mul_apply]
    have h2 : (revMid p) 2 = p 2 := by
      simp [revMid, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have h3 : (revMid p) 3 = p 1 := by simp [revMid, Equiv.Perm.mul_apply]
    have h0 : (revMid p) 0 = p 0 := by
      simp [revMid, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have h4 : (revMid p) 4 = p 4 := by
      simp [revMid, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have hinv : cycloTripleEquiv (assocStarCoeffZ (revMid p)) (assocStarCoeffZ p) := by
      unfold assocStarCoeffZ
      rw [h0, h1, h2, h3, h4]
      exact assocStarCoeffZ_revMid_tuple (p 0, p 1, p 2, p 3, p 4) (perm_list_nodup p)
    have hc : assocStarCoeff ω (revMid p) = assocStarCoeff ω p :=
      evalCyclo_eq_of_cycloTripleEquiv hω hinv
    rw [hc, h0, h1, h2, h3, h4]

/-- **Theorem 1 (First-kind associativity)**: in any complex
ternary algebra associative of the first kind, `Ω(a₀, a₁, a₂, a₃, a₄) = 0`. -/
theorem omegaPoly_eq_zero_of_isAssocFirstKind {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    [Ternar 𝒜] [TernaryAlgebra 𝒜] [IsAssocFirstKind 𝒜] {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (a : Fin 5 → 𝒜) : omegaPoly ω a = 0 := by
  rw [omegaPoly_eq_sum_ternaryAssocFirst hω]
  simp_rw [ternaryAssocFirst_eq_zero hω, ternaryAssocFirst_eq_zero hω.star_isPrimitiveCubeRoot]
  simp

/-- **Theorem 1 (Second-kind associativity / semiheap)**: in any
complex ternary algebra associative of the second kind (`Semiheap`), `Ω(a₀, a₁, a₂, a₃, a₄) = 0`.
-/
theorem omegaPoly_eq_zero_of_semiheap {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Semiheap 𝒜]
    [TernaryAlgebra 𝒜] {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (a : Fin 5 → 𝒜) :
    omegaPoly ω a = 0 := by
  rw [omegaPoly_eq_sum_ternaryAssocSecond hω]
  simp_rw [ternaryAssocSecond_eq_zero hω, ternaryAssocSecond_eq_zero hω.star_isPrimitiveCubeRoot]
  simp

end TheoremOne

end Papers.arxiv_2503_15919
