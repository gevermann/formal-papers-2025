module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Te'eni, Yaron Oz, Eliahu Cohen,
   "One-Query Quantum Algorithms for the Index-$q$ Hidden Subgroup Problem", arXiv:2510.10538,
   https://arxiv.org/abs/2510.10538. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10538.QFT

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Deutsch–Jozsa and Deutsch–Jozsa–Høyer Algorithms

Formalization of Section 3 and Section 3.1 from Amit Te'eni, Yaron Oz, and Eliahu Cohen,
*One-Query Quantum Algorithms for the Index-$q$ Hidden Subgroup Problem* (`arXiv:2510.10538`).

The key insight is that neither the Deutsch–Jozsa (DJ) nor the abelian Deutsch–Jozsa–Høyer (DJH)
algorithm requires any group structure on the oracle's domain `S` or any QFT: any unitary `V`
whose `i₀`-column is constant (mapping `|i₀⟩` to a uniform superposition over `S` up to a global
phase) decides constant vs. balanced functions in a single phase-oracle query.

## Main definitions

* `Papers.arxiv_2510_10538.IsConstFun`, `Papers.arxiv_2510_10538.IsBalancedFun`: constant and
  balanced functions `f : S → X`.
* `Papers.arxiv_2510_10538.HasUniformColumn`,
  `Papers.arxiv_2510_10538.HasStdUniformColumn`: unitaries `V` whose `i₀`-column is uniform
  (Eq. 16 and Section 4).
* `Papers.arxiv_2510_10538.djhState`: final state `V† U_f^{phase} V |i₀⟩` of the generalized
  Deutsch–Jozsa–Høyer algorithm (Section 3.1).
* `Papers.arxiv_2510_10538.djConstSubspace`, `Papers.arxiv_2510_10538.djBalancedSubspace`:
  orthogonal decomposition `ℋ = ℋ_c ⊕ ℋ_b` (Eq. 20).

## Main results

* `Papers.arxiv_2510_10538.exists_stdUniformColumn_unitary`: every finite nonempty set `S`
  admits a unitary `V` with uniform first column `1 / √|S|`.
* `Papers.arxiv_2510_10538.hasStdUniformColumn_qftEquiv_symm`: the inverse QFT `F†` on any
  finite abelian group has uniform `0`-column.
* `Papers.arxiv_2510_10538.djhState_apply_base`: exact amplitude
  `⟨i₀ | V† U_f^{phase} V | i₀⟩ = |S|⁻¹ ∑_{x ∈ S} χ(f(x))` (Eq. 22).
* `Papers.arxiv_2510_10538.measureProb_djhState_of_isConstFun`,
  `Papers.arxiv_2510_10538.measureProb_djhState_of_isBalancedFun`: exact 1-query decision for
  the abelian Deutsch–Jozsa–Høyer algorithm.
* `Papers.arxiv_2510_10538.dj_inner_product`, `Papers.arxiv_2510_10538.dj_orth_decomp`,
  `Papers.arxiv_2510_10538.dj_mem_constSubspace_iff`,
  `Papers.arxiv_2510_10538.dj_mem_balancedSubspace_iff`: inner product formula (Eq. 19) and
  orthogonal subspace characterization (Eq. 20) for standard Deutsch–Jozsa.
-/

public section

namespace Papers.arxiv_2510_10538

open Cslib.Quantum Finset
open scoped BigOperators

section ConstBalanced

variable {S X : Type*}

/-- A function `f : S → X` is **constant** if all inputs map to the same value. -/
def IsConstFun (f : S → X) : Prop :=
  ∃ x₀ : X, ∀ s : S, f s = x₀

/-- Characterization of `IsConstFun`. -/
theorem isConstFun_iff (f : S → X) : IsConstFun f ↔ ∃ x₀ : X, ∀ s : S, f s = x₀ := by
  rfl

/-- A function `f : S → X` between finite types is **balanced** if all fibers `f⁻¹({x})` have
the same cardinality (Section 3.1). -/
def IsBalancedFun (f : S → X) : Prop :=
  ∀ x₁ x₂ : X, Nat.card {s : S // f s = x₁} = Nat.card {s : S // f s = x₂}

/-- Characterization of `IsBalancedFun`. -/
theorem isBalancedFun_iff (f : S → X) :
    IsBalancedFun f ↔ ∀ x₁ x₂ : X, Nat.card {s : S // f s = x₁} = Nat.card {s : S // f s = x₂} := by
  rfl

/-- For a balanced function `f : S → X`, every fiber has size `|S| / |X|` (multiplicative form). -/
theorem card_fiber_mul_card_eq [Fintype S] [Fintype X] {f : S → X} (hf : IsBalancedFun f)
    (x : X) :
    Nat.card {s : S // f s = x} * Fintype.card X = Fintype.card S := by
  classical
  have hsum : ∑ y : X, #{s : S | f s = y} = Fintype.card S := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa using h.symm
  have hcongr : ∀ y : X, #{s : S | f s = y} = Nat.card {s : S // f s = x} := by
    intro y
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hf y x]
  rw [Finset.sum_congr rfl fun y _ ↦ hcongr y, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_comm] at hsum
  exact hsum

/-- For a balanced function `f : S → X` into a nonempty codomain, `|X|` divides `|S|`. -/
theorem card_dvd_of_isBalancedFun [Fintype S] [Fintype X] [Nonempty X] {f : S → X}
    (hf : IsBalancedFun f) :
    Fintype.card X ∣ Fintype.card S := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨Nat.card {s : S // f s = x}, by rw [mul_comm, card_fiber_mul_card_eq hf x]⟩

/-- On a nonempty domain with a nontrivial codomain, constant and balanced functions are
mutually exclusive. -/
theorem IsConstFun.not_isBalancedFun [Finite S] [Nonempty S] [Finite X] [Nontrivial X]
    {f : S → X} (hc : IsConstFun f) : ¬ IsBalancedFun f := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype X := Fintype.ofFinite X
  intro hb
  obtain ⟨x₀, hx₀⟩ := hc
  obtain ⟨x₁, hx₁⟩ := exists_ne x₀
  have h0 : Nat.card {s : S // f s = x₁} = 0 := by
    have : IsEmpty {s : S // f s = x₁} := ⟨fun ⟨s, hs⟩ ↦ hx₁ (hs.symm.trans (hx₀ s))⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  have hS := card_fiber_mul_card_eq hb x₁
  rw [h0, zero_mul] at hS
  exact Fintype.card_ne_zero hS.symm

/-- Summing any function `φ ∘ f` over `S` for a balanced `f : S → X` equals
`(|S| / |X|) * ∑_{x ∈ X} φ(x)`. -/
theorem sum_comp_of_isBalancedFun [Fintype S] [Fintype X] [Nonempty X] {f : S → X}
    (hf : IsBalancedFun f) (φ : X → ℂ) :
    ∑ s : S, φ (f s) = ((Fintype.card S : ℂ) / (Fintype.card X : ℂ)) * ∑ x : X, φ x := by
  classical
  have hX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfib : ∑ s : S, φ (f s) = ∑ x : X, ∑ _s ∈ Finset.univ.filter (fun s : S ↦ f s = x), φ x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hfib]
  have hterm : ∀ x : X,
      ∑ _s ∈ Finset.univ.filter (fun s : S ↦ f s = x), φ x =
        ((Fintype.card S : ℂ) / (Fintype.card X : ℂ)) * φ x := by
    intro x
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (#{s : S | f s = x} : ℂ) = (Fintype.card S : ℂ) / (Fintype.card X : ℂ) := by
      have hnat := card_fiber_mul_card_eq hf x
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have hcast : (Nat.card {s : S // f s = x} : ℂ) * (Fintype.card X : ℂ) =
          (Fintype.card S : ℂ) := by exact_mod_cast hnat
      exact eq_div_of_mul_eq hX hcast
    rw [hcard]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum]

end ConstBalanced

section UniformColumnUnitary

variable {I S : Type*} [Fintype I] [Fintype S]

/-- A unitary `V : ℂI ≃ₗᵢ[ℂ] ℂS` has **uniform `i₀`-column** (Section 4, Step 1) if all entries
`⟨x | V | i₀⟩` are equal for `x ∈ S`. -/
def HasUniformColumn [DecidableEq I]
    (V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (i₀ : I) : Prop :=
  ∀ x y : S, (V (ket i₀)).ofLp x = (V (ket i₀)).ofLp y

/-- A unitary `V : ℂI ≃ₗᵢ[ℂ] ℂS` has **standard uniform `i₀`-column** (Eq. 16) if
`⟨x | V | i₀⟩ = 1 / √|S|` for all `x ∈ S`. -/
def HasStdUniformColumn [DecidableEq I]
    (V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (i₀ : I) : Prop :=
  ∀ x : S, (V (ket i₀)).ofLp x = (((Real.sqrt (Fintype.card S))⁻¹ : ℝ) : ℂ)

/-- Any unitary with standard uniform `i₀`-column has uniform `i₀`-column. -/
theorem HasStdUniformColumn.hasUniformColumn [DecidableEq I]
    {V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {i₀ : I}
    (hV : HasStdUniformColumn V i₀) : HasUniformColumn V i₀ :=
  fun x y ↦ (hV x).trans (hV y).symm

/-- For any unitary with uniform `i₀`-column, every entry `⟨x | V | i₀⟩` has squared modulus
`1 / |S|`. -/
theorem HasUniformColumn.norm_sq_apply [DecidableEq I]
    {V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {i₀ : I}
    (hV : HasUniformColumn V i₀) (x : S) :
    ‖(V (ket i₀)).ofLp x‖ ^ 2 = (Fintype.card S : ℝ)⁻¹ := by
  have : Nonempty S := ⟨x⟩
  have hnorm : ‖V (ket i₀)‖ ^ 2 = 1 := by
    rw [V.norm_map, norm_ket, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  have hcongr : ∀ y : S, ‖(V (ket i₀)).ofLp y‖ ^ 2 = ‖(V (ket i₀)).ofLp x‖ ^ 2 :=
    fun y ↦ by rw [hV y x]
  rw [Finset.sum_congr rfl fun y _ ↦ hcongr y, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hnorm
  exact eq_inv_of_mul_eq_one_right hnorm

/-- The inverse QFT `F† : ℂĜ ≃ₗᵢ[ℂ] ℂG` of any finite abelian group has standard uniform
`0`-column (Section 3 & Section 4). -/
theorem hasStdUniformColumn_qftEquiv_symm (G : Type*) [AddCommGroup G] [Fintype G] :
    HasStdUniformColumn (qftEquiv G).symm (0 : AddChar G ℂ) := by
  intro g
  rw [qftEquiv_symm_ket, charState_apply, AddChar.zero_apply, map_one, mul_one]

/-- Every finite nonempty set `S` with distinguished element `s₀` admits a unitary
`V : ℂS ≃ₗᵢ[ℂ] ℂS` with standard uniform `s₀`-column `⟨x | V | s₀⟩ = 1 / √|S|` (Section 3),
constructed via the cyclic group `ZMod |S|` without assuming any group structure on `S`. -/
theorem exists_stdUniformColumn_unitary [DecidableEq S] [Nonempty S] (s₀ : S) :
    ∃ V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S, HasStdUniformColumn V s₀ := by
  let N := Fintype.card S
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  obtain ⟨e₀⟩ : Nonempty (S ≃ ZMod N) :=
    Fintype.card_eq.mp (by simp [N])
  -- Shift `e₀` so that `s₀` maps to `0 : ZMod N`.
  let e : S ≃ ZMod N := e₀.trans (Equiv.subRight (e₀ s₀))
  have he0 : e s₀ = 0 := by simp [e]
  let eC : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod N) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (ψ.ofLp ∘ e.symm)
      invFun := fun φ ↦ WithLp.toLp 2 (φ.ofLp ∘ e)
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl
      left_inv := fun ψ ↦ by ext s; simp
      right_inv := fun φ ↦ by ext x; simp
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl }
  let eDual : EuclideanSpace ℂ (ZMod N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (AddChar (ZMod N) ℂ) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (ψ.ofLp ∘ (AddChar.zmodAddEquiv (n := N)).symm)
      invFun := fun φ ↦ WithLp.toLp 2 (φ.ofLp ∘ AddChar.zmodAddEquiv (n := N))
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl
      left_inv := fun ψ ↦ by
        ext x
        exact congrArg ψ.ofLp ((AddChar.zmodAddEquiv (n := N)).symm_apply_apply x)
      right_inv := fun φ ↦ by
        ext χ
        exact congrArg φ.ofLp ((AddChar.zmodAddEquiv (n := N)).apply_symm_apply χ)
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv (AddChar.zmodAddEquiv (n := N)).symm.toEquiv _ _ fun _ ↦ rfl }
  refine ⟨eC.trans (eDual.trans ((qftEquiv (ZMod N)).symm.trans eC.symm)), ?_⟩
  intro x
  have hket1 : eC (ket s₀) = ket (0 : ZMod N) := by
    ext y
    change (ket s₀).ofLp (e.symm y) = (ket (0 : ZMod N)).ofLp y
    simp only [ket_apply, e.symm_apply_eq, he0]
  have hket2 : eDual (ket (0 : ZMod N)) = ket (0 : AddChar (ZMod N) ℂ) := by
    ext χ
    change (ket (0 : ZMod N)).ofLp ((AddChar.zmodAddEquiv (n := N)).symm χ) =
      (ket (0 : AddChar (ZMod N) ℂ)).ofLp χ
    simp only [ket_apply, AddEquiv.symm_apply_eq, map_zero]
  change (eC.symm ((qftEquiv (ZMod N)).symm (eDual (eC (ket s₀))))).ofLp x = _
  rw [hket1, hket2, qftEquiv_symm_ket]
  change (charState (0 : AddChar (ZMod N) ℂ)).ofLp (e x) = _
  rw [charState_apply, AddChar.zero_apply, map_one, mul_one, ZMod.card]

end UniformColumnUnitary

section DeutschJozsaHoyer

variable {I S G : Type*} [Fintype I] [DecidableEq I] [Fintype S] [AddCommGroup G] [Fintype G]

/-- Final state `|ψ₃⟩ = V† U_f^{phase} V |i₀⟩` of the generalized Deutsch–Jozsa–Høyer algorithm
(Section 3.1). -/
noncomputable def djhState (V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (i₀ : I)
    (f : S → G) (χ : AddChar G ℂ) : EuclideanSpace ℂ I :=
  V.symm (phaseOracle f χ (V (ket i₀)))

/-- Circuit expansion of `djhState`. -/
theorem djhState_eq (V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (i₀ : I)
    (f : S → G) (χ : AddChar G ℂ) :
    djhState V i₀ f χ = V.symm (phaseOracle f χ (V (ket i₀))) := by
  rfl

/-- `djhState` is a unit vector. -/
theorem norm_djhState (V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (i₀ : I)
    (f : S → G) (χ : AddChar G ℂ) :
    ‖djhState V i₀ f χ‖ = 1 := by
  rw [djhState, V.symm.norm_map, (phaseOracle f χ).norm_map, V.norm_map, norm_ket]

/-- **Exact base-state amplitude for Deutsch–Jozsa–Høyer** (Eq. 22):
for any unitary `V` with uniform `i₀`-column,
`⟨i₀ | V† U_f^{phase} V | i₀⟩ = |S|⁻¹ ∑_{x ∈ S} χ(f(x))`. -/
theorem djhState_apply_base
    {V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {i₀ : I}
    (hV : HasUniformColumn V i₀) (f : S → G) (χ : AddChar G ℂ) :
    (djhState V i₀ f χ).ofLp i₀ =
      (Fintype.card S : ℂ)⁻¹ * ∑ x : S, χ (f x) := by
  have hinner : (djhState V i₀ f χ).ofLp i₀ =
      inner ℂ (V (ket i₀)) (phaseOracle f χ (V (ket i₀))) := by
    have h1 : (djhState V i₀ f χ).ofLp i₀ = inner ℂ (ket i₀) (djhState V i₀ f χ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [ket_apply]
    rw [h1, djhState, ← V.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [phaseOracle_apply, Pi.star_apply]
  have hmul : (V (ket i₀)).ofLp x * star ((V (ket i₀)).ofLp x) = (Fintype.card S : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hV.norm_sq_apply x]
    push_cast
    rfl
  calc χ (f x) * (V (ket i₀)).ofLp x * star ((V (ket i₀)).ofLp x)
      = ((V (ket i₀)).ofLp x * star ((V (ket i₀)).ofLp x)) * χ (f x) := by ring
    _ = (Fintype.card S : ℂ)⁻¹ * χ (f x) := by rw [hmul]

/-- **Deutsch–Jozsa–Høyer on constant functions** (Section 3.1): if `f` is constant, measuring
`djhState V i₀ f χ` yields `i₀` with probability `1`. -/
theorem measureProb_djhState_of_isConstFun [Nonempty S]
    {V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {i₀ : I}
    (hV : HasUniformColumn V i₀) {f : S → G} (hf : IsConstFun f) (χ : AddChar G ℂ) :
    measureProb (djhState V i₀ f χ) {i₀} = 1 := by
  obtain ⟨g₀, hg₀⟩ := hf
  rw [measureProb, Finset.sum_singleton, djhState_apply_base hV]
  have hsum : ∑ x : S, χ (f x) = (Fintype.card S : ℂ) * χ g₀ := by
    simp [hg₀]
  have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hS, one_mul, AddChar.norm_apply, one_pow]

/-- **Deutsch–Jozsa–Høyer on balanced functions** (Section 3.1): if `f` is balanced and `χ ≠ 0`
is any nontrivial character of `G`, measuring `djhState V i₀ f χ` yields `i₀` with probability
`0`. -/
theorem measureProb_djhState_of_isBalancedFun
    {V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ S} {i₀ : I}
    (hV : HasUniformColumn V i₀) {f : S → G} (hf : IsBalancedFun f)
    {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    measureProb (djhState V i₀ f χ) {i₀} = 0 := by
  rw [measureProb, Finset.sum_singleton, djhState_apply_base hV,
    sum_comp_of_isBalancedFun hf (fun g ↦ χ g), AddChar.sum_eq_zero_iff_ne_zero.mpr hχ]
  simp

end DeutschJozsaHoyer

section StandardDeutschJozsa

variable {N : ℕ} [NeZero N]

/-- The unique nontrivial (alternating) character `a ↦ (-1)^a` of `ZMod 2` (Section 3). -/
noncomputable def altChar : AddChar (ZMod 2) ℂ :=
  ZMod.stdAddChar

/-- The alternating character evaluates to `(-1)^a.val` for `a : ZMod 2`. -/
theorem altChar_apply (a : ZMod 2) : altChar a = (-1 : ℂ) ^ a.val := by
  fin_cases a
  · change ZMod.stdAddChar (0 : ZMod 2) = (-1 : ℂ) ^ (0 : ZMod 2).val
    simp [ZMod.val_zero]
  · change ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) ^ (1 : ZMod 2).val
    rw [ZMod.val_one, pow_one]
    have h := ZMod.stdAddChar_coe (N := 2) 1
    simp only [Int.cast_one] at h
    rw [h]
    have hexp : (2 * ↑Real.pi * Complex.I * 1 / (2 : ℕ) : ℂ) = ↑Real.pi * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_pi_mul_I]

/-- The alternating character of `ZMod 2` is nontrivial. -/
theorem altChar_ne_zero : altChar ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1 : ZMod 2)
  rw [altChar_apply, ZMod.val_one, AddChar.zero_apply] at h1
  norm_num at h1

omit [NeZero N] in
/-- The phase oracle for standard Deutsch–Jozsa satisfies `U_f |x⟩ = (-1)^{f(x)} |x⟩` (Eq. 15). -/
theorem dj_phaseOracle_ket (f : Fin N → ZMod 2) (x : Fin N) :
    phaseOracle f altChar (ket x) = ((-1 : ℂ) ^ (f x).val) • ket x := by
  rw [phaseOracle_ket, altChar_apply]

/-- Constant-function subspace `ℋ_c = span_ℂ {ψ₁}` in the Deutsch–Jozsa orthogonal decomposition
(Eq. 20). -/
def djConstSubspace (ψ₁ : EuclideanSpace ℂ (Fin N)) : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Submodule.span ℂ {ψ₁}

/-- Balanced-function subspace `ℋ_b = ℋ_c^⊥` in the Deutsch–Jozsa orthogonal decomposition
(Eq. 20). -/
noncomputable def djBalancedSubspace (ψ₁ : EuclideanSpace ℂ (Fin N)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  (djConstSubspace ψ₁)ᗮ

omit [NeZero N] in
/-- Orthogonal direct-sum decomposition `ℋ = ℋ_c ⊕ ℋ_b` (Eq. 20). -/
theorem dj_orth_decomp (ψ₁ : EuclideanSpace ℂ (Fin N)) :
    IsCompl (djConstSubspace ψ₁) (djBalancedSubspace ψ₁) :=
  Submodule.isCompl_orthogonal (djConstSubspace ψ₁)

/-- **Deutsch–Jozsa inner product formula** (Eq. 19):
for `ψ₁ = V |0⟩` with `HasStdUniformColumn V 0` and `ψ₂ = U_f ψ₁`,
`⟨ψ₁ | ψ₂⟩ = N⁻¹ ∑_{x : Fin N} (-1)^{f(x)}`, which equals `±1` if `f` is constant and `0` if
`f` is balanced. -/
theorem dj_inner_product {V : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hV : HasStdUniformColumn V 0) (f : Fin N → ZMod 2) :
    inner ℂ (V (ket 0)) (phaseOracle f altChar (V (ket 0))) =
      (N : ℂ)⁻¹ * ∑ x : Fin N, (-1 : ℂ) ^ (f x).val := by
  have h1 : inner ℂ (V (ket 0)) (phaseOracle f altChar (V (ket 0))) =
      (djhState V 0 f altChar).ofLp 0 := by
    have h0 : (djhState V 0 f altChar).ofLp 0 = inner ℂ (ket 0) (djhState V 0 f altChar) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [ket_apply]
    rw [h0, djhState, ← V.inner_map_map (ket 0), LinearIsometryEquiv.apply_symm_apply]
  rw [h1, djhState_apply_base hV.hasUniformColumn, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ altChar_apply (f x)

/-- On a constant `f : Fin N → ZMod 2`, `⟨ψ₁ | ψ₂⟩ = ±1` (Eq. 19). -/
theorem dj_inner_product_of_isConstFun
    {V : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hV : HasStdUniformColumn V 0) {f : Fin N → ZMod 2} (hf : IsConstFun f) :
    inner ℂ (V (ket 0)) (phaseOracle f altChar (V (ket 0))) = 1 ∨
      inner ℂ (V (ket 0)) (phaseOracle f altChar (V (ket 0))) = -1 := by
  obtain ⟨c, hc⟩ := hf
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dj_inner_product hV, Finset.sum_congr rfl fun x _ ↦ by rw [hc x], Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  fin_cases c
  · left
    change (-1 : ℂ) ^ (0 : ZMod 2).val = 1
    simp [ZMod.val_zero]
  · right
    change (-1 : ℂ) ^ (1 : ZMod 2).val = -1
    simp [ZMod.val_one]

/-- On a balanced `f : Fin N → ZMod 2`, `⟨ψ₁ | ψ₂⟩ = 0` (Eq. 19). -/
theorem dj_inner_product_of_isBalancedFun
    {V : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hV : HasStdUniformColumn V 0) {f : Fin N → ZMod 2} (hf : IsBalancedFun f) :
    inner ℂ (V (ket 0)) (phaseOracle f altChar (V (ket 0))) = 0 := by
  rw [dj_inner_product hV, Finset.sum_congr rfl fun x _ ↦ (altChar_apply (f x)).symm,
    sum_comp_of_isBalancedFun hf (fun g ↦ altChar g),
    AddChar.sum_eq_zero_iff_ne_zero.mpr altChar_ne_zero]
  simp

/-- Subspace characterization (Section 3, Eq. 20): `ψ₂ ∈ ℋ_c` if and only if `f` is constant. -/
theorem dj_mem_constSubspace_iff
    {V : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hV : HasStdUniformColumn V 0) (f : Fin N → ZMod 2) :
    phaseOracle f altChar (V (ket 0)) ∈ djConstSubspace (V (ket 0)) ↔ IsConstFun f := by
  have hNpos : 0 < N := NeZero.pos N
  have hcoef : (((Real.sqrt (Fintype.card (Fin N)))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by simpa)).ne')
  rw [djConstSubspace, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨f 0, fun x ↦ ?_⟩
    have hx := congrArg (fun ψ : EuclideanSpace ℂ (Fin N) ↦ ψ.ofLp x) hc
    have h0 := congrArg (fun ψ : EuclideanSpace ℂ (Fin N) ↦ ψ.ofLp 0) hc
    simp only [PiLp.smul_apply, smul_eq_mul, phaseOracle_apply] at hx h0
    rw [hV x] at hx
    rw [hV 0] at h0
    have hcx : altChar (f x) = c := mul_right_cancel₀ hcoef hx.symm
    have hc0 : altChar (f 0) = c := mul_right_cancel₀ hcoef h0.symm
    exact ZMod.injective_stdAddChar (hcx.trans hc0.symm)
  · rintro ⟨a, ha⟩
    refine ⟨altChar a, ?_⟩
    ext x
    simp [phaseOracle_apply, ha x]

/-- Subspace characterization (Section 3, Eq. 20): `ψ₂ ∈ ℋ_b` if and only if `f` is balanced. -/
theorem dj_mem_balancedSubspace_iff
    {V : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hV : HasStdUniformColumn V 0) (f : Fin N → ZMod 2) :
    phaseOracle f altChar (V (ket 0)) ∈ djBalancedSubspace (V (ket 0)) ↔ IsBalancedFun f := by
  classical
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [djBalancedSubspace, djConstSubspace, Submodule.mem_orthogonal_singleton_iff_inner_right,
    dj_inner_product hV, mul_eq_zero, inv_eq_zero, or_iff_right hN]
  have hsplit : ∑ x : Fin N, (-1 : ℂ) ^ (f x).val =
      (#{x : Fin N | f x = 0} : ℂ) - (#{x : Fin N | f x = 1} : ℂ) := by
    have hpart : ∑ x : Fin N, (-1 : ℂ) ^ (f x).val =
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ f x = 0), (-1 : ℂ) ^ (f x).val +
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ f x ≠ 0), (-1 : ℂ) ^ (f x).val :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N ↦ f x = 0) _).symm
    rw [hpart]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ f x = 0), (-1 : ℂ) ^ (f x).val =
        (#{x : Fin N | f x = 0} : ℂ) := by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]
      simp [ZMod.val_zero]
    have hne : Finset.univ.filter (fun x : Fin N ↦ f x ≠ 0) =
        Finset.univ.filter (fun x : Fin N ↦ f x = 1) := by
      have h01 : ∀ b : ZMod 2, b ≠ 0 ↔ b = 1 := by decide
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h01]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ f x = 1), (-1 : ℂ) ^ (f x).val =
        -(#{x : Fin N | f x = 1} : ℂ) := by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]
      simp [ZMod.val_one]
    rw [h0, hne, h1, sub_eq_add_neg]
  rw [hsplit, sub_eq_zero, Nat.cast_inj]
  have hcard : ∀ b : ZMod 2, #{x : Fin N | f x = b} = Nat.card {x : Fin N // f x = b} := by
    intro b
    rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
  rw [hcard 0, hcard 1]
  constructor
  · intro h b₁ b₂
    fin_cases b₁ <;> fin_cases b₂
    · rfl
    · exact h
    · exact h.symm
    · rfl
  · intro hb
    exact hb 0 1

/-- Standard Deutsch–Jozsa 1-query decision with any unitary `V` having standard uniform
first column (Section 3): measuring `V† U_f V |0⟩` gives `0` with probability `1` if `f` is
constant and `0` if `f` is balanced. -/
theorem dj_decision {V : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)}
    (hV : HasStdUniformColumn V 0) (f : Fin N → ZMod 2) :
    (IsConstFun f → measureProb (djhState V 0 f altChar) {0} = 1) ∧
      (IsBalancedFun f → measureProb (djhState V 0 f altChar) {0} = 0) :=
  ⟨fun hc ↦ measureProb_djhState_of_isConstFun hV.hasUniformColumn hc altChar,
   fun hb ↦ measureProb_djhState_of_isBalancedFun hV.hasUniformColumn hb altChar_ne_zero⟩

end StandardDeutschJozsa

end Papers.arxiv_2510_10538
