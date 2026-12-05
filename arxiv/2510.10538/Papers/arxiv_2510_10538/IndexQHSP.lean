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

public import Papers.arxiv_2510_10538.DeutschJozsa

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Aut
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

/-!
# The Index-$q$ Hidden Subgroup Problem

Formalization of Section 4 (including Sections 4.1 and 4.2) and Table 1 (rows 3–6) from
Amit Te'eni, Yaron Oz, and Eliahu Cohen,
*One-Query Quantum Algorithms for the Index-$q$ Hidden Subgroup Problem* (`arXiv:2510.10538`).

## Main definitions

* `Papers.arxiv_2510_10538.indexQHSPState`: final state `F U_f^{phase} F† |ρ₀⟩` of the
  one-query index-$q$ HSP algorithm (Section 4, Steps 0–4, Eq. 23–24).
* `Papers.arxiv_2510_10538.kerEqSet`: the finite set `{ρ ∈ Ĝ | ker ρ = H}` of characters
  whose kernel equals `H`.
* `Papers.arxiv_2510_10538.IsAffineBijection`: affine bijections `x ↦ α * x + β` on `ZMod q`.
* `Papers.arxiv_2510_10538.IsCompatibleLabeling`,
  `Papers.arxiv_2510_10538.IsAffineCompatibleLabeling`: compatible and affine-compatible
  `ZMod q` structures on the output set `X`.
* `Papers.arxiv_2510_10538.indexTwoChar`: the defining character `ρ_H` of an index-`1` or
  index-`2` subgroup (Eq. 26).
* `Papers.arxiv_2510_10538.kleinF0`, ..., `Papers.arxiv_2510_10538.kleinNXor`,
  `Papers.arxiv_2510_10538.cubeBadSet`: the Klein four-group partition (Eq. 27) and the `n = 3`
  non-subgroup obstacle (Section 4.1).

## Main results

* `Papers.arxiv_2510_10538.indexQHSP_decision`: 1-query deterministic decision of `[G : H] = 1`
  vs. `[G : H] = q` for any abelian structure on `X`, any nontrivial `χ ∈ X̂`, and any
  uniform-column unitary `V`.
* `Papers.arxiv_2510_10538.exists_injective_addChar_iff_isAddCyclic`,
  `Papers.arxiv_2510_10538.zmodAddEquiv_injective_iff_coprime`: faithful characters exist iff
  the finite abelian group is cyclic, and on `ZMod q` they are `χ_m` with `gcd(m, q) = 1`.
* `Papers.arxiv_2510_10538.natCard_isAffineBijection`,
  `Papers.arxiv_2510_10538.natCard_affineCompatibleLabelings`,
  `Papers.arxiv_2510_10538.mul_totient_eq_factorial_iff`: exact count `q * φ(q)` of
  affine-compatible labelings out of `q!`, matching `q!` iff `q ∈ {2, 3}`.
* `Papers.arxiv_2510_10538.indexQHSP_single_basis_iff`,
  `Papers.arxiv_2510_10538.indexQHSP_identification_of_affineCompatible`: complete
  characterization of single-basis-state collapse and 1-query recovery under affine compatibility
  (Eq. 25), together with `indexQHSPState_inv_char_witness` recording the inverse character `-ρ_f`.
* `Papers.arxiv_2510_10538.indexQHSP_identification_of_prime`,
  `Papers.arxiv_2510_10538.indexQHSP_prime_five_nonAffine_witness`,
  `Papers.arxiv_2510_10538.indexQHSP_exists_failure_of_composite`: sharp prime-vs-composite
  dichotomy for general 1-query identification by the Section 4 algorithm.
* `Papers.arxiv_2510_10538.sk_singleSample_successProb_of_isAddCyclic`,
  `Papers.arxiv_2510_10538.sk_singleSample_successProb_of_not_isAddCyclic`: single-sample
  Shor–Kitaev exact-recovery probability `φ(q) / q` (cyclic) vs. `0` (non-cyclic).
* `Papers.arxiv_2510_10538.indexTwo_chi_comp_f`, `Papers.arxiv_2510_10538.indexTwo_final_state`,
  `Papers.arxiv_2510_10538.klein_admissible_partition`,
  `Papers.arxiv_2510_10538.cubeBadSet_not_hides`,
  `Papers.arxiv_2510_10538.zmod3_perm_isAffine`,
  `Papers.arxiv_2510_10538.indexThree_identification`: Sections 4.1 and 4.2 (`q = 2, 3`).
-/

public section

namespace Papers.arxiv_2510_10538

open Cslib.Quantum Finset
open scoped BigOperators

section DecisionAndBasicState

/-- If `f : G → X` hides `H` and `[G : H] = 1`, then `f` is constant (Section 4). -/
theorem isConstFun_of_hidesSubgroup_index_one {G X : Type*} [AddCommGroup G]
    {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H) (hidx : H.index = 1) :
    IsConstFun f := by
  have htop : H = ⊤ := AddSubgroup.index_eq_one.mp hidx
  rw [isConstFun_iff]
  refine ⟨f 0, fun g ↦ ?_⟩
  rw [(hidesSubgroup_iff f H).mp hf, htop]
  trivial

/-- If `f : G → X` hides `H` and `[G : H] = |X|`, then `f` is balanced (Section 4). -/
theorem isBalancedFun_of_hidesSubgroup_index_eq_card {G X : Type*} [AddCommGroup G] [Finite G]
    [Fintype X] {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H)
    (hidx : H.index = Fintype.card X) : IsBalancedFun f := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨ι, hι, hfeq⟩ := (hidesSubgroup_factor_iff f H).mp hf
  have hcardQ : Fintype.card (G ⧸ H) = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index, hidx]
  have hbij : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hι, hcardQ⟩
  have hfib : ∀ x : X, Nat.card {g : G // f g = x} = Nat.card H := by
    intro x
    obtain ⟨c, hc⟩ := hbij.2 x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hfa : f a = x := (hfeq a).trans hc
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨g.1 - a, ((hidesSubgroup_iff f H).mp hf g.1 a).mp
          (g.2.trans hfa.symm)⟩
        invFun := fun h ↦ ⟨a + h.1, by
          rw [HidesSubgroup.map_add_mem hf a h.2, hfa]⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (add_sub_cancel a g)
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (add_sub_cancel_left a h) }
  rw [isBalancedFun_iff]
  intro x₁ x₂
  rw [hfib x₁, hfib x₂]

variable {G X : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup X] [Fintype X]

/-- **Index-$q$ HSP Decision Theorem** (Section 4, Table 1 row 3): for any finite abelian `G`,
any abelian group structure on `X` of cardinality `q`, any nontrivial character `χ ∈ X̂`, and any
unitary `V` with uniform `i₀`-column, one phase-oracle query distinguishes `[G : H] = 1`
(measuring `i₀` with probability `1`) from `[G : H] = q` (measuring `i₀` with probability `0`). -/
theorem indexQHSP_decision {I : Type*} [Fintype I] [DecidableEq I]
    {q : ℕ} (hX : Fintype.card X = q)
    {V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ G} {i₀ : I}
    (hV : HasUniformColumn V i₀) {f : G → X} {H : AddSubgroup G}
    (hf : HidesSubgroup f H) {χ : AddChar X ℂ} (hχ : χ ≠ 0) :
    (H.index = 1 → measureProb (djhState V i₀ f χ) {i₀} = 1) ∧
      (H.index = q → measureProb (djhState V i₀ f χ) {i₀} = 0) :=
  ⟨fun h1 ↦ measureProb_djhState_of_isConstFun hV (isConstFun_of_hidesSubgroup_index_one hf h1) χ,
   fun hq ↦ measureProb_djhState_of_isBalancedFun hV
     (isBalancedFun_of_hidesSubgroup_index_eq_card hf (hq.trans hX.symm)) hχ⟩

/-- The finite set `{ρ ∈ Ĝ | ker ρ = H}` of characters whose kernel equals `H`. -/
noncomputable def kerEqSet (H : AddSubgroup G) : Finset (AddChar G ℂ) := by
  classical
  exact Finset.univ.filter fun ρ : AddChar G ℂ ↦ addCharKer ρ = H

/-- Membership in `kerEqSet H`. -/
theorem mem_kerEqSet_iff (H : AddSubgroup G) (ρ : AddChar G ℂ) :
    ρ ∈ kerEqSet H ↔ addCharKer ρ = H := by
  classical
  change ρ ∈ Finset.univ.filter (fun τ : AddChar G ℂ ↦ addCharKer τ = H) ↔ addCharKer ρ = H
  simp

/-- Final state `|ψ₃⟩ = F U_f^{phase} F† |ρ₀⟩` of the one-query index-$q$ HSP identification
algorithm (Section 4, Steps 0–3, Eq. 23–24). -/
noncomputable def indexQHSPState (f : G → X) (χ : AddChar X ℂ) :
    EuclideanSpace ℂ (AddChar G ℂ) :=
  djhState (qftEquiv G).symm 0 f χ

/-- `indexQHSPState f χ` equals `F (U_f^{phase} (F† |ρ₀⟩))`. -/
theorem indexQHSPState_eq_qft (f : G → X) (χ : AddChar X ℂ) :
    indexQHSPState f χ = qftEquiv G (phaseOracle f χ ((qftEquiv G).symm (ket 0))) := by
  rw [indexQHSPState, djhState_eq]
  rfl

/-- `indexQHSPState f χ` is a unit vector. -/
theorem norm_indexQHSPState (f : G → X) (χ : AddChar X ℂ) :
    ‖indexQHSPState f χ‖ = 1 :=
  norm_djhState (qftEquiv G).symm 0 f χ

/-- Exact Fourier amplitude formula for `indexQHSPState f χ` (Eq. 24):
`⟨ρ | ψ₃⟩ = |G|⁻¹ ∑_{g ∈ G} χ(f(g)) ρ(g)`. -/
theorem indexQHSPState_apply (f : G → X) (χ : AddChar X ℂ) (ρ : AddChar G ℂ) :
    (indexQHSPState f χ).ofLp ρ =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ (f g) * ρ g := by
  rw [indexQHSPState_eq_qft, qftEquiv_apply, qftEquiv_symm_ket]
  have hterm : ∀ g : G, ρ g * (phaseOracle f χ (charState 0)).ofLp g =
      (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * (χ (f g) * ρ g) := by
    intro g
    rw [phaseOracle_apply, charState_apply, AddChar.zero_apply, map_one, mul_one]
    ring
  rw [Finset.sum_congr rfl fun g _ ↦ hterm g, ← Finset.mul_sum, ← mul_assoc,
    sqrt_inv_mul_sqrt_inv]

/-- **Annihilator support lemma**: if `f` hides `H`, then `indexQHSPState f χ` has zero amplitude
on every character `ρ ∉ H^⊥`. -/
theorem indexQHSPState_apply_eq_zero_of_not_mem_annihilator {f : G → X} {H : AddSubgroup G}
    (hf : HidesSubgroup f H) (χ : AddChar X ℂ) {ρ : AddChar G ℂ}
    (hρ : ρ ∉ annihilator H) :
    (indexQHSPState f χ).ofLp ρ = 0 := by
  rw [mem_annihilator_iff] at hρ
  push Not at hρ
  obtain ⟨h, hh, hρh⟩ := hρ
  rw [indexQHSPState_apply]
  have hshift : ρ h * ∑ g : G, χ (f g) * ρ g = ∑ g : G, χ (f g) * ρ g := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun g ↦ ?_
    change ρ h * (χ (f g) * ρ g) = χ (f (g + h)) * ρ (g + h)
    rw [hf.map_add_mem g hh, AddChar.map_add_eq_mul]
    ring
  rw [eq_zero_of_mul_eq_self_left hρh hshift, mul_zero]

/-- If `f` hides `H` with `[G : H] = |X|` and `χ ≠ 0`, then the trivial character `ρ₀` has zero
amplitude in `indexQHSPState f χ`. -/
theorem indexQHSPState_apply_zero_of_index_eq_card {f : G → X} {H : AddSubgroup G}
    (hf : HidesSubgroup f H) (hidx : H.index = Fintype.card X) {χ : AddChar X ℂ}
    (hχ : χ ≠ 0) :
    (indexQHSPState f χ).ofLp 0 = 0 := by
  have hprob := measureProb_djhState_of_isBalancedFun
    (hasStdUniformColumn_qftEquiv_symm G).hasUniformColumn
    (isBalancedFun_of_hidesSubgroup_index_eq_card hf hidx) hχ
  exact ofLp_eq_zero_of_measureProb_eq_zero hprob (Finset.mem_singleton_self 0)

/-- **Single-basis-state collapse characterization** (Section 4, line 376, with exact inverse `-ρ`):
`indexQHSPState f χ = c • |(-ρ)⟩` if and only if `χ (f g) = c * ρ g` for all `g ∈ G`. -/
theorem indexQHSPState_eq_smul_ket_neg_iff (f : G → X) (χ : AddChar X ℂ) (c : ℂ)
    (ρ : AddChar G ℂ) :
    indexQHSPState f χ = c • ket (-ρ) ↔ ∀ g : G, χ (f g) = c * ρ g := by
  have hsqrt : (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr Fintype.card_pos)).ne')
  constructor
  · intro h g
    have h' := congrArg (fun φ ↦ ((qftEquiv G).symm φ).ofLp g) h
    simp only [indexQHSPState_eq_qft, LinearIsometryEquiv.symm_apply_apply, map_smul,
      qftEquiv_symm_ket, PiLp.smul_apply, smul_eq_mul, phaseOracle_apply, charState_apply,
      AddChar.zero_apply, map_one, mul_one, AddChar.neg_apply, AddChar.map_neg_eq_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply] at h'
    exact mul_right_cancel₀ hsqrt (by rw [h']; ring)
  · intro h
    apply (qftEquiv G).symm.injective
    ext g
    simp only [indexQHSPState_eq_qft, LinearIsometryEquiv.symm_apply_apply, map_smul,
      qftEquiv_symm_ket, PiLp.smul_apply, smul_eq_mul, phaseOracle_apply, charState_apply,
      AddChar.zero_apply, map_one, mul_one, AddChar.neg_apply, AddChar.map_neg_eq_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply, h g]
    ring

/-- If `χ (f g) = χ (f 0) * ρ g` for a character `ρ ∈ Ĝ`, then `indexQHSPState f χ` collapses to
`χ(f(0)) |(-ρ)⟩`, so measurement yields `-ρ` with probability `1` and `ker (-ρ) = ker ρ`
(Section 4, line 376). -/
theorem indexQHSPState_of_char_mul {f : G → X} {χ : AddChar X ℂ} {ρ : AddChar G ℂ}
    (h : ∀ g : G, χ (f g) = χ (f 0) * ρ g) :
    indexQHSPState f χ = χ (f 0) • ket (-ρ) ∧
      measureProb (indexQHSPState f χ) {-ρ} = 1 ∧
      addCharKer (-ρ) = addCharKer ρ := by
  have hst : indexQHSPState f χ = χ (f 0) • ket (-ρ) :=
    (indexQHSPState_eq_smul_ket_neg_iff f χ (χ (f 0)) ρ).mpr h
  refine ⟨hst, ?_, addCharKer_neg ρ⟩
  rw [hst, measureProb_smul, measureProb_ket, ite_eq_left (Finset.mem_singleton_self _),
    AddChar.norm_apply, one_pow, mul_one]

/-- **Witness for Section 4 (line 376)**: under the paper's QFT convention (Eq. 6), when
`ρ_f = χ ∘ f` is a non-real character (`ρ_f ≠ -ρ_f`), the measurement yields `-ρ_f` rather than
`ρ_f`. On `G = X = ZMod 3` with `f = id` and `χ = ZMod.stdAddChar`, the final state is
`|(-stdAddChar)⟩`, with amplitude `0` at `stdAddChar` and the same kernel `⊥`. -/
theorem indexQHSPState_inv_char_witness :
    indexQHSPState (id : ZMod 3 → ZMod 3) ZMod.stdAddChar = ket (-ZMod.stdAddChar) ∧
      (-ZMod.stdAddChar : AddChar (ZMod 3) ℂ) ≠ ZMod.stdAddChar ∧
      (indexQHSPState (id : ZMod 3 → ZMod 3) ZMod.stdAddChar).ofLp ZMod.stdAddChar = 0 ∧
      addCharKer (-ZMod.stdAddChar : AddChar (ZMod 3) ℂ) = ⊥ := by
  have hst : indexQHSPState (id : ZMod 3 → ZMod 3) ZMod.stdAddChar = ket (-ZMod.stdAddChar) := by
    have h := (indexQHSPState_of_char_mul (f := (id : ZMod 3 → ZMod 3))
      (χ := ZMod.stdAddChar) (ρ := ZMod.stdAddChar) (fun g ↦ by simp)).1
    simpa using h
  have hne : (-ZMod.stdAddChar : AddChar (ZMod 3) ℂ) ≠ ZMod.stdAddChar := by
    intro heq
    have h1 := DFunLike.congr_fun heq (1 : ZMod 3)
    rw [AddChar.neg_apply] at h1
    have h2 : (-1 : ZMod 3) = (1 : ZMod 3) := ZMod.injective_stdAddChar h1
    revert h2; decide
  refine ⟨hst, hne, ?_, ?_⟩
  · rw [hst, ket_apply, ite_eq_right hne.symm]
  · rw [addCharKer_neg, addCharKer_eq_bot_iff]
    exact ZMod.injective_stdAddChar

end DecisionAndBasicState

section FaithfulCharactersAndCyclicity

/-- **Cyclicity characterization** (Section 4, line 378): a finite abelian group `A` admits a
faithful (injective) character `χ : AddChar A ℂ` if and only if `A` is cyclic. -/
theorem exists_injective_addChar_iff_isAddCyclic (A : Type*) [AddCommGroup A] [Finite A] :
    (∃ χ : AddChar A ℂ, Function.Injective χ) ↔ IsAddCyclic A := by
  constructor
  · rintro ⟨χ, hχ⟩
    have hmul : Function.Injective χ.toMonoidHom := fun x y hxy ↦
      Multiplicative.toAdd.injective (hχ hxy)
    have hcyc : IsCyclic (Multiplicative A) :=
      isCyclic_of_injective_ringHom χ.toMonoidHom hmul
    exact isAddCyclic_additive_iff.mpr hcyc
  · intro hcyc
    have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    let e : ZMod (Nat.card A) ≃+ A := zmodAddCyclicAddEquiv hcyc
    refine ⟨ZMod.stdAddChar.compAddMonoidHom e.symm.toAddMonoidHom, ?_⟩
    exact ZMod.injective_stdAddChar.comp e.symm.injective

/-- For `ZMod q` (`q > 0`), the character `χ_m = AddChar.zmodAddEquiv m` (`n ↦ e^{2πi m n / q}`)
is faithful (injective) if and only if `gcd(m, q) = 1` (Section 4, line 378). -/
theorem zmodAddEquiv_injective_iff_coprime {q : ℕ} [NeZero q] (m : ZMod q) :
    Function.Injective (AddChar.zmodAddEquiv (n := q) m) ↔ Nat.Coprime m.val q := by
  have heq : (AddChar.zmodAddEquiv (n := q) m : ZMod q → ℂ) =
      ⇑ZMod.stdAddChar ∘ (fun x : ZMod q ↦ m * x) := by
    funext x
    change ((AddChar.zmod q m x : Circle) : ℂ) = ZMod.stdAddChar (m * x)
    have hm : m = ((m.val : ℤ) : ZMod q) := by simp
    have hx : x = ((x.val : ℤ) : ZMod q) := by simp
    have hmx : m * x = ((m.val * x.val : ℤ) : ZMod q) := by simp
    conv_lhs => rw [hm, hx, AddChar.zmod_intCast]
    rw [hmx, ZMod.stdAddChar_coe, Circle.coe_exp]
    push_cast
    congr 1
    ring
  rw [heq, ZMod.injective_stdAddChar.of_comp_iff, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  constructor
  · intro hinj
    have hbij : Function.Bijective (fun x : ZMod q ↦ m * x) :=
      Finite.injective_iff_bijective.mp hinj
    obtain ⟨y, hy⟩ := hbij.2 1
    exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
  · intro hu x y hxy
    exact hu.mul_left_cancel hxy

/-- The number of faithful characters of `ZMod q` is `φ(q)` (Euler's totient). -/
theorem card_injective_addChar_zmod (q : ℕ) [NeZero q] :
    Nat.card {χ : AddChar (ZMod q) ℂ // Function.Injective χ} = Nat.totient q := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : #{χ : AddChar (ZMod q) ℂ | Function.Injective χ} =
      #{m : ZMod q | IsUnit m} := by
    refine Finset.card_equiv (AddChar.zmodAddEquiv (n := q)).symm.toEquiv fun χ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe]
    have h := zmodAddEquiv_injective_iff_coprime ((AddChar.zmodAddEquiv (n := q)).symm χ)
    rw [AddEquiv.apply_symm_apply, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] at h
    exact h
  rw [h1, ← ZMod.card_units_eq_totient q]
  refine Finset.card_bij (fun m hm ↦ (Finset.mem_filter.mp hm).2.unit)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by
      have := congrArg Units.val h
      simpa using this)
    (fun u _ ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; rfl⟩)

/-- Any finite cyclic abelian group `A` has exactly `φ(|A|)` faithful characters. -/
theorem natCard_injective_addChar_of_isAddCyclic (A : Type*) [AddCommGroup A] [Finite A]
    [hcyc : IsAddCyclic A] :
    Nat.card {χ : AddChar A ℂ // Function.Injective χ} = Nat.totient (Nat.card A) := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let e : ZMod (Nat.card A) ≃+ A := zmodAddCyclicAddEquiv hcyc
  rw [← card_injective_addChar_zmod (Nat.card A)]
  refine Nat.card_congr
    { toFun := fun χ ↦ ⟨χ.1.compAddMonoidHom e.toAddMonoidHom, χ.2.comp e.injective⟩
      invFun := fun ψ ↦ ⟨ψ.1.compAddMonoidHom e.symm.toAddMonoidHom, ψ.2.comp e.symm.injective⟩
      left_inv := fun χ ↦ Subtype.ext (by ext a; simp)
      right_inv := fun ψ ↦ Subtype.ext (by ext x; simp) }

end FaithfulCharactersAndCyclicity

section AffineCompatibilityAndCounting

/-- Every additive automorphism `φ : AddAut (ZMod q)` is multiplication by the unit `φ 1`. -/
private theorem zmod_addAut_apply {q : ℕ} (φ : AddAut (ZMod q)) (x : ZMod q) :
    φ x = φ 1 * x := by
  rw [mul_comm, ← x.intCast_zmod_cast, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]

/-- For every additive automorphism `φ : AddAut (ZMod q)`, `φ 1` is a unit of `ZMod q`. -/
private theorem zmod_addAut_isUnit {q : ℕ} (φ : AddAut (ZMod q)) : IsUnit (φ 1) := by
  refine isUnit_iff_exists_inv.mpr ⟨φ.symm 1, ?_⟩
  rw [← zmod_addAut_apply φ (φ.symm 1), φ.apply_symm_apply]

/-- A permutation `σ` of `ZMod q` is an **affine bijection** (Section 4, line 387) if
`σ(x) = α * x + β` for some unit `α ∈ (ZMod q)ˣ` (i.e. `gcd(α, q) = 1`) and `β ∈ ZMod q`. -/
def IsAffineBijection {q : ℕ} (σ : Equiv.Perm (ZMod q)) : Prop :=
  ∃ (α : (ZMod q)ˣ) (β : ZMod q), ∀ x : ZMod q, σ x = (α : ZMod q) * x + β

/-- Affine bijections on `ZMod q` are precisely compositions of constant shifts and group
automorphisms of `ZMod q` (Section 4, line 387). -/
theorem isAffineBijection_iff_shift_comp_aut {q : ℕ} (σ : Equiv.Perm (ZMod q)) :
    IsAffineBijection σ ↔ ∃ (φ : AddAut (ZMod q)) (r : ZMod q), ∀ x : ZMod q, σ x = φ x + r := by
  constructor
  · rintro ⟨α, β, hσ⟩
    refine ⟨AddAut.mulLeft α, β, fun x ↦ ?_⟩
    simpa [Units.smul_def] using hσ x
  · rintro ⟨φ, r, hσ⟩
    exact ⟨(zmod_addAut_isUnit φ).unit, r, fun x ↦ by rw [hσ x, zmod_addAut_apply φ x]; rfl⟩

/-- **Affine bijection count** (Section 4, line 394): on `ZMod q` (`q > 0`), there are exactly
`q * φ(q)` affine bijections. -/
theorem natCard_isAffineBijection (q : ℕ) [NeZero q] :
    Nat.card {σ : Equiv.Perm (ZMod q) // IsAffineBijection σ} = q * Nat.totient q := by
  classical
  let mkAff : (ZMod q)ˣ × ZMod q → Equiv.Perm (ZMod q) := fun p ↦
    { toFun := fun x ↦ (p.1 : ZMod q) * x + p.2
      invFun := fun y ↦ (p.1⁻¹ : ZMod q) * (y - p.2)
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun y ↦ by simp [← mul_assoc] }
  have hmk_inj : Function.Injective mkAff := by
    rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
    have h0 : β₁ = β₂ := by
      have := congrArg (fun σ : Equiv.Perm (ZMod q) ↦ σ 0) h
      simpa [mkAff] using this
    subst h0
    have h1 : (α₁ : ZMod q) = (α₂ : ZMod q) := by
      have := congrArg (fun σ : Equiv.Perm (ZMod q) ↦ σ 1) h
      simpa [mkAff] using this
    exact Prod.ext (Units.ext h1) rfl
  have hcard : Nat.card ((ZMod q)ˣ × ZMod q) = q * Nat.totient q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card,
      mul_comm]
  rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun p _ ↦ mkAff p)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1, p.2, fun _ ↦ rfl⟩⟩)
    (fun _ _ _ _ h ↦ hmk_inj h)
    (fun σ hσ ↦ ?_)
  obtain ⟨α, β, hαβ⟩ := (Finset.mem_filter.mp hσ).2
  exact ⟨(α, β), Finset.mem_univ _, Equiv.ext fun x ↦ (hαβ x).symm⟩

/-- A `ZMod q` labeling `e : X ≃ ZMod q` is **compatible** with `f : G → X` hiding `H`
(Section 4, line 380) if `e ∘ ι` is the trivial homomorphism (when `[G : H] = 1`) or a group
isomorphism `G ⧸ H ≃+ ZMod q` (when `[G : H] = q`). -/
def IsCompatibleLabeling {G X : Type*} [AddCommGroup G] {q : ℕ}
    (f : G → X) (H : AddSubgroup G) (e : X ≃ ZMod q) : Prop :=
  (H.index = 1 ∧ ∀ g : G, e (f g) = 0) ∨
    (H.index = q ∧ ∃ φ : G ⧸ H ≃+ ZMod q, ∀ g : G, e (f g) = φ (QuotientAddGroup.mk g))

/-- A `ZMod q` labeling `e : X ≃ ZMod q` is **affine-compatible** (compatible up to an
automorphism and a constant shift; Section 4, lines 387–393) if `e = σ ∘ e₀` for some compatible
labeling `e₀` and some affine bijection `σ` of `ZMod q`. -/
def IsAffineCompatibleLabeling {G X : Type*} [AddCommGroup G] {q : ℕ}
    (f : G → X) (H : AddSubgroup G) (e : X ≃ ZMod q) : Prop :=
  ∃ (e₀ : X ≃ ZMod q) (σ : Equiv.Perm (ZMod q)),
    IsCompatibleLabeling f H e₀ ∧ IsAffineBijection σ ∧ ∀ x : X, e x = σ (e₀ x)

/-- Every compatible labeling is affine-compatible (take `σ = 1`). -/
theorem IsCompatibleLabeling.isAffineCompatible {G X : Type*} [AddCommGroup G] {q : ℕ}
    {f : G → X} {H : AddSubgroup G} {e : X ≃ ZMod q} (h : IsCompatibleLabeling f H e) :
    IsAffineCompatibleLabeling f H e :=
  ⟨e, Equiv.refl _, h, ⟨1, 0, fun x ↦ by simp⟩, fun _ ↦ rfl⟩

/-- When `[G : H] = 1`, every labeling `e : X ≃ ZMod q` is affine-compatible (via a constant
shift). -/
theorem isAffineCompatibleLabeling_of_index_one {G X : Type*} [AddCommGroup G] {q : ℕ}
    {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H) (hidx : H.index = 1)
    (e : X ≃ ZMod q) :
    IsAffineCompatibleLabeling f H e := by
  obtain ⟨x₀, hx₀⟩ := (isConstFun_iff f).mp (isConstFun_of_hidesSubgroup_index_one hf hidx)
  let r : ZMod q := e x₀
  let e₀ : X ≃ ZMod q := e.trans (Equiv.subRight r)
  let σ : Equiv.Perm (ZMod q) := Equiv.addRight r
  refine ⟨e₀, σ, Or.inl ⟨hidx, fun g ↦ by simp [e₀, hx₀ g, r]⟩,
    ⟨1, r, fun x ↦ by simp [σ]⟩, fun x ↦ by simp [e₀, σ]⟩

/-- **Exact count of affine-compatible labelings** (Section 4, line 394): when `f : G → X` hides
`H` with `G ⧸ H ≅ ZMod q` and `|X| = q`, exactly `q * φ(q)` of the `q!` labelings `X ≃ ZMod q`
are affine-compatible, and the remaining `q! - q * φ(q)` are not. -/
theorem natCard_affineCompatibleLabelings {G X : Type*} [AddCommGroup G] [Finite G]
    [Fintype X] {q : ℕ} [NeZero q] {f : G → X} {H : AddSubgroup G}
    (hf : HidesSubgroup f H) (hidx : H.index = q) (hX : Fintype.card X = q)
    (hcyc : IsAddCyclic (G ⧸ H)) :
    Nat.card {e : X ≃ ZMod q // IsAffineCompatibleLabeling f H e} = q * Nat.totient q ∧
      Nat.card {e : X ≃ ZMod q // ¬ IsAffineCompatibleLabeling f H e} =
        Nat.factorial q - q * Nat.totient q := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨ι, hι, hfeq⟩ := (hidesSubgroup_factor_iff f H).mp hf
  have hcardQ : Nat.card (G ⧸ H) = q := by rw [← AddSubgroup.index, hidx]
  have hbijι : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).mpr
      ⟨hι, by rw [← Nat.card_eq_fintype_card, hcardQ, hX]⟩
  let eι : G ⧸ H ≃ X := Equiv.ofBijective ι hbijι
  let φ₀ : G ⧸ H ≃+ ZMod q := (hcardQ ▸ zmodAddCyclicAddEquiv hcyc).symm
  let e₀ : X ≃ ZMod q := eι.symm.trans φ₀.toEquiv
  have he₀_compat : IsCompatibleLabeling f H e₀ := Or.inr ⟨hidx, φ₀, fun g ↦ by
    have h1 : eι.symm (f g) = QuotientAddGroup.mk g := by
      apply eι.injective
      simpa [eι] using hfeq g
    simp [e₀, h1]⟩
  have hiff : ∀ e : X ≃ ZMod q,
      IsAffineCompatibleLabeling f H e ↔ IsAffineBijection (e₀.symm.trans e) := by
    intro e
    constructor
    · rintro ⟨e₁, σ, hcompat₁, ⟨α, β, hσ⟩, he⟩
      rcases hcompat₁ with ⟨h1, _⟩ | ⟨_, φ₁, hφ₁⟩
      · have hq1 : q = 1 := hidx.symm.trans h1
        subst hq1
        exact ⟨1, 0, fun _ ↦ Subsingleton.elim _ _⟩
      · let ψ : AddAut (ZMod q) := φ₀.symm.trans φ₁
        have hψ : ∀ x : ZMod q, e₁ (e₀.symm x) = ψ x := by
          intro x
          obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (φ₀.symm x)
          have hx : e₀.symm x = f g := by
            simp [e₀, eι, hfeq g, hg]
          rw [hx, hφ₁ g]
          simp [ψ, hg]
        let αψ : (ZMod q)ˣ := (zmod_addAut_isUnit ψ).unit
        refine ⟨α * αψ, β, fun x ↦ ?_⟩
        change e (e₀.symm x) = ((α * αψ : (ZMod q)ˣ) : ZMod q) * x + β
        rw [he, hσ, hψ x, zmod_addAut_apply ψ x, Units.val_mul, mul_assoc]
        rfl
    · intro haff
      exact ⟨e₀, e₀.symm.trans e, he₀_compat, haff, fun x ↦ by simp⟩
  have hcount : Nat.card {e : X ≃ ZMod q // IsAffineCompatibleLabeling f H e} =
      q * Nat.totient q := by
    rw [← natCard_isAffineBijection q]
    refine Nat.card_congr
      { toFun := fun e ↦ ⟨e₀.symm.trans e.1, (hiff e.1).mp e.2⟩
        invFun := fun σ ↦ ⟨e₀.trans σ.1, (hiff (e₀.trans σ.1)).mpr (by
          have htr : e₀.symm.trans (e₀.trans σ.1) = σ.1 := by ext x; simp
          rw [htr]
          exact σ.2)⟩
        left_inv := fun e ↦ Subtype.ext (by ext x; simp)
        right_inv := fun σ ↦ Subtype.ext (by ext x; simp) }
  refine ⟨hcount, ?_⟩
  have htot : Fintype.card (X ≃ ZMod q) = Nat.factorial q := by
    have hcard_eq : Fintype.card X = Fintype.card (ZMod q) := by rw [hX, ZMod.card]
    obtain ⟨eX⟩ := Fintype.card_eq.mp hcard_eq
    have h1 : Fintype.card (X ≃ ZMod q) = Fintype.card (Equiv.Perm (ZMod q)) :=
      Fintype.card_congr
        { toFun := fun e ↦ eX.symm.trans e
          invFun := fun σ ↦ eX.trans σ
          left_inv := fun e ↦ by ext x; simp
          right_inv := fun σ ↦ by ext x; simp }
    rw [h1, Fintype.card_perm, ZMod.card]
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X ≃ ZMod q)))
    (fun e ↦ IsAffineCompatibleLabeling f H e)
  rw [Finset.card_univ, htot] at hadd
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcount ⊢
  omega

/-- **Exact characterization of `q ∈ {2, 3}`** (Section 4, line 395): for `q > 1`, all `q!`
bijections on a `q`-element set are affine (`q * φ(q) = q!`) if and only if `q = 2` or `q = 3`. -/
theorem mul_totient_eq_factorial_iff {q : ℕ} (hq : 1 < q) :
    q * Nat.totient q = Nat.factorial q ↔ q = 2 ∨ q = 3 := by
  constructor
  · intro heq
    by_contra h
    push Not at h
    have hq4 : 4 ≤ q := by omega
    have hφ : Nat.totient q ≤ q - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt q hq)
    have hfac2 : 2 ≤ Nat.factorial (q - 2) := by
      have : Nat.factorial 2 ≤ Nat.factorial (q - 2) := Nat.factorial_le (by omega)
      simpa using this
    have hfac_eq : Nat.factorial q = q * (q - 1) * Nat.factorial (q - 2) := by
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
      simp [Nat.factorial_succ, mul_assoc]
    have hlt : q * Nat.totient q < Nat.factorial q := by
      calc q * Nat.totient q ≤ q * (q - 1) := Nat.mul_le_mul_left q hφ
        _ = q * (q - 1) * 1 := (mul_one _).symm
        _ < q * (q - 1) * Nat.factorial (q - 2) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
        _ = Nat.factorial q := hfac_eq.symm
    exact (ne_of_lt hlt) heq
  · rintro (rfl | rfl) <;> decide

variable {G X : Type*} [AddCommGroup G] [Fintype G] [Fintype X]

/-- **Complete characterization of single-basis-state collapse** (Section 4, lines 376–393):
for `f : G → X` hiding `H` with `[G : H] = q > 1`, `|X| = q`, a `ZMod q` labeling `e : X ≃ ZMod q`,
and a character `χ ∈ (ZMod q)^`, the final state `indexQHSPState (e ∘ f) χ` collapses to a single
basis state `c • |ρ⟩` with `ker ρ = H` if and only if `G ⧸ H` is cyclic, `χ` is faithful, and
`e` is affine-compatible. -/
theorem indexQHSP_single_basis_iff {q : ℕ} [NeZero q] (hq : 1 < q) {f : G → X} {H : AddSubgroup G}
    (hf : HidesSubgroup f H) (hidx : H.index = q) (hX : Fintype.card X = q)
    (e : X ≃ ZMod q) (χ : AddChar (ZMod q) ℂ) :
    (∃ (c : ℂ) (ρ : AddChar G ℂ), addCharKer ρ = H ∧ indexQHSPState (e ∘ f) χ = c • ket ρ) ↔
      (IsAddCyclic (G ⧸ H) ∧ Function.Injective χ ∧ IsAffineCompatibleLabeling f H e) := by
  classical
  constructor
  · rintro ⟨c, ρ, hker, hst⟩
    have hst' : indexQHSPState (e ∘ f) χ = c • ket (-(-ρ)) := by simpa using hst
    have hmul : ∀ g : G, χ (e (f g)) = c * (-ρ) g :=
      (indexQHSPState_eq_smul_ket_neg_iff (e ∘ f) χ c (-ρ)).mp hst'
    have hc : c = χ (e (f 0)) := by simpa using (hmul 0).symm
    have hker_neg : addCharKer (-ρ) = H := (addCharKer_neg ρ).trans hker
    have hmem : -ρ ∈ annihilator H := (mem_annihilator_iff_le_ker H (-ρ)).mpr hker_neg.ge
    have hinjQ : Function.Injective (annihilatorAddEquivQuotient H ⟨-ρ, hmem⟩) :=
      (addCharKer_eq_iff_injective_quotient H ⟨-ρ, hmem⟩).mp hker_neg
    have hcyc : IsAddCyclic (G ⧸ H) :=
      (exists_injective_addChar_iff_isAddCyclic (G ⧸ H)).mp ⟨_, hinjQ⟩
    obtain ⟨ι, hι, hfeq⟩ := (hidesSubgroup_factor_iff f H).mp hf
    have hcardQ : Fintype.card (G ⧸ H) = q := by
      rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index, hidx]
    have hbij_eι : Function.Bijective (e ∘ ι) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨e.injective.comp hι, by rw [hcardQ, ZMod.card]⟩
    have hsurj_ef : Function.Surjective (e ∘ f) := by
      intro z
      obtain ⟨cQ, hcQ⟩ := hbij_eι.2 z
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective cQ
      exact ⟨g, by simpa [Function.comp, hfeq g] using hcQ⟩
    have hχ_inj : Function.Injective χ := by
      intro z₁ z₂ hz
      obtain ⟨g₁, rfl⟩ := hsurj_ef z₁
      obtain ⟨g₂, rfl⟩ := hsurj_ef z₂
      have hρeq : (-ρ) g₁ = (-ρ) g₂ := by
        have hcne : c ≠ 0 := by rw [hc]; exact (χ.val_isUnit _).ne_zero
        exact mul_left_cancel₀ hcne ((hmul g₁).symm.trans (hz.trans (hmul g₂)))
      have hsub : g₁ - g₂ ∈ addCharKer (-ρ) := by
        rw [mem_addCharKer_iff, AddChar.map_sub_eq_div, hρeq,
          div_self (((-ρ).val_isUnit _).ne_zero)]
      rw [hker_neg] at hsub
      exact congrArg e (((hidesSubgroup_iff f H).mp hf g₁ g₂).mpr hsub)
    let r : ZMod q := e (f 0)
    let e₀ : X ≃ ZMod q := e.trans (Equiv.subRight r)
    have hhom : ∀ g₁ g₂ : G, e₀ (f (g₁ + g₂)) = e₀ (f g₁) + e₀ (f g₂) := by
      intro g₁ g₂
      apply hχ_inj
      have h0 : c ≠ 0 := by rw [hc]; exact (χ.val_isUnit _).ne_zero
      change χ (e (f (g₁ + g₂)) - r) = χ ((e (f g₁) - r) + (e (f g₂) - r))
      rw [AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, AddChar.map_sub_eq_div,
        AddChar.map_sub_eq_div, hmul (g₁ + g₂), hmul g₁, hmul g₂, show χ r = c from hc.symm,
        AddChar.map_add_eq_mul]
      field_simp
    let φG : G →+ ZMod q :=
      { toFun := fun g ↦ e₀ (f g)
        map_zero' := by simp [e₀, r]
        map_add' := hhom }
    have hkerφG : φG.ker = H := by
      ext g
      simp only [AddMonoidHom.mem_ker, φG, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e₀,
        Equiv.trans_apply, Equiv.subRight_apply, sub_eq_zero, r, e.apply_eq_iff_eq]
      have := (hidesSubgroup_iff f H).mp hf g 0
      simpa using this
    have hsurjφG : Function.Surjective φG := by
      intro z
      obtain ⟨g, hg⟩ := hsurj_ef (z + r)
      exact ⟨g, by simp [φG, e₀, show e (f g) = z + r from hg]⟩
    let φ : G ⧸ H ≃+ ZMod q :=
      (QuotientAddGroup.quotientAddEquivOfEq hkerφG.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective φG hsurjφG)
    have hcompat : IsCompatibleLabeling f H e₀ := Or.inr ⟨hidx, φ, fun g ↦ rfl⟩
    refine ⟨hcyc, hχ_inj, ⟨e₀, Equiv.addRight r, hcompat, ⟨1, r, fun x ↦ by simp⟩,
      fun x ↦ by simp [e₀]⟩⟩
  · rintro ⟨_, hχ_inj, ⟨e₀, σ, hcompat, ⟨α, β, hσ⟩, he⟩⟩
    rcases hcompat with ⟨h1, _⟩ | ⟨_, φ, hφ⟩
    · omega
    · let ψ : AddChar (ZMod q) ℂ := χ.mulShift (α : ZMod q)
      let ρ : AddChar G ℂ := ψ.compAddMonoidHom (φ.toAddMonoidHom.comp (QuotientAddGroup.mk' H))
      have hmul : ∀ g : G, χ (e (f g)) = χ β * ρ g := by
        intro g
        rw [he, hσ, hφ g, AddChar.map_add_eq_mul, mul_comm]
        rfl
      have hker : addCharKer (-ρ) = H := by
        rw [addCharKer_neg]
        ext g
        simp only [mem_addCharKer_iff, ρ, ψ, AddChar.compAddMonoidHom_apply,
          AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
          QuotientAddGroup.mk'_apply, AddChar.mulShift_apply]
        constructor
        · intro h1
          have h0 : (α : ZMod q) * φ (QuotientAddGroup.mk g) = 0 :=
            hχ_inj (h1.trans χ.map_zero_eq_one.symm)
          have hφ0 : φ (QuotientAddGroup.mk g) = 0 := α.isUnit.mul_right_eq_zero.mp h0
          exact (QuotientAddGroup.eq_zero_iff g).mp (φ.injective (hφ0.trans φ.map_zero.symm))
        · intro hg
          rw [(QuotientAddGroup.eq_zero_iff g).mpr hg, map_zero, mul_zero,
            AddChar.map_zero_eq_one]
      exact ⟨χ β, -ρ, hker, (indexQHSPState_eq_smul_ket_neg_iff (e ∘ f) χ (χ β) ρ).mpr hmul⟩

/-- **Exact 1-query identification under affine compatibility** (Section 4, Eq. 25 & lines 387–393):
if `[G : H] ∈ {1, q}`, `e : X ≃ ZMod q` is affine-compatible, and `χ` is a faithful character of
`ZMod q`, then the one-query algorithm measures a single character `ρ` with `ker ρ = H` with
probability `1`. -/
theorem indexQHSP_identification_of_affineCompatible {q : ℕ} [NeZero q] (hq : 1 < q) {f : G → X}
    {H : AddSubgroup G} (hf : HidesSubgroup f H) (hidx : H.index = 1 ∨ H.index = q)
    (hX : Fintype.card X = q) {e : X ≃ ZMod q} (he : IsAffineCompatibleLabeling f H e)
    {χ : AddChar (ZMod q) ℂ} (hχ : Function.Injective χ) :
    (∃ ρ : AddChar G ℂ, addCharKer ρ = H ∧ measureProb (indexQHSPState (e ∘ f) χ) {ρ} = 1) ∧
      measureProb (indexQHSPState (e ∘ f) χ) (kerEqSet H) = 1 := by
  have hsingle : ∃ ρ : AddChar G ℂ, addCharKer ρ = H ∧
      measureProb (indexQHSPState (e ∘ f) χ) {ρ} = 1 := by
    rcases hidx with h1 | hq'
    · obtain ⟨x₀, hx₀⟩ := (isConstFun_iff f).mp (isConstFun_of_hidesSubgroup_index_one hf h1)
      have htop : H = ⊤ := AddSubgroup.index_eq_one.mp h1
      have h := indexQHSPState_of_char_mul (f := e ∘ f) (χ := χ) (ρ := (0 : AddChar G ℂ))
        (fun g ↦ by simp [hx₀ g, hx₀ 0])
      refine ⟨0, ?_, by simpa using h.2.1⟩
      rw [addCharKer_zero, htop]
    · have hcyc : IsAddCyclic (G ⧸ H) := by
        obtain ⟨e₀, _, hcompat, _, _⟩ := he
        rcases hcompat with ⟨h1, _⟩ | ⟨_, φ, _⟩
        · omega
        · exact isAddCyclic_of_surjective φ.symm.toAddMonoidHom φ.symm.surjective
      obtain ⟨c, ρ, hker, hst⟩ :=
        (indexQHSP_single_basis_iff hq hf hq' hX e χ).mpr ⟨hcyc, hχ, he⟩
      have hnorm : ‖c‖ = 1 := by
        have h1 := norm_indexQHSPState (e ∘ f) χ
        rw [hst, norm_smul, norm_ket, mul_one] at h1
        exact h1
      refine ⟨ρ, hker, ?_⟩
      rw [hst, measureProb_smul, hnorm, one_pow, one_mul, measureProb_ket,
        ite_eq_left (Finset.mem_singleton_self _)]
  refine ⟨hsingle, ?_⟩
  obtain ⟨ρ, hker, hprob⟩ := hsingle
  apply le_antisymm
  · calc measureProb (indexQHSPState (e ∘ f) χ) (kerEqSet H)
        ≤ measureProb (indexQHSPState (e ∘ f) χ) Finset.univ :=
          measureProb_le_measureProb_univ _ _
      _ = 1 := by rw [measureProb_univ, norm_indexQHSPState, one_pow]
  · rw [← hprob]
    exact measureProb_mono _ (Finset.singleton_subset_iff.mpr ((mem_kerEqSet_iff H ρ).mpr hker))

end AffineCompatibilityAndCounting

section PrimeCompositeDichotomy

variable {G X : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup X] [Fintype X]

/-- **Unconditional 1-query identification for every prime index `q`** (strengthening Section 4 /
refining Table 1 row 4): for any prime `q`, any finite abelian `G`, any subgroup `H ≤ G` of index
`1` or `q`, any abelian group structure on `X` of cardinality `q`, and any nontrivial character
`χ ∈ X̂`, the Section 4 algorithm outputs a character `ρ` with `ker ρ = H` with probability `1`
(even when `indexQHSPState f χ` is a superposition of multiple faithful characters in `H^⊥`). -/
theorem indexQHSP_identification_of_prime {q : ℕ} (hq : Nat.Prime q) (hX : Fintype.card X = q)
    {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H) (hidx : H.index = 1 ∨ H.index = q)
    {χ : AddChar X ℂ} (hχ : χ ≠ 0) :
    measureProb (indexQHSPState f χ) (kerEqSet H) = 1 := by
  classical
  have h1 : measureProb (indexQHSPState f χ) Finset.univ = 1 := by
    rw [measureProb_univ, norm_indexQHSPState, one_pow]
  rw [← h1, measureProb, measureProb]
  refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦ ?_
  have hne : addCharKer ρ ≠ H := by rwa [mem_kerEqSet_iff] at hρ
  rcases hidx with hidx1 | hidxq
  · have htop : H = ⊤ := AddSubgroup.index_eq_one.mp hidx1
    have hρ0 : ρ ≠ 0 := fun h0 ↦ hne (by rw [h0, addCharKer_zero, htop])
    obtain ⟨x₀, hx₀⟩ := (isConstFun_iff f).mp (isConstFun_of_hidesSubgroup_index_one hf hidx1)
    have hst := (indexQHSPState_of_char_mul (f := f) (χ := χ) (ρ := (0 : AddChar G ℂ))
      (fun g ↦ by simp [hx₀ g, hx₀ 0])).1
    simp only [hst, neg_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
      ite_eq_right hρ0, mul_zero, norm_zero, zero_pow two_ne_zero]
  · by_cases hmem : ρ ∈ annihilator H
    · by_cases hρ0 : ρ = 0
      · subst hρ0
        rw [indexQHSPState_apply_zero_of_index_eq_card hf (hidxq.trans hX.symm) hχ,
          norm_zero, zero_pow two_ne_zero]
      · exfalso
        apply hne
        have hle : H ≤ addCharKer ρ := (mem_annihilator_iff_le_ker H ρ).mp hmem
        have hdvd : (addCharKer ρ).index ∣ H.index := AddSubgroup.index_dvd_of_le hle
        rw [hidxq] at hdvd
        have hne1 : (addCharKer ρ).index ≠ 1 := by
          intro h1
          have htop : addCharKer ρ = ⊤ := AddSubgroup.index_eq_one.mp h1
          apply hρ0
          ext g
          exact (mem_addCharKer_iff ρ g).mp (htop ▸ trivial)
        have heq_idx : (addCharKer ρ).index = q :=
          (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
        have hcard_eq : Nat.card H = Nat.card (addCharKer ρ) := by
          have hG1 := H.card_mul_index
          have hG2 := (addCharKer ρ).card_mul_index
          rw [hidxq] at hG1
          rw [heq_idx] at hG2
          exact Nat.eq_of_mul_eq_mul_right hq.pos (hG1.trans hG2.symm)
        have hsub_eq : (H : Set G) = (addCharKer ρ : Set G) :=
          Set.eq_of_subset_of_ncard_le hle (by
            simpa [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card'] using hcard_eq.ge)
            (Set.toFinite _)
        exact (SetLike.coe_set_eq.mp hsub_eq).symm
    · rw [indexQHSPState_apply_eq_zero_of_not_mem_annihilator hf χ hmem,
        norm_zero, zero_pow two_ne_zero]

/-- **Witness for Table 1 row 4 (line 116)**: at prime `q = 5`, the transposition `swap 1 2` on
`ZMod 5` is not affine-compatible and does not collapse `indexQHSPState` to a single basis vector,
yet the Section 4 algorithm still recovers `H = ⊥` with probability `1`. -/
theorem indexQHSP_prime_five_nonAffine_witness :
    let f : ZMod 5 → ZMod 5 := Equiv.swap (1 : ZMod 5) 2
    HidesSubgroup f ⊥ ∧
      (⊥ : AddSubgroup (ZMod 5)).index = 5 ∧
      ¬ IsAffineBijection (Equiv.swap (1 : ZMod 5) 2) ∧
      (∀ (c : ℂ) (ρ : AddChar (ZMod 5) ℂ),
        indexQHSPState f ZMod.stdAddChar ≠ c • ket ρ) ∧
      measureProb (indexQHSPState f ZMod.stdAddChar) (kerEqSet (⊥ : AddSubgroup (ZMod 5))) = 1 := by
  intro f
  have hf : HidesSubgroup f ⊥ := by
    rw [hidesSubgroup_iff]
    intro g₁ g₂
    simp [f, sub_eq_zero]
  have hidx : (⊥ : AddSubgroup (ZMod 5)).index = 5 := by
    rw [AddSubgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card]
  have hnot_aff : ¬ IsAffineBijection (Equiv.swap (1 : ZMod 5) 2) := by
    rintro ⟨α, β, h⟩
    have h0 : (0 : ZMod 5) = β := by
      have h0' := h 0
      have hsw : Equiv.swap (1 : ZMod 5) 2 0 = 0 := by decide
      simpa [hsw] using h0'
    have h1 : (2 : ZMod 5) = (α : ZMod 5) + β := by simpa using h 1
    have h2 : (1 : ZMod 5) = (α : ZMod 5) * 2 + β := by simpa using h 2
    subst h0
    simp only [add_zero] at h1 h2
    rw [← h1] at h2
    revert h2; decide
  have hprob : measureProb (indexQHSPState f ZMod.stdAddChar)
      (kerEqSet (⊥ : AddSubgroup (ZMod 5))) = 1 :=
    indexQHSP_identification_of_prime (by decide : Nat.Prime 5) (ZMod.card 5) hf (Or.inr hidx)
      (fun h0 ↦ by
        have := ZMod.injective_stdAddChar (N := 5)
          ((DFunLike.congr_fun h0 (1 : ZMod 5)).trans ZMod.stdAddChar.map_zero_eq_one.symm)
        revert this; decide)
  have hno_single : ∀ (c : ℂ) (ρ : AddChar (ZMod 5) ℂ),
      indexQHSPState f ZMod.stdAddChar ≠ c • ket ρ := by
    intro c ρ hst
    have hker : addCharKer ρ = ⊥ := by
      have hnorm : ‖c‖ = 1 := by
        have h := norm_indexQHSPState f ZMod.stdAddChar
        rw [hst, norm_smul, norm_ket, mul_one] at h
        exact h
      by_contra hne
      have h0 : measureProb (indexQHSPState f ZMod.stdAddChar)
          (kerEqSet (⊥ : AddSubgroup (ZMod 5))) = 0 := by
        rw [hst, measureProb_smul, hnorm, one_pow, one_mul, measureProb_ket, ite_eq_right]
        rwa [mem_kerEqSet_iff]
      linarith
    have haff_comp :
        IsAffineCompatibleLabeling f (⊥ : AddSubgroup (ZMod 5)) (Equiv.refl (ZMod 5)) :=
      ((indexQHSP_single_basis_iff (by decide : 1 < 5) hf hidx (ZMod.card 5)
        (Equiv.refl (ZMod 5)) ZMod.stdAddChar).mp ⟨c, ρ, hker, hst⟩).2.2
    obtain ⟨e₀, σ, hcompat, ⟨α, β, hσ⟩, he⟩ := haff_comp
    rcases hcompat with ⟨h1, _⟩ | ⟨_, φ, hφ⟩
    · omega
    · let φG : AddAut (ZMod 5) :=
        (QuotientAddGroup.quotientBot (G := ZMod 5)).symm.trans φ
      have hφG : ∀ g : ZMod 5, e₀ (f g) = φG g := fun g ↦ hφ g
      let α₀ : (ZMod 5)ˣ := (zmod_addAut_isUnit φG).unit
      apply hnot_aff
      refine ⟨α * α₀, β, fun g ↦ ?_⟩
      have hg := he (f g)
      simp only [Equiv.refl_apply, hσ, hφG] at hg
      rw [zmod_addAut_apply φG g] at hg
      simpa [f, α₀, Units.val_mul, mul_assoc] using hg
  exact ⟨hf, hidx, hnot_aff, hno_single, hprob⟩

/-- **Failure of general 1-query identification for every composite `q`** (confirming Table 1 row 4
for all composite `q ≥ 4`): for every composite `q > 1`, swapping `0` and `1` on `ZMod q` yields
an index-`q` HSP instance on which the Section 4 algorithm fails to recover `H = ⊥` with strictly
positive probability. -/
theorem indexQHSP_exists_failure_of_composite {q : ℕ} [NeZero q] (hq : 1 < q)
    (hcomp : ¬ Nat.Prime q) :
    let f : ZMod q → ZMod q := Equiv.swap (0 : ZMod q) 1
    HidesSubgroup f ⊥ ∧
      (⊥ : AddSubgroup (ZMod q)).index = q ∧
      measureProb (indexQHSPState f ZMod.stdAddChar) (kerEqSet (⊥ : AddSubgroup (ZMod q))) < 1 := by
  classical
  have : Fact (1 < q) := ⟨hq⟩
  intro f
  have hf : HidesSubgroup f ⊥ := by
    rw [hidesSubgroup_iff]
    intro g₁ g₂
    simp [f, sub_eq_zero]
  have hidx : (⊥ : AddSubgroup (ZMod q)).index = q := by
    rw [AddSubgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨hf, hidx, ?_⟩
  obtain ⟨a, ha_dvd, ha1, haq⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hcomp
  obtain ⟨b, hqab⟩ := ha_dvd
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by
    by_contra h
    have hb1 : b = 0 ∨ b = 1 := by omega
    rcases hb1 with rfl | rfl <;> omega
  have hb_lt : b < q := by nlinarith
  have ha_lt : a < q := by nlinarith
  have ha1_lt : a + 1 < q := by nlinarith
  let ρa : AddChar (ZMod q) ℂ := ZMod.stdAddChar.mulShift (a : ZMod q)
  have hker_ne : addCharKer ρa ≠ ⊥ := by
    intro hbot
    have hb_mem : (b : ZMod q) ∈ addCharKer ρa := by
      rw [mem_addCharKer_iff]
      simp only [ρa, AddChar.mulShift_apply, ← Nat.cast_mul, ← hqab, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    rw [hbot, AddSubgroup.mem_bot] at hb_mem
    have hval := congrArg ZMod.val hb_mem
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt, ZMod.val_zero] at hval
    omega
  have hamp_ne : (indexQHSPState f ZMod.stdAddChar).ofLp ρa ≠ 0 := by
    rw [indexQHSPState_apply]
    have hq_ne : (Fintype.card (ZMod q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine mul_ne_zero (inv_ne_zero hq_ne) ?_
    have hsum0 : ∑ g : ZMod q, ZMod.stdAddChar g * ρa g = 0 := by
      have hchar : (fun g : ZMod q ↦ ZMod.stdAddChar g * ρa g) =
          (ZMod.stdAddChar.mulShift ((1 + a : ℕ) : ZMod q) : ZMod q → ℂ) := by
        funext g
        simp only [ρa, AddChar.mulShift_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          AddChar.map_add_eq_mul]
      rw [hchar, AddChar.sum_eq_zero_iff_ne_zero]
      intro h0
      have h1 := DFunLike.congr_fun h0 (1 : ZMod q)
      simp only [AddChar.mulShift_apply, mul_one, AddChar.zero_apply] at h1
      have hzero : ((1 + a : ℕ) : ZMod q) = 0 :=
        ZMod.injective_stdAddChar (h1.trans ZMod.stdAddChar.map_zero_eq_one.symm)
      have hval := congrArg ZMod.val hzero
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
      omega
    have hdiff : ∑ g : ZMod q, ZMod.stdAddChar (f g) * ρa g -
        ∑ g : ZMod q, ZMod.stdAddChar g * ρa g =
        (ZMod.stdAddChar (1 : ZMod q) - 1) * (1 - ρa 1) := by
      rw [← Finset.sum_sub_distrib]
      have hne01 : (0 : ZMod q) ≠ 1 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_one] at hv
        omega
      have hpair : ∑ g : ZMod q, (ZMod.stdAddChar (f g) * ρa g - ZMod.stdAddChar g * ρa g) =
          ∑ g ∈ ({0, 1} : Finset (ZMod q)),
            (ZMod.stdAddChar (f g) * ρa g - ZMod.stdAddChar g * ρa g) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
        have hg0 : g ≠ 0 := fun h ↦ hg (by simp [h])
        have hg1 : g ≠ 1 := fun h ↦ hg (by simp [h])
        have hfg : f g = g := Equiv.swap_apply_of_ne_of_ne hg0 hg1
        rw [hfg, sub_self]
      rw [hpair, Finset.sum_pair hne01]
      simp only [f, Equiv.swap_apply_left, Equiv.swap_apply_right, AddChar.map_zero_eq_one]
      ring
    rw [hsum0, sub_zero] at hdiff
    rw [hdiff]
    have h1ne : ZMod.stdAddChar (1 : ZMod q) ≠ 1 := by
      intro h
      have hv := congrArg ZMod.val
        (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
      rw [ZMod.val_one, ZMod.val_zero] at hv
      omega
    have hane : ρa (1 : ZMod q) ≠ 1 := by
      intro h
      simp only [ρa, AddChar.mulShift_apply, mul_one] at h
      have hv := congrArg ZMod.val
        (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, ZMod.val_zero] at hv
      omega
    exact mul_ne_zero (sub_ne_zero.mpr h1ne) (sub_ne_zero.mpr hane.symm)
  have hcompl := measureProb_compl (indexQHSPState f ZMod.stdAddChar)
    (kerEqSet (⊥ : AddSubgroup (ZMod q)))
  rw [norm_indexQHSPState, one_pow] at hcompl
  have hpos : 0 < measureProb (indexQHSPState f ZMod.stdAddChar)
      (kerEqSet (⊥ : AddSubgroup (ZMod q)))ᶜ := by
    have hmem : ρa ∈ (kerEqSet (⊥ : AddSubgroup (ZMod q)))ᶜ := by
      rw [Finset.mem_compl, mem_kerEqSet_iff]
      exact hker_ne
    have hsingle := measureProb_mono (indexQHSPState f ZMod.stdAddChar)
      (Finset.singleton_subset_iff.mpr hmem)
    have hle : ‖(indexQHSPState f ZMod.stdAddChar).ofLp ρa‖ ^ 2 ≤
        measureProb (indexQHSPState f ZMod.stdAddChar)
          (kerEqSet (⊥ : AddSubgroup (ZMod q)))ᶜ := by
      simpa [measureProb] using hsingle
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hamp_ne)) hle
  linarith

/-- If `G ⧸ H` is not cyclic, no character `ρ ∈ Ĝ` satisfies `ker ρ = H`, so the Section 4
algorithm recovers `H` with probability `0`. -/
theorem indexQHSP_prob_zero_of_not_isAddCyclic {f : G → X} {H : AddSubgroup G}
    (hnc : ¬ IsAddCyclic (G ⧸ H)) (χ : AddChar X ℂ) :
    measureProb (indexQHSPState f χ) (kerEqSet H) = 0 := by
  have hempty : kerEqSet H = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    have hker : addCharKer ρ = H := (mem_kerEqSet_iff H ρ).mp hρ
    have hmem : ρ ∈ annihilator H := (mem_annihilator_iff_le_ker H ρ).mpr hker.ge
    have hinj := (addCharKer_eq_iff_injective_quotient H ⟨ρ, hmem⟩).mp hker
    exact hnc ((exists_injective_addChar_iff_isAddCyclic (G ⧸ H)).mp ⟨_, hinj⟩)
  rw [hempty, measureProb, Finset.sum_empty]

end PrimeCompositeDichotomy

section ShorKitaevComparison

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Single-sample Shor–Kitaev exact-recovery probability (cyclic case)** (Section 4, lines
397–399, Table 1 row 6): when `[G : H] = q` and `G ⧸ H` is cyclic, a single Shor–Kitaev sample
satisfies `ker ρ = H` with probability exactly `φ(q) / q`. -/
theorem sk_singleSample_successProb_of_isAddCyclic {H : AddSubgroup G} {q : ℕ}
    (hidx : H.index = q) (hcyc : IsAddCyclic (G ⧸ H)) (a : G) :
    measureProb (qftEquiv G (skCosetState H a)) (kerEqSet H) =
      (Nat.totient q : ℝ) / (q : ℝ) := by
  rw [measureProb_skAfterQFT, hidx]
  congr 1
  have hcardQ : Nat.card (G ⧸ H) = q := by rw [← AddSubgroup.index, hidx]
  have hcount : Nat.card {ρ : AddChar G ℂ // ρ ∈ kerEqSet H ∧ ρ ∈ annihilator H} =
      Nat.totient q := by
    rw [← hcardQ, ← natCard_injective_addChar_of_isAddCyclic (G ⧸ H)]
    refine Nat.card_congr
      { toFun := fun ρ ↦
          ⟨annihilatorAddEquivQuotient H ⟨ρ.1, ρ.2.2⟩,
            (addCharKer_eq_iff_injective_quotient H ⟨ρ.1, ρ.2.2⟩).mp
              ((mem_kerEqSet_iff H ρ.1).mp ρ.2.1)⟩
        invFun := fun ψ ↦
          let ρ := (annihilatorAddEquivQuotient H).symm ψ.1
          ⟨ρ.1, (mem_kerEqSet_iff H ρ.1).mpr
            ((addCharKer_eq_iff_injective_quotient H ρ).mpr (by simpa [ρ] using ψ.2)), ρ.2⟩
        left_inv := fun ρ ↦ Subtype.ext (by
          change ((annihilatorAddEquivQuotient H).symm
            (annihilatorAddEquivQuotient H ⟨ρ.1, ρ.2.2⟩)).1 = ρ.1
          rw [AddEquiv.symm_apply_apply])
        right_inv := fun ψ ↦ Subtype.ext (by
          change annihilatorAddEquivQuotient H ((annihilatorAddEquivQuotient H).symm ψ.1) = ψ.1
          rw [AddEquiv.apply_symm_apply]) }
  exact_mod_cast hcount

/-- For prime `q` and `[G : H] = q`, single-sample Shor–Kitaev succeeds with probability
`1 - 1 / q` (Section 4, line 399). -/
theorem sk_singleSample_successProb_of_prime {H : AddSubgroup G} {q : ℕ}
    (hq : Nat.Prime q) (hidx : H.index = q) (a : G) :
    measureProb (qftEquiv G (skCosetState H a)) (kerEqSet H) = 1 - 1 / (q : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hcardQ : Nat.card (G ⧸ H) = q := by rw [← AddSubgroup.index, hidx]
  have hcyc : IsAddCyclic (G ⧸ H) := isAddCyclic_of_prime_card hcardQ
  rw [sk_singleSample_successProb_of_isAddCyclic hidx hcyc a, Nat.totient_prime hq,
    Nat.cast_sub hq.one_lt.le, Nat.cast_one, sub_div,
    div_self (Nat.cast_ne_zero.mpr hq.ne_zero)]

/-- **Single-sample Shor–Kitaev exact-recovery probability (non-cyclic case)** (Section 4, line
399): when `G ⧸ H` is not cyclic, a single Shor–Kitaev sample succeeds with probability `0`. -/
theorem sk_singleSample_successProb_of_not_isAddCyclic {H : AddSubgroup G}
    (hnc : ¬ IsAddCyclic (G ⧸ H)) (a : G) :
    measureProb (qftEquiv G (skCosetState H a)) (kerEqSet H) = 0 := by
  have hempty : kerEqSet H = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    have hker : addCharKer ρ = H := (mem_kerEqSet_iff H ρ).mp hρ
    have hmem : ρ ∈ annihilator H := (mem_annihilator_iff_le_ker H ρ).mpr hker.ge
    have hinj := (addCharKer_eq_iff_injective_quotient H ⟨ρ, hmem⟩).mp hker
    exact hnc ((exists_injective_addChar_iff_isAddCyclic (G ⧸ H)).mp ⟨_, hinj⟩)
  rw [hempty, measureProb, Finset.sum_empty]

/-- In Shor–Kitaev, the trivial character `ρ₀` is always sampled with probability `1 / [G : H] > 0`
(Section 4, line 398). -/
theorem sk_singleSample_trivial_prob (H : AddSubgroup G) (a : G) :
    measureProb (qftEquiv G (skCosetState H a)) {0} = (H.index : ℝ)⁻¹ ∧
      0 < (H.index : ℝ)⁻¹ := by
  have hpos : 0 < H.index := by
    rw [AddSubgroup.index]
    exact Nat.card_pos
  exact ⟨measureProb_skAfterQFT_singleton_of_mem a (annihilator H).zero_mem,
    inv_pos.mpr (Nat.cast_pos.mpr hpos)⟩

end ShorKitaevComparison

section IndexTwoAndKlein

variable {G X : Type*} [AddCommGroup G] [Fintype G]

/-- The defining character `ρ_H` of a subgroup `H ≤ G` of index `1` or `2` (Section 4.1, Eq. 26):
`ρ_H(g) = 1` if `g ∈ H` and `ρ_H(g) = -1` if `g ∉ H`. -/
noncomputable def indexTwoChar (H : AddSubgroup G) (hidx : H.index = 1 ∨ H.index = 2) :
    AddChar G ℂ where
  toFun g := by
    classical
    exact if g ∈ H then 1 else -1
  map_zero_eq_one' := by
    classical
    simp
  map_add_eq_mul' a b := by
    classical
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
    · simp [ha, hb, H.add_mem ha hb]
    · have hab : a + b ∉ H := fun h ↦ hb (by simpa using H.sub_mem h ha)
      simp [ha, hb, hab]
    · have hab : a + b ∉ H := fun h ↦ ha (by simpa using H.sub_mem h hb)
      simp [ha, hb, hab]
    · have hidx2 : H.index = 2 := by
        refine hidx.resolve_left fun h1 ↦ ha (AddSubgroup.index_eq_one.mp h1 ▸ trivial)
      have hcard : Fintype.card (G ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index, hidx2]
      have hne0a : (QuotientAddGroup.mk a : G ⧸ H) ≠ 0 :=
        fun h ↦ ha ((QuotientAddGroup.eq_zero_iff a).mp h)
      have hne0negb : (QuotientAddGroup.mk (-b) : G ⧸ H) ≠ 0 :=
        fun h ↦ hb (H.neg_mem_iff.mp ((QuotientAddGroup.eq_zero_iff (-b)).mp h))
      have heq_coset : (QuotientAddGroup.mk a : G ⧸ H) = QuotientAddGroup.mk (-b) := by
        by_contra hne
        have h3 : 3 ≤ Fintype.card (G ⧸ H) := by
          let s : Finset (G ⧸ H) :=
            insert (0 : G ⧸ H)
              (insert (QuotientAddGroup.mk a : G ⧸ H) ({QuotientAddGroup.mk (-b)} : Finset (G ⧸ H)))
          have hmem1 : (0 : G ⧸ H) ∉ insert (QuotientAddGroup.mk a : G ⧸ H)
              ({QuotientAddGroup.mk (-b)} : Finset (G ⧸ H)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne0a.symm, hne0negb.symm⟩
          have hmem2 : (QuotientAddGroup.mk a : G ⧸ H) ∉
              ({QuotientAddGroup.mk (-b)} : Finset (G ⧸ H)) := by
            simpa only [Finset.mem_singleton] using hne
          have hsc : s.card = 3 := by
            simp only [s, Finset.card_insert_of_notMem hmem1, Finset.card_insert_of_notMem hmem2,
              Finset.card_singleton]
          exact hsc ▸ Finset.card_le_univ s
        omega
      have hab : a + b ∈ H := by
        have hmem := QuotientAddGroup.eq.mp heq_coset
        have := H.neg_mem hmem
        simpa [add_comm] using this
      simp [ha, hb, hab]

/-- Evaluation of `indexTwoChar H` on `g ∈ H`. -/
theorem indexTwoChar_apply_of_mem {H : AddSubgroup G} (hidx : H.index = 1 ∨ H.index = 2)
    {g : G} (hg : g ∈ H) :
    indexTwoChar H hidx g = 1 := by
  classical
  change (if g ∈ H then (1 : ℂ) else -1) = 1
  rw [ite_eq_left hg]

/-- Evaluation of `indexTwoChar H` on `g ∉ H`. -/
theorem indexTwoChar_apply_of_notMem {H : AddSubgroup G} (hidx : H.index = 1 ∨ H.index = 2)
    {g : G} (hg : g ∉ H) :
    indexTwoChar H hidx g = -1 := by
  classical
  change (if g ∈ H then (1 : ℂ) else -1) = -1
  rw [ite_eq_right hg]

/-- `indexTwoChar H` has kernel `H`. -/
theorem addCharKer_indexTwoChar (H : AddSubgroup G) (hidx : H.index = 1 ∨ H.index = 2) :
    addCharKer (indexTwoChar H hidx) = H := by
  ext g
  rw [mem_addCharKer_iff]
  by_cases hg : g ∈ H
  · simp [indexTwoChar_apply_of_mem hidx hg, hg]
  · rw [indexTwoChar_apply_of_notMem hidx hg]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hg⟩

/-- `indexTwoChar H` is real-valued (`±1`), so it equals its own inverse character. -/
theorem neg_indexTwoChar (H : AddSubgroup G) (hidx : H.index = 1 ∨ H.index = 2) :
    -(indexTwoChar H hidx) = indexTwoChar H hidx := by
  ext g
  rw [AddChar.neg_apply]
  by_cases hg : g ∈ H
  · rw [indexTwoChar_apply_of_mem hidx (H.neg_mem hg), indexTwoChar_apply_of_mem hidx hg]
  · have hng : -g ∉ H := fun h ↦ hg (H.neg_mem_iff.mp h)
    rw [indexTwoChar_apply_of_notMem hidx hng, indexTwoChar_apply_of_notMem hidx hg]

/-- **Eq. (26)**: for `q = 2`, any 2-element abelian group `X`, any
nontrivial `χ ∈ X̂`, and any `f : G → X` hiding `H` with `[G : H] ∈ {1, 2}`, we have
`χ(f(g)) = ± ρ_H(g)` for all `g ∈ G`. -/
theorem indexTwo_chi_comp_f [AddCommGroup X] [Fintype X] (hX : Fintype.card X = 2)
    {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H)
    (hidx : H.index = 1 ∨ H.index = 2) {χ : AddChar X ℂ} (hχ : χ ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ g : G, χ (f g) = s * indexTwoChar H hidx g := by
  classical
  have hχ_pm : ∀ x : X, χ x = 1 ∨ χ x = -1 := by
    intro x
    have h2 : χ x ^ 2 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, ← hX, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
    exact sq_eq_one_iff.mp h2
  have hχ_inj : Function.Injective χ := by
    rw [AddChar.injective_iff]
    intro x hx
    by_contra hx0
    have hall : ∀ y : X, y = 0 ∨ y = x := by
      intro y
      by_contra hy
      push Not at hy
      have h3 : 3 ≤ Fintype.card X := by
        let s : Finset X := insert (0 : X) (insert x {y})
        have hmem1 : (0 : X) ∉ insert x ({y} : Finset X) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hx0, Ne.symm hy.1⟩
        have hmem2 : x ∉ ({y} : Finset X) := by
          simpa only [Finset.mem_singleton] using Ne.symm hy.2
        have hsc : s.card = 3 := by
          simp only [s, Finset.card_insert_of_notMem hmem1, Finset.card_insert_of_notMem hmem2,
            Finset.card_singleton]
        exact hsc ▸ Finset.card_le_univ s
      omega
    apply hχ
    ext y
    rcases hall y with rfl | rfl
    · exact χ.map_zero_eq_one
    · exact hx
  refine ⟨χ (f 0), hχ_pm (f 0), fun g ↦ ?_⟩
  by_cases hg : g ∈ H
  · rw [indexTwoChar_apply_of_mem hidx hg, mul_one]
    have hfg : f g = f 0 := ((hidesSubgroup_iff f H).mp hf g 0).mpr (by simpa using hg)
    rw [hfg]
  · rw [indexTwoChar_apply_of_notMem hidx hg, mul_neg_one]
    have hne : f g ≠ f 0 := fun h ↦ hg (by simpa using ((hidesSubgroup_iff f H).mp hf g 0).mp h)
    have hχne : χ (f g) ≠ χ (f 0) := fun h ↦ hne (hχ_inj h)
    rcases hχ_pm (f g) with h1 | h1 <;> rcases hχ_pm (f 0) with h0 | h0 <;> simp_all

/-- **Section 4.1 (`q = 2`) final state and exact 1-query recovery**:
`indexQHSPState f χ = ± |ρ_H⟩`, so measuring yields `ρ_H` with probability `1` and `ker ρ_H = H`. -/
theorem indexTwo_final_state [AddCommGroup X] [Fintype X] (hX : Fintype.card X = 2)
    {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H)
    (hidx : H.index = 1 ∨ H.index = 2) {χ : AddChar X ℂ} (hχ : χ ≠ 0) :
    (∃ s : ℂ, (s = 1 ∨ s = -1) ∧ indexQHSPState f χ = s • ket (indexTwoChar H hidx)) ∧
      measureProb (indexQHSPState f χ) {indexTwoChar H hidx} = 1 ∧
      addCharKer (indexTwoChar H hidx) = H := by
  obtain ⟨s, hs, hmul⟩ := indexTwo_chi_comp_f hX hf hidx hχ
  have hst : indexQHSPState f χ = s • ket (indexTwoChar H hidx) := by
    have h := (indexQHSPState_eq_smul_ket_neg_iff f χ s (indexTwoChar H hidx)).mpr hmul
    rwa [neg_indexTwoChar] at h
  refine ⟨⟨s, hs, hst⟩, ?_, addCharKer_indexTwoChar H hidx⟩
  rw [hst, measureProb_smul, measureProb_ket, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  rcases hs with rfl | rfl <;> simp

/-! ### Klein four-group refinement of Deutsch–Jozsa (`n = 2`, Eq. 27) and `n = 3` obstacle -/

/-- Constant-`0` function on the Klein four-group `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinF0 : ZMod 2 × ZMod 2 → ZMod 2 := fun _ ↦ 0

/-- Constant-`1` function on the Klein four-group `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinF1 : ZMod 2 × ZMod 2 → ZMod 2 := fun _ ↦ 1

/-- Left-bit projection on `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinLeft : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.1

/-- Negated left-bit projection `nleft` on `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinNLeft : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.1 + 1

/-- Right-bit projection on `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinRight : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.2

/-- Negated right-bit projection `nright` on `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinNRight : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.2 + 1

/-- Exclusive-OR function `xor` on `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinXor : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.1 + p.2

/-- Negated exclusive-OR function `nxor` on `ZMod 2 × ZMod 2` (Eq. 27). -/
def kleinNXor : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.1 + p.2 + 1

/-- **Klein four-group partition (Section 4.1, Eq. 27 `\label{Klein_partition}`)**:
a function `f : ZMod 2 × ZMod 2 → ZMod 2` is constant or balanced if and only if it belongs to one
of the four pairs `{f_0, f_1}`, `{left, nleft}`, `{right, nright}`, `{xor, nxor}`, which hide the
four index-`1`/index-`2` subgroups `⊤`, `⟨(0, 1)⟩`, `⟨(1, 0)⟩`, `⟨(1, 1)⟩` respectively. -/
theorem klein_admissible_partition (f : ZMod 2 × ZMod 2 → ZMod 2) :
    (IsConstFun f ∨ IsBalancedFun f) ↔
      (f = kleinF0 ∨ f = kleinF1) ∨
      (f = kleinLeft ∨ f = kleinNLeft) ∨
      (f = kleinRight ∨ f = kleinNRight) ∨
      (f = kleinXor ∨ f = kleinNXor) := by
  have hbal_iff : IsBalancedFun f ↔
      #{p : ZMod 2 × ZMod 2 | f p = 0} = #{p : ZMod 2 × ZMod 2 | f p = 1} := by
    rw [isBalancedFun_iff]
    have hcard : ∀ b : ZMod 2,
        Nat.card {p : ZMod 2 × ZMod 2 // f p = b} = #{p : ZMod 2 × ZMod 2 | f p = b} := by
      intro b; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    constructor
    · intro hb; rw [← hcard 0, ← hcard 1]; exact hb 0 1
    · intro h b₁ b₂
      rw [hcard b₁, hcard b₂]
      fin_cases b₁ <;> fin_cases b₂
      · rfl
      · exact h
      · exact h.symm
      · rfl
  rw [isConstFun_iff, hbal_iff]
  have hfun : f = fun p : ZMod 2 × ZMod 2 ↦
      if p = (0, 0) then f (0, 0)
      else if p = (0, 1) then f (0, 1)
      else if p = (1, 0) then f (1, 0)
      else f (1, 1) := by
    funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  generalize h00 : f (0, 0) = v00 at hfun
  generalize h01 : f (0, 1) = v01 at hfun
  generalize h10 : f (1, 0) = v10 at hfun
  generalize h11 : f (1, 1) = v11 at hfun
  subst hfun
  fin_cases v00 <;> fin_cases v01 <;> fin_cases v10 <;> fin_cases v11 <;>
    simp only [kleinF0, kleinF1, kleinLeft, kleinNLeft, kleinRight, kleinNRight,
      kleinXor, kleinNXor, funext_iff, Prod.forall] <;> decide

/-- Each of the four pairs in the Klein four-group partition (Eq. 27) hides its corresponding
subgroup `⊤`, `⟨(0, 1)⟩`, `⟨(1, 0)⟩`, or `⟨(1, 1)⟩`. -/
theorem klein_partition_hides :
    (HidesSubgroup kleinF0 ⊤ ∧ HidesSubgroup kleinF1 ⊤) ∧
    (HidesSubgroup kleinLeft (AddSubgroup.zmultiples ((0, 1) : ZMod 2 × ZMod 2)) ∧
      HidesSubgroup kleinNLeft (AddSubgroup.zmultiples ((0, 1) : ZMod 2 × ZMod 2))) ∧
    (HidesSubgroup kleinRight (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 2)) ∧
      HidesSubgroup kleinNRight (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 2))) ∧
    (HidesSubgroup kleinXor (AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2)) ∧
      HidesSubgroup kleinNXor (AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2))) := by
  have hzmul : ∀ (g x : ZMod 2 × ZMod 2),
      x ∈ AddSubgroup.zmultiples g ↔ x = 0 ∨ x = g := by
    intro g x
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : ∀ a : ZMod 2, (2 : ℤ) • a = 0 := by decide
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left
        ext
        · change (k + k) • g.1 = 0
          rw [← two_mul, mul_comm, mul_zsmul, h2 g.1, zsmul_zero]
        · change (k + k) • g.2 = 0
          rw [← two_mul, mul_comm, mul_zsmul, h2 g.2, zsmul_zero]
      · right
        ext
        · change (2 * k + 1) • g.1 = g.1
          rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, h2 g.1, zsmul_zero, zero_add]
        · change (2 * k + 1) • g.2 = g.2
          rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, h2 g.2, zsmul_zero, zero_add]
    · rintro (rfl | rfl)
      · exact AddSubgroup.zero_mem _
      · exact AddSubgroup.mem_zmultiples x
  simp only [hidesSubgroup_iff, hzmul, AddSubgroup.mem_top,
    kleinF0, kleinF1, kleinLeft, kleinNLeft, kleinRight, kleinNRight, kleinXor, kleinNXor]
  refine ⟨⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, ?_, ?_, ?_⟩
  · constructor <;> intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ <;>
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide
  · constructor <;> intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ <;>
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide
  · constructor <;> intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ <;>
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide

/-- The 4-element subset `{000, 001, 010, 100} ⊆ (ZMod 2)^3` (Section 4.1, line 420). -/
def cubeBadSet : Finset (Fin 3 → ZMod 2) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}

/-- **Obstacle for `n > 2` (Section 4.1, line 420)**: `cubeBadSet` has size `4 = 2^3 / 2`, contains
`0`, and is not a subgroup of `(ZMod 2)^3`; consequently, its indicator function is balanced yet
hides no subgroup of `(ZMod 2)^3`. -/
theorem cubeBadSet_not_hides :
    cubeBadSet.card = 4 ∧
      (0 : Fin 3 → ZMod 2) ∈ cubeBadSet ∧
      (¬ ∃ H : AddSubgroup (Fin 3 → ZMod 2), ∀ x, x ∈ H ↔ x ∈ cubeBadSet) ∧
      let f : (Fin 3 → ZMod 2) → ZMod 2 := fun x ↦ if x ∈ cubeBadSet then 0 else 1
      IsBalancedFun f ∧ ¬ ∃ H : AddSubgroup (Fin 3 → ZMod 2), HidesSubgroup f H := by
  have hcard : cubeBadSet.card = 4 := by decide
  have h0 : (0 : Fin 3 → ZMod 2) ∈ cubeBadSet := by
    have h0eq : (0 : Fin 3 → ZMod 2) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
    rw [h0eq]
    decide
  have hnot_sub : ¬ ∃ H : AddSubgroup (Fin 3 → ZMod 2), ∀ x, x ∈ H ↔ x ∈ cubeBadSet := by
    rintro ⟨H, hH⟩
    have h1 : (![0, 0, 1] : Fin 3 → ZMod 2) ∈ H := (hH _).mpr (by decide)
    have h2 : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ H := (hH _).mpr (by decide)
    have hsum : (![0, 0, 1] + ![0, 1, 0] : Fin 3 → ZMod 2) ∈ cubeBadSet :=
      (hH _).mp (H.add_mem h1 h2)
    revert hsum; decide
  refine ⟨hcard, h0, hnot_sub, ?_, ?_⟩
  · rw [isBalancedFun_iff]
    intro b₁ b₂
    have hcard_eq : ∀ b : ZMod 2,
        Nat.card {x : Fin 3 → ZMod 2 // (if x ∈ cubeBadSet then (0 : ZMod 2) else 1) = b} =
          #{x : Fin 3 → ZMod 2 | (if x ∈ cubeBadSet then (0 : ZMod 2) else 1) = b} := by
      intro b; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq b₁, hcard_eq b₂]
    fin_cases b₁ <;> fin_cases b₂ <;> decide
  · rintro ⟨H, hH⟩
    apply hnot_sub
    refine ⟨H, fun x ↦ ?_⟩
    have hfx := (hidesSubgroup_iff (fun y ↦ if y ∈ cubeBadSet then (0 : ZMod 2) else 1) H).mp hH x 0
    simp only [sub_zero, ite_eq_left h0] at hfx
    rw [← hfx]
    by_cases hx : x ∈ cubeBadSet <;> simp [hx]

end IndexTwoAndKlein

section IndexThree

/-- **Section 4.2 (`q = 3`)**: all `3! = 6` bijections on `ZMod 3` are affine (2 automorphisms
`x ↦ x` and `x ↦ 2x`, each shifted by `0, 1, 2`). -/
theorem zmod3_perm_isAffine (σ : Equiv.Perm (ZMod 3)) : IsAffineBijection σ := by
  classical
  have hcard := natCard_isAffineBijection 3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  have hall : #{τ : Equiv.Perm (ZMod 3) | IsAffineBijection τ} =
      (Finset.univ : Finset (Equiv.Perm (ZMod 3))).card := by
    rw [hcard, Finset.card_univ, Fintype.card_perm, ZMod.card]
    decide
  have hmem : σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod 3) ↦ IsAffineBijection τ) := by
    rw [Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hall.ge]
    exact Finset.mem_univ σ
  exact (Finset.mem_filter.mp hmem).2

/-- **Unconditional 1-query identification for `q = 3`** (Section 4.2): for any finite abelian `G`,
any subgroup `H ≤ G` of index `1` or `3`, any 3-element abelian group `X`, and any nontrivial
`χ ∈ X̂`, the Section 4 algorithm measures a single character `ρ ∈ Ĝ` with `ker ρ = H` with
probability `1`. -/
theorem indexThree_identification {G X : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup X] [Fintype X] (hX : Fintype.card X = 3)
    {f : G → X} {H : AddSubgroup G} (hf : HidesSubgroup f H)
    (hidx : H.index = 1 ∨ H.index = 3) {χ : AddChar X ℂ} (hχ : χ ≠ 0) :
    (∃ ρ : AddChar G ℂ, addCharKer ρ = H ∧ measureProb (indexQHSPState f χ) {ρ} = 1) ∧
      measureProb (indexQHSPState f χ) (kerEqSet H) = 1 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hXcyc : IsAddCyclic X := isAddCyclic_of_prime_card (by rw [Nat.card_eq_fintype_card, hX])
  let eX : X ≃+ ZMod 3 :=
    addEquivOfAddCyclicCardEq (by rw [Nat.card_eq_fintype_card, hX, Nat.card_zmod])
  let χ' : AddChar (ZMod 3) ℂ := χ.compAddMonoidHom eX.symm.toAddMonoidHom
  have hχ'_ne : χ' ≠ 0 := fun h0 ↦ hχ <| by
    ext x
    have := DFunLike.congr_fun h0 (eX x)
    simpa [χ'] using this
  have hχ'_inj : Function.Injective χ' := by
    rw [AddChar.injective_iff]
    intro x hx
    by_contra hx0
    apply hχ'_ne
    ext y
    have hyx : (y * x⁻¹).val • x = y := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hx0]
    rw [← hyx, AddChar.map_nsmul_eq_pow, hx, one_pow, AddChar.zero_apply]
  have he_aff : IsAffineCompatibleLabeling f H eX.toEquiv := by
    rcases hidx with h1 | h3
    · exact isAffineCompatibleLabeling_of_index_one hf h1 eX.toEquiv
    · obtain ⟨ι, hι, hfeq⟩ := (hidesSubgroup_factor_iff f H).mp hf
      have hcardQ : Nat.card (G ⧸ H) = 3 := by rw [← AddSubgroup.index, h3]
      have hcycQ : IsAddCyclic (G ⧸ H) := isAddCyclic_of_prime_card hcardQ
      have hbijι : Function.Bijective ι :=
        (Fintype.bijective_iff_injective_and_card ι).mpr
          ⟨hι, by rw [← Nat.card_eq_fintype_card, hcardQ, hX]⟩
      let eι : G ⧸ H ≃ X := Equiv.ofBijective ι hbijι
      let φ₀ : G ⧸ H ≃+ ZMod 3 :=
        addEquivOfAddCyclicCardEq (by rw [hcardQ, Nat.card_zmod])
      let e₀ : X ≃ ZMod 3 := eι.symm.trans φ₀.toEquiv
      have hcompat : IsCompatibleLabeling f H e₀ := Or.inr ⟨h3, φ₀, fun g ↦ by
        have h1 : eι.symm (f g) = QuotientAddGroup.mk g := by
          apply eι.injective
          simpa [eι] using hfeq g
        simp [e₀, h1]⟩
      exact ⟨e₀, e₀.symm.trans eX.toEquiv, hcompat, zmod3_perm_isAffine _, fun x ↦ by simp⟩
  have hstate_eq : indexQHSPState (eX.toEquiv ∘ f) χ' = indexQHSPState f χ := by
    ext ρ
    simp [indexQHSPState_apply, χ']
  simpa only [hstate_eq] using
    indexQHSP_identification_of_affineCompatible (by decide : 1 < 3) hf hidx hX he_aff hχ'_inj

end IndexThree

end Papers.arxiv_2510_10538
