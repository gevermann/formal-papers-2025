module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Papers.arxiv_2506_12341.CyclicTrivialBridge

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Cyclic Trivial Left Brace Cohomology Example and Group Cohomology Identification

Full formalization of the cyclic (`n = s = 1`) cohomology simplification examples for
$H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/d\mathbb{Z})$ with trivial right action $\Yleft = 0$:

- **Case (a)** ($c(A - \mathrm{Id}) = d\,\mathrm{Id}$): explicit second cohomology isomorphism
  $\overline{T}_\Phi : \ker(A - \mathrm{Id}) \oplus \ker(N(A)) / \mathrm{im}(A - \mathrm{Id})
  \simeq_+ \mathrm{Ho}^2_{\blackdiamond}(H, I)$, explicit evaluation on cocycle representatives,
  and canonical identification with $H^0(\mathbb{Z}/d\mathbb{Z}, I) \oplus
  H^1(\mathbb{Z}/d\mathbb{Z}, I)$ via Mathlib's `groupCohomology`.
- **Case (b)** ($A - \mathrm{Id} = cd\,\mathrm{Id}$): explicit second cohomology isomorphism
  $\overline{T}_\Phi : (\ker(cN(A)) / \mathrm{im}(d\,\mathrm{Id})) \oplus \ker(d\,\mathrm{Id})
  \simeq_+ \mathrm{Ho}^2_{\blackdiamond}(H, I)$, explicit evaluation on cocycle representatives,
  and the binomial expansion of $N(A) = \sum_{\ell=0}^{d-1} \binom{d}{\ell+1}(cd)^\ell \mathrm{Id}$.
- **$c = 0$ specialization remark**: reduction of both shear maps and cohomology isomorphisms to
  the identity shear and `cyclicTrivialCohomologyEquiv` when $d\,\mathrm{Id} = 0$ or
  $A = \mathrm{Id}$.
- **Non-vacuity witnesses**: explicit nontrivial instantiations of both Case (a) (with
  `groupCohomology`) and Case (b) on $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/2\mathbb{Z})$ and
  $I = \mathbb{Z}/4\mathbb{Z}$ with $A = -\mathrm{Id} \neq \mathrm{Id}$ and $c = 1 \neq 0$.

## Main declarations

- **Case (a) cohomology equivalence**: `cyclicCaseACohomologyH2Equiv`,
  `cyclicCaseACohomologyH2Equiv_def`, `cyclicCaseACohomologyH2Equiv_apply`.
- **Group cohomology identification**: `zmod_mem_zpowers_one`, `cyclicEndRep`,
  `cyclicEndRep_rho_apply`, `cyclicEndRep_rho_gen`, `cyclicEndRep_sub_one_eq`,
  `cyclicEndRep_norm_eq`, `kerSubOneEquivGroupCohomology0`,
  `kerNormQuotEquivGroupCohomology1`, `kerNormQuotEquivGroupCohomology1_mk`,
  `cyclicCaseACohomologyH2EquivGroupCohomology`.
- **Case (b) cohomology equivalence and binomial norm**: `cyclicCaseBCohomologyH2Equiv`,
  `cyclicCaseBCohomologyH2Equiv_def`, `cyclicCaseBCohomologyH2Equiv_apply`,
  `normEnd_eq_sum_choose_of_sub_one_eq_zsmul`.
- **$c = 0$ specialization**: `shearLeftAddEquiv_zero`, `shearRightAddEquiv_zero`,
  `caseA_zero_iff`, `caseB_zero_iff`, `cyclicCaseACohomologyH2Equiv_zero_apply`,
  `cyclicCaseBCohomologyH2Equiv_zero_apply`.
- **Non-vacuity witnesses**: `cyclicCaseA_nontrivial_witness`,
  `cyclicCaseB_nontrivial_witness`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Section 3.3,
Example `\label{ejemplo}` (lines 1523–1577):
- Case (a) and `\label{Phi barra1}` (lines 1532–1549): `cyclicCaseACohomologyH2Equiv`,
  `cyclicCaseACohomologyH2Equiv_apply`, `cyclicEndRep`, `kerSubOneEquivGroupCohomology0`,
  `kerNormQuotEquivGroupCohomology1`, `cyclicCaseACohomologyH2EquivGroupCohomology`.
- Case (b), and `\label{acqua1}` (lines 1553–1575):
  `cyclicCaseBCohomologyH2Equiv`, `cyclicCaseBCohomologyH2Equiv_apply`,
  `normEnd_eq_sum_choose_of_sub_one_eq_zsmul`.
- Remark on `c = 0` (line 1576): `shearLeftAddEquiv_zero`, `shearRightAddEquiv_zero`,
  `caseA_zero_iff`, `caseB_zero_iff`, `cyclicCaseACohomologyH2Equiv_zero_apply`,
  `cyclicCaseBCohomologyH2Equiv_zero_apply`.

## Formalization Notes

None.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2506_12341

/-! ### 1. Case (a) full cohomology isomorphism -/

section CaseACohomology

/-- Case (a) cohomology isomorphism `T̄_Φ = T̄ ∘ Φ̄` identifying
`ker(A - 1) × (ker(N(A)) / im(A - 1))` with `CohomologyH2Socle hAct` whenever
`c • (A - 1) = d • 1`. -/
noncomputable def cyclicCaseACohomologyH2Equiv {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End I)) :
    ((cyclicTrivialEnd hAct - 1 : AddMonoid.End I) : I →+ I).ker ×
      ((normEnd (cyclicTrivialEnd hAct) d : I →+ I).ker ⧸
        ((cyclicTrivialEnd hAct - 1 : AddMonoid.End I) : I →+ I).range.addSubgroupOf
          (normEnd (cyclicTrivialEnd hAct) d : I →+ I).ker) ≃+
      CohomologyH2Socle hAct :=
  (cyclicCohomCaseAAddEquiv (cyclicTrivialEnd hAct) d hc).trans
    (cyclicTrivialCohomologyEquiv hd hAct)

/-- Unfolding equation for `cyclicCaseACohomologyH2Equiv`. -/
theorem cyclicCaseACohomologyH2Equiv_def {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End I)) :
    cyclicCaseACohomologyH2Equiv hd hAct hc =
      (cyclicCohomCaseAAddEquiv (cyclicTrivialEnd hAct) d hc).trans
        (cyclicTrivialCohomologyEquiv hd hAct) := by
  rfl

private lemma mem_ker_T1_T2_caseA {d : ℕ} {I : Type*} [AddCommGroup I]
    {A : AddMonoid.End I} {c : ℤ} (hc : c • (A - 1) = d • (1 : AddMonoid.End I))
    (γ : ((A - 1 : AddMonoid.End I) : I →+ I).ker)
    (𝔣₀ : (normEnd A d : I →+ I).ker) :
    (γ.1 + c • 𝔣₀.1, 𝔣₀.1) ∈ (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker := by
  refine ⟨?_, 𝔣₀.2⟩
  change cyclicCohomT1 A d (γ.1 + c • 𝔣₀.1, 𝔣₀.1) = 0
  rw [← shearLeftAddEquiv_apply c γ.1 𝔣₀.1, cyclicCohomT1_shearLeftAddEquiv hc]
  have hγ : A γ.1 - γ.1 = 0 := γ.2
  change γ.1 - A γ.1 = 0
  exact neg_eq_zero.mp (by rw [← hγ]; abel)

/-- Explicit evaluation of `cyclicCaseACohomologyH2Equiv` on `(γ, [𝔣₀])`: it sends `(γ, [𝔣₀])`
to the cohomology class of `(α_{γ + c • 𝔣₀}, -f_{𝔣₀})`. -/
theorem cyclicCaseACohomologyH2Equiv_apply {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End I))
    (γ : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End I) : I →+ I).ker)
    (𝔣₀ : (normEnd (cyclicTrivialEnd hAct) d : I →+ I).ker) :
    ∃ hcoc, cyclicCaseACohomologyH2Equiv hd hAct hc (γ, QuotientAddGroup.mk 𝔣₀) =
      CohomologyH2.mk ⟨((cyclicStdSymmCocycle hd (γ.1 + c • 𝔣₀.1)).1,
        -cyclicTrivialF d (cyclicTrivialEnd hAct) 𝔣₀.1), hcoc⟩ := by
  have hmem := mem_ker_T1_T2_caseA hc γ 𝔣₀
  refine ⟨(cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct _ _).mpr hmem, ?_⟩
  rw [cyclicCaseACohomologyH2Equiv_def, AddEquiv.trans_apply,
    cyclicCohomCaseAAddEquiv_apply (cyclicTrivialEnd hAct) d hc γ 𝔣₀ hmem,
    cyclicTrivialCohomologyEquiv_mk]
  rfl

end CaseACohomology

/-! ### 2. Canonical `H⁰(ℤ/dℤ, I) ⊕ H¹(ℤ/dℤ, I)` identification via `groupCohomology` -/

section GroupCohomologyIdentification

private lemma end_pow_mod_eq {I : Type*} [AddCommGroup I] {A : AddMonoid.End I} {d : ℕ}
    (hAd : A ^ d = 1) (n : ℕ) : A ^ (n % d) = A ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hAd, one_pow, one_mul]

/-- The element `Multiplicative.ofAdd 1` generates `Multiplicative (ZMod d)`. -/
theorem zmod_mem_zpowers_one (d : ℕ) [NeZero d] (x : Multiplicative (ZMod d)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod d)) := by
  refine ⟨((Multiplicative.toAdd x).val : ℤ), ?_⟩
  dsimp only
  rw [zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
    ofAdd_toAdd]

/-- Canonical `ℤ`-representation of `Multiplicative (ZMod d)` on `I` sending the generator
`Multiplicative.ofAdd 1` to an endomorphism `A : AddMonoid.End I` satisfying `A ^ d = 1`. -/
@[expose] def cyclicEndRep (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) : Rep ℤ (Multiplicative (ZMod d)) :=
  Rep.of
    { toFun := fun g ↦ (A ^ (Multiplicative.toAdd g).val).toIntLinearMap
      map_one' := by
        ext x
        change (A ^ (0 : ZMod d).val) x = x
        rw [ZMod.val_zero, pow_zero, AddMonoid.End.one_apply]
      map_mul' := fun g₁ g₂ ↦ by
        ext x
        change (A ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val) x =
          (A ^ (Multiplicative.toAdd g₁).val) ((A ^ (Multiplicative.toAdd g₂).val) x)
        rw [ZMod.val_add, end_pow_mod_eq hAd, pow_add]
        rfl }

/-- Underlying action formula of `cyclicEndRep d A hAd`. -/
@[simp, grind =]
theorem cyclicEndRep_rho_apply (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) (g : Multiplicative (ZMod d)) (x : I) :
    (cyclicEndRep d A hAd).ρ g x = (A ^ (Multiplicative.toAdd g).val) x := rfl

/-- The generator `Multiplicative.ofAdd 1` acts on `cyclicEndRep d A hAd` as `A`. -/
theorem cyclicEndRep_rho_gen (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) (x : I) :
    (cyclicEndRep d A hAd).ρ (Multiplicative.ofAdd 1) x = A x := by
  rw [cyclicEndRep_rho_apply, toAdd_ofAdd]
  have hval : (1 : ZMod d).val = 1 % d := by
    rw [← Nat.cast_one, ZMod.val_natCast]
  rw [hval, end_pow_mod_eq hAd 1, pow_one]

/-- The representation endomorphism `applyAsHom (ofAdd 1) - 𝟙` on `cyclicEndRep d A hAd`
coincides as an additive homomorphism with `A - 1`. -/
theorem cyclicEndRep_sub_one_eq (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) :
    (Rep.applyAsHom (cyclicEndRep d A hAd) (Multiplicative.ofAdd 1) -
      𝟙 (cyclicEndRep d A hAd)).hom.toLinearMap.toAddMonoidHom =
        ((A - 1 : AddMonoid.End I) : I →+ I) := by
  apply AddMonoidHom.ext
  intro (x : I)
  change (A ^ (1 : ZMod d).val) x - x = A x - x
  have hval : (1 : ZMod d).val = 1 % d := by
    rw [← Nat.cast_one, ZMod.val_natCast]
  rw [hval, end_pow_mod_eq hAd 1, pow_one]

/-- The representation norm map of `cyclicEndRep d A hAd` coincides with `normEnd A d`. -/
theorem cyclicEndRep_norm_eq (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) :
    (cyclicEndRep d A hAd).norm.asHom.hom.toLinearMap.toAddMonoidHom = normEnd A d := by
  apply AddMonoidHom.ext
  intro (x : I)
  let x' : ↑(cyclicEndRep d A hAd) := x
  have hlhs : (cyclicEndRep d A hAd).norm.asHom.hom.toLinearMap.toAddMonoidHom x' =
      ∑ g : Multiplicative (ZMod d), (cyclicEndRep d A hAd).ρ g x' :=
    LinearMap.sum_apply Finset.univ (fun g ↦ (cyclicEndRep d A hAd).ρ g) x'
  refine hlhs.trans ?_
  change (∑ g : Multiplicative (ZMod d), (A ^ (Multiplicative.toAdd g).val) x) = normEnd A d x
  rw [normEnd_apply]
  let e : Multiplicative (ZMod d) ≃ Fin d :=
    { toFun := fun g ↦ ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩
      invFun := fun i ↦ Multiplicative.ofAdd (i : ZMod d)
      left_inv := fun g ↦ by
        apply Multiplicative.toAdd.injective
        simp
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  rw [Fintype.sum_equiv e _ (fun i : Fin d ↦ (A ^ (i : ℕ)) x)]
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ k) x) d]
  · intro g; rfl

private def moduleCatIsoToAddEquiv {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by
    change (e.hom ≫ e.inv) x = x
    rw [e.hom_inv_id]
    rfl
  right_inv x := by
    change (e.inv ≫ e.hom) x = x
    rw [e.inv_hom_id]
    rfl
  map_add' := map_add e.hom.hom

/-- Canonical additive equivalence `ker(A - 1) ≃+ H⁰(ℤ/dℤ, I)` for `A ^ d = 1`. -/
noncomputable def kerSubOneEquivGroupCohomology0 (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) :
    ((A - 1 : AddMonoid.End I) : I →+ I).ker ≃+
      groupCohomology (cyclicEndRep d A hAd) 0 :=
  let g : Multiplicative (ZMod d) := Multiplicative.ofAdd 1
  let hker : ∀ x : I, x ∈ ((A - 1 : AddMonoid.End I) : I →+ I).ker ↔
      x ∈ LinearMap.ker (Rep.applyAsHom (cyclicEndRep d A hAd) g -
        𝟙 (cyclicEndRep d A hAd)).hom.toLinearMap := fun x ↦ by
    change (A - 1 : AddMonoid.End I) x = 0 ↔
      (Rep.applyAsHom (cyclicEndRep d A hAd) g -
        𝟙 (cyclicEndRep d A hAd)).hom.toLinearMap.toAddMonoidHom x = 0
    rw [cyclicEndRep_sub_one_eq]
    rfl
  let eKer : ((A - 1 : AddMonoid.End I) : I →+ I).ker ≃+
      LinearMap.ker (Rep.applyAsHom (cyclicEndRep d A hAd) g -
        𝟙 (cyclicEndRep d A hAd)).hom.toLinearMap :=
    { toFun := fun x ↦ ⟨x.1, (hker x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hker x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  eKer.trans
    (moduleCatIsoToAddEquiv
      (Rep.FiniteCyclicGroup.groupCohomologyIso₀ (cyclicEndRep d A hAd) g
        (zmod_mem_zpowers_one d)).symm)

/-- Evaluation of `kerSubOneEquivGroupCohomology0` via Mathlib's `groupCohomologyIso₀`. -/
theorem kerSubOneEquivGroupCohomology0_apply (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1)
    (x : ((A - 1 : AddMonoid.End I) : I →+ I).ker)
    (hx : x.1 ∈ LinearMap.ker (Rep.applyAsHom (cyclicEndRep d A hAd) (Multiplicative.ofAdd 1) -
      𝟙 (cyclicEndRep d A hAd)).hom.toLinearMap) :
    kerSubOneEquivGroupCohomology0 d A hAd x =
      (Rep.FiniteCyclicGroup.groupCohomologyIso₀ (cyclicEndRep d A hAd)
        (Multiplicative.ofAdd 1) (zmod_mem_zpowers_one d)).inv ⟨x.1, hx⟩ := by
  rfl

/-- Canonical additive equivalence `ker(N(A)) / im(A - 1) ≃+ H¹(ℤ/dℤ, I)` for `A ^ d = 1`. -/
noncomputable def kerNormQuotEquivGroupCohomology1 (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) :
    ((normEnd A d : I →+ I).ker ⧸
      ((A - 1 : AddMonoid.End I) : I →+ I).range.addSubgroupOf
        (normEnd A d : I →+ I).ker) ≃+
      groupCohomology (cyclicEndRep d A hAd) 1 :=
  let g : Multiplicative (ZMod d) := Multiplicative.ofAdd 1
  let hg := zmod_mem_zpowers_one d
  let π := Rep.FiniteCyclicGroup.groupCohomologyπOdd (cyclicEndRep d A hAd) g hg 1 odd_one
  let hker : ∀ x : I, x ∈ (normEnd A d : I →+ I).ker ↔
      x ∈ LinearMap.ker (cyclicEndRep d A hAd).norm.asHom.hom.toLinearMap := fun x ↦ by
    change normEnd A d x = 0 ↔
      (cyclicEndRep d A hAd).norm.asHom.hom.toLinearMap.toAddMonoidHom x = 0
    rw [cyclicEndRep_norm_eq]
    rfl
  let hrange : ∀ x : I, x ∈ ((A - 1 : AddMonoid.End I) : I →+ I).range ↔
      x ∈ LinearMap.range (Rep.applyAsHom (cyclicEndRep d A hAd) g -
        𝟙 (cyclicEndRep d A hAd)).hom.toLinearMap := fun x ↦ by
    change (∃ y, (A - 1 : AddMonoid.End I) y = x) ↔
      ∃ y, (Rep.applyAsHom (cyclicEndRep d A hAd) g -
        𝟙 (cyclicEndRep d A hAd)).hom.toLinearMap.toAddMonoidHom y = x
    rw [cyclicEndRep_sub_one_eq]
    rfl
  let eKer : (normEnd A d : I →+ I).ker →+
      LinearMap.ker (cyclicEndRep d A hAd).norm.asHom.hom.toLinearMap :=
    { toFun := fun x ↦ ⟨x.1, (hker x.1).mp x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let φ : (normEnd A d : I →+ I).ker →+ groupCohomology (cyclicEndRep d A hAd) 1 :=
    π.hom.toAddMonoidHom.comp eKer
  let Φ : ((normEnd A d : I →+ I).ker ⧸
      ((A - 1 : AddMonoid.End I) : I →+ I).range.addSubgroupOf (normEnd A d : I →+ I).ker) →+
      groupCohomology (cyclicEndRep d A hAd) 1 :=
    QuotientAddGroup.lift _ φ fun x hx ↦ by
      rw [AddMonoidHom.mem_ker]
      exact (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
        (cyclicEndRep d A hAd) g hg 1 odd_one (eKer x)).mpr
        ((hrange x.1).mp hx)
  AddEquiv.ofBijective Φ <| by
    refine ⟨(injective_iff_map_eq_zero Φ).mpr fun q hq ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      have h0 : π (eKer x) = 0 := hq
      rw [Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff] at h0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact (hrange x.1).mpr h0
    · obtain ⟨x, hx⟩ :=
        Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective
          (cyclicEndRep d A hAd) g hg 1 odd_one y
      exact ⟨QuotientAddGroup.mk ⟨x.1, (hker x.1).mpr x.2⟩, hx⟩

/-- Evaluation of `kerNormQuotEquivGroupCohomology1` on coset representatives via Mathlib's
canonical quotient map `Rep.FiniteCyclicGroup.groupCohomologyπOdd`. -/
theorem kerNormQuotEquivGroupCohomology1_mk (d : ℕ) [NeZero d] {I : Type} [AddCommGroup I]
    (A : AddMonoid.End I) (hAd : A ^ d = 1) (x : (normEnd A d : I →+ I).ker)
    (hx : x.1 ∈ LinearMap.ker (cyclicEndRep d A hAd).norm.asHom.hom.toLinearMap) :
    kerNormQuotEquivGroupCohomology1 d A hAd (QuotientAddGroup.mk x) =
      Rep.FiniteCyclicGroup.groupCohomologyπOdd (cyclicEndRep d A hAd)
        (Multiplicative.ofAdd 1) (zmod_mem_zpowers_one d) 1 odd_one ⟨x.1, hx⟩ := by
  rfl

/-- Headline Case (a) group cohomology isomorphism: under `c • (A - 1) = d • 1`,
`CohomologyH2Socle hAct ≃+ H⁰(ℤ/dℤ, I) × H¹(ℤ/dℤ, I)`. -/
noncomputable def cyclicCaseACohomologyH2EquivGroupCohomology {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {I : Type} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End I)) :
    CohomologyH2Socle hAct ≃+
      groupCohomology (cyclicEndRep d (cyclicTrivialEnd hAct)
        (cyclicTrivialEnd_pow_eq_one hAct)) 0 ×
      groupCohomology (cyclicEndRep d (cyclicTrivialEnd hAct)
        (cyclicTrivialEnd_pow_eq_one hAct)) 1 :=
  (cyclicCaseACohomologyH2Equiv hd hAct hc).symm.trans
    ((kerSubOneEquivGroupCohomology0 d (cyclicTrivialEnd hAct)
        (cyclicTrivialEnd_pow_eq_one hAct)).prodCongr
      (kerNormQuotEquivGroupCohomology1 d (cyclicTrivialEnd hAct)
        (cyclicTrivialEnd_pow_eq_one hAct)))

/-- Unfolding equation for `cyclicCaseACohomologyH2EquivGroupCohomology`. -/
theorem cyclicCaseACohomologyH2EquivGroupCohomology_def {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {I : Type} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : c • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End I)) :
    cyclicCaseACohomologyH2EquivGroupCohomology hd hAct hc =
      (cyclicCaseACohomologyH2Equiv hd hAct hc).symm.trans
        ((kerSubOneEquivGroupCohomology0 d (cyclicTrivialEnd hAct)
            (cyclicTrivialEnd_pow_eq_one hAct)).prodCongr
          (kerNormQuotEquivGroupCohomology1 d (cyclicTrivialEnd hAct)
            (cyclicTrivialEnd_pow_eq_one hAct))) := by
  rfl

end GroupCohomologyIdentification

/-! ### 3. Case (b) full cohomology isomorphism and binomial expansion of `N(A)` -/

section CaseBCohomology

/-- Case (b) cohomology isomorphism `T̄_Φ = T̄ ∘ Φ̄` identifying
`(ker(c • N(A)) / im(d • 1)) × ker(d • 1)` with `CohomologyH2Socle hAct` whenever
`A - 1 = c • (d • 1)`. -/
noncomputable def cyclicCaseBCohomologyH2Equiv {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : cyclicTrivialEnd hAct - 1 = c • (d • (1 : AddMonoid.End I))) :
    (((c • normEnd (cyclicTrivialEnd hAct) d : AddMonoid.End I) : I →+ I).ker ⧸
        ((d • (1 : AddMonoid.End I)) : I →+ I).range.addSubgroupOf
          ((c • normEnd (cyclicTrivialEnd hAct) d : AddMonoid.End I) : I →+ I).ker) ×
      ((d • (1 : AddMonoid.End I)) : I →+ I).ker ≃+
      CohomologyH2Socle hAct :=
  (cyclicCohomCaseBAddEquiv (cyclicTrivialEnd hAct) d hc).trans
    (cyclicTrivialCohomologyEquiv hd hAct)

/-- Unfolding equation for `cyclicCaseBCohomologyH2Equiv`. -/
theorem cyclicCaseBCohomologyH2Equiv_def {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : cyclicTrivialEnd hAct - 1 = c • (d • (1 : AddMonoid.End I))) :
    cyclicCaseBCohomologyH2Equiv hd hAct hc =
      (cyclicCohomCaseBAddEquiv (cyclicTrivialEnd hAct) d hc).trans
        (cyclicTrivialCohomologyEquiv hd hAct) := by
  rfl

private lemma nsmul_one_apply {I : Type*} [AddCommGroup I] (k : ℕ) (z : I) :
    (k • (1 : AddMonoid.End I)) z = k • z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    change (k • (1 : AddMonoid.End I)) z + (1 : AddMonoid.End I) z = k • z + z
    rw [ih, AddMonoid.End.one_apply]

private lemma mem_ker_T1_T2_caseB {d : ℕ} {I : Type*} [AddCommGroup I]
    {A : AddMonoid.End I} {c : ℤ} (hc : A - 1 = c • (d • (1 : AddMonoid.End I)))
    (γ : ((c • normEnd A d : AddMonoid.End I) : I →+ I).ker)
    (𝔣₀ : ((d • (1 : AddMonoid.End I)) : I →+ I).ker) :
    (γ.1, 𝔣₀.1 + c • γ.1) ∈ (cyclicCohomT1 A d).ker ⊓ (cyclicCohomT2 A d).ker := by
  have h𝔣₀ : d • 𝔣₀.1 = 0 := (nsmul_one_apply d 𝔣₀.1).symm.trans 𝔣₀.2
  have hN𝔣₀ : normEnd A d 𝔣₀.1 = 0 := normEnd_eq_zero_of_nsmul_eq_zero hc h𝔣₀
  have hNγ : normEnd A d (c • γ.1) = 0 := by rw [map_zsmul]; exact γ.2
  refine ⟨?_, ?_⟩
  · change cyclicCohomT1 A d (γ.1, 𝔣₀.1 + c • γ.1) = 0
    rw [← shearRightAddEquiv_apply c γ.1 𝔣₀.1, cyclicCohomT1_shearRightAddEquiv hc, h𝔣₀]
  · change normEnd A d (𝔣₀.1 + c • γ.1) = 0
    rw [map_add, hN𝔣₀, hNγ, zero_add]

/-- Explicit evaluation of `cyclicCaseBCohomologyH2Equiv` on `([γ], 𝔣₀)`: it sends `([γ], 𝔣₀)`
to the cohomology class of `(α_γ, -f_{𝔣₀ + c • γ})`. -/
theorem cyclicCaseBCohomologyH2Equiv_apply {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    {c : ℤ} (hc : cyclicTrivialEnd hAct - 1 = c • (d • (1 : AddMonoid.End I)))
    (γ : ((c • normEnd (cyclicTrivialEnd hAct) d : AddMonoid.End I) : I →+ I).ker)
    (𝔣₀ : ((d • (1 : AddMonoid.End I)) : I →+ I).ker) :
    ∃ hcoc, cyclicCaseBCohomologyH2Equiv hd hAct hc (QuotientAddGroup.mk γ, 𝔣₀) =
      CohomologyH2.mk ⟨((cyclicStdSymmCocycle hd γ.1).1,
        -cyclicTrivialF d (cyclicTrivialEnd hAct) (𝔣₀.1 + c • γ.1)), hcoc⟩ := by
  have hmem := mem_ker_T1_T2_caseB hc γ 𝔣₀
  refine ⟨(cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct _ _).mpr hmem, ?_⟩
  rw [cyclicCaseBCohomologyH2Equiv_def, AddEquiv.trans_apply,
    cyclicCohomCaseBAddEquiv_apply (cyclicTrivialEnd hAct) d hc γ 𝔣₀ hmem,
    cyclicTrivialCohomologyEquiv_mk]
  rfl

private lemma zsmul_one_pow {I : Type*} [AddCommGroup I] (z : ℤ) (k : ℕ) :
    (z • (1 : AddMonoid.End I)) ^ k = (z ^ k) • (1 : AddMonoid.End I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, smul_mul_assoc, one_mul, smul_smul]

private lemma sum_Ico_choose_eq (ℓ d : ℕ) :
    ∑ k ∈ Finset.Ico ℓ d, k.choose ℓ = d.choose (ℓ + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases h : ℓ ≤ d
    · rw [Finset.sum_Ico_succ_top h, ih, Nat.choose_succ_succ, add_comm]
    · have h1 : Finset.Ico ℓ (d + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [h1, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

/-- Binomial expansion of `normEnd A d` under `A - 1 = c • (d • 1)`:
`N(A) = ∑ ℓ ∈ range d, (d.choose (ℓ + 1) * (c * d) ^ ℓ) • 1`. -/
theorem normEnd_eq_sum_choose_of_sub_one_eq_zsmul {I : Type*} [AddCommGroup I]
    {A : AddMonoid.End I} {d : ℕ} {c : ℤ}
    (hc : A - 1 = c • (d • (1 : AddMonoid.End I))) :
    normEnd A d =
      ∑ ℓ ∈ Finset.range d, ((d.choose (ℓ + 1) : ℤ) * (c * (d : ℤ)) ^ ℓ) •
        (1 : AddMonoid.End I) := by
  have hA : A = (c * (d : ℤ)) • (1 : AddMonoid.End I) + 1 := by
    have hcd : c • (d • (1 : AddMonoid.End I)) = (c * (d : ℤ)) • (1 : AddMonoid.End I) := by
      rw [← natCast_zsmul, mul_zsmul]
    rw [hcd] at hc
    exact eq_add_of_sub_eq hc
  have hpow : ∀ k : ℕ, A ^ k =
      ∑ ℓ ∈ Finset.range (k + 1), ((k.choose ℓ : ℤ) * (c * (d : ℤ)) ^ ℓ) •
        (1 : AddMonoid.End I) := fun k ↦ by
    rw [hA, (Commute.one_right _).add_pow]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [one_pow, mul_one, zsmul_one_pow, ← nsmul_eq_mul', ← natCast_zsmul, smul_smul]
  rw [normEnd_def]
  simp_rw [hpow]
  have hswap :
      (∑ k ∈ Finset.range d, ∑ ℓ ∈ Finset.range (k + 1),
        ((k.choose ℓ : ℤ) * (c * (d : ℤ)) ^ ℓ) • (1 : AddMonoid.End I)) =
      ∑ ℓ ∈ Finset.range d, ∑ k ∈ Finset.Ico ℓ d,
        ((k.choose ℓ : ℤ) * (c * (d : ℤ)) ^ ℓ) • (1 : AddMonoid.End I) := by
    have h1 : ∀ k ∈ Finset.range d,
        (∑ ℓ ∈ Finset.range (k + 1),
          ((k.choose ℓ : ℤ) * (c * (d : ℤ)) ^ ℓ) • (1 : AddMonoid.End I)) =
        ∑ ℓ ∈ Finset.range d,
          if ℓ ≤ k then ((k.choose ℓ : ℤ) * (c * (d : ℤ)) ^ ℓ) • (1 : AddMonoid.End I)
          else 0 := fun k hk ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ℓ
      simp only [Finset.mem_range, Finset.mem_filter]
      have hk' := Finset.mem_range.mp hk
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hswap]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_mul]
  congr 2
  exact_mod_cast sum_Ico_choose_eq ℓ d

end CaseBCohomology

/-! ### 4. The `c = 0` specialization remark -/

section ZeroShearSpecialization

variable {I : Type*} [AddCommGroup I]

/-- Left shear by `c = 0` is the identity automorphism on `I × I`. -/
@[simp, grind =]
theorem shearLeftAddEquiv_zero :
    shearLeftAddEquiv (I := I) 0 = AddEquiv.refl (I × I) := by
  ext ⟨x, y⟩ <;> simp

/-- Right shear by `c = 0` is the identity automorphism on `I × I`. -/
@[simp, grind =]
theorem shearRightAddEquiv_zero :
    shearRightAddEquiv (I := I) 0 = AddEquiv.refl (I × I) := by
  ext ⟨x, y⟩ <;> simp

/-- In Case (a), `c = 0` holds iff `d • 1 = 0` in `AddMonoid.End I`. -/
theorem caseA_zero_iff (A : AddMonoid.End I) (d : ℕ) :
    (0 : ℤ) • (A - 1) = d • (1 : AddMonoid.End I) ↔ d • (1 : AddMonoid.End I) = 0 := by
  rw [zero_smul, eq_comm]

/-- In Case (b), `c = 0` holds iff `A = 1` in `AddMonoid.End I`. -/
theorem caseB_zero_iff (A : AddMonoid.End I) (d : ℕ) :
    A - 1 = (0 : ℤ) • (d • (1 : AddMonoid.End I)) ↔ A = 1 := by
  rw [zero_smul, sub_eq_zero]

/-- When `c = 0` in Case (a) (`d • 1 = 0`), the shifted differentials agree with the original
`T₁`, `T₂`, and `S`, and `cyclicCaseACohomologyH2Equiv` coincides with
`cyclicTrivialCohomologyEquiv` on pairs `(γ, [𝔣₀])`. -/
theorem cyclicCaseACohomologyH2Equiv_zero_apply {d : ℕ} (hd : 2 ≤ d)
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (hc : (0 : ℤ) • (cyclicTrivialEnd hAct - 1) = d • (1 : AddMonoid.End I))
    (γ : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End I) : I →+ I).ker)
    (𝔣₀ : (normEnd (cyclicTrivialEnd hAct) d : I →+ I).ker) :
    ∃ hmem, cyclicCaseACohomologyH2Equiv hd hAct hc (γ, QuotientAddGroup.mk 𝔣₀) =
      cyclicTrivialCohomologyEquiv hd hAct (QuotientAddGroup.mk ⟨(γ.1, 𝔣₀.1), hmem⟩) := by
  have hmem0 := mem_ker_T1_T2_caseA hc γ 𝔣₀
  have hmem : (γ.1, 𝔣₀.1) ∈ (cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker := by
    simpa only [zero_smul, add_zero] using hmem0
  refine ⟨hmem, ?_⟩
  rw [cyclicCaseACohomologyH2Equiv_def, AddEquiv.trans_apply,
    cyclicCohomCaseAAddEquiv_apply (cyclicTrivialEnd hAct) d hc γ 𝔣₀ hmem0]
  congr 1
  exact congrArg QuotientAddGroup.mk (Subtype.ext <| by ext <;> simp)

/-- When `c = 0` in Case (b) (`A = 1`), the shifted differentials agree with the original `T₁`,
`T₂`, and `S`, and `cyclicCaseBCohomologyH2Equiv` coincides with `cyclicTrivialCohomologyEquiv`
on pairs `([γ], 𝔣₀)`. -/
theorem cyclicCaseBCohomologyH2Equiv_zero_apply {d : ℕ} (hd : 2 ≤ d)
    {bd : TrivialLeftBrace (ZMod d) → I → I}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod d)) I bd 0)
    (hc : cyclicTrivialEnd hAct - 1 = (0 : ℤ) • (d • (1 : AddMonoid.End I)))
    (γ : (((0 : ℤ) • normEnd (cyclicTrivialEnd hAct) d : AddMonoid.End I) : I →+ I).ker)
    (𝔣₀ : ((d • (1 : AddMonoid.End I)) : I →+ I).ker) :
    ∃ hmem, cyclicCaseBCohomologyH2Equiv hd hAct hc (QuotientAddGroup.mk γ, 𝔣₀) =
      cyclicTrivialCohomologyEquiv hd hAct (QuotientAddGroup.mk ⟨(γ.1, 𝔣₀.1), hmem⟩) := by
  have hmem0 := mem_ker_T1_T2_caseB hc γ 𝔣₀
  have hmem : (γ.1, 𝔣₀.1) ∈ (cyclicCohomT1 (cyclicTrivialEnd hAct) d).ker ⊓
      (cyclicCohomT2 (cyclicTrivialEnd hAct) d).ker := by
    simpa only [zero_smul, add_zero] using hmem0
  refine ⟨hmem, ?_⟩
  rw [cyclicCaseBCohomologyH2Equiv_def, AddEquiv.trans_apply,
    cyclicCohomCaseBAddEquiv_apply (cyclicTrivialEnd hAct) d hc γ 𝔣₀ hmem0]
  congr 1
  exact congrArg QuotientAddGroup.mk (Subtype.ext <| by ext <;> simp)

end ZeroShearSpecialization

/-! ### 5. Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for Case (a) and `cyclicCaseACohomologyH2EquivGroupCohomology`:
for `H = TrivialLeftBrace (ZMod 2)` acting on `I = ZMod 4` via `A = -1` (nontrivial, `A ≠ 1`)
and `c = 1 ≠ 0`, `c • (A - 1) = 2 • 1` holds and both `CohomologyH2Socle hAct` and
`H⁰(ℤ/2ℤ, ZMod 4) × H¹(ℤ/2ℤ, ZMod 4)` are nontrivial. -/
theorem cyclicCaseA_nontrivial_witness :
    ∃ (bd : TrivialLeftBrace (ZMod 2) → ZMod 4 → ZMod 4)
      (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod 2)) (ZMod 4) bd 0)
      (c : ℤ),
      c ≠ 0 ∧ cyclicTrivialEnd hAct ≠ 1 ∧
      ∃ (_ : c • (cyclicTrivialEnd hAct - 1) = 2 • (1 : AddMonoid.End (ZMod 4))),
        Nontrivial (CohomologyH2Socle hAct) ∧
        Nontrivial (groupCohomology
          (cyclicEndRep 2 (cyclicTrivialEnd hAct) (cyclicTrivialEnd_pow_eq_one hAct)) 0 ×
          groupCohomology
          (cyclicEndRep 2 (cyclicTrivialEnd hAct) (cyclicTrivialEnd_pow_eq_one hAct)) 1) := by
  let A : AddMonoid.End (ZMod 4) := AddMonoid.End.mulLeft (-1 : ZMod 4)
  have hAd : A ^ 2 = 1 := by
    rw [addMonoidEndZMod_pow_eq_one_iff]
    decide
  let hAct := isExtensionAction_cyclicTrivialBd (d := 2) hAd
  have hEnd : cyclicTrivialEnd hAct = A := cyclicTrivialEnd_cyclicTrivialBd hAd
  have hAne : cyclicTrivialEnd hAct ≠ 1 := by
    intro h
    have h1 : A 1 = (1 : AddMonoid.End (ZMod 4)) 1 := by rw [← hEnd, h]
    exact absurd h1 (by decide)
  have hc : (1 : ℤ) • (cyclicTrivialEnd hAct - 1) = 2 • (1 : AddMonoid.End (ZMod 4)) := by
    rw [one_smul, hEnd]
    ext x
    change (-1 : ZMod 4) * x - x = (2 • (1 : AddMonoid.End (ZMod 4))) x
    rw [nsmul_one_apply]
    fin_cases x <;> decide
  have hmem2 : (2 : ZMod 4) ∈ ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod 4)) :
      ZMod 4 →+ ZMod 4).ker := by
    change (cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod 4)) (2 : ZMod 4) = 0
    rw [hEnd]
    decide
  let x₂ : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod 4)) : ZMod 4 →+ ZMod 4).ker :=
    ⟨(2 : ZMod 4), hmem2⟩
  have hne : (x₂,
      (0 : (normEnd (cyclicTrivialEnd hAct) 2 : ZMod 4 →+ ZMod 4).ker ⧸
        ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod 4)) :
          ZMod 4 →+ ZMod 4).range.addSubgroupOf
          (normEnd (cyclicTrivialEnd hAct) 2 : ZMod 4 →+ ZMod 4).ker)) ≠ 0 := by
    intro h
    have h2 : (2 : ZMod 4) = 0 := congrArg (fun p ↦ p.1.1) h
    exact absurd h2 (by decide)
  let eA := cyclicCaseACohomologyH2Equiv (le_refl 2) hAct hc
  have hntH2 : Nontrivial (CohomologyH2Socle hAct) :=
    nontrivial_iff.mpr
      ⟨eA (x₂, 0), 0, fun h ↦ hne (eA.injective (h.trans (map_zero eA).symm))⟩
  let eG := cyclicCaseACohomologyH2EquivGroupCohomology (le_refl 2) hAct hc
  have hntG : Nontrivial (groupCohomology
      (cyclicEndRep 2 (cyclicTrivialEnd hAct) (cyclicTrivialEnd_pow_eq_one hAct)) 0 ×
      groupCohomology
      (cyclicEndRep 2 (cyclicTrivialEnd hAct) (cyclicTrivialEnd_pow_eq_one hAct)) 1) :=
    @Equiv.nontrivial _ _ eG.symm.toEquiv hntH2
  exact ⟨cyclicTrivialBd 2 A, hAct, 1, one_ne_zero, hAne, hc, hntH2, hntG⟩

/-- Non-vacuity witness for Case (b) and `normEnd_eq_sum_choose_of_sub_one_eq_zsmul`:
for `H = TrivialLeftBrace (ZMod 2)` acting on `I = ZMod 4` via `A = mulLeft 3 = 1 + 1 • (2 • 1)`
(nontrivial, `A ≠ 1`) and `c = 1 ≠ 0`, `CohomologyH2Socle hAct` is nontrivial and the binomial
expansion of `N(A)` holds. -/
theorem cyclicCaseB_nontrivial_witness :
    ∃ (bd : TrivialLeftBrace (ZMod 2) → ZMod 4 → ZMod 4)
      (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod 2)) (ZMod 4) bd 0)
      (c : ℤ),
      c ≠ 0 ∧ cyclicTrivialEnd hAct ≠ 1 ∧
      ∃ (_ : cyclicTrivialEnd hAct - 1 = c • (2 • (1 : AddMonoid.End (ZMod 4)))),
        Nontrivial (CohomologyH2Socle hAct) ∧
        normEnd (cyclicTrivialEnd hAct) 2 =
          ∑ ℓ ∈ Finset.range 2,
            (((2 : ℕ).choose (ℓ + 1) : ℤ) * (c * (2 : ℤ)) ^ ℓ) •
              (1 : AddMonoid.End (ZMod 4)) := by
  let A : AddMonoid.End (ZMod 4) := AddMonoid.End.mulLeft (3 : ZMod 4)
  have hAd : A ^ 2 = 1 := by
    rw [addMonoidEndZMod_pow_eq_one_iff]
    decide
  let hAct := isExtensionAction_cyclicTrivialBd (d := 2) hAd
  have hEnd : cyclicTrivialEnd hAct = A := cyclicTrivialEnd_cyclicTrivialBd hAd
  have hAne : cyclicTrivialEnd hAct ≠ 1 := by
    intro h
    have h1 : A 1 = (1 : AddMonoid.End (ZMod 4)) 1 := by rw [← hEnd, h]
    exact absurd h1 (by decide)
  have hc : cyclicTrivialEnd hAct - 1 = (1 : ℤ) • (2 • (1 : AddMonoid.End (ZMod 4))) := by
    rw [one_smul, hEnd]
    ext x
    change (3 : ZMod 4) * x - x = (2 • (1 : AddMonoid.End (ZMod 4))) x
    rw [nsmul_one_apply]
    fin_cases x <;> decide
  have hmem2 : (2 : ZMod 4) ∈ ((2 • (1 : AddMonoid.End (ZMod 4))) : ZMod 4 →+ ZMod 4).ker := by
    change (2 • (1 : AddMonoid.End (ZMod 4))) (2 : ZMod 4) = 0
    rw [nsmul_one_apply]
    decide
  let y₂ : ((2 • (1 : AddMonoid.End (ZMod 4))) : ZMod 4 →+ ZMod 4).ker := ⟨(2 : ZMod 4), hmem2⟩
  have hne : ((0 : (((1 : ℤ) • normEnd (cyclicTrivialEnd hAct) 2 :
          AddMonoid.End (ZMod 4)) : ZMod 4 →+ ZMod 4).ker ⧸
        ((2 • (1 : AddMonoid.End (ZMod 4))) : ZMod 4 →+ ZMod 4).range.addSubgroupOf
          (((1 : ℤ) • normEnd (cyclicTrivialEnd hAct) 2 :
            AddMonoid.End (ZMod 4)) : ZMod 4 →+ ZMod 4).ker),
      y₂) ≠ 0 := by
    intro h
    have h2 : (2 : ZMod 4) = 0 := congrArg (fun p ↦ p.2.1) h
    exact absurd h2 (by decide)
  let eB := cyclicCaseBCohomologyH2Equiv (le_refl 2) hAct hc
  have hntH2 : Nontrivial (CohomologyH2Socle hAct) :=
    nontrivial_iff.mpr
      ⟨eB (0, y₂), 0, fun h ↦ hne (eB.injective (h.trans (map_zero eB).symm))⟩
  exact ⟨cyclicTrivialBd 2 A, hAct, 1, one_ne_zero, hAne, hc, hntH2,
    normEnd_eq_sum_choose_of_sub_one_eq_zsmul hc⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_12341
