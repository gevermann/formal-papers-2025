module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2506_19371.AutPlusTorsion

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Appendix D (Part 1): Dihedral Braid Group `DB₃` and Nielsen's Theorem' on `Aut(F₂)`

This module formalizes the first part of Appendix D (*Le groupe des tresses diédrales à trois brins
$DB_{3}$ et $Aut(F_{2})$*) of Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à trois brins, le
tore modulaire et $Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`, French original):

1. **Dihedral Braid Group `DB₃ = B₃ ⋊ Δ` and Presentation** (Appendix D *Définition*,
   lines 2895–2916): defines the order-`2` reflection group `DeltaGroup = Multiplicative (ZMod 2)`,
   its involution action `deltaAction` on `BraidGroup 3` (`a^d = b⁻¹`, `b^d = a⁻¹`), the semidirect
   product `DihedralBraid3 = BraidGroup 3 ⋊[deltaAction] DeltaGroup`, the exact split short exact
   sequence `1 → B₃ → DB₃ → Δ → 1`, and the presentation isomorphism
   `PresentedGroup relsDB3 ≃* DihedralBraid3` for `⟨a, b, d | d², aba(bab)⁻¹, bdad⟩`.
2. **Appendix D *Proposition*: `deltaAut` and `Φ : DB₃ →* Aut(F₂)`** (lines 2919–2951): defines
   `deltaAut : MulAut (FreeGroup (Fin 2))` sending `(u, v) ↦ (v, u)`, proves `deltaAut ^ 2 = 1`,
   `orderOf deltaAut = 2`, `deltaAut⁻¹ * alphaAut * deltaAut = betaAut⁻¹`,
   `deltaAut⁻¹ * betaAut * deltaAut = alphaAut⁻¹`, and `deltaAut commUV = commUV⁻¹`, extends
   `braid3ToAutF2` to an injective homomorphism `dihedralBraid3ToAutF2 : DB₃ →* Aut(F₂)`, and
   computes `autAbelianHom deltaAut = matD` and `autAbelianHom (iotaAut * deltaAut) = matSD`.
3. **Nielsen's Theorem' (1917) (*Théorème' (de Nielsen, 1917)*), parts (i)–(iv)**
   (lines 2957–3001): records hopficity of `F₂` (`surjective_end_freeGroup2_bijective`), establishes
   `[Aut(F₂) : Aut⁺(F₂)] = 2`, `Aut(F₂) = Int(F₂) ⊔ Φ(DB₃)`, `Int(F₂) ⊓ Φ(DB₃) = ⟨φ_{[u, v]}⟩`, and
   the amalgamated semidirect product isomorphism `Int(F₂) ⋊_{Φ, ⟨Φ(s⁴)⟩} DB₃ ≃* Aut(F₂)`, records
   `ker(ρ : Aut(F₂) →* GL(2, ℤ)) = Int(F₂)`, and characterizes `Aut(F₂)` and `Φ(DB₃)` inside
   `End(F₂)` by `(C'w)` and `(C'1)`.

## Main declarations

- `DeltaGroup`, `deltaGen`, `invSwapBraid3`, `deltaAction`, `DihedralBraid3`,
  `dihedralBraid3_exact_seq`, `relsDB3`, `presentedDB3Equiv`.
- `deltaAut`, `orderOf_deltaAut`, `deltaAut_conj_alphaAut`, `deltaAut_conj_betaAut`,
  `deltaAut_commUV`, `dihedralBraid3ToAutF2`, `dihedralBraid3ToAutF2_injective`,
  `matD`, `matSD`, `autAbelianHom_deltaAut`, `autAbelianHom_iotaAut_mul_deltaAut`.
- `nielsen_prime_part_i`, `nielsen_prime_part_ii_sup`, `autPlusF2_index_two`,
  `nielsen_prime_part_ii_inf`, `amalgamatedSemidirectEquivAutF2`, `nielsen_prime_part_iii`,
  `PreservesCommSignedConj`, `PreservesCommSigned`, `mem_autF2_iff_preservesCommSignedConj`,
  `mem_dihedralBraid3Range_iff_preservesCommSigned`.

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`, French original, lines 2887–3001).

## Formalization Notes

None in lines 2887–3001 (see `AutFullTorsion.lean` and `README.md#formalization-notes` for lines
3030–3040).
-/

public section

namespace Papers.arxiv_2506_19371

open TauCeti TauCeti.BraidGroup
open scoped MatrixGroups

private noncomputable def abVec1 (z : FreeGroup (Fin 2)) : Fin 2 → ℤ :=
  abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of z))

@[simp] private lemma abVec1_one : abVec1 1 = 0 := by simp [abVec1]

private lemma abFree1_genU : abVec1 genU = ![1, 0] := by
  ext i; fin_cases i <;> simp [abVec1, genU_def]

private lemma abFree1_genV : abVec1 genV = ![0, 1] := by
  ext i; fin_cases i <;> simp [abVec1, genV_def]

/-! ### 1. Dihedral Braid Group `DB₃ = B₃ ⋊ Δ` and Presentation -/

section DihedralBraidGroup

/-- The two-element reflection group `Δ = {1, d} ≃* ZMod 2` (written multiplicatively). -/
abbrev DeltaGroup : Type := Multiplicative (ZMod 2)

/-- The canonical nontrivial generator `d` of `DeltaGroup`. -/
@[expose] def deltaGen : DeltaGroup := Multiplicative.ofAdd (1 : ZMod 2)

theorem deltaGen_def : deltaGen = Multiplicative.ofAdd (1 : ZMod 2) := by rfl

@[simp, grind =]
theorem deltaGen_sq : deltaGen ^ 2 = 1 := by
  rw [deltaGen_def, ← ofAdd_nsmul]; rfl

@[simp]
theorem deltaGen_inv : deltaGen⁻¹ = deltaGen :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, deltaGen_sq])

theorem deltaGroup_cases (ε : DeltaGroup) : ε = 1 ∨ ε = deltaGen := by
  have h : Multiplicative.toAdd ε = 0 ∨ Multiplicative.toAdd ε = 1 := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact hz (Multiplicative.toAdd ε)
  rcases h with h | h
  · left; exact Multiplicative.toAdd.injective h
  · right; exact Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd 1).symm)

private lemma invSwapBraid3_rel :
    (sigma (1 : Fin (3 - 1)))⁻¹ * (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹ =
      (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹ *
        (sigma (0 : Fin (3 - 1)))⁻¹ := by
  have hbraid : sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
    sigma_braid (Or.inl rfl)
  calc
    (sigma (1 : Fin (3 - 1)))⁻¹ * (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹
      = (sigma 1 * sigma 0 * sigma 1)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = (sigma 0 * sigma 1 * sigma 0)⁻¹ := by rw [← hbraid]
    _ = (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹ *
          (sigma (0 : Fin (3 - 1)))⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]

/-- The involutive braid automorphism `b ↦ b^d` mapping `sigma 0 ↦ (sigma 1)⁻¹` and
`sigma 1 ↦ (sigma 0)⁻¹`. -/
def invSwapBraid3 : MulAut (BraidGroup 3) :=
  let f : BraidGroup 3 →* BraidGroup 3 :=
    liftBraid3 (sigma (1 : Fin (3 - 1)))⁻¹ (sigma (0 : Fin (3 - 1)))⁻¹ invSwapBraid3_rel
  have hf : f.comp f = MonoidHom.id (BraidGroup 3) := by
    refine BraidGroup.hom_ext fun i ↦ ?_; fin_cases i
    · change liftBraid3 _ _ invSwapBraid3_rel (liftBraid3 _ _ invSwapBraid3_rel (sigma 0)) =
        sigma 0
      rw [liftBraid3_sigma_zero, map_inv, liftBraid3_sigma_one, inv_inv]
    · change liftBraid3 _ _ invSwapBraid3_rel (liftBraid3 _ _ invSwapBraid3_rel (sigma 1)) =
        sigma 1
      rw [liftBraid3_sigma_one, map_inv, liftBraid3_sigma_zero, inv_inv]
  MonoidHom.toMulEquiv f f hf hf

@[simp, grind =]
theorem invSwapBraid3_sigma_zero :
    invSwapBraid3 (sigma (0 : Fin (3 - 1))) = (sigma (1 : Fin (3 - 1)))⁻¹ :=
  liftBraid3_sigma_zero ..

@[simp, grind =]
theorem invSwapBraid3_sigma_one :
    invSwapBraid3 (sigma (1 : Fin (3 - 1))) = (sigma (0 : Fin (3 - 1)))⁻¹ :=
  liftBraid3_sigma_one ..

@[simp, grind =]
theorem invSwapBraid3_halfTwist : invSwapBraid3 (halfTwist 3) = (halfTwist 3)⁻¹ := by
  rw [halfTwist_three, map_mul, map_mul, invSwapBraid3_sigma_zero, invSwapBraid3_sigma_one]
  have hb : sigma (1 : Fin (3 - 1)) * sigma 0 * sigma 1 = sigma 0 * sigma 1 * sigma 0 :=
    (sigma_braid (Or.inl rfl)).symm
  calc (sigma (1 : Fin (3 - 1)))⁻¹ * (sigma 0)⁻¹ * (sigma 1)⁻¹
      = (sigma 1 * sigma 0 * sigma 1)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = (sigma 0 * sigma 1 * sigma 0)⁻¹ := by rw [hb]

@[simp, grind =]
theorem invSwapBraid3_fullTwist : invSwapBraid3 (fullTwist 3) = (fullTwist 3)⁻¹ := by
  rw [fullTwist_def, map_pow, invSwapBraid3_halfTwist, inv_pow]

@[simp, grind =]
theorem invSwapBraid3_fullTwist_sq : invSwapBraid3 (fullTwist 3 ^ 2) = (fullTwist 3 ^ 2)⁻¹ := by
  rw [map_pow, invSwapBraid3_fullTwist, inv_pow]

@[simp]
theorem invSwapBraid3_sq : invSwapBraid3 ^ 2 = 1 :=
  MulEquiv.ext fun b ↦ invSwapBraid3.symm_apply_apply b

/-- The action `Δ →* Aut(B₃)` sending `1 ↦ 1` and `d ↦ invSwapBraid3`. -/
def deltaAction : DeltaGroup →* MulAut (BraidGroup 3) where
  toFun ε := if Multiplicative.toAdd ε = 0 then 1 else invSwapBraid3
  map_one' := by simp
  map_mul' ε₁ ε₂ := by
    rcases deltaGroup_cases ε₁ with rfl | rfl <;> rcases deltaGroup_cases ε₂ with rfl | rfl
    · simp
    · simp [deltaGen_def]
    · simp [deltaGen_def]
    · rw [← sq, deltaGen_sq]
      simp [deltaGen_def, ← sq]

theorem deltaAction_one : deltaAction 1 = 1 := map_one deltaAction

@[simp, grind =]
theorem deltaAction_deltaGen : deltaAction deltaGen = invSwapBraid3 := by
  simp [deltaAction, deltaGen_def]

/-- **Appendix D Definition**: The dihedral braid group on 3 strands `DB₃ = B₃ ⋊ Δ`. -/
abbrev DihedralBraid3 : Type := BraidGroup 3 ⋊[deltaAction] DeltaGroup

/-- The canonical normal inclusion `B₃ →* DB₃` and split projection `DB₃ →* Δ`. -/
theorem dihedralBraid3_exact_seq :
    Function.Injective (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3) ∧
      Function.Surjective (SemidirectProduct.rightHom : DihedralBraid3 →* DeltaGroup) ∧
      (SemidirectProduct.rightHom : DihedralBraid3 →* DeltaGroup).ker =
        (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3).range ∧
      SemidirectProduct.rightHom.comp (SemidirectProduct.inr : DeltaGroup →* DihedralBraid3) =
        MonoidHom.id DeltaGroup := by
  refine ⟨SemidirectProduct.inl_injective, SemidirectProduct.rightHom_surjective, ?_, ?_⟩
  · ext x; simp only [MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right, MonoidHom.mem_range]
    exact ⟨fun hr ↦ ⟨x.left, by ext <;> simp [hr]⟩, fun ⟨b, hb⟩ ↦ by rw [← hb]; rfl⟩
  · ext ε; rfl

/-- Relator set `{d², aba(bab)⁻¹, bdad}` for the Appendix D presentation
`DB₃ = ⟨a, b, d | d², aba(bab)⁻¹, bdad⟩` (with `0 ↦ a`, `1 ↦ b`, `2 ↦ d`). -/
def relsDB3 : Set (FreeGroup (Fin 3)) :=
  { FreeGroup.of 2 ^ 2,
    FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 0 * FreeGroup.of 2 }

theorem relsDB3_def :
    relsDB3 =
      { FreeGroup.of 2 ^ 2,
        FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
          (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 0 * FreeGroup.of 2 } := by rfl

private lemma relsDB3_proof :
    ∀ r ∈ relsDB3,
      FreeGroup.lift
        (fun i : Fin 3 ↦
          if i = 0 then (SemidirectProduct.inl (sigma (0 : Fin (3 - 1))) : DihedralBraid3)
          else if i = 1 then SemidirectProduct.inl (sigma (1 : Fin (3 - 1)))
          else SemidirectProduct.inr deltaGen)
        r = 1 := by
  rintro r (rfl | rfl | rfl)
  · simp only [map_pow, FreeGroup.lift_apply_of, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [← map_pow, deltaGen_sq, map_one]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    have h1 : sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
      sigma_braid (Or.inl rfl)
    calc (SemidirectProduct.inl (sigma (0 : Fin (3 - 1))) : DihedralBraid3) *
          SemidirectProduct.inl (sigma 1) * SemidirectProduct.inl (sigma 0) *
          (SemidirectProduct.inl (sigma 1) * SemidirectProduct.inl (sigma 0) *
            SemidirectProduct.inl (sigma 1))⁻¹
        = SemidirectProduct.inl (sigma 0 * sigma 1 * sigma 0) *
            (SemidirectProduct.inl (sigma 1 * sigma 0 * sigma 1))⁻¹ := by simp [map_mul]
      _ = 1 := by rw [h1, mul_inv_cancel]
  · simp only [map_mul, FreeGroup.lift_apply_of, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ext
    · have hright : (SemidirectProduct.inl (sigma (1 : Fin (3 - 1))) *
          SemidirectProduct.inr deltaGen : DihedralBraid3).right = deltaGen := by simp
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr, mul_one, map_one,
        hright, deltaAction_deltaGen, invSwapBraid3_sigma_zero, mul_inv_cancel,
        SemidirectProduct.one_left]
    · simp [← sq]

/-- **Appendix D Presentation**: `PresentedGroup relsDB3 ≃* DB₃` identifying
`⟨a, b, d | d², aba(bab)⁻¹, bdad⟩` with `B₃ ⋊ Δ`. -/
noncomputable def presentedDB3Equiv : PresentedGroup relsDB3 ≃* DihedralBraid3 :=
  let toDB3 : PresentedGroup relsDB3 →* DihedralBraid3 := PresentedGroup.toGroup relsDB3_proof
  let genA : PresentedGroup relsDB3 := PresentedGroup.of 0
  let genB : PresentedGroup relsDB3 := PresentedGroup.of 1
  let genD : PresentedGroup relsDB3 := PresentedGroup.of 2
  have hd2 : genD ^ 2 = 1 := by
    have h := PresentedGroup.one_of_mem (rels := relsDB3)
      (Or.inl rfl : FreeGroup.of 2 ^ 2 ∈ relsDB3)
    simpa [genD, PresentedGroup.of, map_pow] using h
  have hdinv : genD⁻¹ = genD := inv_eq_of_mul_eq_one_left (by rw [← sq, hd2])
  have haba : genA * genB * genA = genB * genA * genB := by
    have h := PresentedGroup.one_of_mem (rels := relsDB3)
      (Or.inr (Or.inl rfl) : _ ∈ relsDB3)
    simp only [map_mul, map_inv] at h
    exact eq_of_mul_inv_eq_one (by simpa [genA, genB, PresentedGroup.of, mul_assoc] using h)
  have hbdad : genB * genD * genA * genD = 1 := by
    have h := PresentedGroup.one_of_mem (rels := relsDB3)
      (Or.inr (Or.inr rfl) : _ ∈ relsDB3)
    simpa [genA, genB, genD, PresentedGroup.of, map_mul, mul_assoc] using h
  have had : genD * genA * genD⁻¹ = genB⁻¹ := by
    rw [hdinv]
    calc genD * genA * genD = genB⁻¹ * (genB * genD * genA * genD) := by group
      _ = genB⁻¹ := by rw [hbdad, mul_one]
  have hbd : genD * genB * genD⁻¹ = genA⁻¹ := by
    rw [hdinv]
    have hd2' : genD * genD = 1 := by rw [← sq, hd2]
    have hinv_b : genD * genB⁻¹ * genD = genA := by
      have had' : genD * genA * genD = genB⁻¹ := by rwa [hdinv] at had
      rw [← had']
      calc genD * (genD * genA * genD) * genD
          = (genD * genD) * genA * (genD * genD) := by group
        _ = genA := by rw [hd2', one_mul, mul_one]
    have hinv := congrArg Inv.inv hinv_b
    simpa [mul_inv_rev, hdinv, mul_assoc] using hinv
  let braidToPres : BraidGroup 3 →* PresentedGroup relsDB3 := liftBraid3 genA genB haba
  let deltaToPres : DeltaGroup →* PresentedGroup relsDB3 :=
    { toFun := fun ε ↦ if Multiplicative.toAdd ε = 0 then 1 else genD
      map_one' := by simp
      map_mul' := fun ε₁ ε₂ ↦ by
        rcases deltaGroup_cases ε₁ with rfl | rfl <;> rcases deltaGroup_cases ε₂ with rfl | rfl
        · simp
        · simp [deltaGen_def]
        · simp [deltaGen_def]
        · rw [← sq, deltaGen_sq]; simp [deltaGen_def, ← sq, hd2] }
  let fromDB3 : DihedralBraid3 →* PresentedGroup relsDB3 :=
    SemidirectProduct.lift braidToPres deltaToPres fun ε ↦ by
      rcases deltaGroup_cases ε with rfl | rfl
      · ext x; simp
      · refine BraidGroup.hom_ext fun i ↦ ?_; fin_cases i
        · change braidToPres (invSwapBraid3 (sigma 0)) =
              deltaToPres deltaGen * braidToPres (sigma 0) * (deltaToPres deltaGen)⁻¹
          rw [invSwapBraid3_sigma_zero, map_inv]
          have hdg : deltaToPres deltaGen = genD := by simp [deltaToPres, deltaGen_def]
          rw [hdg]
          simp only [braidToPres, liftBraid3_sigma_one, liftBraid3_sigma_zero]
          exact had.symm
        · change braidToPres (invSwapBraid3 (sigma 1)) =
              deltaToPres deltaGen * braidToPres (sigma 1) * (deltaToPres deltaGen)⁻¹
          rw [invSwapBraid3_sigma_one, map_inv]
          have hdg : deltaToPres deltaGen = genD := by simp [deltaToPres, deltaGen_def]
          rw [hdg]
          simp only [braidToPres, liftBraid3_sigma_zero, liftBraid3_sigma_one]
          exact hbd.symm
  MonoidHom.toMulEquiv toDB3 fromDB3
    (PresentedGroup.ext fun i ↦ by
      fin_cases i
      · simp [toDB3, fromDB3, braidToPres, liftBraid3_sigma_zero, genA]
      · simp [toDB3, fromDB3, braidToPres, liftBraid3_sigma_one, genB]
      · simp [toDB3, fromDB3, deltaToPres, deltaGen_def, genD])
    (SemidirectProduct.hom_ext
      (BraidGroup.hom_ext fun i ↦ by
        fin_cases i
        · simp [toDB3, fromDB3, braidToPres, liftBraid3_sigma_zero, genA]
        · simp [toDB3, fromDB3, braidToPres, liftBraid3_sigma_one, genB])
      (MonoidHom.ext fun ε ↦ by
        rcases deltaGroup_cases ε with rfl | rfl
        · simp
        · simp [toDB3, fromDB3, deltaToPres, deltaGen_def, genD]))

end DihedralBraidGroup

/-! ### 2. Appendix D Proposition: `deltaAut` and `Φ : DB₃ →* Aut(F₂)` -/

section DihedralBraidRep

/-- The involution `δ ∈ Aut(F₂)` exchanging the generators `(u, v) ↦ (v, u)`. -/
def deltaAut : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV else genU)
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV else genU)
    (freeGroup2_hom_ext (by simp [genU_def, genV_def]) (by simp [genU_def, genV_def]))
    (freeGroup2_hom_ext (by simp [genU_def, genV_def]) (by simp [genU_def, genV_def]))

theorem deltaAut_def :
    deltaAut =
      MonoidHom.toMulEquiv
        (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV else genU)
        (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV else genU)
        (freeGroup2_hom_ext (by simp [genU_def, genV_def]) (by simp [genU_def, genV_def]))
        (freeGroup2_hom_ext (by simp [genU_def, genV_def]) (by simp [genU_def, genV_def])) := by
  simp only [deltaAut]

@[simp, grind =]
theorem deltaAut_genU : deltaAut genU = genV := by simp [deltaAut, genU_def]

@[simp, grind =]
theorem deltaAut_genV : deltaAut genV = genU := by simp [deltaAut, genV_def]

@[simp, grind =]
theorem deltaAut_symm_genU : deltaAut.symm genU = genV := by simp [deltaAut, genU_def]

@[simp, grind =]
theorem deltaAut_symm_genV : deltaAut.symm genV = genU := by simp [deltaAut, genV_def]

/-- `deltaAut` is an involution (`deltaAut ^ 2 = 1`). -/
theorem deltaAut_sq : deltaAut ^ 2 = 1 :=
  freeGroup2_mulAut_ext (by simp [sq, MulAut.mul_apply]) (by simp [sq, MulAut.mul_apply])

@[simp]
theorem deltaAut_inv : deltaAut⁻¹ = deltaAut :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, deltaAut_sq])

/-- `deltaAut` has multiplicative order `2` in `MulAut (FreeGroup (Fin 2))`. -/
theorem orderOf_deltaAut : orderOf deltaAut = 2 :=
  orderOf_eq_prime deltaAut_sq fun h1 ↦ by
    have hu := congrArg (fun φ : MulAut (FreeGroup (Fin 2)) ↦ abVec1 (φ genU) 0) h1
    simp [abFree1_genU, abFree1_genV] at hu

/-- `deltaAut⁻¹ * alphaAut * deltaAut = betaAut⁻¹` (`α^δ = β⁻¹`). -/
theorem deltaAut_conj_alphaAut :
    deltaAut⁻¹ * alphaAut * deltaAut = betaAut⁻¹ := by
  rw [deltaAut_inv]
  refine freeGroup2_mulAut_ext ?_ ?_ <;>
    simp [MulAut.mul_apply, map_mul, alphaAut_genU, alphaAut_genV, MulAut.inv_def,
      betaAut_symm_genU, betaAut_symm_genV]

/-- `deltaAut⁻¹ * betaAut * deltaAut = alphaAut⁻¹` (`β^δ = α⁻¹`). -/
theorem deltaAut_conj_betaAut :
    deltaAut⁻¹ * betaAut * deltaAut = alphaAut⁻¹ := by
  rw [deltaAut_inv]
  refine freeGroup2_mulAut_ext ?_ ?_ <;>
    simp [MulAut.mul_apply, map_mul, betaAut_genU, betaAut_genV, MulAut.inv_def,
      alphaAut_symm_genU, alphaAut_symm_genV]

/-- `deltaAut` inverts the commutator `commUV` (`δ([u, v]) = [u, v]⁻¹`). -/
theorem deltaAut_commUV : deltaAut commUV = commUV⁻¹ := by
  simp only [commUV_def, map_mul, map_inv, deltaAut_genU, deltaAut_genV, mul_inv_rev, inv_inv]
  group

private def deltaAutGroupHom : DeltaGroup →* MulAut (FreeGroup (Fin 2)) where
  toFun ε := if Multiplicative.toAdd ε = 0 then 1 else deltaAut
  map_one' := by simp
  map_mul' ε₁ ε₂ := by
    rcases deltaGroup_cases ε₁ with rfl | rfl <;> rcases deltaGroup_cases ε₂ with rfl | rfl
    · simp
    · simp [deltaGen_def]
    · simp [deltaGen_def]
    · rw [← sq, deltaGen_sq]; simp [deltaGen_def, ← sq, deltaAut_sq]

private lemma dihedralBraid3ToAutF2_act (ε : DeltaGroup) :
    braid3ToAutF2.comp (deltaAction ε).toMonoidHom =
      (MulAut.conj (deltaAutGroupHom ε)).toMonoidHom.comp braid3ToAutF2 := by
  rcases deltaGroup_cases ε with rfl | rfl
  · ext b; simp
  · refine BraidGroup.hom_ext fun i ↦ ?_; fin_cases i
    · change braid3ToAutF2 (deltaAction deltaGen (sigma 0)) =
          deltaAutGroupHom deltaGen * braid3ToAutF2 (sigma 0) * (deltaAutGroupHom deltaGen)⁻¹
      rw [deltaAction_deltaGen, invSwapBraid3_sigma_zero, map_inv, braid3ToAutF2_sigma_one,
        braid3ToAutF2_sigma_zero]
      have hdg : deltaAutGroupHom deltaGen = deltaAut := by simp [deltaAutGroupHom, deltaGen_def]
      rw [hdg]
      have h := deltaAut_conj_alphaAut; rw [deltaAut_inv] at h
      calc betaAut⁻¹ = deltaAut * alphaAut * deltaAut := h.symm
        _ = deltaAut * alphaAut * deltaAut⁻¹ := by rw [deltaAut_inv]
    · change braid3ToAutF2 (deltaAction deltaGen (sigma 1)) =
          deltaAutGroupHom deltaGen * braid3ToAutF2 (sigma 1) * (deltaAutGroupHom deltaGen)⁻¹
      rw [deltaAction_deltaGen, invSwapBraid3_sigma_one, map_inv, braid3ToAutF2_sigma_zero,
        braid3ToAutF2_sigma_one]
      have hdg : deltaAutGroupHom deltaGen = deltaAut := by simp [deltaAutGroupHom, deltaGen_def]
      rw [hdg]
      have h := deltaAut_conj_betaAut; rw [deltaAut_inv] at h
      calc alphaAut⁻¹ = deltaAut * betaAut * deltaAut := h.symm
        _ = deltaAut * betaAut * deltaAut⁻¹ := by rw [deltaAut_inv]

/-- **Appendix D Proposition (construction)**: the extension `Φ : DB₃ →* Aut(F₂)` sending
`inl b ↦ braid3ToAutF2 b` and `inr d ↦ deltaAut`. -/
def dihedralBraid3ToAutF2 : DihedralBraid3 →* MulAut (FreeGroup (Fin 2)) :=
  SemidirectProduct.lift braid3ToAutF2 deltaAutGroupHom dihedralBraid3ToAutF2_act

@[simp, grind =]
theorem dihedralBraid3ToAutF2_inl (b : BraidGroup 3) :
    dihedralBraid3ToAutF2 (SemidirectProduct.inl b) = braid3ToAutF2 b :=
  SemidirectProduct.lift_inl ..

@[simp, grind =]
theorem dihedralBraid3ToAutF2_inr_deltaGen :
    dihedralBraid3ToAutF2 (SemidirectProduct.inr deltaGen) = deltaAut := by
  rw [dihedralBraid3ToAutF2, SemidirectProduct.lift_inr]
  simp [deltaAutGroupHom, deltaGen_def]

/-- The reflection matrix `D = [[0, 1], [1, 0]] ∈ GL(2, ℤ)`. -/
@[expose] def matD : GL (Fin 2) ℤ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The reflection matrix `SD = [[-1, 0], [0, 1]] ∈ GL(2, ℤ)`. -/
@[expose] def matSD : GL (Fin 2) ℤ where
  val := !![-1, 0; 0, 1]
  inv := !![-1, 0; 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem coe_matD : (matD : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] := by rfl

@[simp]
theorem coe_matSD : (matSD : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] := by rfl

theorem matD_det : (matD : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by rw [coe_matD]; decide

theorem matSD_det : (matSD : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by rw [coe_matSD]; decide

theorem matD_sq : matD ^ 2 = 1 := Units.ext (by
  rw [Units.val_pow_eq_pow_val, sq, coe_matD]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

theorem matSD_sq : matSD ^ 2 = 1 := Units.ext (by
  rw [Units.val_pow_eq_pow_val, sq, coe_matSD]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

theorem orderOf_matD : orderOf matD = 2 :=
  orderOf_eq_prime matD_sq fun h1 ↦ by
    have h00 := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1
    simp at h00

theorem orderOf_matSD : orderOf matSD = 2 :=
  orderOf_eq_prime matSD_sq fun h1 ↦ by
    have h00 := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1
    simp at h00

theorem matS_toGL_mul_matD : Matrix.SpecialLinearGroup.toGL matS * matD = matSD :=
  Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, matS_zero_zero, matS_zero_one, matS_one_zero,
        matS_one_one])

@[simp, grind =]
theorem autAbelianHom_deltaAut : autAbelianHom deltaAut = matD := by
  apply Units.ext; ext i j
  rw [coe_autAbelianHom, endAbelianMat_def, Matrix.of_apply, coe_matD]
  fin_cases i <;> fin_cases j <;>
    simp only [MulEquiv.coe_toMonoidHom, Matrix.of_apply]
  · change abelianizationFreeGroupEquiv
        (Additive.ofMul (Group.Abelianization.of (deltaAut genU))) 0 = 0
    rw [deltaAut_genU, genV_def, abelianizationFreeGroupEquiv_of]; rfl
  · change abelianizationFreeGroupEquiv
        (Additive.ofMul (Group.Abelianization.of (deltaAut genV))) 0 = 1
    rw [deltaAut_genV, genU_def, abelianizationFreeGroupEquiv_of]; rfl
  · change abelianizationFreeGroupEquiv
        (Additive.ofMul (Group.Abelianization.of (deltaAut genU))) 1 = 1
    rw [deltaAut_genU, genV_def, abelianizationFreeGroupEquiv_of]; rfl
  · change abelianizationFreeGroupEquiv
        (Additive.ofMul (Group.Abelianization.of (deltaAut genV))) 1 = 0
    rw [deltaAut_genV, genU_def, abelianizationFreeGroupEquiv_of]; rfl

theorem autAbelianHom_iotaAut_mul_deltaAut : autAbelianHom (iotaAut * deltaAut) = matSD := by
  rw [map_mul, autAbelianHom_iotaAut, autAbelianHom_deltaAut, matS_toGL_mul_matD]

/-- **Appendix D Proposition (injectivity)**: `Φ : DB₃ →* Aut(F₂)` is injective. -/
theorem dihedralBraid3ToAutF2_injective : Function.Injective dihedralBraid3ToAutF2 := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro ⟨b, ε⟩ hb
  rw [MonoidHom.mem_ker] at hb
  have hsplit : (⟨b, ε⟩ : DihedralBraid3) =
      SemidirectProduct.inl b * SemidirectProduct.inr ε := by
    ext <;> simp
  rw [hsplit, map_mul, dihedralBraid3ToAutF2_inl] at hb
  rcases deltaGroup_cases ε with rfl | rfl
  · simp only [map_one, mul_one] at hb
    exact hsplit.trans (by rw [braid3ToAutF2_injective (hb.trans (map_one _).symm)]; simp)
  · rw [dihedralBraid3ToAutF2_inr_deltaGen] at hb
    have hdet := congrArg (fun φ : MulAut (FreeGroup (Fin 2)) ↦
      (autAbelianHom φ : Matrix (Fin 2) (Fin 2) ℤ).det) hb
    rw [map_mul, autAbelianHom_braid3ToAutF2, autAbelianHom_deltaAut, map_one,
      Units.val_one, Matrix.det_one, Units.val_mul, Matrix.det_mul,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, (braid3ToSL2Z b).prop, matD_det] at hdet
    omega

end DihedralBraidRep

/-! ### 3. Nielsen's Theorem' (1917) (i)–(iv) for `Aut(F₂)` -/

section NielsenPrimeTheorem

/-- **Nielsen's Theorem' (1917), part (i)**: every surjective endomorphism of `F₂` is
bijective (an automorphism). -/
theorem nielsen_prime_part_i {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hsurj : Function.Surjective f) : Function.Bijective f :=
  surjective_end_freeGroup2_bijective hsurj

private lemma gl2z_det_eq_one_or_neg_one (g : GL (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  have hi : IsUnit (g : Matrix (Fin 2) (Fin 2) ℤ).det :=
    Matrix.isUnit_det_of_left_inverse (B := ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ))
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  exact Int.isUnit_iff.mp hi

/-- Every automorphism `φ : Aut(F₂)` satisfies either `φ ∈ Aut⁺(F₂)` or `φ * δ ∈ Aut⁺(F₂)`,
establishing `[Aut(F₂) : Aut⁺(F₂)] = 2` and `Aut(F₂) = Int(F₂) ⊔ Φ(DB₃)`. -/
theorem nielsen_prime_part_ii_sup :
    MulAut.innerAut (FreeGroup (Fin 2)) ⊔ dihedralBraid3ToAutF2.range = ⊤ := by
  refine eq_top_iff.mpr fun φ _ ↦ ?_
  have hle : nielsenSubgroupH ≤
      MulAut.innerAut (FreeGroup (Fin 2)) ⊔ dihedralBraid3ToAutF2.range := by
    rw [nielsenSubgroupH_def]
    refine sup_le le_sup_left ?_
    rintro _ ⟨b, rfl⟩
    exact Subgroup.mem_sup_right ⟨SemidirectProduct.inl b, dihedralBraid3ToAutF2_inl b⟩
  rcases gl2z_det_eq_one_or_neg_one (autAbelianHom φ) with hpos | hneg
  · exact hle (autPlusF2_eq_nielsenSubgroupH ▸ (mem_autPlusF2_iff φ).mpr hpos)
  · have hplus : φ * deltaAut ∈ AutPlusF2 := by
      rw [mem_autPlusF2_iff, map_mul, Units.val_mul, Matrix.det_mul, hneg,
        autAbelianHom_deltaAut, matD_det]; norm_num
    have h1 := hle (autPlusF2_eq_nielsenSubgroupH ▸ hplus)
    have h2 : deltaAut ∈ MulAut.innerAut (FreeGroup (Fin 2)) ⊔ dihedralBraid3ToAutF2.range :=
      Subgroup.mem_sup_right ⟨SemidirectProduct.inr deltaGen, dihedralBraid3ToAutF2_inr_deltaGen⟩
    simpa [mul_assoc, ← sq, deltaAut_sq] using Subgroup.mul_mem _ h1 h2

/-- Index-`2` partition: `Aut⁺(F₂)` and its coset `Aut⁺(F₂) * δ` cover `Aut(F₂)` disjointly. -/
theorem autPlusF2_index_two (φ : MulAut (FreeGroup (Fin 2))) :
    Xor (φ ∈ AutPlusF2) (φ * deltaAut ∈ AutPlusF2) := by
  have hmul : (autAbelianHom (φ * deltaAut) : Matrix (Fin 2) (Fin 2) ℤ).det =
      -(autAbelianHom φ : Matrix (Fin 2) (Fin 2) ℤ).det := by
    rw [map_mul, Units.val_mul, Matrix.det_mul, autAbelianHom_deltaAut, matD_det, mul_neg_one]
  rcases gl2z_det_eq_one_or_neg_one (autAbelianHom φ) with hpos | hneg
  · exact Or.inl ⟨(mem_autPlusF2_iff φ).mpr hpos, fun h ↦ by
      have h1 := (mem_autPlusF2_iff _).mp h; rw [hmul, hpos] at h1; omega⟩
  · exact Or.inr ⟨(mem_autPlusF2_iff _).mpr (by rw [hmul, hneg]; omega), fun h ↦ by
      have h1 := (mem_autPlusF2_iff _).mp h; rw [hneg] at h1; omega⟩

/-- `Int(F₂) ⊓ Φ(DB₃) = ⟨φ_{[u, v]}⟩ = ⟨Φ(inl (s⁴))⟩`. -/
theorem nielsen_prime_part_ii_inf :
    MulAut.innerAut (FreeGroup (Fin 2)) ⊓ dihedralBraid3ToAutF2.range =
      Subgroup.zpowers (MulAut.conj commUV) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rintro φ ⟨hinn, ⟨b, ε⟩, rfl⟩
    have hker : autAbelianHom (dihedralBraid3ToAutF2 ⟨b, ε⟩) = 1 :=
      innerAut_le_ker_autAbelianHom 2 hinn
    have hsplit : (⟨b, ε⟩ : DihedralBraid3) =
        SemidirectProduct.inl b * SemidirectProduct.inr ε := by
      ext <;> simp
    rw [hsplit, map_mul, dihedralBraid3ToAutF2_inl] at hker ⊢
    rcases deltaGroup_cases ε with rfl | rfl
    · simp only [map_one, mul_one] at hker ⊢
      exact innerAut_inf_braid3ToAutF2_range ▸ ⟨hinn, b, rfl⟩
    · exfalso
      rw [dihedralBraid3ToAutF2_inr_deltaGen] at hker
      have hdet := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ).det) hker
      rw [map_mul, autAbelianHom_braid3ToAutF2, autAbelianHom_deltaAut, Units.val_mul,
        Matrix.det_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, (braid3ToSL2Z b).prop,
        matD_det, Units.val_one, Matrix.det_one] at hdet
      omega
  · exact ⟨⟨commUV, rfl⟩, ⟨fullTwist 3 ^ 2, 1⟩, by
      change dihedralBraid3ToAutF2 (SemidirectProduct.inl (fullTwist 3 ^ 2)) = MulAut.conj commUV
      rw [dihedralBraid3ToAutF2_inl, braid3ToAutF2_fullTwist_sq]⟩

/-- Conjugation action `DB₃ →* Aut(Int(F₂))` via `Φ`. -/
@[expose] def dihedralBraid3ConjInnerAutHom :
    DihedralBraid3 →* MulAut (MulAut.innerAut (FreeGroup (Fin 2))) where
  toFun db :=
    { toFun := fun φ ↦
        ⟨dihedralBraid3ToAutF2 db * (φ : MulAut (FreeGroup (Fin 2))) *
            (dihedralBraid3ToAutF2 db)⁻¹,
          (MulAut.instNormalInnerAut _).conj_mem _ φ.2 (dihedralBraid3ToAutF2 db)⟩
      invFun := fun φ ↦
        ⟨(dihedralBraid3ToAutF2 db)⁻¹ * (φ : MulAut (FreeGroup (Fin 2))) *
            dihedralBraid3ToAutF2 db,
          (MulAut.instNormalInnerAut _).conj_mem _ φ.2 (dihedralBraid3ToAutF2 db)⁻¹⟩
      left_inv := fun _ ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun _ ↦ Subtype.ext (by dsimp only; group)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' d₁ d₂ := MulEquiv.ext fun φ ↦ Subtype.ext (by
    change dihedralBraid3ToAutF2 (d₁ * d₂) * (φ : MulAut (FreeGroup (Fin 2))) *
        (dihedralBraid3ToAutF2 (d₁ * d₂))⁻¹ =
      dihedralBraid3ToAutF2 d₁ * (dihedralBraid3ToAutF2 d₂ * (φ : MulAut (FreeGroup (Fin 2))) *
        (dihedralBraid3ToAutF2 d₂)⁻¹) * (dihedralBraid3ToAutF2 d₁)⁻¹
    rw [map_mul, mul_inv_rev]; group)

@[simp, grind =]
theorem dihedralBraid3ConjInnerAutHom_apply_coe (db : DihedralBraid3)
    (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    ((dihedralBraid3ConjInnerAutHom db φ : MulAut.innerAut (FreeGroup (Fin 2))) :
      MulAut (FreeGroup (Fin 2))) =
      dihedralBraid3ToAutF2 db * (φ : MulAut (FreeGroup (Fin 2))) *
        (dihedralBraid3ToAutF2 db)⁻¹ := rfl

/-- Amalgamating embedding `Multiplicative ℤ →* DB₃` sending `k ↦ inl ((fullTwist 3 ^ 2) ^ k)`. -/
def amalgCenterHomDB3 : Multiplicative ℤ →* DihedralBraid3 :=
  SemidirectProduct.inl.comp amalgCenterHomBraid3

theorem amalgCenterHomDB3_def (k : Multiplicative ℤ) :
    amalgCenterHomDB3 k = SemidirectProduct.inl ((fullTwist 3 ^ 2) ^ Multiplicative.toAdd k) := by
  rfl

/-- Compatibility between `dihedralBraid3ConjInnerAutHom`, `amalgCenterHomDB3`, and
`amalgCenterHomInnerAut`. -/
theorem dihedralBraid3ConjInnerAutHom_inner (m : Multiplicative ℤ)
    (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    dihedralBraid3ConjInnerAutHom (amalgCenterHomDB3 m) φ =
      amalgCenterHomInnerAut m * φ * (amalgCenterHomInnerAut m)⁻¹ := by
  apply Subtype.ext
  rw [dihedralBraid3ConjInnerAutHom_apply_coe, amalgCenterHomDB3_def, dihedralBraid3ToAutF2_inl,
    map_zpow, braid3ToAutF2_fullTwist_sq, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    amalgCenterHomInnerAut_apply_coe, map_zpow]

private lemma amalgCenterHomDB3_range_normal : amalgCenterHomDB3.range.Normal := by
  have hrange : amalgCenterHomDB3.range =
      Subgroup.zpowers (SemidirectProduct.inl (fullTwist 3 ^ 2) : DihedralBraid3) := by
    ext x; simp only [MonoidHom.mem_range, amalgCenterHomDB3_def, Subgroup.mem_zpowers_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨Multiplicative.toAdd k, by
        simpa only [← map_zpow (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3)] using hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, by
        simpa only [toAdd_ofAdd,
          ← map_zpow (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3)] using hk⟩⟩
  rw [hrange]; refine ⟨fun z hz g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hsplit : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
    (SemidirectProduct.inl_left_mul_inr_right g).symm
  have hcomm_inl : SemidirectProduct.inl g.left * SemidirectProduct.inl (fullTwist 3 ^ 2) *
      (SemidirectProduct.inl g.left)⁻¹ =
      (SemidirectProduct.inl (fullTwist 3 ^ 2) : DihedralBraid3) := by
    rw [← (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3).map_inv,
      ← (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3).map_mul,
      ← (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3).map_mul]
    congr 1
    rw [Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2) g.left,
      mul_inv_cancel_right]
  have hconj_inr : SemidirectProduct.inr g.right * SemidirectProduct.inl (fullTwist 3 ^ 2) *
      (SemidirectProduct.inr g.right)⁻¹ =
      (SemidirectProduct.inl (deltaAction g.right (fullTwist 3 ^ 2)) : DihedralBraid3) := by
    rw [← (SemidirectProduct.inr : DeltaGroup →* DihedralBraid3).map_inv]
    exact (SemidirectProduct.inl_aut (φ := deltaAction) g.right (fullTwist 3 ^ 2)).symm
  have hconj1 : ∃ s ∈ ({(1 : ℤ), -1} : Set ℤ),
      g * (SemidirectProduct.inl (fullTwist 3 ^ 2) : DihedralBraid3) * g⁻¹ =
        SemidirectProduct.inl (fullTwist 3 ^ 2) ^ s := by
    rcases deltaGroup_cases g.right with hr | hr
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [zpow_one, hsplit, hr, (SemidirectProduct.inr : DeltaGroup →* DihedralBraid3).map_one,
        mul_one, hcomm_inl]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [zpow_neg_one, ← (SemidirectProduct.inl : BraidGroup 3 →* DihedralBraid3).map_inv]
      have hsub := hconj_inr
      rw [hr, deltaAction_deltaGen, invSwapBraid3_fullTwist_sq] at hsub
      rw [hsplit, hr]
      calc (SemidirectProduct.inl g.left * SemidirectProduct.inr deltaGen) *
            SemidirectProduct.inl (fullTwist 3 ^ 2) *
            (SemidirectProduct.inl g.left * SemidirectProduct.inr deltaGen)⁻¹
          = SemidirectProduct.inl g.left *
              (SemidirectProduct.inr deltaGen * SemidirectProduct.inl (fullTwist 3 ^ 2) *
                (SemidirectProduct.inr deltaGen)⁻¹) * (SemidirectProduct.inl g.left)⁻¹ := by
            group
        _ = SemidirectProduct.inl g.left * SemidirectProduct.inl (fullTwist 3 ^ 2)⁻¹ *
              (SemidirectProduct.inl g.left)⁻¹ := by rw [hsub]
        _ = SemidirectProduct.inl (g.left * (fullTwist 3 ^ 2)⁻¹ * g.left⁻¹) := by
            simp only [map_inv, map_mul]
        _ = SemidirectProduct.inl (fullTwist 3 ^ 2)⁻¹ := by
            congr 1
            have hcomm := (Subgroup.mem_center_iff.mp
              (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2) g.left).symm
            calc g.left * (fullTwist 3 ^ 2)⁻¹ * g.left⁻¹
                = (g.left * (fullTwist 3 ^ 2) * g.left⁻¹)⁻¹ := by group
              _ = (fullTwist 3 ^ 2)⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
  obtain ⟨s, _, hs⟩ := hconj1
  refine Subgroup.mem_zpowers_iff.mpr ⟨s * k, ?_⟩
  rw [zpow_mul, ← hs]
  exact ((MulAut.conj g).toMonoidHom.map_zpow _ k).symm

private lemma dihedralBraid3ConjInnerAutHom_equiv (db : DihedralBraid3) (m m' : Multiplicative ℤ)
    (hm' : amalgCenterHomDB3 m' = db * amalgCenterHomDB3 m * db⁻¹) :
    dihedralBraid3ConjInnerAutHom db (amalgCenterHomInnerAut m) = amalgCenterHomInnerAut m' := by
  have h1 : dihedralBraid3ToAutF2 (amalgCenterHomDB3 m') =
      dihedralBraid3ToAutF2 db * dihedralBraid3ToAutF2 (amalgCenterHomDB3 m) *
        (dihedralBraid3ToAutF2 db)⁻¹ := by
    rw [hm', map_mul, map_mul, map_inv]
  have h2 (n : Multiplicative ℤ) :
      dihedralBraid3ToAutF2 (amalgCenterHomDB3 n) =
        (amalgCenterHomInnerAut n : MulAut (FreeGroup (Fin 2))) := by
    rw [amalgCenterHomDB3_def, dihedralBraid3ToAutF2_inl, map_zpow, braid3ToAutF2_fullTwist_sq,
      ← map_zpow, amalgCenterHomInnerAut_apply_coe]
  rw [h2, h2] at h1
  exact Subtype.ext h1.symm

/-- Normal subgroup instance for the amalgamating anti-diagonal image in
`Int(F₂) ⋊[dihedralBraid3ConjInnerAutHom] DB₃`. -/
instance instNormalAmalgAutF2 :
    (amalgAntiDiagHom dihedralBraid3ConjInnerAutHom amalgCenterHomInnerAut amalgCenterHomDB3
      dihedralBraid3ConjInnerAutHom_inner).range.Normal :=
  amalgAntiDiagHom_range_normal amalgCenterHomDB3_range_normal
    dihedralBraid3ConjInnerAutHom_equiv dihedralBraid3ConjInnerAutHom_inner

theorem dihedralBraid3_range_le_normalizer_innerAut :
    dihedralBraid3ToAutF2.range ≤
      Subgroup.normalizer
        (MulAut.innerAut (FreeGroup (Fin 2)) : Set (MulAut (FreeGroup (Fin 2)))) := by
  intro φ _
  rw [Subgroup.mem_normalizer_iff]
  intro ψ
  exact ⟨fun h ↦ (MulAut.instNormalInnerAut _).conj_mem _ h φ,
    fun h ↦ by simpa [mul_assoc] using (MulAut.instNormalInnerAut _).conj_mem _ h φ⁻¹⟩

/-- Normal subgroup instance for the internal amalgamated product of `Int(F₂)` and `Φ(DB₃)`. -/
instance instNormalAmalgInternalAutF2 :
    (amalgAntiDiagHom
      (conjActionHom (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
        dihedralBraid3_range_le_normalizer_innerAut)
      (Subgroup.inclusion
        (inf_le_left : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ dihedralBraid3ToAutF2.range ≤
          MulAut.innerAut (FreeGroup (Fin 2))))
      (Subgroup.inclusion
        (inf_le_right : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ dihedralBraid3ToAutF2.range ≤
          dihedralBraid3ToAutF2.range))
      (conjActionHom_inf_inner (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
        dihedralBraid3_range_le_normalizer_innerAut)).range.Normal :=
  amalgAntiDiagHom_range_normal
    (inf_range_inclusion_right_normal (MulAut.innerAut (FreeGroup (Fin 2)))
      dihedralBraid3ToAutF2.range dihedralBraid3_range_le_normalizer_innerAut)
    (conjActionHom_inf_equiv (MulAut.innerAut (FreeGroup (Fin 2)))
      dihedralBraid3ToAutF2.range dihedralBraid3_range_le_normalizer_innerAut)
    (conjActionHom_inf_inner (MulAut.innerAut (FreeGroup (Fin 2)))
      dihedralBraid3ToAutF2.range dihedralBraid3_range_le_normalizer_innerAut)

/-- Transport of the external amalgamated semidirect product `Int(F₂) ⋊_{Φ, Y} DB₃` to the
internal subgroup-intersection amalgamated semidirect product `Int(F₂) ⋊ Φ(DB₃)`. -/
noncomputable def amalgAutF2Congr :
    AmalgamatedSemidirectProduct dihedralBraid3ConjInnerAutHom amalgCenterHomInnerAut
      amalgCenterHomDB3 dihedralBraid3ConjInnerAutHom_inner ≃*
    AmalgamatedSemidirectProduct
      (conjActionHom (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
        dihedralBraid3_range_le_normalizer_innerAut)
      (Subgroup.inclusion
        (inf_le_left : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ dihedralBraid3ToAutF2.range ≤
          MulAut.innerAut (FreeGroup (Fin 2))))
      (Subgroup.inclusion
        (inf_le_right : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ dihedralBraid3ToAutF2.range ≤
          dihedralBraid3ToAutF2.range))
      (conjActionHom_inf_inner (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
        dihedralBraid3_range_le_normalizer_innerAut) := by
  let K := MulAut.innerAut (FreeGroup (Fin 2))
  let L := dihedralBraid3ToAutF2.range
  let dbEquivRange : DihedralBraid3 ≃* L :=
    MulEquiv.ofBijective dihedralBraid3ToAutF2.rangeRestrict
      ⟨fun a b hab ↦ dihedralBraid3ToAutF2_injective (congrArg Subtype.val hab),
        dihedralBraid3ToAutF2.rangeRestrict_surjective⟩
  let toInternal :
      AmalgamatedSemidirectProduct dihedralBraid3ConjInnerAutHom amalgCenterHomInnerAut
        amalgCenterHomDB3 dihedralBraid3ConjInnerAutHom_inner →*
      AmalgamatedSemidirectProduct
        (conjActionHom K L dihedralBraid3_range_le_normalizer_innerAut)
        (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
        (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
        (conjActionHom_inf_inner K L dihedralBraid3_range_le_normalizer_innerAut) :=
    amalgLift
      (amalgInl (h_inner :=
        conjActionHom_inf_inner K L dihedralBraid3_range_le_normalizer_innerAut))
      ((amalgInr (h_inner :=
        conjActionHom_inf_inner K L dihedralBraid3_range_le_normalizer_innerAut)).comp
          dbEquivRange.toMonoidHom)
      (fun db φ ↦ by
        have hconj :
            conjActionHom K L dihedralBraid3_range_le_normalizer_innerAut (dbEquivRange db) φ =
              dihedralBraid3ConjInnerAutHom db φ := Subtype.ext rfl
        rw [← hconj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          ← amalgInr_conj_amalgInl (h_inner :=
            conjActionHom_inf_inner K L dihedralBraid3_range_le_normalizer_innerAut)])
      (fun m ↦ by
        have hm_mem : MulAut.conj (commUV ^ Multiplicative.toAdd m) ∈ K ⊓ L := by
          rw [nielsen_prime_part_ii_inf, Subgroup.mem_zpowers_iff]
          exact ⟨Multiplicative.toAdd m, (map_zpow _ _ _).symm⟩
        let m' : (K ⊓ L : Subgroup (MulAut (FreeGroup (Fin 2)))) :=
          ⟨MulAut.conj (commUV ^ Multiplicative.toAdd m), hm_mem⟩
        have hleft :
            amalgCenterHomInnerAut m = Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m' :=
          Subtype.ext rfl
        have hright :
            dbEquivRange (amalgCenterHomDB3 m) =
              Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L) m' := by
          apply Subtype.ext
          change dihedralBraid3ToAutF2 (SemidirectProduct.inl
            ((fullTwist 3 ^ 2) ^ Multiplicative.toAdd m)) =
            MulAut.conj (commUV ^ Multiplicative.toAdd m)
          rw [dihedralBraid3ToAutF2_inl, map_zpow, braid3ToAutF2_fullTwist_sq, map_zpow]
        rw [hleft, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hright]
        exact amalgInl_kappa_eq_amalgInr_lambda
          (h_inner := conjActionHom_inf_inner K L dihedralBraid3_range_le_normalizer_innerAut) m')
  let fromInternal :
      AmalgamatedSemidirectProduct
        (conjActionHom K L dihedralBraid3_range_le_normalizer_innerAut)
        (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
        (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
        (conjActionHom_inf_inner K L dihedralBraid3_range_le_normalizer_innerAut) →*
      AmalgamatedSemidirectProduct dihedralBraid3ConjInnerAutHom amalgCenterHomInnerAut
        amalgCenterHomDB3 dihedralBraid3ConjInnerAutHom_inner :=
    amalgLift
      (amalgInl (h_inner := dihedralBraid3ConjInnerAutHom_inner))
      ((amalgInr (h_inner := dihedralBraid3ConjInnerAutHom_inner)).comp
        dbEquivRange.symm.toMonoidHom)
      (fun l φ ↦ by
        have hbl : dihedralBraid3ToAutF2 (dbEquivRange.symm l) = (l : MulAut (FreeGroup (Fin 2))) :=
          congrArg Subtype.val (dbEquivRange.apply_symm_apply l)
        have hconj :
            dihedralBraid3ConjInnerAutHom (dbEquivRange.symm l) φ =
              conjActionHom K L dihedralBraid3_range_le_normalizer_innerAut l φ :=
          Subtype.ext (by simp [hbl, dihedralBraid3ConjInnerAutHom])
        rw [← hconj, ← amalgInr_conj_amalgInl (h_inner := dihedralBraid3ConjInnerAutHom_inner)]
        rfl)
      (fun m ↦ by
        have hm : (m : MulAut (FreeGroup (Fin 2))) ∈ Subgroup.zpowers (MulAut.conj commUV) := by
          rw [← nielsen_prime_part_ii_inf]; exact m.2
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
        have hleft :
            Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m =
              amalgCenterHomInnerAut (Multiplicative.ofAdd k) := by
          apply Subtype.ext
          simp only [Subgroup.coe_inclusion, ← hk, amalgCenterHomInnerAut_apply_coe, toAdd_ofAdd,
            map_zpow]
        have hright :
            dbEquivRange.symm (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L) m) =
              amalgCenterHomDB3 (Multiplicative.ofAdd k) := by
          apply dbEquivRange.injective; apply Subtype.ext
          rw [MulEquiv.apply_symm_apply]; change (m : MulAut (FreeGroup (Fin 2))) =
            dihedralBraid3ToAutF2 (amalgCenterHomDB3 (Multiplicative.ofAdd k))
          rw [← hk, amalgCenterHomDB3_def, toAdd_ofAdd, dihedralBraid3ToAutF2_inl, map_zpow,
            braid3ToAutF2_fullTwist_sq]
        rw [hleft, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hright]
        exact amalgInl_kappa_eq_amalgInr_lambda (h_inner := dihedralBraid3ConjInnerAutHom_inner)
          (Multiplicative.ofAdd k))
  exact MonoidHom.toMulEquiv toInternal fromInternal
    (amalgHom_ext (h_inner := dihedralBraid3ConjInnerAutHom_inner)
      (MonoidHom.ext fun φ ↦ by simp [toInternal, fromInternal])
      (MonoidHom.ext fun db ↦ by simp [toInternal, fromInternal]))
    (amalgHom_ext
      (h_inner := conjActionHom_inf_inner K L dihedralBraid3_range_le_normalizer_innerAut)
      (MonoidHom.ext fun φ ↦ by simp [toInternal, fromInternal])
      (MonoidHom.ext fun l ↦ by simp [toInternal, fromInternal]))

theorem amalgAutF2Congr_amalgInl (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    amalgAutF2Congr (amalgInl (h_inner := dihedralBraid3ConjInnerAutHom_inner) φ) =
      amalgInl (h_inner := conjActionHom_inf_inner
        (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
        dihedralBraid3_range_le_normalizer_innerAut) φ := by
  simp [amalgAutF2Congr]

theorem amalgAutF2Congr_amalgInr (db : DihedralBraid3) :
    amalgAutF2Congr (amalgInr (h_inner := dihedralBraid3ConjInnerAutHom_inner) db) =
      amalgInr (h_inner := conjActionHom_inf_inner
        (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
        dihedralBraid3_range_le_normalizer_innerAut) ⟨dihedralBraid3ToAutF2 db, ⟨db, rfl⟩⟩ := by
  simp [amalgAutF2Congr]; rfl

/-- **Nielsen's Theorem' (1917), part (ii)**: `Int(F₂) ⋊_{Φ, ⟨Φ(s⁴)⟩} DB₃ ≃* Aut(F₂)`. -/
noncomputable def amalgamatedSemidirectEquivAutF2 :
    AmalgamatedSemidirectProduct dihedralBraid3ConjInnerAutHom amalgCenterHomInnerAut
      amalgCenterHomDB3 dihedralBraid3ConjInnerAutHom_inner ≃*
    MulAut (FreeGroup (Fin 2)) :=
  amalgAutF2Congr.trans
    ((amalgamatedSemidirectMulEquivSup
      (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
      dihedralBraid3_range_le_normalizer_innerAut).trans
      ((MulEquiv.subgroupCongr nielsen_prime_part_ii_sup).trans Subgroup.topEquiv))

@[simp, grind =]
theorem amalgamatedSemidirectEquivAutF2_amalgInl (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    amalgamatedSemidirectEquivAutF2
        (amalgInl (h_inner := dihedralBraid3ConjInnerAutHom_inner) φ) =
      (φ : MulAut (FreeGroup (Fin 2))) := by
  change (((amalgamatedSemidirectMulEquivSup
    (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
    dihedralBraid3_range_le_normalizer_innerAut
    (amalgAutF2Congr (amalgInl (h_inner := dihedralBraid3ConjInnerAutHom_inner) φ))) :
      ↥(MulAut.innerAut (FreeGroup (Fin 2)) ⊔ dihedralBraid3ToAutF2.range)) :
      MulAut (FreeGroup (Fin 2))) = (φ : MulAut (FreeGroup (Fin 2)))
  rw [amalgAutF2Congr_amalgInl, amalgamatedSemidirectMulEquivSup_amalgInl_coe]

@[simp, grind =]
theorem amalgamatedSemidirectEquivAutF2_amalgInr (db : DihedralBraid3) :
    amalgamatedSemidirectEquivAutF2
        (amalgInr (h_inner := dihedralBraid3ConjInnerAutHom_inner) db) =
      dihedralBraid3ToAutF2 db := by
  change (((amalgamatedSemidirectMulEquivSup
    (MulAut.innerAut (FreeGroup (Fin 2))) dihedralBraid3ToAutF2.range
    dihedralBraid3_range_le_normalizer_innerAut
    (amalgAutF2Congr (amalgInr (h_inner := dihedralBraid3ConjInnerAutHom_inner) db))) :
      ↥(MulAut.innerAut (FreeGroup (Fin 2)) ⊔ dihedralBraid3ToAutF2.range)) :
      MulAut (FreeGroup (Fin 2))) = dihedralBraid3ToAutF2 db
  rw [amalgAutF2Congr_amalgInr, amalgamatedSemidirectMulEquivSup_amalgInr_coe]

/-- **Nielsen's Theorem' (1917), part (iii)**: `ker(ρ : Aut(F₂) →* GL(2, ℤ)) = Int(F₂)`. -/
theorem nielsen_prime_part_iii :
    (autAbelianHom (n := 2)).ker = MulAut.innerAut (FreeGroup (Fin 2)) :=
  ker_autAbelianHom_fin2_eq_innerAut

/-- Condition `(C'w)` for an endomorphism `f : F₂ →* F₂`:
`[f(u), f(v)] = w⁻¹ * [u, v]^±1 * w` for some `w : F₂`. -/
def PreservesCommSignedConj (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : Prop :=
  ∃ w : FreeGroup (Fin 2),
    (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = w⁻¹ * commUV * w ∨
      (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = w⁻¹ * commUV⁻¹ * w

/-- Definitional unfolding of `PreservesCommSignedConj`. -/
theorem preservesCommSignedConj_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    PreservesCommSignedConj f ↔
      ∃ w : FreeGroup (Fin 2),
        (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = w⁻¹ * commUV * w ∨
          (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = w⁻¹ * commUV⁻¹ * w := Iff.rfl

/-- Condition `(C'1)` for an endomorphism `f : F₂ →* F₂`:
`[f(u), f(v)] = [u, v]` or `[f(u), f(v)] = [u, v]⁻¹`. -/
def PreservesCommSigned (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : Prop :=
  (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = commUV ∨
    (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = commUV⁻¹

/-- Definitional unfolding of `PreservesCommSigned`. -/
theorem preservesCommSigned_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    PreservesCommSigned f ↔
      (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = commUV ∨
        (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = commUV⁻¹ := Iff.rfl

private lemma comp_deltaAut_comm (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    let f' := f.comp deltaAut.toMonoidHom
    (f' genU)⁻¹ * (f' genV)⁻¹ * f' genU * f' genV =
      ((f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV)⁻¹ := by
  dsimp only
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, deltaAut_genU, deltaAut_genV,
    mul_inv_rev, inv_inv]
  group

/-- **Nielsen's Theorem' (1917), part (iv) (full group)**: an endomorphism `f : F₂ →* F₂` is an
automorphism (`f ∈ Aut(F₂)`) if and only if it preserves `[u, v]` up to signed conjugacy
(`PreservesCommSignedConj f`, condition `(C'w)`). -/
theorem mem_autF2_iff_preservesCommSignedConj (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    (∃ φ : MulAut (FreeGroup (Fin 2)), φ.toMonoidHom = f) ↔ PreservesCommSignedConj f := by
  constructor
  · rintro ⟨φ, rfl⟩
    rcases autPlusF2_index_two φ with ⟨hplus, _⟩ | ⟨hplus, _⟩
    · obtain ⟨w, hw⟩ :=
        (mem_autPlusF2_range_iff_preservesCommConj _).mp ⟨φ, hplus, rfl⟩
      exact ⟨w, Or.inl hw⟩
    · obtain ⟨w, hw⟩ :=
        (mem_autPlusF2_range_iff_preservesCommConj _).mp ⟨φ * deltaAut, hplus, rfl⟩
      refine ⟨w, Or.inr ?_⟩
      have hcomm := comp_deltaAut_comm φ.toMonoidHom
      change ((φ * deltaAut).toMonoidHom genU)⁻¹ * ((φ * deltaAut).toMonoidHom genV)⁻¹ *
          (φ * deltaAut).toMonoidHom genU * (φ * deltaAut).toMonoidHom genV =
        ((φ.toMonoidHom genU)⁻¹ * (φ.toMonoidHom genV)⁻¹ * φ.toMonoidHom genU *
          φ.toMonoidHom genV)⁻¹ at hcomm
      rw [hw] at hcomm
      calc (φ.toMonoidHom genU)⁻¹ * (φ.toMonoidHom genV)⁻¹ * φ.toMonoidHom genU *
            φ.toMonoidHom genV
          = ((φ.toMonoidHom genU)⁻¹ * (φ.toMonoidHom genV)⁻¹ * φ.toMonoidHom genU *
              φ.toMonoidHom genV)⁻¹⁻¹ := (inv_inv _).symm
        _ = (w⁻¹ * commUV * w)⁻¹ := by rw [← hcomm]
        _ = w⁻¹ * commUV⁻¹ * w := by group
  · rintro ⟨w, hw | hw⟩
    · obtain ⟨φ, _, hφ⟩ := (mem_autPlusF2_range_iff_preservesCommConj f).mpr ⟨w, hw⟩
      exact ⟨φ, hφ⟩
    · have hcw : PreservesCommConj (f.comp deltaAut.toMonoidHom) := by
        refine ⟨w, ?_⟩
        rw [comp_deltaAut_comm f, hw]
        group
      obtain ⟨φ, _, hφ⟩ := (mem_autPlusF2_range_iff_preservesCommConj _).mpr hcw
      refine ⟨φ * deltaAut, MonoidHom.ext fun z ↦ ?_⟩
      have hz := DFunLike.congr_fun hφ (deltaAut z)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hz
      have hsq : deltaAut (deltaAut z) = z := by
        change (deltaAut ^ 2) z = z; rw [deltaAut_sq]; rfl
      rw [hsq] at hz
      exact hz

/-- **Nielsen's Theorem' (1917), part (iv) (subgroup `Φ(DB₃)`)**: an endomorphism `f : F₂ →* F₂`
belongs to `Φ(DB₃)` if and only if `[f(u), f(v)] = [u, v] ^ ±1` (`PreservesCommSigned f`,
condition `(C'1)`). -/
theorem mem_dihedralBraid3Range_iff_preservesCommSigned
    (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    (∃ φ ∈ dihedralBraid3ToAutF2.range, φ.toMonoidHom = f) ↔ PreservesCommSigned f := by
  constructor
  · rintro ⟨_, ⟨db, rfl⟩, rfl⟩
    have hsplit : db = SemidirectProduct.inl db.left * SemidirectProduct.inr db.right := by
      ext <;> simp
    rw [hsplit, map_mul, dihedralBraid3ToAutF2_inl]
    rcases deltaGroup_cases db.right with hr | hr
    · rw [hr, show SemidirectProduct.inr (1 : DeltaGroup) = (1 : DihedralBraid3) from map_one _,
        map_one, mul_one]
      exact Or.inl ((fixesComm_def _).mp (fixesComm_of_mem_braid3Range ⟨db.left, rfl⟩))
    · rw [hr, dihedralBraid3ToAutF2_inr_deltaGen]
      have h1 : braid3ToAutF2 db.left commUV = commUV := by
        have hc1 := fixesComm_of_mem_braid3Range ⟨db.left, rfl⟩
        rw [fixesComm_def] at hc1
        simpa [commUV_def, map_mul, map_inv] using hc1
      right
      have hcomm :
          ((braid3ToAutF2 db.left * deltaAut).toMonoidHom genU)⁻¹ *
              ((braid3ToAutF2 db.left * deltaAut).toMonoidHom genV)⁻¹ *
              (braid3ToAutF2 db.left * deltaAut).toMonoidHom genU *
              (braid3ToAutF2 db.left * deltaAut).toMonoidHom genV =
            (braid3ToAutF2 db.left) (deltaAut commUV) := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, commUV_def, map_mul, map_inv]
      rw [hcomm, deltaAut_commUV, map_inv, h1]
  · rintro (hc1 | hc1)
    · obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (mem_braid3Range_iff_fixesComm f).mpr hc1
      exact ⟨braid3ToAutF2 b, ⟨SemidirectProduct.inl b, dihedralBraid3ToAutF2_inl b⟩, hb⟩
    · have hc1' : FixesComm (f.comp deltaAut.toMonoidHom) := by
        rw [fixesComm_def, comp_deltaAut_comm f, hc1, inv_inv]
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (mem_braid3Range_iff_fixesComm _).mpr hc1'
      refine ⟨braid3ToAutF2 b * deltaAut,
        ⟨SemidirectProduct.inl b * SemidirectProduct.inr deltaGen, by simp⟩,
        MonoidHom.ext fun z ↦ ?_⟩
      have hz := DFunLike.congr_fun hb (deltaAut z)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hz
      have hsq : deltaAut (deltaAut z) = z := by
        change (deltaAut ^ 2) z = z; rw [deltaAut_sq]; rfl
      rw [hsq] at hz; exact hz

end NielsenPrimeTheorem

end Papers.arxiv_2506_19371

