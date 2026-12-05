module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Properzi, Yufei Qin, "L-algebras and
   their ideals: from simplicity to semidirect products", arXiv:2512.08579,
   https://arxiv.org/abs/2512.08579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08579.SemidirectIdeals

/-!
# $\rho$-Ideals, $\rho$-Prime Spectrum, and Prime Spectrum of Semidirect Products

This module formalizes Section 3.2 (`arXiv:2512.08579v1`, lines 1020-1309) on $\rho$-ideals,
$\rho$-prime spectra, ideal enumeration, lattice structure, prime spectrum classification, and
symmetric semidirect product ideal correspondence:

- `IsRhoIdeal`, `RhoIdeal`, `IsRhoPrime`, `RhoPrimeSpectrum`, `isRhoPrime_of_isPrime`, and
  `rhoPrime_not_isPrime_counterexample` showing that a $\rho$-prime ideal need not be prime (using
  `finTwoDiagSwapOp` on `BooleanAsLAlgebra (Fin 2 → Bool)`).
- The sharp ideal replacement `maxSndIdeal` for `ker(ρ^I)`, `semidirectMaxIdeal`, standard-axiom
  disproofs of literal Lemma 3.13(1), monotonicity (Lemma 3.13(2)), and factorizable ideal
  characterization (Lemma 3.13(3)).
- Exact ideal enumeration `card_ideal_semidirect_eq_sum` (Corollary 3.14).
- Complete distributive sublattice structure on `RhoIdeal ρ` and the $\rho$-ideal closure
  `rhoClosure` (Proposition 3.15).
- Prime ideals of `Semidirect ρ` (Proposition 3.16 repaired + disproof, intersection identity
  fixing the reversed inclusion in Theorem 3.17, disproof of literal `Q = ker(ρ^P)`, sharp iff
  `isPrime_semidirect_iff`, and spectrum bijection `specSemidirectEquiv`).
- Zariski topology on `RhoPrimeSpectrum ρ`, `Topology.IsEmbedding` of `fromPrimeSpectrum`, open
  map property `specSemidirectEquiv_isOpenMap` (Remark 3.18), homeomorphism when `ρ` acts
  trivially, and explicit counterexample showing `specSemidirectEquiv` is not continuous in
  general.
- Specialization to KL-operations (`rhoPrimeSpectrumHomeomorphOfKL`, `specSemidirectEquivOfKL`,
  Proposition 3.19) and ideal order isomorphism between `CKLAlgebra.SymSemidirect ρ` and
  `Semidirect ρ.toLAlgebraOperation` (`symSemidirectIdealOrderIso`, Proposition 3.20).

Uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_08579

open QuantumAlgebra
open QuantumAlgebra.LAlgebra

section RhoIdealsAndPrime

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

/-- An ideal `I` of `X` is a *$\rho$-ideal* (condition `(I'1)`) if `ρ v x ∈ I` for all
`v : Y` and `x ∈ I`. -/
def IsRhoIdeal (ρ : Operation X Y) (I : Ideal X) : Prop := ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I

lemma isRhoIdeal_def (ρ : Operation X Y) (I : Ideal X) :
    IsRhoIdeal ρ I = ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I := by rfl
@[simp, grind =] lemma isRhoIdeal_iff (ρ : Operation X Y) (I : Ideal X) :
    IsRhoIdeal ρ I ↔ ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I := Iff.rfl
lemma IsRhoIdeal.forall_mem {ρ : Operation X Y} {I : Ideal X} (hI : IsRhoIdeal ρ I) :
    ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I := hI
lemma IsRhoIdeal.apply {ρ : Operation X Y} {I : Ideal X} (hI : IsRhoIdeal ρ I)
    (v : Y) {x : X} (hx : x ∈ I) : ρ v x ∈ I := hI v x hx
lemma idealFst_isRhoIdeal {ρ : Operation X Y} (K : Ideal (Semidirect ρ)) :
    IsRhoIdeal ρ (idealFst K) := idealFst_invariant K

/-- Bundled $\rho$-ideal of `X` with respect to an L-algebra operation `ρ : Operation X Y`. -/
structure RhoIdeal (ρ : Operation X Y) where
  /-- Underlying ideal of `X`. -/
  asIdeal : Ideal X
  /-- Proof that `asIdeal` is `ρ`-invariant. -/
  isRhoIdeal : IsRhoIdeal ρ asIdeal

namespace RhoIdeal

variable {ρ : Operation X Y}

lemma asIdeal_injective : Function.Injective (asIdeal (ρ := ρ)) :=
  fun I J h ↦ by cases I; cases J; congr

@[ext] theorem ext {I J : RhoIdeal ρ} (h : I.asIdeal = J.asIdeal) : I = J :=
  asIdeal_injective h

instance instSetLike : SetLike (RhoIdeal ρ) X where
  coe I := (I.asIdeal : Set X)
  coe_injective _ _ h := ext (SetLike.coe_injective h)
instance instPartialOrder : PartialOrder (RhoIdeal ρ) := PartialOrder.ofSetLike (RhoIdeal ρ)
instance instCoeOutIdeal : CoeOut (RhoIdeal ρ) (Ideal X) := ⟨RhoIdeal.asIdeal⟩

@[simp] lemma mem_mk (I : Ideal X) (hI : IsRhoIdeal ρ I) (x : X) :
    x ∈ (⟨I, hI⟩ : RhoIdeal ρ) ↔ x ∈ I := Iff.rfl
lemma coe_asIdeal (I : RhoIdeal ρ) : (I.asIdeal : Set X) = (I : Set X) := by rfl
@[simp] lemma mem_asIdeal {I : RhoIdeal ρ} {x : X} : x ∈ I.asIdeal ↔ x ∈ I := Iff.rfl
lemma le_iff {I J : RhoIdeal ρ} : I ≤ J ↔ I.asIdeal ≤ J.asIdeal := Iff.rfl

end RhoIdeal

/-- A proper $\rho$-ideal `P` of `X` is *$\rho$-prime* if whenever `I₁ ⊓ I₂ ≤ P` for
$\rho$-ideals `I₁, I₂`, either `I₁ ≤ P` or `I₂ ≤ P`. -/
def IsRhoPrime (ρ : Operation X Y) (P : Ideal X) : Prop :=
  IsRhoIdeal ρ P ∧ P ≠ ⊤ ∧
    ∀ I₁ I₂ : Ideal X, IsRhoIdeal ρ I₁ → IsRhoIdeal ρ I₂ → I₁ ⊓ I₂ ≤ P → I₁ ≤ P ∨ I₂ ≤ P

lemma isRhoPrime_def (ρ : Operation X Y) (P : Ideal X) :
    IsRhoPrime ρ P = (IsRhoIdeal ρ P ∧ P ≠ ⊤ ∧
      ∀ I₁ I₂ : Ideal X, IsRhoIdeal ρ I₁ → IsRhoIdeal ρ I₂ → I₁ ⊓ I₂ ≤ P → I₁ ≤ P ∨ I₂ ≤ P) :=
  by rfl
lemma isRhoPrime_iff (ρ : Operation X Y) (P : Ideal X) :
    IsRhoPrime ρ P ↔ IsRhoIdeal ρ P ∧ P ≠ ⊤ ∧
      ∀ I₁ I₂ : Ideal X, IsRhoIdeal ρ I₁ → IsRhoIdeal ρ I₂ → I₁ ⊓ I₂ ≤ P → I₁ ≤ P ∨ I₂ ≤ P :=
  Iff.rfl
lemma IsRhoPrime.isRhoIdeal {ρ : Operation X Y} {P : Ideal X} (hP : IsRhoPrime ρ P) :
    IsRhoIdeal ρ P := hP.1
lemma IsRhoPrime.ne_top {ρ : Operation X Y} {P : Ideal X} (hP : IsRhoPrime ρ P) : P ≠ ⊤ := hP.2.1
lemma IsRhoPrime.inf_le {ρ : Operation X Y} {P : Ideal X} (hP : IsRhoPrime ρ P)
    {I₁ I₂ : Ideal X} (h1 : IsRhoIdeal ρ I₁) (h2 : IsRhoIdeal ρ I₂) (hinf : I₁ ⊓ I₂ ≤ P) :
    I₁ ≤ P ∨ I₂ ≤ P := hP.2.2 I₁ I₂ h1 h2 hinf

/-- Every prime ideal that is a $\rho$-ideal is $\rho$-prime. -/
theorem isRhoPrime_of_isPrime {ρ : Operation X Y} {P : Ideal X}
    (hP : P.IsPrime) (hρ : IsRhoIdeal ρ P) : IsRhoPrime ρ P :=
  let ⟨hne, hp⟩ := Ideal.isPrime_iff_inf_le.1 hP
  ⟨hρ, hne, fun I₁ I₂ _ _ hinf ↦ hp I₁ I₂ hinf⟩

/-- The $\rho$-spectrum of `X`: the space of $\rho$-prime ideals of `X`. -/
structure RhoPrimeSpectrum (ρ : Operation X Y) where
  /-- Underlying $\rho$-prime ideal of `X`. -/
  asIdeal : Ideal X
  /-- Proof that `asIdeal` is $\rho$-prime. -/
  isRhoPrime : IsRhoPrime ρ asIdeal

namespace RhoPrimeSpectrum
variable {ρ : Operation X Y}
lemma asIdeal_injective : Function.Injective (asIdeal (ρ := ρ)) :=
  fun P Q h ↦ by cases P; cases Q; congr
@[ext] theorem ext {P Q : RhoPrimeSpectrum ρ} (h : P.asIdeal = Q.asIdeal) : P = Q :=
  asIdeal_injective h
/-- Equivalence with the subtype `{P : Ideal X // IsRhoPrime ρ P}`. -/
def equivSubtype (ρ : Operation X Y) :
    RhoPrimeSpectrum ρ ≃ {P : Ideal X // IsRhoPrime ρ P} where
  toFun P := ⟨P.asIdeal, P.isRhoPrime⟩
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Underlying `RhoIdeal ρ` of a point in `RhoPrimeSpectrum ρ`. -/
def toRhoIdeal (P : RhoPrimeSpectrum ρ) : RhoIdeal ρ := ⟨P.asIdeal, P.isRhoPrime.isRhoIdeal⟩
@[simp] lemma asIdeal_toRhoIdeal (P : RhoPrimeSpectrum ρ) :
    P.toRhoIdeal.asIdeal = P.asIdeal := by rfl
end RhoPrimeSpectrum

section RhoPrimeCounterexample

private lemma fin2_lMul_val (a b : BooleanAsLAlgebra (Fin 2 → Bool)) (i : Fin 2) :
    (lMul a b).val i = (!(a.val i) || b.val i) := by rw [BooleanAsLAlgebra.lMul_val]; rfl

private def fin2E0 : BooleanAsLAlgebra (Fin 2 → Bool) := ⟨fun i ↦ decide (i = 0)⟩
private def fin2E1 : BooleanAsLAlgebra (Fin 2 → Bool) := ⟨fun i ↦ decide (i = 1)⟩

private lemma fin2_ext {a b : BooleanAsLAlgebra (Fin 2 → Bool)}
    (h0 : a.val 0 = b.val 0) (h1 : a.val 1 = b.val 1) : a = b :=
  BooleanAsLAlgebra.ext (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))

private lemma fin2_cases (a : BooleanAsLAlgebra (Fin 2 → Bool)) :
    a = 1 ∨ a = 0 ∨ a = fin2E0 ∨ a = fin2E1 := by
  cases h0 : a.val 0 <;> cases h1 : a.val 1
  · exact Or.inr (Or.inl (fin2_ext (by simp [h0, BooleanAsLAlgebra.val_zero])
      (by simp [h1, BooleanAsLAlgebra.val_zero])))
  · exact Or.inr (Or.inr (Or.inr (fin2_ext (by simp [h0, fin2E1]) (by simp [h1, fin2E1]))))
  · exact Or.inr (Or.inr (Or.inl (fin2_ext (by simp [h0, fin2E0]) (by simp [h1, fin2E0]))))
  · exact Or.inl (fin2_ext (by simp [h0, BooleanAsLAlgebra.val_one])
      (by simp [h1, BooleanAsLAlgebra.val_one]))

/-- The only `finTwoDiagSwapOp`-ideals of `BooleanAsLAlgebra (Fin 2 → Bool)` are `⊥` and `⊤`. -/
theorem isRhoIdeal_finTwoDiagSwapOp_eq_bot_or_top
    {I : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))} (hI : IsRhoIdeal finTwoDiagSwapOp I) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ a ∈ I, a ≠ 1 := by
      by_contra h; push Not at h
      exact hbot (Ideal.ext fun a ↦ ⟨fun ha ↦ h a ha, fun ha ↦ (Ideal.mem_bot.1 ha) ▸ I.one_mem⟩)
    obtain ⟨a, haI, ha1⟩ := hex
    have hzero : (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈ I := by
      rcases fin2_cases a with rfl | rfl | rfl | rfl
      · exact absurd rfl ha1
      · exact haI
      · have he1 : finTwoDiagSwapOp fin2E0 fin2E0 = fin2E1 := by
          refine fin2_ext ?_ ?_ <;> simp [finTwoDiagSwapOp_apply, fin2E0, fin2E1]
        have hl : lMul fin2E0 (0 : BooleanAsLAlgebra (Fin 2 → Bool)) = fin2E1 := by
          refine fin2_ext ?_ ?_ <;>
            simp [fin2_lMul_val, BooleanAsLAlgebra.val_zero, fin2E0, fin2E1]
        exact I.mem_of_lMul_mem haI (hl.symm ▸ he1 ▸ hI.apply fin2E0 haI)
      · have he0 : finTwoDiagSwapOp fin2E0 fin2E1 = fin2E0 := by
          refine fin2_ext ?_ ?_ <;> simp [finTwoDiagSwapOp_apply, fin2E0, fin2E1]
        have hl : lMul fin2E1 (0 : BooleanAsLAlgebra (Fin 2 → Bool)) = fin2E0 := by
          refine fin2_ext ?_ ?_ <;>
            simp [fin2_lMul_val, BooleanAsLAlgebra.val_zero, fin2E0, fin2E1]
        exact I.mem_of_lMul_mem haI (hl.symm ▸ he0 ▸ hI.apply fin2E0 haI)
    exact Ideal.ext fun x ↦ ⟨fun _ ↦ Ideal.mem_top x, fun _ ↦
      I.mem_of_le hzero (BoundedLAlgebra.zero_le x)⟩

private lemma bot_ne_top_fin2_bool :
    (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))) ≠ ⊤ := by
  intro h
  have h0 : (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈
      (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))) := h ▸ Ideal.mem_top _
  have hv := congrArg (fun x : BooleanAsLAlgebra (Fin 2 → Bool) ↦ x.val 0) (Ideal.mem_bot.1 h0)
  simp [BooleanAsLAlgebra.val_zero, BooleanAsLAlgebra.val_one] at hv

/-- `⊥` is `finTwoDiagSwapOp`-prime in `BooleanAsLAlgebra (Fin 2 → Bool)`. -/
theorem isRhoPrime_bot_finTwoDiagSwapOp :
    IsRhoPrime finTwoDiagSwapOp (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))) := by
  refine ⟨fun v x hx ↦ ?_, bot_ne_top_fin2_bool, fun I₁ I₂ h1 h2 hinf ↦ ?_⟩
  · rw [Ideal.mem_bot] at hx ⊢; rw [hx, (finTwoDiagSwapOp v).map_one]
  · rcases isRhoIdeal_finTwoDiagSwapOp_eq_bot_or_top h1 with rfl | rfl
    · exact Or.inl le_rfl
    · rcases isRhoIdeal_finTwoDiagSwapOp_eq_bot_or_top h2 with rfl | rfl
      · exact Or.inr le_rfl
      · rw [inf_idem] at hinf; exact absurd (top_unique hinf) bot_ne_top_fin2_bool

/-- `⊥` is not a prime ideal of `BooleanAsLAlgebra (Fin 2 → Bool)`. -/
theorem not_isPrime_bot_fin2_bool :
    ¬ (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))).IsPrime := by
  intro h
  let I0 : Ideal (BooleanAsLAlgebra (Fin 2 → Bool)) := Ideal.ofCKL {x | x.val 0 = true} rfl
    fun {x y} hx hxy ↦ by simpa [fin2_lMul_val, show x.val 0 = true from hx] using hxy
  let I1 : Ideal (BooleanAsLAlgebra (Fin 2 → Bool)) := Ideal.ofCKL {x | x.val 1 = true} rfl
    fun {x y} hx hxy ↦ by simpa [fin2_lMul_val, show x.val 1 = true from hx] using hxy
  have hinf : I0 ⊓ I1 ≤ (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))) := fun x ⟨hx0, hx1⟩ ↦
    Ideal.mem_bot.2 <| fin2_ext
      (by simpa [BooleanAsLAlgebra.val_one] using (Ideal.mem_ofCKL _ _ _ x).1 hx0)
      (by simpa [BooleanAsLAlgebra.val_one] using (Ideal.mem_ofCKL _ _ _ x).1 hx1)
  rcases (Ideal.isPrime_iff_inf_le.1 h).2 I0 I1 hinf with hI0 | hI1
  · have hv := congrArg (fun x : BooleanAsLAlgebra (Fin 2 → Bool) ↦ x.val 1)
      (Ideal.mem_bot.1 (hI0 ((Ideal.mem_ofCKL _ _ _ fin2E0).2 (by decide))))
    simp [fin2E0, BooleanAsLAlgebra.val_one] at hv
  · have hv := congrArg (fun x : BooleanAsLAlgebra (Fin 2 → Bool) ↦ x.val 0)
      (Ideal.mem_bot.1 (hI1 ((Ideal.mem_ofCKL _ _ _ fin2E1).2 (by decide))))
    simp [fin2E1, BooleanAsLAlgebra.val_one] at hv

/-- Counterexample showing that a $\rho$-prime ideal need not be a prime ideal. -/
theorem rhoPrime_not_isPrime_counterexample :
    IsRhoPrime finTwoDiagSwapOp (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))) ∧
      ¬ (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))).IsPrime :=
  ⟨isRhoPrime_bot_finTwoDiagSwapOp, not_isPrime_bot_fin2_bool⟩

/-- Non-vacuity witness for `RhoPrimeSpectrum finTwoDiagSwapOp`. -/
theorem nonempty_rhoPrimeSpectrum_finTwoDiagSwapOp :
    Nonempty (RhoPrimeSpectrum finTwoDiagSwapOp) :=
  ⟨⟨⊥, isRhoPrime_bot_finTwoDiagSwapOp⟩⟩

end RhoPrimeCounterexample

end RhoIdealsAndPrime

section Lemma313

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

lemma mem_quotOpKerSet_iff_forall_equivMod {ρ : Operation X Y} {I : Ideal X}
    (hI : IsRhoIdeal ρ I) (u : Y) :
    u ∈ quotOpKerSet (ρ := ρ) I hI.forall_mem ↔ ∀ y : X, I.EquivMod (ρ u y) y := by
  rw [mem_quotOpKerSet]; refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
  · have hy := DFunLike.congr_fun h (LAlgebra.Quotient.mk' y)
    rw [quotFirstOp_mk', Hom.id_apply, LAlgebra.Quotient.mk'_eq_mk'] at hy; exact hy
  · ext q; induction q using LAlgebra.Quotient.ind with | h y =>
    rw [quotFirstOp_mk', Hom.id_apply, LAlgebra.Quotient.mk'_eq_mk']; exact h y
lemma quotOpKerSet_eq_of_eq {ρ : Operation X Y} {I₁ I₂ : Ideal X}
    (hI₁ : IsRhoIdeal ρ I₁) (hI₂ : IsRhoIdeal ρ I₂) (h : I₁ = I₂) :
    quotOpKerSet (ρ := ρ) I₁ hI₁.forall_mem = quotOpKerSet (ρ := ρ) I₂ hI₂.forall_mem := by
  subst h; rfl

/-- Semidirect product ideal `I ⋊ ⊥` associated to a $\rho$-ideal `I`. -/
def semidirectBotIdeal (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I) :
    Ideal (Semidirect ρ) :=
  semidirectIdeal I ⊥ hI.forall_mem fun u hu x hx y ↦ by
    rw [Ideal.mem_bot.1 hu, ρ.apply_one]
    exact ⟨I.lMul_lMul_mem y hx, I.lMul_lMul_self_mem y hx⟩
@[simp, grind =] lemma mem_semidirectBotIdeal {ρ : Operation X Y} (I : Ideal X)
    (hI : IsRhoIdeal ρ I) (p : Semidirect ρ) :
    p ∈ semidirectBotIdeal ρ I hI ↔ p.fst ∈ I ∧ p.snd = 1 :=
  (mem_semidirectIdeal I ⊥ hI.forall_mem _ p).trans (by rw [Ideal.mem_bot])
@[simp] lemma idealFst_semidirectBotIdeal (ρ : Operation X Y) (I : Ideal X)
    (hI : IsRhoIdeal ρ I) : idealFst (semidirectBotIdeal ρ I hI) = I :=
  idealFst_semidirectIdeal I ⊥ hI.forall_mem _
@[simp] lemma idealSnd_semidirectBotIdeal (ρ : Operation X Y) (I : Ideal X)
    (hI : IsRhoIdeal ρ I) : idealSnd (semidirectBotIdeal ρ I hI) = ⊥ :=
  idealSnd_semidirectIdeal I ⊥ hI.forall_mem _

/-- Sharp ideal replacement for `ker(ρ^I)`: the largest ideal `U : Ideal Y` contained in
`quotOpKerSet I hI` (defined via `(X ⋊ {1}) · (I ⋊ {1})`). -/
def maxSndIdeal (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I) : Ideal Y :=
  idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) (semidirectBotIdeal ρ I hI))
lemma maxSndIdeal_def (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I) :
    maxSndIdeal ρ I hI =
      idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) (semidirectBotIdeal ρ I hI)) :=
  by rfl
/-- Universal property characterizing `maxSndIdeal ρ I hI`: `U ≤ maxSndIdeal ρ I hI` iff
`(U : Set Y) ⊆ quotOpKerSet I hI`. -/
theorem le_maxSndIdeal_iff {ρ : Operation X Y} {I : Ideal X} {hI : IsRhoIdeal ρ I}
    {U : Ideal Y} :
    U ≤ maxSndIdeal ρ I hI ↔ (U : Set Y) ⊆ quotOpKerSet (ρ := ρ) I hI.forall_mem := by
  have hq := quotOpKerSet_eq_of_eq (idealFst_isRhoIdeal (semidirectBotIdeal ρ I hI)) hI
    (idealFst_semidirectBotIdeal ρ I hI)
  rw [maxSndIdeal_def, le_idealSnd_lImp_ker_sndHom_iff_subset_quotOpKerSet, hq]
/-- `maxSndIdeal ρ I hI` equals the supremum of all ideals of `Y` contained in
`quotOpKerSet I hI`. -/
theorem maxSndIdeal_eq_sSup (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I) :
    maxSndIdeal ρ I hI =
      sSup {W : Ideal Y | (W : Set Y) ⊆ quotOpKerSet (ρ := ρ) I hI.forall_mem} :=
  _root_.le_antisymm (le_sSup (le_maxSndIdeal_iff.1 le_rfl))
    (sSup_le fun _ hW ↦ le_maxSndIdeal_iff.2 hW)
/-- Whenever `quotOpKerSet I hI` happens to be an ideal `V₀` of `Y`, it equals
`maxSndIdeal ρ I hI`. -/
theorem maxSndIdeal_eq_of_isIdeal {ρ : Operation X Y} {I : Ideal X} {hI : IsRhoIdeal ρ I}
    {V₀ : Ideal Y} (hV₀ : (V₀ : Set Y) = quotOpKerSet (ρ := ρ) I hI.forall_mem) :
    maxSndIdeal ρ I hI = V₀ :=
  _root_.le_antisymm
    (show (maxSndIdeal ρ I hI : Set Y) ⊆ (V₀ : Set Y) from hV₀ ▸ le_maxSndIdeal_iff.1 le_rfl)
    (le_maxSndIdeal_iff.2 (hV₀ ▸ Set.Subset.rfl))
lemma idealSnd_lImp_ker_sndHom_eq_maxSndIdeal {ρ : Operation X Y} (K : Ideal (Semidirect ρ)) :
    idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K) =
      maxSndIdeal ρ (idealFst K) (idealFst_isRhoIdeal K) := by
  rw [idealSnd_lImp_ker_sndHom_eq_sSup, maxSndIdeal_eq_sSup]
private lemma semidirectIdeal_cond2_of_subset {ρ : Operation X Y} {I : Ideal X}
    (hI : IsRhoIdeal ρ I) {U : Ideal Y}
    (hU : (U : Set Y) ⊆ quotOpKerSet (ρ := ρ) I hI.forall_mem) :
    ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I := by
  intro u hu x hx y
  have hmod := I.equivMod_lMul (I.equivMod_one_iff.2 hx)
    ((mem_quotOpKerSet_iff_forall_equivMod hI u).1 (hU hu) y)
  rw [one_lMul] at hmod; exact I.equivMod_iff.1 hmod

/-- The maximal factorizable ideal `I ⋊ maxSndIdeal ρ I hI` of `Semidirect ρ` with first
component `I`. -/
def semidirectMaxIdeal (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I) :
    Ideal (Semidirect ρ) :=
  semidirectIdeal I (maxSndIdeal ρ I hI) hI.forall_mem
    (semidirectIdeal_cond2_of_subset hI (le_maxSndIdeal_iff.1 le_rfl))
@[simp, grind =] lemma mem_semidirectMaxIdeal {ρ : Operation X Y} (I : Ideal X)
    (hI : IsRhoIdeal ρ I) (p : Semidirect ρ) :
    p ∈ semidirectMaxIdeal ρ I hI ↔ p.fst ∈ I ∧ p.snd ∈ maxSndIdeal ρ I hI :=
  mem_semidirectIdeal I (maxSndIdeal ρ I hI) hI.forall_mem _ p
@[simp] lemma idealFst_semidirectMaxIdeal (ρ : Operation X Y) (I : Ideal X)
    (hI : IsRhoIdeal ρ I) : idealFst (semidirectMaxIdeal ρ I hI) = I :=
  idealFst_semidirectIdeal I (maxSndIdeal ρ I hI) hI.forall_mem _
@[simp] lemma idealSnd_semidirectMaxIdeal (ρ : Operation X Y) (I : Ideal X)
    (hI : IsRhoIdeal ρ I) : idealSnd (semidirectMaxIdeal ρ I hI) = maxSndIdeal ρ I hI :=
  idealSnd_semidirectIdeal I (maxSndIdeal ρ I hI) hI.forall_mem _
lemma semidirectMaxIdeal_eq_lImp (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I) :
    semidirectMaxIdeal ρ I hI =
      Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) (semidirectBotIdeal ρ I hI) :=
  ideal_eq_of_idealFst_eq_of_idealSnd_eq
    (by rw [idealFst_semidirectMaxIdeal, idealFst_lImp_ker_sndHom, idealFst_semidirectBotIdeal])
    (by rw [idealSnd_semidirectMaxIdeal, maxSndIdeal_def])

section Lemma313Disproofs

/-- Disproof of the parenthetical literal claim `J ⋊ ker(ρ^I)` in Lemma 3.13(1) as well. -/
theorem lemma_3_13_part1_other_ker_not_ideal (J : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))) :
    ¬ ∃ L : Ideal (Semidirect finTwoDiagSwapOp),
      (L : Set (Semidirect finTwoDiagSwapOp)) =
        {p : Semidirect finTwoDiagSwapOp |
          p.fst ∈ J ∧
          p.snd ∈ quotOpKerSet (ρ := finTwoDiagSwapOp)
            (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool)))
            isRhoPrime_bot_finTwoDiagSwapOp.isRhoIdeal.forall_mem} := by
  rintro ⟨L, hL⟩; apply lemma_3_11_part3_ker_not_ideal; refine ⟨idealSnd L, ?_⟩; ext u
  have hmem : (⟨1, u⟩ : Semidirect finTwoDiagSwapOp) ∈ (L : Set (Semidirect finTwoDiagSwapOp)) ↔
      u ∈ quotOpKerSet (ρ := finTwoDiagSwapOp)
        (idealFst (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))
        (idealFst_invariant (⊥ : Ideal (Semidirect finTwoDiagSwapOp))) := by
    rw [hL, Set.mem_ofPred_eq,
      quotOpKerSet_eq_of_eq (idealFst_isRhoIdeal (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))
        isRhoPrime_bot_finTwoDiagSwapOp.isRhoIdeal idealFst_bot]
    exact and_iff_right J.one_mem
  simpa [SetLike.mem_coe, mem_idealSnd] using hmem

/-- Disproof of literal Lemma 3.13(1): `I ⋊ ker(ρ^I)` fails to be an ideal of `Semidirect ρ`
even when `I` is `ρ`-prime and both factors are Hilbert algebras. -/
theorem lemma_3_13_part1_ker_not_ideal :
    ¬ ∃ K : Ideal (Semidirect finTwoDiagSwapOp),
      (K : Set (Semidirect finTwoDiagSwapOp)) =
        {p : Semidirect finTwoDiagSwapOp |
          p.fst ∈ (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool))) ∧
          p.snd ∈ quotOpKerSet (ρ := finTwoDiagSwapOp)
            (⊥ : Ideal (BooleanAsLAlgebra (Fin 2 → Bool)))
            isRhoPrime_bot_finTwoDiagSwapOp.isRhoIdeal.forall_mem} :=
  lemma_3_13_part1_other_ker_not_ideal ⊥

/-- Universal disproof of literal Lemma 3.13(1). -/
theorem lemma_3_13_part1_not_forall :
    ¬ ∀ (X Y : Type) [LAlgebra X] [LAlgebra Y] (ρ : Operation X Y)
        (I J : Ideal X) (hI : IsRhoIdeal ρ I) (_ : IsRhoIdeal ρ J),
      (∃ K : Ideal (Semidirect ρ),
        (K : Set (Semidirect ρ)) =
          {p : Semidirect ρ | p.fst ∈ I ∧ p.snd ∈ quotOpKerSet (ρ := ρ) I hI.forall_mem}) ∧
      (∃ L : Ideal (Semidirect ρ),
        (L : Set (Semidirect ρ)) =
          {p : Semidirect ρ | p.fst ∈ J ∧
            p.snd ∈ quotOpKerSet (ρ := ρ) I hI.forall_mem}) := fun h ↦
  lemma_3_13_part1_ker_not_ideal (h (BooleanAsLAlgebra (Fin 2 → Bool))
    (BooleanAsLAlgebra (Fin 2 → Bool)) finTwoDiagSwapOp ⊥ ⊥
    isRhoPrime_bot_finTwoDiagSwapOp.isRhoIdeal isRhoPrime_bot_finTwoDiagSwapOp.isRhoIdeal).1

end Lemma313Disproofs

/-- Lemma 3.13(2) on `quotOpKerSet`: if `J ≤ I`, then `quotOpKerSet J ⊆ quotOpKerSet I`. -/
theorem quotOpKerSet_subset_of_le {ρ : Operation X Y} {I J : Ideal X}
    (hI : IsRhoIdeal ρ I) (hJ : IsRhoIdeal ρ J) (hJI : J ≤ I) :
    quotOpKerSet (ρ := ρ) J hJ.forall_mem ⊆ quotOpKerSet (ρ := ρ) I hI.forall_mem := by
  intro u hu; rw [mem_quotOpKerSet_iff_forall_equivMod hJ] at hu
  rw [mem_quotOpKerSet_iff_forall_equivMod hI]; intro y
  have hy := (J.equivMod_iff).1 (hu y); exact I.equivMod_iff.2 ⟨hJI hy.1, hJI hy.2⟩

/-- Lemma 3.13(2): if `J ≤ I` are $\rho$-ideals, then
`maxSndIdeal ρ J hJ ≤ maxSndIdeal ρ I hI`. -/
theorem maxSndIdeal_mono {ρ : Operation X Y} {I J : Ideal X}
    (hI : IsRhoIdeal ρ I) (hJ : IsRhoIdeal ρ J) (hJI : J ≤ I) :
    maxSndIdeal ρ J hJ ≤ maxSndIdeal ρ I hI :=
  le_maxSndIdeal_iff.2 ((le_maxSndIdeal_iff.1 le_rfl).trans (quotOpKerSet_subset_of_le hI hJ hJI))

/-- Construction of the ideal `I ⋊ U` from `U ≤ maxSndIdeal ρ I hI`. -/
def semidirectIdealOfLe (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I)
    (U : Ideal Y) (hU : U ≤ maxSndIdeal ρ I hI) : Ideal (Semidirect ρ) :=
  semidirectIdeal I U hI.forall_mem (semidirectIdeal_cond2_of_subset hI (le_maxSndIdeal_iff.1 hU))

@[simp, grind =] lemma mem_semidirectIdealOfLe {ρ : Operation X Y} (I : Ideal X)
    (hI : IsRhoIdeal ρ I) (U : Ideal Y) (hU : U ≤ maxSndIdeal ρ I hI) (p : Semidirect ρ) :
    p ∈ semidirectIdealOfLe ρ I hI U hU ↔ p.fst ∈ I ∧ p.snd ∈ U :=
  mem_semidirectIdeal I U hI.forall_mem _ p
@[simp] lemma idealFst_semidirectIdealOfLe (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I)
    (U : Ideal Y) (hU : U ≤ maxSndIdeal ρ I hI) :
    idealFst (semidirectIdealOfLe ρ I hI U hU) = I :=
  idealFst_semidirectIdeal I U hI.forall_mem _
@[simp] lemma idealSnd_semidirectIdealOfLe (ρ : Operation X Y) (I : Ideal X) (hI : IsRhoIdeal ρ I)
    (U : Ideal Y) (hU : U ≤ maxSndIdeal ρ I hI) :
    idealSnd (semidirectIdealOfLe ρ I hI U hU) = U :=
  idealSnd_semidirectIdeal I U hI.forall_mem _

/-- Lemma 3.13(3): if `(U : Set Y) ⊆ quotOpKerSet I hI`, then `I ⋊ U` is an ideal of
`Semidirect ρ`. -/
theorem isIdeal_semidirectSet_of_subset_quotOpKerSet {ρ : Operation X Y} {I : Ideal X}
    (hI : IsRhoIdeal ρ I) {U : Ideal Y}
    (hU : (U : Set Y) ⊆ quotOpKerSet (ρ := ρ) I hI.forall_mem) :
    ∃ K : Ideal (Semidirect ρ), (K : Set (Semidirect ρ)) = semidirectIdealSet I U :=
  ⟨semidirectIdeal I U hI.forall_mem (semidirectIdeal_cond2_of_subset hI hU), by
    ext p; rw [SetLike.mem_coe, mem_semidirectIdeal, mem_semidirectIdealSet]⟩

/-- Lemma 3.13(3) via `maxSndIdeal`: if `U ≤ maxSndIdeal ρ I hI`, then `I ⋊ U` is an ideal of
`Semidirect ρ`. -/
theorem isIdeal_semidirectSet_of_le_maxSndIdeal {ρ : Operation X Y} {I : Ideal X}
    (hI : IsRhoIdeal ρ I) {U : Ideal Y} (hU : U ≤ maxSndIdeal ρ I hI) :
    ∃ K : Ideal (Semidirect ρ), (K : Set (Semidirect ρ)) = semidirectIdealSet I U :=
  ⟨semidirectIdealOfLe ρ I hI U hU, by
    ext p; rw [SetLike.mem_coe, mem_semidirectIdealOfLe, mem_semidirectIdealSet]⟩

/-- Exact characterization of factorizable ideals via `IsRhoIdeal` and `maxSndIdeal`. -/
theorem isIdeal_semidirectSet_iff_le_maxSndIdeal {ρ : Operation X Y} (I : Ideal X) (U : Ideal Y) :
    (∃ K : Ideal (Semidirect ρ), (K : Set (Semidirect ρ)) = semidirectIdealSet I U) ↔
      ∃ hI : IsRhoIdeal ρ I, U ≤ maxSndIdeal ρ I hI := by
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun ⟨hI, hU⟩ ↦ isIdeal_semidirectSet_of_le_maxSndIdeal hI hU⟩
  have hcond := (isIdeal_semidirectSet_iff (ρ := ρ) I U).1 ⟨K, hK⟩
  refine ⟨hcond.1, le_maxSndIdeal_iff.2 fun u hu ↦ ?_⟩
  rw [mem_quotOpKerSet_iff_forall_equivMod hcond.1]; intro y
  exact I.equivMod_iff.2 (by simpa only [one_lMul] using hcond.2 u hu 1 I.one_mem y)

end Lemma313

section Corollary314

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

private lemma sigma_subtype_ext {ρ : Operation X Y} {I₁ I₂ : RhoIdeal ρ} (hI : I₁ = I₂)
    {U₁ : {U : Ideal Y // U ≤ maxSndIdeal ρ I₁.asIdeal I₁.isRhoIdeal}}
    {U₂ : {U : Ideal Y // U ≤ maxSndIdeal ρ I₂.asIdeal I₂.isRhoIdeal}} (hU : U₁.1 = U₂.1) :
    (⟨I₁, U₁⟩ : Σ I : RhoIdeal ρ, {U : Ideal Y // U ≤ maxSndIdeal ρ I.asIdeal I.isRhoIdeal}) =
      ⟨I₂, U₂⟩ := by
  subst hI; congr 1; exact Subtype.ext hU

-- @probe_exempt
/-- Explicit equivalence classifying ideals of `Semidirect ρ` as pairs `(I, U)` with `I` a
$\rho$-ideal and `U ≤ maxSndIdeal ρ I.asIdeal I.isRhoIdeal`. -/
def idealSemidirectEquivSigma (ρ : Operation X Y) :
    Ideal (Semidirect ρ) ≃
      Σ I : RhoIdeal ρ, {U : Ideal Y // U ≤ maxSndIdeal ρ I.asIdeal I.isRhoIdeal} where
  toFun K :=
    ⟨⟨idealFst K, idealFst_isRhoIdeal K⟩,
      ⟨idealSnd K, le_maxSndIdeal_iff.2 fun u hu ↦ by
        rw [mem_quotOpKerSet]; exact theorem_3_8_quotFirstOp_eq_id K u hu⟩⟩
  invFun p := semidirectIdealOfLe ρ p.1.asIdeal p.1.isRhoIdeal p.2.1 p.2.2
  left_inv K := ideal_eq_of_idealFst_eq_of_idealSnd_eq
    (idealFst_semidirectIdealOfLe ρ (idealFst K) _ (idealSnd K) _)
    (idealSnd_semidirectIdealOfLe ρ (idealFst K) _ (idealSnd K) _)
  right_inv p := by
    rcases p with ⟨⟨I, hI⟩, ⟨U, hU⟩⟩
    exact sigma_subtype_ext (RhoIdeal.ext (idealFst_semidirectIdealOfLe ρ I hI U hU))
      (idealSnd_semidirectIdealOfLe ρ I hI U hU)

/-- Equivalent sigma classification parameterized directly by `quotOpKerSet`. -/
def idealSemidirectEquivSigmaQuotOpKerSet (ρ : Operation X Y) :
    Ideal (Semidirect ρ) ≃
      Σ I : RhoIdeal ρ,
        {U : Ideal Y // (U : Set Y) ⊆ quotOpKerSet (ρ := ρ) I.asIdeal I.isRhoIdeal.forall_mem} :=
  (idealSemidirectEquivSigma ρ).trans
    (Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight fun _ ↦ le_maxSndIdeal_iff)

namespace RhoIdeal
instance instFinite [Finite X] (ρ : Operation X Y) : Finite (RhoIdeal ρ) :=
  have : Finite (Ideal X) := Finite.of_injective (fun I : Ideal X ↦ (I : Set X))
    SetLike.coe_injective
  Finite.of_injective (fun I : RhoIdeal ρ ↦ I.asIdeal) RhoIdeal.asIdeal_injective
noncomputable instance instFintype [Finite X] (ρ : Operation X Y) : Fintype (RhoIdeal ρ) :=
  Fintype.ofFinite (RhoIdeal ρ)
end RhoIdeal

-- @probe_exempt
/-- Corollary 3.14 (sharp formula): for finite `X` and `Y`,
`|ℐ(X ⋊_ρ Y)| = ∑ I ∈ ρℐ(X), |{U ∈ ℐ(Y) | U ≤ maxSndIdeal ρ I}|`. -/
theorem card_ideal_semidirect_eq_sum [Finite X] [Finite Y] (ρ : Operation X Y) :
    Nat.card (Ideal (Semidirect ρ)) =
      ∑ I : RhoIdeal ρ, Nat.card {U : Ideal Y // U ≤ maxSndIdeal ρ I.asIdeal I.isRhoIdeal} := by
  classical
  have : Finite (Ideal Y) := Finite.of_injective (fun U : Ideal Y ↦ (U : Set Y))
    SetLike.coe_injective
  have : ∀ I : RhoIdeal ρ, Fintype {U : Ideal Y // U ≤ maxSndIdeal ρ I.asIdeal I.isRhoIdeal} :=
    fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr (idealSemidirectEquivSigma ρ), Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card.symm

-- @probe_exempt
/-- Corollary 3.14 (direct `quotOpKerSet` form):
`|ℐ(X ⋊_ρ Y)| = ∑ I ∈ ρℐ(X), |{U ∈ ℐ(Y) | U ⊆ quotOpKerSet I}|`. -/
theorem card_ideal_semidirect_eq_sum_quotOpKerSet [Finite X] [Finite Y] (ρ : Operation X Y) :
    Nat.card (Ideal (Semidirect ρ)) = ∑ I : RhoIdeal ρ,
      Nat.card {U : Ideal Y //
        (U : Set Y) ⊆ quotOpKerSet (ρ := ρ) I.asIdeal I.isRhoIdeal.forall_mem} := by
  rw [card_ideal_semidirect_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ le_maxSndIdeal_iff)

end Corollary314

section Proposition315

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

/-- Proposition 3.15 (characterization): `I` is a $\rho$-ideal of `X` iff `I ⋊ {1}` is an ideal
of `Semidirect ρ`. -/
theorem isRhoIdeal_iff_semidirect_bot (ρ : Operation X Y) (I : Ideal X) :
    IsRhoIdeal ρ I ↔
      ∃ K : Ideal (Semidirect ρ), (K : Set (Semidirect ρ)) = semidirectIdealSet I (⊥ : Ideal Y) :=
  ⟨fun hI ↦ ⟨semidirectBotIdeal ρ I hI, by
      ext p; rw [SetLike.mem_coe, mem_semidirectBotIdeal, mem_semidirectIdealSet, Ideal.mem_bot]⟩,
    fun h ↦ ((isIdeal_semidirectSet_iff (ρ := ρ) I ⊥).1 h).1⟩

lemma isRhoIdeal_bot (ρ : Operation X Y) : IsRhoIdeal ρ (⊥ : Ideal X) := fun v x hx ↦ by
  rw [Ideal.mem_bot] at hx ⊢; rw [hx, ρ.apply_self_one v]
lemma isRhoIdeal_top (ρ : Operation X Y) : IsRhoIdeal ρ (⊤ : Ideal X) := fun _ _ _ ↦ trivial
lemma isRhoIdeal_inf {ρ : Operation X Y} {I J : Ideal X}
    (hI : IsRhoIdeal ρ I) (hJ : IsRhoIdeal ρ J) : IsRhoIdeal ρ (I ⊓ J) :=
  fun v _ hx ↦ ⟨hI.apply v hx.1, hJ.apply v hx.2⟩
lemma isRhoIdeal_sInf {ρ : Operation X Y} {S : Set (Ideal X)}
    (hS : ∀ I ∈ S, IsRhoIdeal ρ I) : IsRhoIdeal ρ (sInf S) := fun v _ hx ↦
  Ideal.mem_sInf.2 fun I hIS ↦ (hS I hIS).apply v (Ideal.mem_sInf.1 hx I hIS)
lemma isRhoIdeal_iInf {ρ : Operation X Y} {ι : Sort*} {I : ι → Ideal X}
    (hI : ∀ i, IsRhoIdeal ρ (I i)) : IsRhoIdeal ρ (⨅ i, I i) :=
  isRhoIdeal_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hI i
lemma isRhoIdeal_sup {ρ : Operation X Y} {I J : Ideal X}
    (hI : IsRhoIdeal ρ I) (hJ : IsRhoIdeal ρ J) : IsRhoIdeal ρ (I ⊔ J) := by
  intro v y hy; obtain ⟨x, hxI, hxy⟩ := (Ideal.mem_sup_iff_exists_equiv I J).1 hy
  refine (Ideal.mem_sup_iff_exists_equiv I J).2 ⟨ρ v x, hI.apply v hxI, ?_⟩
  rw [Ideal.equivMod_iff] at hxy ⊢; rw [← (ρ v).map_lMul, ← (ρ v).map_lMul]
  exact ⟨hJ.apply v hxy.1, hJ.apply v hxy.2⟩
lemma isRhoIdeal_sSup {ρ : Operation X Y} {S : Set (Ideal X)}
    (hS : ∀ I ∈ S, IsRhoIdeal ρ I) : IsRhoIdeal ρ (sSup S) := by
  let φ : List Y → Hom X X := fun l ↦ l.foldr (fun v f ↦ (ρ v).comp f) (Hom.id X)
  let J : Ideal X := ⨅ l : List Y, Ideal.comap (φ l) (sSup S)
  have hφ_mem : ∀ {I : Ideal X}, I ∈ S → ∀ (l : List Y) {x : X}, x ∈ I → φ l x ∈ I := by
    intro I hIS l; induction l with
    | nil => intro x hx; simpa [φ, Hom.id_apply] using hx
    | cons w l ih =>
      intro x hx; dsimp only [φ, List.foldr_cons]; rw [Hom.comp_apply]
      exact (hS I hIS).apply w (ih hx)
  have hφ_append : ∀ (l : List Y) (v : Y) (x : X), φ (l ++ [v]) x = φ l (ρ v x) := by
    intro l v x; induction l with
    | nil => simp [φ, Hom.id_apply]
    | cons w l ih =>
      dsimp only [φ, List.cons_append, List.foldr_cons]; rw [Hom.comp_apply, Hom.comp_apply, ih]
  have hEq : sSup S = J := _root_.le_antisymm
    (sSup_le fun I hIS ↦ le_iInf fun l x hx ↦
      (Ideal.mem_comap (φ l) (sSup S)).2 (le_sSup hIS (hφ_mem hIS l hx)))
    (by simpa [J, φ] using iInf_le (fun l : List Y ↦ Ideal.comap (φ l) (sSup S)) [])
  rw [hEq]; intro v x hx; rw [Ideal.mem_iInf] at hx ⊢; intro l
  rw [Ideal.mem_comap, ← hφ_append l v x]
  exact (Ideal.mem_comap (φ (l ++ [v])) (sSup S)).1 (hx (l ++ [v]))
lemma isRhoIdeal_iSup {ρ : Operation X Y} {ι : Sort*} {I : ι → Ideal X}
    (hI : ∀ i, IsRhoIdeal ρ (I i)) : IsRhoIdeal ρ (⨆ i, I i) :=
  isRhoIdeal_sSup fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

namespace RhoIdeal
variable {ρ : Operation X Y}
instance instBot : Bot (RhoIdeal ρ) where bot := ⟨⊥, isRhoIdeal_bot ρ⟩
instance instTop : Top (RhoIdeal ρ) where top := ⟨⊤, isRhoIdeal_top ρ⟩
instance instInhabited : Inhabited (RhoIdeal ρ) := ⟨⊥⟩
instance instMin : Min (RhoIdeal ρ) where
  min I J := ⟨I.asIdeal ⊓ J.asIdeal, isRhoIdeal_inf I.isRhoIdeal J.isRhoIdeal⟩
instance instMax : Max (RhoIdeal ρ) where
  max I J := ⟨I.asIdeal ⊔ J.asIdeal, isRhoIdeal_sup I.isRhoIdeal J.isRhoIdeal⟩
instance instInfSet : InfSet (RhoIdeal ρ) where
  sInf S := ⟨sInf (asIdeal '' S), isRhoIdeal_sInf fun _ ⟨I, _, h⟩ ↦ h ▸ I.isRhoIdeal⟩
instance instSupSet : SupSet (RhoIdeal ρ) where
  sSup S := ⟨sSup (asIdeal '' S), isRhoIdeal_sSup fun _ ⟨I, _, h⟩ ↦ h ▸ I.isRhoIdeal⟩
@[simp] lemma asIdeal_bot : ((⊥ : RhoIdeal ρ).asIdeal) = ⊥ := by rfl
@[simp] lemma asIdeal_top : ((⊤ : RhoIdeal ρ).asIdeal) = ⊤ := by rfl
@[simp] lemma asIdeal_inf (I J : RhoIdeal ρ) : (I ⊓ J).asIdeal = I.asIdeal ⊓ J.asIdeal := by rfl
@[simp] lemma asIdeal_sup (I J : RhoIdeal ρ) : (I ⊔ J).asIdeal = I.asIdeal ⊔ J.asIdeal := by rfl
@[simp] lemma asIdeal_sInf (S : Set (RhoIdeal ρ)) : (sInf S).asIdeal = sInf (asIdeal '' S) := rfl
@[simp] lemma asIdeal_sSup (S : Set (RhoIdeal ρ)) : (sSup S).asIdeal = sSup (asIdeal '' S) := rfl
@[simp] lemma mem_bot {x : X} : x ∈ (⊥ : RhoIdeal ρ) ↔ x = 1 := Ideal.mem_bot
@[simp] lemma mem_top (x : X) : x ∈ (⊤ : RhoIdeal ρ) := trivial
@[simp] lemma mem_inf {I J : RhoIdeal ρ} {x : X} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Proposition 3.15: `RhoIdeal ρ` is a complete sublattice of `Ideal X`. -/
instance instCompleteLattice : CompleteLattice (RhoIdeal ρ) where
  toPartialOrder := instPartialOrder
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  sSup := sSup
  sInf := sInf
  top := ⊤
  bot := ⊥
  le_sup_left I J := le_sup_left (a := I.asIdeal) (b := J.asIdeal)
  le_sup_right I J := le_sup_right (a := I.asIdeal) (b := J.asIdeal)
  sup_le _ _ _ hI hJ := sup_le (α := Ideal X) hI hJ
  inf_le_left I J := inf_le_left (a := I.asIdeal) (b := J.asIdeal)
  inf_le_right I J := inf_le_right (a := I.asIdeal) (b := J.asIdeal)
  le_inf _ _ _ hI hJ := le_inf (α := Ideal X) hI hJ
  isLUB_sSup _ := ⟨fun I hIS ↦ le_sSup (α := Ideal X) ⟨I, hIS, rfl⟩,
    fun _ hK ↦ sSup_le (α := Ideal X) fun _ ⟨_, hIS, h⟩ ↦
      h.symm.le.trans (RhoIdeal.le_iff.1 (hK hIS))⟩
  isGLB_sInf _ := ⟨fun I hIS ↦ sInf_le (α := Ideal X) ⟨I, hIS, rfl⟩,
    fun _ hK ↦ le_sInf (α := Ideal X) fun _ ⟨_, hIS, h⟩ ↦
      (RhoIdeal.le_iff.1 (hK hIS)).trans h.le⟩
  le_top I := le_top (a := I.asIdeal)
  bot_le I := bot_le (a := I.asIdeal)
@[simp] lemma asIdeal_iInf {ι : Sort*} (I : ι → RhoIdeal ρ) :
    (⨅ i, I i).asIdeal = ⨅ i, (I i).asIdeal := by
  change (sInf (Set.range I)).asIdeal = sInf (Set.range (fun i ↦ (I i).asIdeal))
  rw [asIdeal_sInf, ← Set.range_comp]; rfl
@[simp] lemma asIdeal_iSup {ι : Sort*} (I : ι → RhoIdeal ρ) :
    (⨆ i, I i).asIdeal = ⨆ i, (I i).asIdeal := by
  change (sSup (Set.range I)).asIdeal = sSup (Set.range (fun i ↦ (I i).asIdeal))
  rw [asIdeal_sSup, ← Set.range_comp]; rfl
@[simp] lemma mem_sInf {S : Set (RhoIdeal ρ)} {x : X} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  rw [← mem_asIdeal, asIdeal_sInf, Ideal.mem_sInf]
  exact ⟨fun h I hIS ↦ h I.asIdeal ⟨I, hIS, rfl⟩, fun h _ ⟨I, hIS, hEq⟩ ↦ hEq ▸ h I hIS⟩
@[simp] lemma mem_iInf {ι : Sort*} {I : ι → RhoIdeal ρ} {x : X} :
    x ∈ (⨅ i, I i) ↔ ∀ i, x ∈ I i := by
  rw [← mem_asIdeal, asIdeal_iInf, Ideal.mem_iInf]; rfl
/-- Proposition 3.15: `RhoIdeal ρ` is a distributive lattice. -/
instance instDistribLattice : DistribLattice (RhoIdeal ρ) where
  toLattice := CompleteLattice.toLattice
  le_sup_inf I J K := le_iff.2 (by simp only [asIdeal_inf, asIdeal_sup]; exact le_sup_inf)
end RhoIdeal

/-- Smallest $\rho$-ideal of `X` containing a given ideal `I : Ideal X`. -/
def rhoClosure (ρ : Operation X Y) (I : Ideal X) : RhoIdeal ρ :=
  sInf {J : RhoIdeal ρ | I ≤ J.asIdeal}
lemma le_rhoClosure (ρ : Operation X Y) (I : Ideal X) : I ≤ (rhoClosure ρ I).asIdeal := by
  rw [rhoClosure, RhoIdeal.asIdeal_sInf]; exact le_sInf fun _ ⟨_, hJ, hEq⟩ ↦ hEq ▸ hJ
lemma rhoClosure_le_iff {ρ : Operation X Y} {I : Ideal X} {J : RhoIdeal ρ} :
    rhoClosure ρ I ≤ J ↔ I ≤ J.asIdeal :=
  ⟨fun h ↦ (le_rhoClosure ρ I).trans h,
    fun h ↦ by rw [rhoClosure]; exact sInf_le (α := RhoIdeal ρ) (Set.mem_ofPred.2 h)⟩

end Proposition315

section Prop316AndThm317

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

@[simp] lemma idealFst_inf {ρ : Operation X Y} (K₁ K₂ : Ideal (Semidirect ρ)) :
    idealFst (K₁ ⊓ K₂) = idealFst K₁ ⊓ idealFst K₂ := by ext x; simp
@[simp] lemma idealSnd_inf {ρ : Operation X Y} (K₁ K₂ : Ideal (Semidirect ρ)) :
    idealSnd (K₁ ⊓ K₂) = idealSnd K₁ ⊓ idealSnd K₂ := by ext u; simp
@[simp] lemma idealFst_comap_sndHom (ρ : Operation X Y) (Q : Ideal Y) :
    idealFst (Ideal.comap (Semidirect.sndHom ρ) Q) = ⊤ := by ext x; simp
@[simp] lemma idealSnd_comap_sndHom (ρ : Operation X Y) (Q : Ideal Y) :
    idealSnd (Ideal.comap (Semidirect.sndHom ρ) Q) = Q := by ext u; simp
lemma le_comap_sndHom_iff {ρ : Operation X Y} (K : Ideal (Semidirect ρ)) (Q : Ideal Y) :
    K ≤ Ideal.comap (Semidirect.sndHom ρ) Q ↔ idealSnd K ≤ Q := by
  refine ⟨fun h u hu ↦ by simpa using h ((mem_idealSnd K u).1 hu), fun h p hp ↦ ?_⟩
  rw [Ideal.mem_comap, Semidirect.sndHom_apply]; exact h ((mem_semidirect_ideal_iff K p).1 hp).2

/-- Proposition 3.16(1): if `Q : Ideal Y` is prime, then `⊤ ⋊ Q` (`comap sndHom Q`) is prime
in `Semidirect ρ`. -/
theorem isPrime_comap_sndHom {ρ : Operation X Y} {Q : Ideal Y} (hQ : Q.IsPrime) :
    (Ideal.comap (Semidirect.sndHom ρ) Q).IsPrime := by
  rw [Ideal.isPrime_iff_inf_le]; refine ⟨fun htop ↦ ?_, fun K₁ K₂ hinf ↦ ?_⟩
  · apply hQ.ne_top; rw [← idealSnd_comap_sndHom ρ Q, htop, idealSnd_top]
  · have hinfSnd : idealSnd K₁ ⊓ idealSnd K₂ ≤ Q := by
      rw [← idealSnd_inf, ← idealSnd_comap_sndHom ρ Q]; exact idealSnd_mono hinf
    exact ((Ideal.isPrime_iff_inf_le.1 hQ).2 (idealSnd K₁) (idealSnd K₂) hinfSnd).imp
      (le_comap_sndHom_iff K₁ Q).2 (le_comap_sndHom_iff K₂ Q).2

/-- Disproof of literal Proposition 3.16(2): `P ⋊ ker(ρ^P)` need not even be an ideal (let alone
prime) for a $\rho$-prime ideal `P`. -/
theorem prop_3_16_part2_not_forall :
    ¬ ∀ (X Y : Type) [LAlgebra X] [LAlgebra Y] (ρ : Operation X Y) (P : Ideal X)
        (hP : IsRhoPrime ρ P),
      ∃ K : Ideal (Semidirect ρ),
        (K : Set (Semidirect ρ)) =
          {p : Semidirect ρ |
            p.fst ∈ P ∧ p.snd ∈ quotOpKerSet (ρ := ρ) P hP.isRhoIdeal.forall_mem} ∧
        K.IsPrime := by
  intro h
  obtain ⟨K, hK, _⟩ := h (BooleanAsLAlgebra (Fin 2 → Bool)) (BooleanAsLAlgebra (Fin 2 → Bool))
    finTwoDiagSwapOp ⊥ isRhoPrime_bot_finTwoDiagSwapOp
  exact lemma_3_13_part1_ker_not_ideal ⟨K, hK⟩

private lemma semidirect_le_semidirectMaxIdeal_of_isRhoIdeal {ρ : Operation X Y}
    (K : Ideal (Semidirect ρ)) {P : Ideal X} (hP : IsRhoIdeal ρ P) :
    K ≤ semidirectMaxIdeal ρ P hP ↔ idealFst K ≤ P := by
  refine ⟨fun h ↦ by simpa [idealFst_semidirectMaxIdeal] using idealFst_mono h, fun h p hp ↦ ?_⟩
  rw [mem_semidirect_ideal_iff] at hp; rw [mem_semidirectMaxIdeal]
  have hs : idealSnd K ≤ maxSndIdeal ρ (idealFst K) (idealFst_isRhoIdeal K) :=
    le_maxSndIdeal_iff.2 fun u hu ↦ by
      rw [mem_quotOpKerSet]; exact theorem_3_8_quotFirstOp_eq_id K u hu
  exact ⟨h hp.1, maxSndIdeal_mono hP (idealFst_isRhoIdeal K) h (hs hp.2)⟩

private lemma semidirect_le_semidirectMaxIdeal_iff {ρ : Operation X Y}
    (K : Ideal (Semidirect ρ)) (P : RhoPrimeSpectrum ρ) :
    K ≤ semidirectMaxIdeal ρ P.asIdeal P.isRhoPrime.isRhoIdeal ↔ idealFst K ≤ P.asIdeal :=
  semidirect_le_semidirectMaxIdeal_of_isRhoIdeal K P.isRhoPrime.isRhoIdeal

/-- Repaired Proposition 3.16(2): if `P` is a $\rho$-prime ideal of `X`, then
`semidirectMaxIdeal ρ P hP.isRhoIdeal` (`P ⋊ maxSndIdeal ρ P hP.isRhoIdeal`) is a prime ideal of
`Semidirect ρ`. -/
theorem isPrime_semidirectMaxIdeal {ρ : Operation X Y} {P : Ideal X} (hP : IsRhoPrime ρ P) :
    (semidirectMaxIdeal ρ P hP.isRhoIdeal).IsPrime := by
  rw [Ideal.isPrime_iff_inf_le]; refine ⟨fun htop ↦ ?_, fun K₁ K₂ hinf ↦ ?_⟩
  · apply hP.ne_top; rw [← idealFst_semidirectMaxIdeal ρ P hP.isRhoIdeal, htop, idealFst_top]
  · have hinfFst : idealFst K₁ ⊓ idealFst K₂ ≤ P := by
      rw [← idealFst_inf, ← idealFst_semidirectMaxIdeal ρ P hP.isRhoIdeal]
      exact idealFst_mono hinf
    exact (hP.inf_le (idealFst_isRhoIdeal K₁) (idealFst_isRhoIdeal K₂) hinfFst).imp
      (semidirect_le_semidirectMaxIdeal_of_isRhoIdeal K₁ hP.isRhoIdeal).2
      (semidirect_le_semidirectMaxIdeal_of_isRhoIdeal K₂ hP.isRhoIdeal).2

/-- Exact intersection identity for `quotOpKerSet`:
`quotOpKerSet (P₁ ⊓ P₂) = quotOpKerSet P₁ ∩ quotOpKerSet P₂`. -/
theorem quotOpKerSet_inf {ρ : Operation X Y} {P₁ P₂ : Ideal X}
    (h1 : IsRhoIdeal ρ P₁) (h2 : IsRhoIdeal ρ P₂) :
    quotOpKerSet (ρ := ρ) (P₁ ⊓ P₂) (isRhoIdeal_inf h1 h2).forall_mem =
      quotOpKerSet (ρ := ρ) P₁ h1.forall_mem ∩ quotOpKerSet (ρ := ρ) P₂ h2.forall_mem := by
  ext u; rw [Set.mem_inter_iff, mem_quotOpKerSet_iff_forall_equivMod (isRhoIdeal_inf h1 h2),
    mem_quotOpKerSet_iff_forall_equivMod h1, mem_quotOpKerSet_iff_forall_equivMod h2]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩, fun ⟨h1u, h2u⟩ y ↦ ?_⟩
  · have hy := (Ideal.equivMod_iff _).1 (h y); exact (Ideal.equivMod_iff _).2 ⟨hy.1.1, hy.2.1⟩
  · have hy := (Ideal.equivMod_iff _).1 (h y); exact (Ideal.equivMod_iff _).2 ⟨hy.1.2, hy.2.2⟩
  · exact (Ideal.equivMod_iff _).2 ⟨⟨((Ideal.equivMod_iff _).1 (h1u y)).1,
      ((Ideal.equivMod_iff _).1 (h2u y)).1⟩,
      ⟨((Ideal.equivMod_iff _).1 (h1u y)).2, ((Ideal.equivMod_iff _).1 (h2u y)).2⟩⟩

/-- Exact intersection identity for `maxSndIdeal`. -/
theorem maxSndIdeal_inf {ρ : Operation X Y} {P₁ P₂ : Ideal X}
    (h1 : IsRhoIdeal ρ P₁) (h2 : IsRhoIdeal ρ P₂) :
    maxSndIdeal ρ (P₁ ⊓ P₂) (isRhoIdeal_inf h1 h2) =
      maxSndIdeal ρ P₁ h1 ⊓ maxSndIdeal ρ P₂ h2 := by
  apply eq_of_forall_le_iff; intro W
  rw [le_maxSndIdeal_iff, quotOpKerSet_inf h1 h2, Set.subset_inter_iff,
    ← le_maxSndIdeal_iff, ← le_maxSndIdeal_iff, le_inf_iff]

/-- Corrected bridge lemma replacing the reversed inclusion in Theorem 3.17's proof: if
`P₁ ⊓ P₂ ≤ P`, then `maxSndIdeal ρ P₁ ⊓ maxSndIdeal ρ P₂ ≤ maxSndIdeal ρ P`. -/
theorem inf_maxSndIdeal_le_of_inf_le {ρ : Operation X Y} {P P₁ P₂ : Ideal X}
    (hP : IsRhoIdeal ρ P) (h1 : IsRhoIdeal ρ P₁) (h2 : IsRhoIdeal ρ P₂)
    (hinf : P₁ ⊓ P₂ ≤ P) :
    maxSndIdeal ρ P₁ h1 ⊓ maxSndIdeal ρ P₂ h2 ≤ maxSndIdeal ρ P hP := by
  rw [← maxSndIdeal_inf h1 h2]; exact maxSndIdeal_mono hP (isRhoIdeal_inf h1 h2) hinf

theorem inf_semidirectMaxIdeal_le_of_inf_le {ρ : Operation X Y} {P P₁ P₂ : Ideal X}
    (hP : IsRhoIdeal ρ P) (h1 : IsRhoIdeal ρ P₁) (h2 : IsRhoIdeal ρ P₂)
    (hinf : P₁ ⊓ P₂ ≤ P) :
    semidirectMaxIdeal ρ P₁ h1 ⊓ semidirectMaxIdeal ρ P₂ h2 ≤ semidirectMaxIdeal ρ P hP := by
  intro p ⟨hp1, hp2⟩
  have h1' := (mem_semidirectMaxIdeal P₁ h1 p).1 hp1
  have h2' := (mem_semidirectMaxIdeal P₂ h2 p).1 hp2
  exact (mem_semidirectMaxIdeal P hP p).2
    ⟨hinf ⟨h1'.1, h2'.1⟩, inf_maxSndIdeal_le_of_inf_le hP h1 h2 hinf ⟨h1'.2, h2'.2⟩⟩

/-- Disproof of literal Theorem 3.17(2) (`Q = ker(ρ^P)`): `semidirectMaxIdeal finTwoDiagSwapOp ⊥`
is a prime ideal `K` with `idealFst K ≠ ⊤`, yet `(idealSnd K : Set _) ≠ quotOpKerSet ⊥ _`
(`{1} ≠ {1, 0}`). -/
theorem theorem_3_17_literal_false :
    ∃ K : Ideal (Semidirect finTwoDiagSwapOp),
      K.IsPrime ∧ idealFst K ≠ ⊤ ∧
        (idealSnd K : Set (BooleanAsLAlgebra (Fin 2 → Bool))) ≠
          quotOpKerSet (ρ := finTwoDiagSwapOp) (idealFst K) (idealFst_invariant K) := by
  have hP := isRhoPrime_bot_finTwoDiagSwapOp
  let K := semidirectMaxIdeal finTwoDiagSwapOp ⊥ hP.isRhoIdeal
  refine ⟨K, isPrime_semidirectMaxIdeal hP, by simp [K, bot_ne_top_fin2_bool], fun heq ↦ ?_⟩
  have h0ker : (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈
      quotOpKerSet (ρ := finTwoDiagSwapOp) (idealFst K) (idealFst_invariant K) := by
    rw [quotOpKerSet_eq_of_eq (idealFst_isRhoIdeal K) hP.isRhoIdeal
      (idealFst_semidirectMaxIdeal _ _ _), mem_quotOpKerSet_iff_forall_equivMod hP.isRhoIdeal]
    intro y
    have h0eq : (0 : BooleanAsLAlgebra (Fin 2 → Bool)).val 0 =
        (0 : BooleanAsLAlgebra (Fin 2 → Bool)).val 1 := by simp [BooleanAsLAlgebra.val_zero]
    rw [finTwoDiagSwapOp_apply, ite_eq_left_iff.2 (fun h ↦ absurd h0eq h)]
    exact Ideal.equivMod_refl _ y
  rw [← heq] at h0ker
  have h0m : (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈
      maxSndIdeal finTwoDiagSwapOp ⊥ hP.isRhoIdeal := by simpa [K] using h0ker
  have he0mem : fin2E0 ∈ maxSndIdeal finTwoDiagSwapOp ⊥ hP.isRhoIdeal :=
    (maxSndIdeal _ _ _).mem_of_le h0m (BoundedLAlgebra.zero_le fin2E0)
  have he0ker := (mem_quotOpKerSet_iff_forall_equivMod hP.isRhoIdeal _).1
    ((le_maxSndIdeal_iff.1 le_rfl) he0mem) fin2E0
  have hswap : finTwoDiagSwapOp fin2E0 fin2E0 = fin2E1 := by
    refine fin2_ext ?_ ?_ <;> simp [finTwoDiagSwapOp_apply, fin2E0, fin2E1]
  have hl : lMul fin2E1 fin2E0 = fin2E0 := by
    refine fin2_ext ?_ ?_ <;> simp [fin2_lMul_val, fin2E0, fin2E1]
  have h1 := Ideal.mem_bot.1 ((Ideal.equivMod_iff _).1 (hswap ▸ he0ker)).1
  have hv := congrArg (fun x : BooleanAsLAlgebra (Fin 2 → Bool) ↦ x.val 1) (hl ▸ h1)
  simp [fin2E0, BooleanAsLAlgebra.val_one] at hv

/-- Universal disproof of the literal `Q = ker(ρ^P)` claim in Theorem 3.17. -/
theorem theorem_3_17_not_forall :
    ¬ ∀ (X Y : Type) [LAlgebra X] [LAlgebra Y] (ρ : Operation X Y) (K : Ideal (Semidirect ρ)),
      K.IsPrime →
        (idealFst K = ⊤ ∧ (idealSnd K).IsPrime) ∨
        (IsRhoPrime ρ (idealFst K) ∧
          (idealSnd K : Set Y) = quotOpKerSet (ρ := ρ) (idealFst K) (idealFst_invariant K)) := by
  intro h; obtain ⟨K, hKp, hne, hset⟩ := theorem_3_17_literal_false
  rcases h (BooleanAsLAlgebra (Fin 2 → Bool)) (BooleanAsLAlgebra (Fin 2 → Bool))
      finTwoDiagSwapOp K hKp with ⟨htop, _⟩ | ⟨_, hker⟩
  · exact hne htop
  · exact hset hker

/-- Repaired Theorem 3.17: exact characterization of prime ideals of `Semidirect ρ`. -/
theorem isPrime_semidirect_iff {ρ : Operation X Y} (K : Ideal (Semidirect ρ)) :
    K.IsPrime ↔
      (idealFst K = ⊤ ∧ (idealSnd K).IsPrime) ∨
      (∃ hP : IsRhoPrime ρ (idealFst K),
        idealSnd K = maxSndIdeal ρ (idealFst K) hP.isRhoIdeal) := by
  constructor
  · intro hK
    rcases (Ideal.isPrime_iff.1 hK).2 (Ideal.ker (Semidirect.sndHom ρ)) with hker | hlImp
    · left
      have hfst : idealFst K = ⊤ := top_unique <|
        (show (⊤ : Ideal X) = idealFst (Ideal.ker (Semidirect.sndHom ρ)) by ext x; simp).trans_le
          (idealFst_mono hker)
      refine ⟨hfst, (Ideal.isPrime_iff_inf_le).2 ⟨fun htop ↦ ?_, fun U₁ U₂ hinf ↦ ?_⟩⟩
      · exact hK.ne_top (ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [hfst]) (by simp [htop]))
      · have hM : Ideal.comap (Semidirect.sndHom ρ) U₁ ⊓
            Ideal.comap (Semidirect.sndHom ρ) U₂ ≤ K := by
          intro p ⟨hp1, hp2⟩; rw [mem_semidirect_ideal_iff, hfst]
          rw [SetLike.mem_coe, Ideal.mem_comap, Semidirect.sndHom_apply] at hp1 hp2
          exact ⟨trivial, hinf ⟨hp1, hp2⟩⟩
        exact ((Ideal.isPrime_iff_inf_le.1 hK).2 _ _ hM).imp
          (fun h1 ↦ by simpa [idealSnd_comap_sndHom] using idealSnd_mono h1)
          (fun h2 ↦ by simpa [idealSnd_comap_sndHom] using idealSnd_mono h2)
    · right
      have hK_eq_max : K = semidirectMaxIdeal ρ (idealFst K) (idealFst_isRhoIdeal K) := by
        apply ideal_eq_of_idealFst_eq_of_idealSnd_eq (idealFst_semidirectMaxIdeal _ _ _).symm
        rw [idealSnd_semidirectMaxIdeal]; apply _root_.le_antisymm
        · exact le_maxSndIdeal_iff.2 fun u hu ↦ by
            rw [mem_quotOpKerSet]; exact theorem_3_8_quotFirstOp_eq_id K u hu
        · rw [← idealSnd_lImp_ker_sndHom_eq_maxSndIdeal]; exact idealSnd_mono hlImp
      have hsnd_eq := congrArg idealSnd hK_eq_max
      rw [idealSnd_semidirectMaxIdeal] at hsnd_eq
      have hne_top : idealFst K ≠ ⊤ := fun htop ↦ hK.ne_top <|
        ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [htop]) <| by
          rw [hsnd_eq, idealSnd_top, eq_top_iff, le_maxSndIdeal_iff]
          have hsub : (⊤ : Set Y) ⊆ quotOpKerSet (ρ := ρ) (⊤ : Ideal X)
              (isRhoIdeal_top ρ).forall_mem := fun _ _ ↦
            (mem_quotOpKerSet_iff_forall_equivMod (isRhoIdeal_top ρ) _).2 fun _ ↦
              (Ideal.equivMod_iff _).2 ⟨trivial, trivial⟩
          exact hsub.trans (quotOpKerSet_subset_of_le (idealFst_isRhoIdeal K)
            (isRhoIdeal_top ρ) htop.ge)
      refine ⟨⟨idealFst_isRhoIdeal K, hne_top, fun P₁ P₂ h1 h2 hinf ↦ ?_⟩, hsnd_eq⟩
      have hM : semidirectMaxIdeal ρ P₁ h1 ⊓ semidirectMaxIdeal ρ P₂ h2 ≤ K :=
        hK_eq_max ▸ inf_semidirectMaxIdeal_le_of_inf_le (idealFst_isRhoIdeal K) h1 h2 hinf
      exact ((Ideal.isPrime_iff_inf_le.1 hK).2 _ _ hM).imp
        (fun hM1 ↦ by simpa [idealFst_semidirectMaxIdeal] using idealFst_mono hM1)
        (fun hM2 ↦ by simpa [idealFst_semidirectMaxIdeal] using idealFst_mono hM2)
  · rintro (⟨hfst, hsnd⟩ | ⟨hP, hsnd⟩)
    · rw [ideal_eq_of_idealFst_eq_of_idealSnd_eq (K₁ := K)
        (K₂ := Ideal.comap (Semidirect.sndHom ρ) (idealSnd K)) (by simp [hfst]) (by simp)]
      exact isPrime_comap_sndHom hsnd
    · rw [ideal_eq_of_idealFst_eq_of_idealSnd_eq (K₁ := K)
        (K₂ := semidirectMaxIdeal ρ (idealFst K) hP.isRhoIdeal) (by simp) (by simp [hsnd])]
      exact isPrime_semidirectMaxIdeal hP

/-- Theorem 3.17 (spectrum bijection): `PrimeSpectrum (Semidirect ρ) ≃ RhoPrimeSpectrum ρ ⊕
PrimeSpectrum Y`. -/
noncomputable def specSemidirectEquiv (ρ : Operation X Y) :
    PrimeSpectrum (Semidirect ρ) ≃ RhoPrimeSpectrum ρ ⊕ PrimeSpectrum Y where
  toFun K := by
    classical
    exact if h : idealFst K.asIdeal = ⊤ then
      Sum.inr ⟨idealSnd K.asIdeal,
        ((isPrime_semidirect_iff K.asIdeal).1 K.isPrime).elim And.right
          fun ⟨hP, _⟩ ↦ absurd h hP.ne_top⟩
    else
      Sum.inl ⟨idealFst K.asIdeal,
        ((isPrime_semidirect_iff K.asIdeal).1 K.isPrime).elim
          (fun ⟨htop, _⟩ ↦ absurd htop h) fun ⟨hP, _⟩ ↦ hP⟩
  invFun
    | Sum.inl P => ⟨semidirectMaxIdeal ρ P.asIdeal P.isRhoPrime.isRhoIdeal,
        isPrime_semidirectMaxIdeal P.isRhoPrime⟩
    | Sum.inr Q => ⟨Ideal.comap (Semidirect.sndHom ρ) Q.asIdeal,
        isPrime_comap_sndHom Q.isPrime⟩
  left_inv K := by
    classical
    dsimp only; split_ifs with h
    · exact PrimeSpectrum.ext (ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [h]) (by simp))
    · rcases (isPrime_semidirect_iff K.asIdeal).1 K.isPrime with ⟨htop, _⟩ | ⟨_, hsnd⟩
      · exact absurd htop h
      · exact PrimeSpectrum.ext
          (ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp) (by simp [hsnd]))
  right_inv x := by
    classical
    rcases x with P | Q <;> dsimp only <;> split_ifs with h
    · exact absurd h (by rw [idealFst_semidirectMaxIdeal]; exact P.isRhoPrime.ne_top)
    · congr 1; exact RhoPrimeSpectrum.ext (idealFst_semidirectMaxIdeal _ _ _)
    · congr 1; exact PrimeSpectrum.ext (idealSnd_comap_sndHom _ _)
    · exact absurd (idealFst_comap_sndHom ρ Q.asIdeal) h

@[simp] lemma specSemidirectEquiv_symm_inl (ρ : Operation X Y) (P : RhoPrimeSpectrum ρ) :
    (specSemidirectEquiv ρ).symm (Sum.inl P) =
      ⟨semidirectMaxIdeal ρ P.asIdeal P.isRhoPrime.isRhoIdeal,
        isPrime_semidirectMaxIdeal P.isRhoPrime⟩ := by rw [specSemidirectEquiv]; rfl
@[simp] lemma specSemidirectEquiv_symm_inr (ρ : Operation X Y) (Q : PrimeSpectrum Y) :
    (specSemidirectEquiv ρ).symm (Sum.inr Q) =
      ⟨Ideal.comap (Semidirect.sndHom ρ) Q.asIdeal, isPrime_comap_sndHom Q.isPrime⟩ := by
  rw [specSemidirectEquiv]; rfl
lemma specSemidirectEquiv_of_idealFst_eq_top (ρ : Operation X Y)
    (K : PrimeSpectrum (Semidirect ρ)) (h : idealFst K.asIdeal = ⊤) :
    ∃ (hQ : (idealSnd K.asIdeal).IsPrime),
      specSemidirectEquiv ρ K = Sum.inr ⟨idealSnd K.asIdeal, hQ⟩ := by
  rcases (isPrime_semidirect_iff K.asIdeal).1 K.isPrime with ⟨_, hQ⟩ | ⟨hP, _⟩
  · refine ⟨hQ, (specSemidirectEquiv ρ).symm.injective ?_⟩
    rw [Equiv.symm_apply_apply, specSemidirectEquiv_symm_inr]
    exact PrimeSpectrum.ext (ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [h]) (by simp))
  · exact absurd h hP.ne_top
lemma specSemidirectEquiv_of_idealFst_ne_top (ρ : Operation X Y)
    (K : PrimeSpectrum (Semidirect ρ)) (h : idealFst K.asIdeal ≠ ⊤) :
    ∃ (hP : IsRhoPrime ρ (idealFst K.asIdeal)),
      specSemidirectEquiv ρ K = Sum.inl ⟨idealFst K.asIdeal, hP⟩ := by
  rcases (isPrime_semidirect_iff K.asIdeal).1 K.isPrime with ⟨htop, _⟩ | ⟨hP, hsnd⟩
  · exact absurd htop h
  · refine ⟨hP, (specSemidirectEquiv ρ).symm.injective ?_⟩
    rw [Equiv.symm_apply_apply, specSemidirectEquiv_symm_inl]
    exact PrimeSpectrum.ext (ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp) (by simp [hsnd]))

end Prop316AndThm317

section Remark318

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

namespace RhoPrimeSpectrum

/-- Basic open set `U_J = {P ∈ ρSpec(X) | ¬ J ≤ P}` of `RhoPrimeSpectrum ρ` for `J : RhoIdeal ρ`.
-/
def rhoBasicOpen {ρ : Operation X Y} (J : RhoIdeal ρ) : Set (RhoPrimeSpectrum ρ) :=
  {P : RhoPrimeSpectrum ρ | ¬ J.asIdeal ≤ P.asIdeal}

lemma rhoBasicOpen_def {ρ : Operation X Y} (J : RhoIdeal ρ) :
    rhoBasicOpen J = {P : RhoPrimeSpectrum ρ | ¬ J.asIdeal ≤ P.asIdeal} := by rfl
@[simp] lemma mem_rhoBasicOpen_iff {ρ : Operation X Y} {J : RhoIdeal ρ} {P : RhoPrimeSpectrum ρ} :
    P ∈ rhoBasicOpen J ↔ ¬ J.asIdeal ≤ P.asIdeal := Iff.rfl
@[simp] lemma rhoBasicOpen_bot (ρ : Operation X Y) : rhoBasicOpen (⊥ : RhoIdeal ρ) = ∅ := by
  ext P; simp [bot_le]
@[simp] lemma rhoBasicOpen_top (ρ : Operation X Y) :
    rhoBasicOpen (⊤ : RhoIdeal ρ) = Set.univ := by ext P; simp [P.isRhoPrime.ne_top]
@[simp] lemma rhoBasicOpen_inf {ρ : Operation X Y} (J₁ J₂ : RhoIdeal ρ) :
    rhoBasicOpen (J₁ ⊓ J₂) = rhoBasicOpen J₁ ∩ rhoBasicOpen J₂ := by
  ext P; simp only [mem_rhoBasicOpen_iff, RhoIdeal.asIdeal_inf, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun h1 ↦ h (inf_le_left.trans h1), fun h2 ↦ h (inf_le_right.trans h2)⟩,
    fun ⟨h1, h2⟩ hinf ↦ (P.isRhoPrime.inf_le J₁.isRhoIdeal J₂.isRhoIdeal hinf).elim h1 h2⟩
lemma rhoBasicOpen_sSup {ρ : Operation X Y} (S : Set (RhoIdeal ρ)) :
    rhoBasicOpen (sSup S) = ⋃ J ∈ S, rhoBasicOpen J := by
  ext P; simp only [mem_rhoBasicOpen_iff, RhoIdeal.asIdeal_sSup, sSup_le_iff, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_iUnion, exists_prop]
  push Not; rfl
lemma rhoBasicOpen_iSup {ρ : Operation X Y} {ι : Sort*} (J : ι → RhoIdeal ρ) :
    rhoBasicOpen (⨆ i, J i) = ⋃ i, rhoBasicOpen (J i) := by
  ext P; simp only [mem_rhoBasicOpen_iff, RhoIdeal.asIdeal_iSup, iSup_le_iff, Set.mem_iUnion]
  push Not; rfl
lemma rhoBasicOpen_mono {ρ : Operation X Y} {J₁ J₂ : RhoIdeal ρ} (h : J₁ ≤ J₂) :
    rhoBasicOpen J₁ ⊆ rhoBasicOpen J₂ := fun _ hP h2 ↦ hP ((RhoIdeal.le_iff.1 h).trans h2)

/-- For every ideal `I : Ideal X`, `{P | ¬ I ≤ P.asIdeal}` equals `rhoBasicOpen (rhoClosure ρ I)`.
-/
theorem rhoBasicOpen_rhoClosure (ρ : Operation X Y) (I : Ideal X) :
    {P : RhoPrimeSpectrum ρ | ¬ I ≤ P.asIdeal} = rhoBasicOpen (rhoClosure ρ I) := by
  ext P; simp only [Set.mem_ofPred_eq, mem_rhoBasicOpen_iff]
  exact not_congr (rhoClosure_le_iff (J := P.toRhoIdeal)).symm

/-- Canonical Zariski topology on `RhoPrimeSpectrum ρ` whose open sets are `rhoBasicOpen J` for
`J : RhoIdeal ρ`. -/
instance instTopologicalSpace (ρ : Operation X Y) : TopologicalSpace (RhoPrimeSpectrum ρ) where
  IsOpen U := ∃ J : RhoIdeal ρ, rhoBasicOpen J = U
  isOpen_univ := ⟨⊤, rhoBasicOpen_top ρ⟩
  isOpen_inter := by rintro _ _ ⟨J₁, rfl⟩ ⟨J₂, rfl⟩; exact ⟨J₁ ⊓ J₂, rhoBasicOpen_inf J₁ J₂⟩
  isOpen_sUnion S hS := by
    refine ⟨sSup {J : RhoIdeal ρ | rhoBasicOpen J ∈ S}, ?_⟩
    rw [rhoBasicOpen_sSup]; ext P
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sUnion]
    exact ⟨fun ⟨J, hJS, hP⟩ ↦ ⟨rhoBasicOpen J, hJS, hP⟩,
      fun ⟨U, hUS, hPU⟩ ↦ let ⟨J, hJ⟩ := hS U hUS; ⟨J, hJ.symm ▸ hUS, hJ ▸ hPU⟩⟩

theorem isOpen_iff_exists {ρ : Operation X Y} {U : Set (RhoPrimeSpectrum ρ)} :
    IsOpen U ↔ ∃ J : RhoIdeal ρ, rhoBasicOpen J = U := Iff.rfl
theorem isOpen_rhoBasicOpen {ρ : Operation X Y} (J : RhoIdeal ρ) :
    IsOpen (rhoBasicOpen J) := ⟨J, rfl⟩
theorem isTopologicalBasis_rhoBasicOpen (ρ : Operation X Y) :
    TopologicalSpace.IsTopologicalBasis (Set.range (rhoBasicOpen (ρ := ρ))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨J, hJ⟩ ↦ hJ ▸ isOpen_rhoBasicOpen J) ?_
  rintro P U hPU hU; obtain ⟨J, rfl⟩ := isOpen_iff_exists.mp hU
  exact ⟨rhoBasicOpen J, ⟨J, rfl⟩, hPU, Set.Subset.rfl⟩

instance instT0Space (ρ : Operation X Y) : T0Space (RhoPrimeSpectrum ρ) := by
  rw [t0Space_iff_inseparable]; intro P Q hPQ; ext1; apply _root_.le_antisymm
  · by_contra hle
    exact mem_rhoBasicOpen_iff.mp ((hPQ.mem_open_iff (isOpen_rhoBasicOpen P.toRhoIdeal)).mpr
      (mem_rhoBasicOpen_iff.mpr hle)) le_rfl
  · by_contra hle
    exact mem_rhoBasicOpen_iff.mp ((hPQ.mem_open_iff (isOpen_rhoBasicOpen Q.toRhoIdeal)).mp
      (mem_rhoBasicOpen_iff.mpr hle)) le_rfl

/-- Inclusion from `{P ∈ PrimeSpectrum X | IsRhoIdeal ρ P}` into `RhoPrimeSpectrum ρ`. -/
def fromPrimeSpectrum (ρ : Operation X Y) :
    {P : PrimeSpectrum X // IsRhoIdeal ρ P.asIdeal} → RhoPrimeSpectrum ρ :=
  fun P ↦ ⟨P.1.asIdeal, isRhoPrime_of_isPrime P.1.isPrime P.2⟩

@[simp] lemma asIdeal_fromPrimeSpectrum (ρ : Operation X Y)
    (P : {P : PrimeSpectrum X // IsRhoIdeal ρ P.asIdeal}) :
    (fromPrimeSpectrum ρ P).asIdeal = P.1.asIdeal := by rfl
lemma fromPrimeSpectrum_injective (ρ : Operation X Y) :
    Function.Injective (fromPrimeSpectrum ρ) := fun _ _ h ↦
  Subtype.ext (PrimeSpectrum.ext (congrArg RhoPrimeSpectrum.asIdeal h))

/-- `fromPrimeSpectrum ρ` is a topological embedding: on `PrimeSpectrum X ∩ ρSpec(X)`, the
Zariski topology of `RhoPrimeSpectrum ρ` agrees with the subspace topology from `PrimeSpectrum X`.
-/
theorem fromPrimeSpectrum_isEmbedding (ρ : Operation X Y) :
    Topology.IsEmbedding (fromPrimeSpectrum ρ) := by
  refine Topology.IsEmbedding.mk (Topology.IsInducing.mk ?_) (fromPrimeSpectrum_injective ρ)
  rw [TopologicalSpace.ext_iff]; intro s; rw [isOpen_induced_iff, isOpen_induced_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩; obtain ⟨I, rfl⟩ := (PrimeSpectrum.isOpen_iff_exists).1 hU
    refine ⟨rhoBasicOpen (rhoClosure ρ I), isOpen_rhoBasicOpen _, ?_⟩
    ext P; simp only [Set.mem_preimage, mem_rhoBasicOpen_iff, PrimeSpectrum.mem_basicOpen_iff,
      asIdeal_fromPrimeSpectrum]
    exact not_congr (rhoClosure_le_iff (J := ⟨P.1.asIdeal, P.2⟩))
  · rintro ⟨V, hV, rfl⟩; obtain ⟨J, rfl⟩ := isOpen_iff_exists.1 hV
    refine ⟨PrimeSpectrum.basicOpen J.asIdeal, PrimeSpectrum.isOpen_basicOpen _, ?_⟩
    ext P; simp [PrimeSpectrum.mem_basicOpen_iff, mem_rhoBasicOpen_iff]

theorem fromPrimeSpectrum_continuous (ρ : Operation X Y) : Continuous (fromPrimeSpectrum ρ) :=
  (fromPrimeSpectrum_isEmbedding ρ).continuous

end RhoPrimeSpectrum

/-- Explicit image of `PrimeSpectrum.basicOpen K` under `specSemidirectEquiv ρ` (Remark 3.18). -/
theorem specSemidirectEquiv_image_basicOpen (ρ : Operation X Y) (K : Ideal (Semidirect ρ)) :
    specSemidirectEquiv ρ '' PrimeSpectrum.basicOpen K =
      Sum.inl '' RhoPrimeSpectrum.rhoBasicOpen ⟨idealFst K, idealFst_isRhoIdeal K⟩ ∪
        Sum.inr '' PrimeSpectrum.basicOpen (idealSnd K) := by
  rw [(specSemidirectEquiv ρ).image_eq_preimage_symm]; ext z
  rcases z with P | Q
  · simp [specSemidirectEquiv_symm_inl, PrimeSpectrum.mem_basicOpen_iff,
      semidirect_le_semidirectMaxIdeal_iff]
  · simp [specSemidirectEquiv_symm_inr, PrimeSpectrum.mem_basicOpen_iff, le_comap_sndHom_iff]

/-- Remark 3.18: `specSemidirectEquiv ρ` is an open map. -/
theorem specSemidirectEquiv_isOpenMap (ρ : Operation X Y) :
    IsOpenMap (specSemidirectEquiv ρ) := by
  intro U hU; obtain ⟨K, rfl⟩ := (PrimeSpectrum.isOpen_iff_exists).1 hU
  rw [specSemidirectEquiv_image_basicOpen, isOpen_sum_iff]; refine ⟨?_, ?_⟩
  · convert RhoPrimeSpectrum.isOpen_rhoBasicOpen ⟨idealFst K, idealFst_isRhoIdeal K⟩
    ext P; simp
  · convert PrimeSpectrum.isOpen_basicOpen (idealSnd K)
    ext Q; simp

/-- Equivalently, `(specSemidirectEquiv ρ).symm` is continuous. -/
theorem continuous_specSemidirectEquiv_symm (ρ : Operation X Y) :
    Continuous (specSemidirectEquiv ρ).symm := by
  rw [continuous_def]; intro U hU; rw [← (specSemidirectEquiv ρ).image_eq_preimage_symm]
  exact specSemidirectEquiv_isOpenMap ρ U hU

/-- When `ρ u = Hom.id X` for all `u : Y`, `specSemidirectEquiv ρ` upgrades to a homeomorphism
`PrimeSpectrum (Semidirect ρ) ≃ₜ RhoPrimeSpectrum ρ ⊕ PrimeSpectrum Y`. -/
noncomputable def specSemidirectHomeomorphOfTriv (ρ : Operation X Y)
    (hρ : ∀ u : Y, ρ u = Hom.id X) :
    PrimeSpectrum (Semidirect ρ) ≃ₜ RhoPrimeSpectrum ρ ⊕ PrimeSpectrum Y where
  toEquiv := specSemidirectEquiv ρ
  continuous_invFun := continuous_specSemidirectEquiv_symm ρ
  continuous_toFun := by
    rw [continuous_def]; intro W hW; rw [isOpen_sum_iff] at hW
    obtain ⟨J, hJ⟩ := (RhoPrimeSpectrum.isOpen_iff_exists).1 hW.1
    obtain ⟨V, hV⟩ := (PrimeSpectrum.isOpen_iff_exists).1 hW.2
    have hV_bot : ∀ u ∈ V, ∀ x ∈ (⊥ : Ideal X), ∀ y : X,
        lMul (lMul x (ρ u y)) y ∈ (⊥ : Ideal X) ∧
          lMul y (lMul x (ρ u y)) ∈ (⊥ : Ideal X) := fun u _ x hx y ↦ by
      rw [Ideal.mem_bot.1 hx, one_lMul, hρ u, Hom.id_apply, lMul_self]
      exact ⟨Ideal.one_mem _, Ideal.one_mem _⟩
    let K1 : Ideal (Semidirect ρ) := semidirectBotIdeal ρ J.asIdeal J.isRhoIdeal
    let K2 : Ideal (Semidirect ρ) := semidirectIdeal ⊥ V (isRhoIdeal_bot ρ).forall_mem hV_bot
    have hpre : (specSemidirectEquiv ρ) ⁻¹' W =
        PrimeSpectrum.basicOpen K1 ∪ PrimeSpectrum.basicOpen K2 := by
      ext M; rw [Set.mem_preimage, Set.mem_union, PrimeSpectrum.mem_basicOpen_iff,
        PrimeSpectrum.mem_basicOpen_iff]
      by_cases hfst : idealFst M.asIdeal = ⊤
      · obtain ⟨_, hM⟩ := specSemidirectEquiv_of_idealFst_eq_top ρ M hfst
        rw [hM, ← Set.mem_preimage (f := Sum.inr), ← hV, PrimeSpectrum.mem_basicOpen_iff]
        have hK1 : K1 ≤ M.asIdeal := fun p hp ↦ by
          rw [mem_semidirectBotIdeal] at hp; rw [mem_semidirect_ideal_iff, hfst]
          exact ⟨trivial, hp.2.symm ▸ (idealSnd M.asIdeal).one_mem⟩
        have hK2 : K2 ≤ M.asIdeal ↔ V ≤ idealSnd M.asIdeal := by
          refine ⟨fun h u hu ↦ (mem_idealSnd M.asIdeal u).2 (h <|
              (mem_semidirectIdeal ⊥ V _ _ ⟨1, u⟩).2 ⟨Ideal.one_mem _, hu⟩), fun h p hp ↦ ?_⟩
          have hp' := (mem_semidirectIdeal ⊥ V (isRhoIdeal_bot ρ).forall_mem hV_bot p).1 hp
          rw [mem_semidirect_ideal_iff, hfst]; exact ⟨trivial, h hp'.2⟩
        simp [hK1, hK2]
      · obtain ⟨_, hM⟩ := specSemidirectEquiv_of_idealFst_ne_top ρ M hfst
        rw [hM, ← Set.mem_preimage (f := Sum.inl), ← hJ, RhoPrimeSpectrum.mem_rhoBasicOpen_iff]
        have hK2 : K2 ≤ M.asIdeal := fun p hp ↦ by
          have hp' := (mem_semidirectIdeal ⊥ V (isRhoIdeal_bot ρ).forall_mem hV_bot p).1 hp
          have htop_max :
              maxSndIdeal ρ (idealFst M.asIdeal) (idealFst_isRhoIdeal M.asIdeal) = ⊤ := by
            rw [eq_top_iff, le_maxSndIdeal_iff]; intro w _
            rw [mem_quotOpKerSet_iff_forall_equivMod (idealFst_isRhoIdeal M.asIdeal)]
            intro y; rw [hρ w, Hom.id_apply]; exact Ideal.equivMod_refl _ y
          rcases (isPrime_semidirect_iff M.asIdeal).1 M.isPrime with ⟨htop, _⟩ | ⟨_, hsnd⟩
          · exact absurd htop hfst
          · rw [mem_semidirect_ideal_iff]
            exact ⟨(Ideal.mem_bot.1 hp'.1).symm ▸ (idealFst M.asIdeal).one_mem,
              hsnd.symm ▸ htop_max ▸ Ideal.mem_top p.snd⟩
        have hK1 : K1 ≤ M.asIdeal ↔ J.asIdeal ≤ idealFst M.asIdeal := by
          refine ⟨fun h x hx ↦ (mem_idealFst M.asIdeal x).2
              (h <| (mem_semidirectBotIdeal _ _ _).2 ⟨hx, rfl⟩), fun h p hp ↦ ?_⟩
          rw [mem_semidirectBotIdeal] at hp; rw [mem_semidirect_ideal_iff]
          exact ⟨h hp.1, hp.2.symm ▸ (idealSnd M.asIdeal).one_mem⟩
        simp [hK1, hK2]
    change IsOpen (⇑(specSemidirectEquiv ρ) ⁻¹' W)
    rw [hpre]; exact (PrimeSpectrum.isOpen_basicOpen K1).union (PrimeSpectrum.isOpen_basicOpen K2)

section NotHomeomorphCounterexample

private lemma mem_sndHom_ker_not_bot
    (ρ : Operation Bool Bool := (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation) :
    (⟨false, true⟩ : Semidirect ρ) ∈ Ideal.ker (Semidirect.sndHom ρ) ∧
      (⟨false, true⟩ : Semidirect ρ) ∉ (⊥ : Ideal (Semidirect ρ)) := by
  have h1 : (1 : Bool) = true := by decide
  refine ⟨by rw [Ideal.mem_ker, Semidirect.sndHom_apply, ← h1], fun hf ↦ ?_⟩
  have hfst := congrArg Semidirect.fst (Ideal.mem_bot.1 hf); simp [h1] at hfst
private theorem selfOperation_bool_ideals
    (K : Ideal (Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation)) :
    K = ⊥ ∨ K = Ideal.ker (Semidirect.sndHom _) ∨ K = ⊤ := by
  let ρ := (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation
  rcases isSimple_iff.1 QuantumAlgebra.Bool.isSimple (idealFst K) with hF | hF <;>
    rcases isSimple_iff.1 QuantumAlgebra.Bool.isSimple (idealSnd K) with hS | hS
  · exact Or.inl (ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [hF]) (by simp [hS]))
  · exfalso
    have hbot : (K : Set (Semidirect ρ)) = semidirectIdealSet (⊥ : Ideal Bool) ⊤ := by
      ext p; rw [SetLike.mem_coe, mem_semidirect_ideal_iff, mem_semidirectIdealSet, hF, hS]
    have htriv := (isIdeal_bot_semidirect_iff (ρ := ρ) ⊤).1 ⟨K, hbot⟩ false (Ideal.mem_top false)
    have hf := DFunLike.congr_fun htriv false
    change HilbertAlgebra.selfOperation Bool false false = Hom.id Bool false at hf
    simp [HilbertAlgebra.selfOperation_apply, Hom.id_apply] at hf
  · refine Or.inr (Or.inl (ideal_eq_of_idealFst_eq_of_idealSnd_eq (hF.trans ?_) (hS.trans ?_)))
    · ext x; simp [Ideal.mem_ker]
    · ext u; simp [Ideal.mem_ker, Ideal.mem_bot]
  · exact Or.inr (Or.inr (ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [hF]) (by simp [hS])))
private lemma selfOperation_bool_ker_isPrime :
    (Ideal.ker (Semidirect.sndHom
      (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation)).IsPrime := by
  have hker : Ideal.ker (Semidirect.sndHom
      (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation) =
      Ideal.comap (Semidirect.sndHom _) (⊥ : Ideal Bool) := by
    ext p; simp [Ideal.mem_ker, Ideal.mem_comap, Ideal.mem_bot]
  exact hker ▸ isPrime_comap_sndHom QuantumAlgebra.Bool.isPrime_bot
private lemma selfOperation_bool_bot_isPrime :
    (⊥ : Ideal (Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation)).IsPrime := by
  let ρ := (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation
  refine (isPrime_semidirect_iff (⊥ : Ideal (Semidirect ρ))).2 (Or.inr ?_)
  have hP : IsRhoPrime ρ (idealFst (⊥ : Ideal (Semidirect ρ))) := by
    rw [idealFst_bot]
    exact isRhoPrime_of_isPrime QuantumAlgebra.Bool.isPrime_bot (isRhoIdeal_bot ρ)
  refine ⟨hP, ?_⟩; rw [idealSnd_bot]
  rcases isSimple_iff.1 QuantumAlgebra.Bool.isSimple
      (maxSndIdeal ρ (idealFst (⊥ : Ideal (Semidirect ρ))) hP.isRhoIdeal) with hbot | htop
  · exact hbot.symm
  · exfalso
    have hf : false ∈ quotOpKerSet (ρ := ρ) (idealFst (⊥ : Ideal (Semidirect ρ)))
        hP.isRhoIdeal.forall_mem := (le_maxSndIdeal_iff.1 htop.ge) (Ideal.mem_top false)
    have hff := (mem_quotOpKerSet_iff_forall_equivMod hP.isRhoIdeal false).1 hf false
    rw [idealFst_bot, Ideal.equivMod_iff] at hff
    have h1 : (1 : Bool) = true := by decide
    have hc : lMul (ρ false false) false = true := by simpa [Ideal.mem_bot, h1] using hff.1
    change lMul (HilbertAlgebra.selfOperation Bool false false) false = true at hc
    rw [HilbertAlgebra.selfOperation_apply] at hc; simp [h1] at hc

private lemma selfOperation_bool_bot_mem_nonempty_open
    {U : Set (PrimeSpectrum (Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    (⟨⊥, selfOperation_bool_bot_isPrime⟩ : PrimeSpectrum
      (Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation)) ∈ U := by
  obtain ⟨K, rfl⟩ := (PrimeSpectrum.isOpen_iff_exists).1 hU
  rcases selfOperation_bool_ideals K with rfl | rfl | rfl
  · simp at hne
  · exact PrimeSpectrum.mem_basicOpen_iff.2 fun hle ↦
      (mem_sndHom_ker_not_bot).2 (hle (mem_sndHom_ker_not_bot).1)
  · exact PrimeSpectrum.mem_basicOpen_iff.2 fun h ↦
      selfOperation_bool_bot_isPrime.ne_top (top_unique h)

/-- Even for the Hilbert operation `HilbertAlgebra.selfOperation Bool`, `specSemidirectEquiv` is
not continuous (its open-map inverse is continuous, while the forward map fails to pull back
`∅ ⊕ Set.univ`). -/
theorem specSemidirectEquiv_not_continuous_selfOperation_bool :
    ¬ Continuous
      (specSemidirectEquiv (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation) := by
  intro hcont
  let ρ := (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation
  let W : Set (RhoPrimeSpectrum ρ ⊕ PrimeSpectrum Bool) := Sum.inr '' Set.univ
  have hW : IsOpen W := by rw [isOpen_sum_iff]; exact ⟨by simp [W], by simp [W]⟩
  let P2 : PrimeSpectrum (Semidirect ρ) :=
    ⟨Ideal.ker (Semidirect.sndHom ρ), selfOperation_bool_ker_isPrime⟩
  have hP2_in : P2 ∈ (specSemidirectEquiv ρ) ⁻¹' W := by
    obtain ⟨_, hEq⟩ := specSemidirectEquiv_of_idealFst_eq_top ρ P2 (by ext x; simp [P2])
    rw [Set.mem_preimage, hEq]; exact ⟨_, trivial, rfl⟩
  have hbot_in := selfOperation_bool_bot_mem_nonempty_open
    (hcont.isOpen_preimage W hW) ⟨P2, hP2_in⟩
  have hbot_ne : idealFst (⊥ : Ideal (Semidirect ρ)) ≠ ⊤ := by
    rw [idealFst_bot]; intro htop
    have hf : false ∈ (⊥ : Ideal Bool) := htop ▸ Ideal.mem_top false
    simp at hf
  obtain ⟨_, hEq⟩ := specSemidirectEquiv_of_idealFst_ne_top ρ
    ⟨⊥, selfOperation_bool_bot_isPrime⟩ hbot_ne
  rw [Set.mem_preimage, hEq] at hbot_in
  rcases hbot_in with ⟨_, _, hfalse⟩; cases hfalse
/-- Even stronger: there is no homeomorphism at all between
`PrimeSpectrum (Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation)` and
`RhoPrimeSpectrum ... ⊕ PrimeSpectrum Bool` (one is Sierpinski, the other discrete of size 2). -/
theorem not_nonempty_specSemidirect_homeomorph_selfOperation_bool :
    IsEmpty
      (PrimeSpectrum (Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation) ≃ₜ
        RhoPrimeSpectrum (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation ⊕
          PrimeSpectrum Bool) := by
  refine ⟨fun f ↦ ?_⟩
  let ρ := (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation
  let P1 : PrimeSpectrum (Semidirect ρ) := ⟨⊥, selfOperation_bool_bot_isPrime⟩
  let P2 : PrimeSpectrum (Semidirect ρ) :=
    ⟨Ideal.ker (Semidirect.sndHom ρ), selfOperation_bool_ker_isPrime⟩
  have hP12 : P1 ≠ P2 := fun h ↦ (mem_sndHom_ker_not_bot).2 <| by
    have h' := congrArg PrimeSpectrum.asIdeal h
    change (⟨false, true⟩ : Semidirect ρ) ∈ P1.asIdeal; rw [h']; exact (mem_sndHom_ker_not_bot).1
  have hP1_unique : ∀ P : RhoPrimeSpectrum ρ,
      P = ⟨⊥, isRhoPrime_of_isPrime QuantumAlgebra.Bool.isPrime_bot (isRhoIdeal_bot ρ)⟩ :=
    fun P ↦ RhoPrimeSpectrum.ext <|
      (isSimple_iff.1 QuantumAlgebra.Bool.isSimple P.asIdeal).resolve_right P.isRhoPrime.ne_top
  have hQ_unique : ∀ Q : PrimeSpectrum Bool, Q = ⟨⊥, QuantumAlgebra.Bool.isPrime_bot⟩ :=
    fun Q ↦ PrimeSpectrum.ext <|
      (isSimple_iff.1 QuantumAlgebra.Bool.isSimple Q.asIdeal).resolve_right Q.isPrime.ne_top
  have hclopen : ∀ y : RhoPrimeSpectrum ρ ⊕ PrimeSpectrum Bool, IsOpen ({y} : Set _) := fun y ↦ by
    rw [isOpen_sum_iff]; rcases y with P | Q
    · exact ⟨by convert isOpen_univ; ext P'; simp [hP1_unique P', hP1_unique P],
        by convert isOpen_empty; ext Q; simp⟩
    · exact ⟨by convert isOpen_empty; ext P; simp,
        by convert isOpen_univ; ext Q'; simp [hQ_unique Q', hQ_unique Q]⟩
  have hopenP2 : IsOpen ({P2} : Set (PrimeSpectrum (Semidirect ρ))) := by
    have hpre : f ⁻¹' ({f P2} : Set _) = ({P2} : Set _) := by ext z; simp [f.injective.eq_iff]
    rw [← hpre]; exact (hclopen (f P2)).preimage f.continuous
  exact hP12 (selfOperation_bool_bot_mem_nonempty_open hopenP2 ⟨P2, rfl⟩)

end NotHomeomorphCounterexample

end Remark318

section Prop319KL

variable {X Y : Type*} [KLAlgebra X] [KLAlgebra Y]

/-- Proposition 3.19(1): for a KL-operation `ρ : KLAlgebra.Operation X Y`, every ideal of `X` is a
$\rho$-ideal. -/
theorem isRhoIdeal_of_kl (ρ : KLAlgebra.Operation X Y) (I : Ideal X) :
    IsRhoIdeal ρ.toOperation I := fun v x hx ↦ I.mem_of_le hx (ρ.le_apply v x)

/-- Proposition 3.19(2): for a KL-operation `ρ`, an ideal `P` is $\rho$-prime iff it is prime. -/
theorem isRhoPrime_iff_isPrime_of_kl (ρ : KLAlgebra.Operation X Y) (P : Ideal X) :
    IsRhoPrime ρ.toOperation P ↔ P.IsPrime := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ isRhoPrime_of_isPrime hP (isRhoIdeal_of_kl ρ P)⟩
  rw [Ideal.isPrime_iff_inf_le]
  exact ⟨hP.ne_top, fun I₁ I₂ hinf ↦
    hP.inf_le (isRhoIdeal_of_kl ρ I₁) (isRhoIdeal_of_kl ρ I₂) hinf⟩

/-- Order isomorphism `RhoIdeal ρ.toOperation ≃o Ideal X` for a KL-operation `ρ`. -/
def rhoIdealOrderIsoOfKL (ρ : KLAlgebra.Operation X Y) :
    RhoIdeal ρ.toOperation ≃o Ideal X where
  toFun I := I.asIdeal
  invFun I := ⟨I, isRhoIdeal_of_kl ρ I⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Homeomorphism `RhoPrimeSpectrum ρ.toOperation ≃ₜ PrimeSpectrum X` for a KL-operation `ρ`. -/
def rhoPrimeSpectrumHomeomorphOfKL (ρ : KLAlgebra.Operation X Y) :
    RhoPrimeSpectrum ρ.toOperation ≃ₜ PrimeSpectrum X where
  toFun P := ⟨P.asIdeal, (isRhoPrime_iff_isPrime_of_kl ρ P.asIdeal).1 P.isRhoPrime⟩
  invFun P := ⟨P.asIdeal, isRhoPrime_of_isPrime P.isPrime (isRhoIdeal_of_kl ρ P.asIdeal)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]; intro U hU; obtain ⟨I, rfl⟩ := (PrimeSpectrum.isOpen_iff_exists).1 hU
    convert RhoPrimeSpectrum.isOpen_rhoBasicOpen ⟨I, isRhoIdeal_of_kl ρ I⟩
    ext P; simp [PrimeSpectrum.mem_basicOpen_iff, RhoPrimeSpectrum.mem_rhoBasicOpen_iff]
  continuous_invFun := by
    rw [continuous_def]; intro U hU; obtain ⟨J, rfl⟩ := (RhoPrimeSpectrum.isOpen_iff_exists).1 hU
    convert PrimeSpectrum.isOpen_basicOpen J.asIdeal
    ext P; simp [PrimeSpectrum.mem_basicOpen_iff, RhoPrimeSpectrum.mem_rhoBasicOpen_iff]

/-- Proposition 3.19(3): for a KL-operation `ρ`, `PrimeSpectrum (Semidirect ρ.toOperation)` is in
bijection with `PrimeSpectrum X ⊕ PrimeSpectrum Y`. -/
noncomputable def specSemidirectEquivOfKL (ρ : KLAlgebra.Operation X Y) :
    PrimeSpectrum (Semidirect ρ.toOperation) ≃ PrimeSpectrum X ⊕ PrimeSpectrum Y :=
  (specSemidirectEquiv ρ.toOperation).trans
    (Equiv.sumCongr (rhoPrimeSpectrumHomeomorphOfKL ρ).toEquiv (Equiv.refl _))

/-- `specSemidirectEquivOfKL ρ` is an open map. -/
theorem specSemidirectEquivOfKL_isOpenMap (ρ : KLAlgebra.Operation X Y) :
    IsOpenMap (specSemidirectEquivOfKL ρ) := by
  intro U hU
  let e : RhoPrimeSpectrum ρ.toOperation ⊕ PrimeSpectrum Y ≃ₜ
      PrimeSpectrum X ⊕ PrimeSpectrum Y :=
    Homeomorph.sumCongr (rhoPrimeSpectrumHomeomorphOfKL ρ) (Homeomorph.refl _)
  change IsOpen ((⇑e ∘ ⇑(specSemidirectEquiv ρ.toOperation)) '' U)
  rw [Set.image_comp]
  exact e.isOpenMap _ (specSemidirectEquiv_isOpenMap ρ.toOperation U hU)

/-- Counterexample showing `specSemidirectEquivOfKL` is not continuous in general (and hence
Proposition 3.19's `≅` is an open bijection, not a homeomorphism in general). -/
theorem specSemidirectEquivOfKL_not_continuous_selfOperation_bool :
    ¬ Continuous (specSemidirectEquivOfKL (HilbertAlgebra.selfOperation Bool).toKLOperation) := by
  intro hcont
  let ρkl := (HilbertAlgebra.selfOperation Bool).toKLOperation
  let hsum : RhoPrimeSpectrum ρkl.toOperation ⊕ PrimeSpectrum Bool ≃ₜ
      PrimeSpectrum Bool ⊕ PrimeSpectrum Bool :=
    Homeomorph.sumCongr (rhoPrimeSpectrumHomeomorphOfKL ρkl) (Homeomorph.refl _)
  have hcomp : ⇑(specSemidirectEquiv ρkl.toOperation) = hsum.symm ∘ specSemidirectEquivOfKL ρkl :=
    funext fun K ↦ (hsum.symm_apply_apply (specSemidirectEquiv ρkl.toOperation K)).symm
  apply specSemidirectEquiv_not_continuous_selfOperation_bool
  change Continuous (specSemidirectEquiv ρkl.toOperation)
  rw [hcomp]; exact hsum.symm.continuous.comp hcont

/-- No homeomorphism exists between
`PrimeSpectrum (Semidirect (selfOperation Bool).toKLOperation)` and
`PrimeSpectrum Bool ⊕ PrimeSpectrum Bool`. -/
theorem not_nonempty_specSemidirect_homeomorph_of_kl_selfOperation_bool :
    IsEmpty
      (PrimeSpectrum (Semidirect (HilbertAlgebra.selfOperation Bool).toKLOperation.toOperation) ≃ₜ
        PrimeSpectrum Bool ⊕ PrimeSpectrum Bool) := by
  refine ⟨fun f ↦ ?_⟩
  let ρkl := (HilbertAlgebra.selfOperation Bool).toKLOperation
  let hsum : RhoPrimeSpectrum ρkl.toOperation ⊕ PrimeSpectrum Bool ≃ₜ
      PrimeSpectrum Bool ⊕ PrimeSpectrum Bool :=
    Homeomorph.sumCongr (rhoPrimeSpectrumHomeomorphOfKL ρkl) (Homeomorph.refl _)
  exact not_nonempty_specSemidirect_homeomorph_selfOperation_bool.false (f.trans hsum.symm)

end Prop319KL

section Prop320SymSemidirect

variable {X Y : Type*} [CKLAlgebra X] [CKLAlgebra Y]

/-- Condition `(I'2)` for `symIdealFst L` and `symIdealSnd L` inside `Semidirect`. -/
theorem symIdeal_cond2 {ρ : CKLAlgebra.Operation X Y}
    (L : Ideal (CKLAlgebra.SymSemidirect ρ)) :
    ∀ u ∈ symIdealSnd L, ∀ x ∈ symIdealFst L, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ symIdealFst L ∧ lMul y (lMul x (ρ u y)) ∈ symIdealFst L := by
  intro u hu x hx y; refine ⟨?_, ?_⟩
  · have hmul : lMul (lMul (CKLAlgebra.SymSemidirect.inrHom ρ u)
        (CKLAlgebra.SymSemidirect.inlHom ρ y)) (CKLAlgebra.SymSemidirect.inlHom ρ y) =
        CKLAlgebra.SymSemidirect.inlHom ρ (lMul (ρ u y) y) := Subtype.ext <| by
      rw [Subalgebra.coe_lMul, Subalgebra.coe_lMul, CKLAlgebra.SymSemidirect.val_inrHom,
        CKLAlgebra.SymSemidirect.val_inlHom]
      apply Semidirect.ext <;> simp
    have h1y : lMul (ρ u y) y ∈ symIdealFst L := by
      rw [mem_symIdealFst, ← hmul]
      exact L.lMul_lMul_mem (CKLAlgebra.SymSemidirect.inlHom ρ y) ((mem_symIdealSnd L u).1 hu)
    rw [← LAlgebra.Quotient.mk'_eq_one_iff (symIdealFst L), LAlgebra.Quotient.mk'_lMul,
      LAlgebra.Quotient.mk'_lMul, (LAlgebra.Quotient.mk'_eq_one_iff (symIdealFst L)).2 hx,
      one_lMul, ← LAlgebra.Quotient.mk'_lMul, LAlgebra.Quotient.mk'_eq_one_iff]
    exact h1y
  · have h1 : lMul y (lMul x (ρ u y)) = 1 := by
      rw [CKLAlgebra.lMul_left_comm, (le_iff_lMul_eq_one y (ρ u y)).1 (ρ.le_apply u y), lMul_one]
    exact h1.symm ▸ (symIdealFst L).one_mem

/-- Proposition 3.20: canonical order isomorphism between ideals of the symmetric semidirect
product `CKLAlgebra.SymSemidirect ρ` and ideals of the semidirect product
`Semidirect ρ.toLAlgebraOperation`. -/
def symSemidirectIdealOrderIso (ρ : CKLAlgebra.Operation X Y) :
    Ideal (CKLAlgebra.SymSemidirect ρ) ≃o Ideal (Semidirect ρ.toLAlgebraOperation) where
  toFun L := semidirectIdeal (symIdealFst L) (symIdealSnd L)
    (symIdealFst_invariant L) (symIdeal_cond2 L)
  invFun K := Ideal.comap (CKLAlgebra.SymSemidirect.valHom ρ) K
  left_inv L := by
    ext p; rw [Ideal.mem_comap, CKLAlgebra.SymSemidirect.valHom_apply, mem_semidirectIdeal,
      ← mem_symSemidirect_ideal_iff L p]
  right_inv K := by
    ext q
    rw [mem_semidirectIdeal, mem_symIdealFst, mem_symIdealSnd, Ideal.mem_comap, Ideal.mem_comap,
      CKLAlgebra.SymSemidirect.valHom_apply, CKLAlgebra.SymSemidirect.valHom_apply,
      CKLAlgebra.SymSemidirect.val_inlHom, CKLAlgebra.SymSemidirect.val_inrHom,
      ← mem_idealFst K q.fst, ← mem_idealSnd K q.snd, ← mem_semidirect_ideal_iff K q]
  map_rel_iff' {L₁ L₂} := by
    refine ⟨fun h p hp ↦ ?_, fun h q hq ↦ ?_⟩
    · exact (mem_symSemidirect_ideal_iff L₂ p).2 <| (mem_semidirectIdeal _ _ _ _ _).1 <| h <|
        (mem_semidirectIdeal _ _ _ _ _).2 ((mem_symSemidirect_ideal_iff L₁ p).1 hp)
    · have hq' := (mem_semidirectIdeal _ _ _ _ q).1 hq
      exact (mem_semidirectIdeal _ _ _ _ q).2
        ⟨(mem_symIdealFst L₂ _).2 (h ((mem_symIdealFst L₁ _).1 hq'.1)),
          (mem_symIdealSnd L₂ _).2 (h ((mem_symIdealSnd L₁ _).1 hq'.2))⟩

@[simp, grind =] lemma mem_symSemidirectIdealOrderIso {ρ : CKLAlgebra.Operation X Y}
    (L : Ideal (CKLAlgebra.SymSemidirect ρ)) (q : Semidirect ρ.toLAlgebraOperation) :
    q ∈ symSemidirectIdealOrderIso ρ L ↔ q.fst ∈ symIdealFst L ∧ q.snd ∈ symIdealSnd L :=
  mem_semidirectIdeal _ _ _ _ q
@[simp, grind =] lemma mem_symSemidirectIdealOrderIso_symm {ρ : CKLAlgebra.Operation X Y}
    (K : Ideal (Semidirect ρ.toLAlgebraOperation)) (p : CKLAlgebra.SymSemidirect ρ) :
    p ∈ (symSemidirectIdealOrderIso ρ).symm K ↔ p.1 ∈ K := by
  change p ∈ Ideal.comap (CKLAlgebra.SymSemidirect.valHom ρ) K ↔ p.1 ∈ K
  rw [Ideal.mem_comap, CKLAlgebra.SymSemidirect.valHom_apply]
@[simp] lemma idealFst_symSemidirectIdealOrderIso {ρ : CKLAlgebra.Operation X Y}
    (L : Ideal (CKLAlgebra.SymSemidirect ρ)) :
    idealFst (symSemidirectIdealOrderIso ρ L) = symIdealFst L := by
  ext x; simp [(symIdealSnd L).one_mem]
@[simp] lemma idealSnd_symSemidirectIdealOrderIso {ρ : CKLAlgebra.Operation X Y}
    (L : Ideal (CKLAlgebra.SymSemidirect ρ)) :
    idealSnd (symSemidirectIdealOrderIso ρ L) = symIdealSnd L := by
  ext u; simp [(symIdealFst L).one_mem]

/-- Ideal cardinality equality for CKL-algebras `X` and `Y`. -/
theorem symIdeal_card_eq (ρ : CKLAlgebra.Operation X Y) :
    Nat.card (Ideal (CKLAlgebra.SymSemidirect ρ)) =
      Nat.card (Ideal (Semidirect ρ.toLAlgebraOperation)) :=
  Nat.card_congr (symSemidirectIdealOrderIso ρ).toEquiv

end Prop320SymSemidirect

end Papers.arxiv_2512_08579
