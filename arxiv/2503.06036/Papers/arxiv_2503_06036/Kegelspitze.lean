module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06036.DAlgebraicTheory
public import Papers.arxiv_2503_06036.ValuationBasis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 3): Kegelspitze Theory and Principal-Ideal Totalization (`arXiv:2503.06036`)

This module formalizes the kegelspitze $D$-algebraic theory $\mathbb{K}$ (`main.tex:657-673`),
the total kegelspitze structure on $\mathcal{V}_{\le 1}(L)$, consistent kegelspitzen
$\mathbf{DCPO}(\mathbb{K}, \Omega)$ (`main.tex:728-735`), principal-ideal totalization on
`Set.Iic u`, and the core equational laws of total kegelspitzen.

## Main definitions
- `Papers.arxiv_2503_06036.kegelSignature`, `Papers.arxiv_2503_06036.kegelTheory`:
  the kegelspitze $D$-algebraic theory $\mathbb{K}$ (`main.tex:657-673`, with the standard
  Keimel–Plotkin associativity coefficient $(s - rs)/(1 - rs)$ for $rs < 1$).
- `Papers.arxiv_2503_06036.subprobValuationAlgebra`: total kegelspitze structure on
  `SubprobValuation L` (`main.tex:696-699`).
- `Papers.arxiv_2503_06036.kegelOrderBoundSystem`,
  `Papers.arxiv_2503_06036.ConsistentKegelspitze`: consistent kegelspitzen
  $\mathbf{DCPO}(\mathbb{K}, \Omega)$ (`main.tex:728-731`).
- `Papers.arxiv_2503_06036.principalIdealKegelspitze`: total kegelspitze structure on any
  principal ideal `Set.Iic u` of a consistent kegelspitze.
- `Papers.arxiv_2503_06036.tZero`, `Papers.arxiv_2503_06036.tBary`,
  `Papers.arxiv_2503_06036.tSMul`: total kegelspitze operations.

## Main results
- `Papers.arxiv_2503_06036.subprobValuation_fails_literal_kegelspitze_law4`: counterexample
  showing the literal associativity coefficient $(r - rs)/(1 - rs)$ in `main.tex:670` fails in
  $\mathcal{V}_{\le 1}(L)$.
- `Papers.arxiv_2503_06036.kBary_dSup_pair`, `Papers.arxiv_2503_06036.kSMul_dSup`:
  directed-supremum preservation for consistent barycentric operations and scalar multiplication.
- `Papers.arxiv_2503_06036.principalIdealKegelspitze_evalRel`: every total term evaluation in
  `principalIdealKegelspitze A u` witnesses `EvalRel` in `A`.
- `Papers.arxiv_2503_06036.tBary_smul_smul`: core barycentric-scaling identity in any total
  kegelspitze.
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

/-! ### 1. The Kegelspitze D-Algebraic Theory `𝕂` -/

section KegelTheory

/-- Carrier-only operators `Σ₀ = {0} ∪ {+_r : r ∈ [0, 1]}` of the kegelspitze theory `𝕂`
(`main.tex:660`). -/
inductive KegelOp0 : Type where
  /-- Nullary zero constant `0`. -/
  | zero : KegelOp0
  /-- Binary barycentric operation `+_r` for `r ∈ [0, 1]`. -/
  | bary : unitInterval → KegelOp0

/-- Mixed parameter/carrier operator `Σ₁ = {⋆}` of the kegelspitze theory `𝕂` (`main.tex:661`). -/
inductive KegelOp1 : Type where
  /-- Scalar multiplication `⋆ : [0, 1] × K → K`. -/
  | smul : KegelOp1
  deriving DecidableEq

/-- Signature of the kegelspitze $D$-algebraic theory `𝕂` (`main.tex:658-664`). -/
@[expose, reducible] def kegelSignature : DSignature.{0} where
  Op0 := KegelOp0
  Op1 := KegelOp1
  arity0
    | .zero => 0
    | .bary _ => 2
  arity1
    | .smul => 2
  ParamIdx := PUnit
  ParamCarrier _ := unitInterval
  paramOrder _ := inferInstance
  paramDcpo _ := instIsDcpoUnitInterval
  theta _ k := if k.1 = 0 then some PUnit.unit else none

/-- Zero term `0` in `kegelSignature`. -/
@[expose] def kegelZeroTerm : DTerm kegelSignature :=
  .op0 .zero fun k ↦ Fin.elim0 k

/-- Barycentric combination term `t₁ +_r t₂` in `kegelSignature`. -/
@[expose] def kegelBaryTerm (r : unitInterval) (t₁ t₂ : DTerm kegelSignature) :
    DTerm kegelSignature :=
  .op0 (.bary r) fun k ↦ if k.1 = 0 then t₁ else t₂

/-- Scalar multiplication term `r ⋆ t` in `kegelSignature`. -/
@[expose] def kegelSmulTerm (r : unitInterval) (t : DTerm kegelSignature) :
    DTerm kegelSignature :=
  .op1 .smul (fun _ _ _ ↦ r) (fun _ _ ↦ t)

/-- Substitution into `kegelZeroTerm`. -/
@[simp] theorem kegelZeroTerm_subst (σ : ℕ → DTerm kegelSignature) :
    kegelZeroTerm.subst σ = kegelZeroTerm := by
  simp only [kegelZeroTerm, DTerm.subst_op0]; congr 1; ext k; exact k.elim0

/-- Substitution into `kegelBaryTerm`. -/
@[simp] theorem kegelBaryTerm_subst (σ : ℕ → DTerm kegelSignature) (r : unitInterval)
    (t₁ t₂ : DTerm kegelSignature) :
    (kegelBaryTerm r t₁ t₂).subst σ = kegelBaryTerm r (t₁.subst σ) (t₂.subst σ) := by
  simp only [kegelBaryTerm, DTerm.subst_op0]; congr 1; ext k; split_ifs <;> rfl

/-- Substitution into `kegelSmulTerm`. -/
@[simp] theorem kegelSmulTerm_subst (σ : ℕ → DTerm kegelSignature) (r : unitInterval)
    (t : DTerm kegelSignature) :
    (kegelSmulTerm r t).subst σ = kegelSmulTerm r (t.subst σ) := by
  simp [kegelSmulTerm, DTerm.subst_op1]

/-- Input tuple for scalar multiplication `(r, x)` in `kegelSignature`. -/
@[expose] def kegelSmulInput {L : Type u} (r : unitInterval) (x : L) :
    Op1Input kegelSignature L .smul where
  param _ _ _ := r
  carrier _ _ := x

/-- Mapping a function over any `Op1Input` for `.smul` yields a `kegelSmulInput`. -/
theorem kegelSmulInput_map {L M : Type*} (f : L → M) (x : Op1Input kegelSignature L .smul) :
    x.map f =
      kegelSmulInput (x.param ⟨0, by decide⟩ () rfl) (f (x.carrier ⟨1, by decide⟩ rfl)) := by
  apply Op1Input.ext
  · funext k m hk; cases m
    have hk0 : k = ⟨0, by decide⟩ := by
      fin_cases k
      · rfl
      · simp [kegelSignature] at hk
    subst hk0; rfl
  · funext k hk
    have hk1 : k = ⟨1, by decide⟩ := by
      fin_cases k
      · simp [kegelSignature] at hk
      · rfl
    subst hk1; rfl

/-- Order characterization of `kegelSmulInput`. -/
theorem kegelSmulInput_le_iff {L : Type u} [PartialOrder L] {r₁ r₂ : unitInterval} {x₁ x₂ : L} :
    kegelSmulInput r₁ x₁ ≤ kegelSmulInput r₂ x₂ ↔ r₁ ≤ r₂ ∧ x₁ ≤ x₂ :=
  ⟨fun h ↦ ⟨h.1 ⟨0, by decide⟩ PUnit.unit rfl, h.2 ⟨1, by decide⟩ rfl⟩,
   fun ⟨hr, hx⟩ ↦ ⟨fun _ _ _ ↦ hr, fun _ _ ↦ hx⟩⟩

/-- `kegelSmulInput` is jointly Scott continuous. -/
theorem kegelSmulInput_scottContinuous {L : Type u} [PartialOrder L] :
    ScottContinuous (fun p : unitInterval × L ↦ kegelSmulInput p.1 p.2) := by
  intro d _ _ ⟨r, x⟩ hrx
  have hlub := isLUB_prod.mp hrx
  refine ⟨by rintro _ ⟨⟨r', x'⟩, hp, rfl⟩; exact kegelSmulInput_le_iff.mpr (hrx.1 hp),
    fun u hu ↦ ⟨fun k m hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · exact hlub.1.2 (by rintro _ ⟨⟨r', x'⟩, hp, rfl⟩; exact (hu ⟨(r', x'), hp, rfl⟩).1 k m hk)
  · exact hlub.2.2 (by rintro _ ⟨⟨r', x'⟩, hp, rfl⟩; exact (hu ⟨(r', x'), hp, rfl⟩).2 k hk)

/-- Multiplication in `[0, 1]`. -/
@[expose] def uiMul (r s : unitInterval) : unitInterval :=
  ⟨r.1 * s.1, mul_nonneg r.2.1 s.2.1, by nlinarith [r.2.1, r.2.2, s.2.1, s.2.2]⟩

/-- Symmetry `1 - r` in `[0, 1]`. -/
@[expose] def uiSymm (r : unitInterval) : unitInterval :=
  ⟨1 - r.1, sub_nonneg.mpr r.2.2, by linarith [r.2.1]⟩

/-- Real value of `uiSymm`. -/
@[simp] theorem uiSymm_val (r : unitInterval) : (uiSymm r).1 = 1 - r.1 := rfl

/-- The Keimel–Plotkin associativity coefficient `(s - rs) / (1 - rs) ∈ [0, 1]` for `r s ∈ [0, 1]`
with `r * s < 1` (repaired from the swapped numerator `(r - rs) / (1 - rs)` in `main.tex:670`). -/
@[expose] noncomputable def kegelAssocCoeff (r s : unitInterval) (hrs : r.1 * s.1 < 1) :
    unitInterval :=
  ⟨(s.1 - r.1 * s.1) / (1 - r.1 * s.1),
   div_nonneg (by nlinarith [r.2.2, s.2.1]) (by linarith),
   (div_le_one (by linarith)).mpr (by linarith [s.2.2])⟩

/-- The nine equational laws of the kegelspitze theory `𝕂` (`main.tex:666-672`, with the repaired
Keimel–Plotkin law (4) for `r * s < 1`). -/
@[expose] def kegelLaws : Set (DLaw kegelSignature) :=
  { .eq (kegelBaryTerm 1 (.var 0) (.var 1)) (.var 0),
    .eq (kegelSmulTerm 0 (.var 0)) kegelZeroTerm,
    .eq (kegelSmulTerm 1 (.var 0)) (.var 0) } ∪
  { l | ∃ r : unitInterval,
      l = .eq (kegelBaryTerm r (.var 0) (.var 0)) (.var 0) ∨
      l = .eq (kegelBaryTerm r (.var 0) (.var 1)) (kegelBaryTerm (uiSymm r) (.var 1) (.var 0)) ∨
      l = .eq (kegelSmulTerm r (.var 0)) (kegelBaryTerm r (.var 0) kegelZeroTerm) ∨
      l = .eq (kegelSmulTerm r kegelZeroTerm) kegelZeroTerm } ∪
  { l | ∃ r s : unitInterval,
      l = .eq (kegelSmulTerm (uiMul r s) (.var 0))
        (kegelSmulTerm r (kegelSmulTerm s (.var 0))) ∨
      l = .eq (kegelSmulTerm r (kegelBaryTerm s (.var 0) (.var 1)))
        (kegelBaryTerm s (kegelSmulTerm r (.var 0)) (kegelSmulTerm r (.var 1))) ∨
      ∃ hrs : r.1 * s.1 < 1,
        l = .eq (kegelBaryTerm s (kegelBaryTerm r (.var 0) (.var 1)) (.var 2))
          (kegelBaryTerm (uiMul r s) (.var 0)
            (kegelBaryTerm (kegelAssocCoeff r s hrs) (.var 1) (.var 2))) }

/-- The kegelspitze $D$-algebraic theory `𝕂` (`main.tex:658-673`). -/
@[expose, reducible] def kegelTheory : DTheory.{0} where
  toDSignature := kegelSignature
  laws := kegelLaws

/-- Formalization Note (`main.tex:670`): the literal law (4) written in the preprint,
`(x +_r y) +_s z = x +_{rs} (y +_{(r - rs)/(1 - rs)} z)`, fails in `𝒱_{≤ 1}(L)` for every
nonempty dcpo `L` (take `r = 1/2`, `s = 0`, `x = 0`, `y = δ_a`, `z = 0`). -/
theorem subprobValuation_fails_literal_kegelspitze_law4 {L : Type u} [PartialOrder L] [IsDcpo L]
    [Nonempty L] :
    ∃ (r s : unitInterval) (hrs : r.1 * s.1 < 1) (x y z : SubprobValuation L),
      let qLit : unitInterval :=
        ⟨(r.1 - r.1 * s.1) / (1 - r.1 * s.1),
         div_nonneg (by nlinarith [r.2.1, s.2.2]) (by linarith),
         (div_le_one (by linarith)).mpr (by linarith [r.2.2])⟩
      subprobBary s (subprobBary r x y) z ≠
        subprobBary (uiMul r s) x (subprobBary qLit y z) := by
  obtain ⟨a⟩ := ‹Nonempty L›
  let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let s : unitInterval := ⟨0, by norm_num, by norm_num⟩
  have hrs : r.1 * s.1 < 1 := by dsimp [r, s]; norm_num
  refine ⟨r, s, hrs, subprobZero, subprobDirac a, subprobZero, fun h ↦ ?_⟩
  have htop : (subprobBary s (subprobBary r (subprobZero (L := L)) (subprobDirac a))
      subprobZero).1 ⊤ =
      (subprobBary (uiMul r s) subprobZero
        (subprobBary ⟨(r.1 - r.1 * s.1) / (1 - r.1 * s.1),
          div_nonneg (by nlinarith [r.2.1, s.2.2]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [r.2.2])⟩
          (subprobDirac a) subprobZero)).1 ⊤ :=
    congrArg (fun μ : SubprobValuation L ↦ μ.1 ⊤) h
  classical
  simp only [subprobBary_apply, subprobZero_apply, subprobDirac_apply, mem_top_scottOpen,
    ↓reduceIte, mul_zero, add_zero, mul_one, uiMul, r, s] at htop
  norm_num at htop

/-- The probabilistic power domain `𝒱_{≤ 1}(L)` is a total dcpo kegelspitze (`main.tex:696-699`). -/
noncomputable def subprobValuationAlgebra (L : Type u) [PartialOrder L] [IsDcpo L] :
    DcpoAlgebra kegelTheory (SubprobValuation L) where
  op0
    | .zero, _ => subprobZero
    | .bary r, x => subprobBary r (x 0) (x 1)
  op0_scott := fun f ↦ by
    cases f with
    | zero => exact fun _ hne _ _ _ ↦ ⟨by rintro _ ⟨_, _, rfl⟩; exact le_rfl,
        fun _ hu ↦ hu ⟨hne.some, hne.some_mem, rfl⟩⟩
    | bary r =>
      have hpair : ScottContinuous
          (fun x : Fin 2 → SubprobValuation L ↦ (x 0, x 1)) := by
        intro D _ _ a hlub
        refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨hlub.1 hx 0, hlub.1 hx 1⟩, fun ⟨u₀, u₁⟩ hu ↦ ?_⟩
        exact ⟨(isLUB_pi.mp hlub 0).2 (by rintro _ ⟨x, hx, rfl⟩; exact (hu ⟨x, hx, rfl⟩).1),
               (isLUB_pi.mp hlub 1).2 (by rintro _ ⟨x, hx, rfl⟩; exact (hu ⟨x, hx, rfl⟩).2)⟩
      exact hpair.comp (subprobBary_scottContinuous r)
  op1
    | .smul, x => subprobSMul (x.param ⟨0, by decide⟩ PUnit.unit rfl) (x.carrier ⟨1, by decide⟩ rfl)
  op1_scott := fun g ↦ by
    cases g
    have hproj : ScottContinuous (fun x : Op1Input kegelSignature (SubprobValuation L) .smul ↦
        (x.param ⟨0, by decide⟩ PUnit.unit rfl, x.carrier ⟨1, by decide⟩ rfl)) := by
      intro D _ _ a hlub
      refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨(hlub.1 hx).1 _ _ _, (hlub.1 hx).2 _ _⟩,
        fun ⟨u₀, u₁⟩ hu ↦ ?_⟩
      have hle : a ≤ kegelSmulInput u₀ u₁ := hlub.2 fun x hx ↦
        ⟨fun k m hk ↦ by
          have hk0 : k = ⟨0, by decide⟩ := by
            fin_cases k
            · rfl
            · simp [kegelSignature] at hk
          subst hk0; cases hk; exact (hu ⟨x, hx, rfl⟩).1,
         fun k hk ↦ by
          have hk1 : k = ⟨1, by decide⟩ := by
            fin_cases k
            · simp [kegelSignature] at hk
            · rfl
          subst hk1; exact (hu ⟨x, hx, rfl⟩).2⟩
      exact ⟨hle.1 ⟨0, by decide⟩ PUnit.unit rfl, hle.2 ⟨1, by decide⟩ rfl⟩
    exact hproj.comp subprobSMul_scottContinuous
  obeys_laws := by
    intro l hl ρ
    have hEq : ∀ {μ₁ μ₂ : SubprobValuation L}, (∀ U : ScottOpen L, μ₁.1 U = μ₂.1 U) → μ₁ = μ₂ :=
      fun h ↦ Subtype.ext (DFunLike.ext _ _ h)
    rcases hl with (hl | hl) | hl
    · rcases hl with rfl | rfl | rfl
      · -- (1) x +_1 y = x
        apply hEq; intro U
        simp [evalTotal_op0, evalTotal_var, kegelBaryTerm, subprobBary_apply]
      · -- (6a) 0 ⋆ x = 0
        apply hEq; intro U
        simp [evalTotal_op1, evalTotal_op0, evalTotal_var, kegelSmulTerm, kegelZeroTerm,
          subprobSMul_apply, subprobZero_apply]
      · -- (7) 1 ⋆ x = x
        apply hEq; intro U
        simp [evalTotal_op1, evalTotal_var, kegelSmulTerm, subprobSMul_apply]
    · rcases hl with ⟨r, rfl | rfl | rfl | rfl⟩
      · -- (2) x +_r x = x
        apply hEq; intro U
        simp only [evalTotal_op0, evalTotal_var, kegelBaryTerm, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero, subprobBary_apply]
        rw [← add_mul, ← ENNReal.ofReal_add r.2.1 (sub_nonneg.mpr r.2.2)]
        norm_num
      · -- (3) x +_r y = y +_{1-r} x
        apply hEq; intro U
        simp only [evalTotal_op0, evalTotal_var, kegelBaryTerm, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero, subprobBary_apply, uiSymm, sub_sub_cancel]
        exact add_comm _ _
      · -- (5) r ⋆ x = x +_r 0
        apply hEq; intro U
        simp [evalTotal_op1, evalTotal_op0, evalTotal_var, kegelSmulTerm, kegelBaryTerm,
          kegelZeroTerm, subprobSMul_apply, subprobBary_apply, subprobZero_apply]
      · -- (6b) r ⋆ 0 = 0
        apply hEq; intro U
        simp [evalTotal_op1, evalTotal_op0, kegelSmulTerm, kegelZeroTerm, subprobSMul_apply,
          subprobZero_apply]
    · rcases hl with ⟨r, s, rfl | rfl | ⟨hrs, rfl⟩⟩
      · -- (8) (rs) ⋆ x = r ⋆ (s ⋆ x)
        apply hEq; intro U
        simp only [evalTotal_op1, evalTotal_var, kegelSmulTerm, subprobSMul_apply, uiMul]
        rw [ENNReal.ofReal_mul r.2.1, mul_assoc]
      · -- (9) r ⋆ (x +_s y) = r ⋆ x +_s r ⋆ y
        apply hEq; intro U
        simp only [evalTotal_op1, evalTotal_op0, evalTotal_var, kegelSmulTerm, kegelBaryTerm,
          Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, subprobSMul_apply, subprobBary_apply]
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal r.1) (ENNReal.ofReal s.1),
          mul_comm (ENNReal.ofReal r.1) (ENNReal.ofReal (1 - s.1)), mul_assoc, mul_assoc]
      · -- (4) (x +_r y) +_s z = x +_{rs} (y +_{(s - rs)/(1 - rs)} z)
        apply hEq; intro U
        simp only [evalTotal_op0, evalTotal_var, kegelBaryTerm, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero, subprobBary_apply, uiMul, kegelAssocCoeff]
        have h1rs : 0 < 1 - r.1 * s.1 := by linarith
        have h1r : 0 ≤ 1 - r.1 := sub_nonneg.mpr r.2.2
        have h1s : 0 ≤ 1 - s.1 := sub_nonneg.mpr s.2.2
        have hq1 : (1 - r.1 * s.1) * ((s.1 - r.1 * s.1) / (1 - r.1 * s.1)) = s.1 * (1 - r.1) := by
          field_simp [ne_of_gt h1rs]
        have hq2 : (1 - r.1 * s.1) * (1 - (s.1 - r.1 * s.1) / (1 - r.1 * s.1)) = 1 - s.1 := by
          field_simp [ne_of_gt h1rs]; ring
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, add_assoc]
        congr 1
        · rw [← ENNReal.ofReal_mul s.2.1, mul_comm s.1 r.1]
        · congr 1
          · rw [← ENNReal.ofReal_mul s.2.1, ← ENNReal.ofReal_mul (le_of_lt h1rs), hq1]
          · rw [← ENNReal.ofReal_mul (le_of_lt h1rs), hq2]

end KegelTheory

/-! ### 2. Consistent Kegelspitzen and Principal-Ideal Totalization -/

section ConsistentKegelspitze

/-- The consistency order bound system `Ω = { Ω^{+_r} : r ∈ [0, 1] }` for `𝕂` (`main.tex:729`). -/
@[expose, reducible] def kegelOrderBoundSystem : OrderBoundSystem.{0, u} kegelSignature where
  bound
    | .zero => totalOrderBound 0
    | .bary _ => upperConsistentBound

/-- A consistent kegelspitze: an object of `DCPO(𝕂, Ω)` (`main.tex:730`). -/
abbrev ConsistentKegelspitze (K : Type u) [PartialOrder K] [IsDcpo K] : Type u :=
  Obda kegelTheory kegelOrderBoundSystem.{u} K

variable {K : Type u} [PartialOrder K] [IsDcpo K]

/-- Zero element `0` of a consistent kegelspitze. -/
@[expose] def kZero (A : ConsistentKegelspitze K) : K :=
  A.op0 .zero Fin.elim0 trivial

/-- Consistent barycentric combination `x +_r y` of upper-bounded elements. -/
@[expose] def kBary (A : ConsistentKegelspitze K) (r : unitInterval) (x y : K)
    (h : ∃ u : K, x ≤ u ∧ y ≤ u) : K :=
  A.op0 (.bary r) (fun k : Fin 2 ↦ if k.1 = 0 then x else y)
    (by rcases h with ⟨u, hx, hy⟩; exact ⟨u, hx, hy⟩)

/-- Scalar multiplication `r ⋆ x` in a consistent kegelspitze. -/
@[expose] def kSMul (A : ConsistentKegelspitze K) (r : unitInterval) (x : K) : K :=
  A.op1 .smul (kegelSmulInput r x)

/-- `kBary` is proof-irrelevant in the upper-bound witness. -/
theorem kBary_congr (A : ConsistentKegelspitze K) {r₁ r₂ : unitInterval} (hr : r₁ = r₂)
    {x₁ x₂ y₁ y₂ : K} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : ∃ u, x₁ ≤ u ∧ y₁ ≤ u) (h₂ : ∃ u, x₂ ≤ u ∧ y₂ ≤ u) :
    kBary A r₁ x₁ y₁ h₁ = kBary A r₂ x₂ y₂ h₂ := by
  subst hr; subst hx; subst hy; rfl

private theorem kEval_zero (A : ConsistentKegelspitze K) (ρ : ℕ → K) :
    EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ kegelZeroTerm (kZero A) := by
  unfold kegelZeroTerm kZero
  exact EvalRel.op0 (Ω := kegelOrderBoundSystem) .zero Fin.elim0 Fin.elim0
    (fun k ↦ Fin.elim0 k) trivial

private theorem kEval_bary (A : ConsistentKegelspitze K) (ρ : ℕ → K) {r t₁ t₂ v₁ v₂}
    (h₁ : EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ t₁ v₁)
    (h₂ : EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ t₂ v₂)
    (hb : ∃ u : K, v₁ ≤ u ∧ v₂ ≤ u) :
    EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ (kegelBaryTerm r t₁ t₂) (kBary A r v₁ v₂ hb) := by
  unfold kegelBaryTerm kBary
  refine EvalRel.op0 (Ω := kegelOrderBoundSystem) (.bary r)
    (fun k : Fin 2 ↦ if k.1 = 0 then t₁ else t₂)
    (fun k : Fin 2 ↦ if k.1 = 0 then v₁ else v₂)
    (fun k ↦ by fin_cases k <;> assumption)
    (by rcases hb with ⟨u, hx, hy⟩; exact ⟨u, hx, hy⟩)

private theorem kEval_smul (A : ConsistentKegelspitze K) (ρ : ℕ → K) {r t v}
    (hv : EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ t v) :
    EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ (kegelSmulTerm r t) (kSMul A r v) := by
  unfold kegelSmulTerm kSMul
  exact EvalRel.op1 KegelOp1.smul (fun _ _ _ ↦ r) (fun _ _ ↦ t) (fun _ _ ↦ v) (fun _ _ ↦ hv)

private theorem kLaw_eq (A : ConsistentKegelspitze K) {e₁ e₂ : DTerm kegelSignature}
    (hl : DLaw.eq e₁ e₂ ∈ kegelTheory.laws) (ρ : ℕ → K) {v₁ v₂ : K}
    (h₁ : EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ e₁ v₁)
    (h₂ : EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ e₂ v₂) : v₁ = v₂ := by
  have hL : DerivesLe kegelTheory e₁ e₂ := by
    have h := DerivesLe.law_eq_left hl DTerm.var
    rwa [DTerm.subst_var, DTerm.subst_var] at h
  have hR : DerivesLe kegelTheory e₂ e₁ := by
    have h := DerivesLe.law_eq_right hl DTerm.var
    rwa [DTerm.subst_var, DTerm.subst_var] at h
  exact le_antisymm (A.skipped_laws hL ρ h₁ h₂) (A.skipped_laws hR ρ h₂ h₁)

/-- `kSMul` is jointly Scott continuous. -/
theorem kSMul_scottContinuous (A : ConsistentKegelspitze K) :
    ScottContinuous (fun p : unitInterval × K ↦ kSMul A p.1 p.2) :=
  kegelSmulInput_scottContinuous.comp (A.op1_scott .smul)

/-- `kSMul` is monotone in both arguments. -/
theorem kSMul_mono (A : ConsistentKegelspitze K) {r₁ r₂ : unitInterval} {x₁ x₂ : K}
    (hr : r₁ ≤ r₂) (hx : x₁ ≤ x₂) : kSMul A r₁ x₁ ≤ kSMul A r₂ x₂ :=
  (kSMul_scottContinuous A).monotone (show (r₁, x₁) ≤ (r₂, x₂) from ⟨hr, hx⟩)

/-- `0 ⋆ x = 0` in any consistent kegelspitze. -/
theorem kSMul_zero (A : ConsistentKegelspitze K) (x : K) : kSMul A 0 x = kZero A :=
  kLaw_eq A (Or.inl (Or.inl (by simp))) (fun _ ↦ x) (kEval_smul A _ (.var 0)) (kEval_zero A _)

/-- `1 ⋆ x = x` in any consistent kegelspitze. -/
theorem kSMul_one (A : ConsistentKegelspitze K) (x : K) : kSMul A 1 x = x :=
  kLaw_eq A (Or.inl (Or.inl (by simp))) (fun _ ↦ x) (kEval_smul A _ (.var 0)) (.var 0)

/-- `r ⋆ 0 = 0` in any consistent kegelspitze. -/
theorem kSMul_zero_right (A : ConsistentKegelspitze K) (r : unitInterval) :
    kSMul A r (kZero A) = kZero A :=
  kLaw_eq A (Or.inl (Or.inr ⟨r, Or.inr (Or.inr (Or.inr rfl))⟩)) (fun _ ↦ kZero A)
    (kEval_smul A _ (kEval_zero A _)) (kEval_zero A _)

/-- `0 ≤ x` in any consistent kegelspitze (`0 = 0 ⋆ x ≤ 1 ⋆ x = x`). -/
theorem kZero_le (A : ConsistentKegelspitze K) (x : K) : kZero A ≤ x := by
  calc kZero A = kSMul A 0 x := (kSMul_zero A x).symm
    _ ≤ kSMul A 1 x := kSMul_mono A (by change (0 : ℝ) ≤ 1; norm_num) le_rfl
    _ = x := kSMul_one A x

/-- `r ⋆ x ≤ x` in any consistent kegelspitze. -/
theorem kSMul_le_self (A : ConsistentKegelspitze K) (r : unitInterval) (x : K) :
    kSMul A r x ≤ x := by
  calc kSMul A r x ≤ kSMul A 1 x := kSMul_mono A r.2.2 le_rfl
    _ = x := kSMul_one A x

/-- `(r * s) ⋆ x = r ⋆ (s ⋆ x)` in any consistent kegelspitze. -/
theorem kSMul_mul (A : ConsistentKegelspitze K) (r s : unitInterval) (x : K) :
    kSMul A (uiMul r s) x = kSMul A r (kSMul A s x) :=
  kLaw_eq A (Or.inr ⟨r, s, Or.inl rfl⟩) (fun _ ↦ x)
    (kEval_smul A _ (.var 0)) (kEval_smul A _ (kEval_smul A _ (.var 0)))

/-- `kBary` is monotone in both carrier arguments. -/
theorem kBary_mono (A : ConsistentKegelspitze K) (r : unitInterval) {x₁ x₂ y₁ y₂ : K}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (h₁ : ∃ u, x₁ ≤ u ∧ y₁ ≤ u) (h₂ : ∃ u, x₂ ≤ u ∧ y₂ ≤ u) :
    kBary A r x₁ y₁ h₁ ≤ kBary A r x₂ y₂ h₂ := by
  let p₁ : Fin 2 → K := fun k ↦ if k.1 = 0 then x₁ else y₁
  let p₂ : Fin 2 → K := fun k ↦ if k.1 = 0 then x₂ else y₂
  have hle : p₁ ≤ p₂ := fun k ↦ by fin_cases k <;> assumption
  have hsub : ({p₁, p₂} : Set (Fin 2 → K)) ⊆ upperConsistentBound.pred K := by
    rintro a (rfl | rfl)
    · rcases h₁ with ⟨u, h1, h2⟩; exact ⟨u, h1, h2⟩
    · rcases h₂ with ⟨u, h1, h2⟩; exact ⟨u, h1, h2⟩
  have hlub : IsLUB ({p₁, p₂} : Set (Fin 2 → K)) p₂ :=
    ⟨fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hle
      · exact le_rfl,
     fun _ hu ↦ hu (Or.inr rfl)⟩
  exact (A.op0_scott (.bary r) hsub ⟨p₁, Or.inl rfl⟩ (directedOn_pair hle)
    (by rcases h₂ with ⟨u, h1, h2⟩; exact ⟨u, h1, h2⟩) hlub).1 ⟨p₁, Or.inl rfl, rfl⟩

/-- `x +_r x = x` in any consistent kegelspitze. -/
theorem kBary_id (A : ConsistentKegelspitze K) (r : unitInterval) (x : K) :
    kBary A r x x ⟨x, le_rfl, le_rfl⟩ = x :=
  kLaw_eq A (Or.inl (Or.inr ⟨r, Or.inl rfl⟩)) (fun _ ↦ x)
    (kEval_bary A _ (.var 0) (.var 0) ⟨x, le_rfl, le_rfl⟩) (.var 0)

/-- If `x ≤ u` and `y ≤ u`, then `x +_r y ≤ u`. -/
theorem kBary_le_of_le (A : ConsistentKegelspitze K) (r : unitInterval) {x y u : K}
    (hx : x ≤ u) (hy : y ≤ u) : kBary A r x y ⟨u, hx, hy⟩ ≤ u := by
  calc kBary A r x y ⟨u, hx, hy⟩ ≤ kBary A r u u ⟨u, le_rfl, le_rfl⟩ :=
        kBary_mono A r hx hy ⟨u, hx, hy⟩ ⟨u, le_rfl, le_rfl⟩
    _ = u := kBary_id A r u

/-- Joint directed-supremum preservation for `kBary` when the two suprema are upper-bounded
(`main.tex:887`). -/
theorem kBary_dSup_pair (A : ConsistentKegelspitze K) (r : unitInterval)
    {D₁ D₂ : Set K} (h₁ne : D₁.Nonempty) (h₁dir : DirectedOn (· ≤ ·) D₁)
    (h₂ne : D₂.Nonempty) (h₂dir : DirectedOn (· ≤ ·) D₂)
    {a₁ a₂ u : K} (ha₁ : IsLUB D₁ a₁) (ha₂ : IsLUB D₂ a₂) (hu₁ : a₁ ≤ u) (hu₂ : a₂ ≤ u) :
    IsLUB { q : K | ∃ (x : K) (hx : x ∈ D₁) (y : K) (hy : y ∈ D₂),
        q = kBary A r x y ⟨u, (ha₁.1 hx).trans hu₁, (ha₂.1 hy).trans hu₂⟩ }
      (kBary A r a₁ a₂ ⟨u, hu₁, hu₂⟩) := by
  let P : Set (Fin 2 → K) := { p | p 0 ∈ D₁ ∧ p 1 ∈ D₂ }
  let pa : Fin 2 → K := fun k ↦ if k.1 = 0 then a₁ else a₂
  have hPsub : P ⊆ upperConsistentBound.pred K := fun p hp ↦
    ⟨u, (ha₁.1 hp.1).trans hu₁, (ha₂.1 hp.2).trans hu₂⟩
  have hPne : P.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := h₁ne; obtain ⟨y₀, hy₀⟩ := h₂ne
    exact ⟨fun k ↦ if k.1 = 0 then x₀ else y₀, hx₀, hy₀⟩
  have hPdir : DirectedOn (· ≤ ·) P := by
    intro p hp q hq
    obtain ⟨x, hx, hx1, hx2⟩ := h₁dir (p 0) hp.1 (q 0) hq.1
    obtain ⟨y, hy, hy1, hy2⟩ := h₂dir (p 1) hp.2 (q 1) hq.2
    refine ⟨fun k ↦ if k.1 = 0 then x else y, ⟨hx, hy⟩, fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k <;> assumption
    · fin_cases k <;> assumption
  have hPlub : IsLUB P pa := by
    refine ⟨fun p hp k ↦ ?_, fun b hb k ↦ ?_⟩
    · fin_cases k
      · exact ha₁.1 hp.1
      · exact ha₂.1 hp.2
    · fin_cases k
      · obtain ⟨y₀, hy₀⟩ := h₂ne
        refine ha₁.2 fun x hx ↦ ?_
        exact hb (a := fun j ↦ if j.1 = 0 then x else y₀) ⟨hx, hy₀⟩ 0
      · obtain ⟨x₀, hx₀⟩ := h₁ne
        refine ha₂.2 fun y hy ↦ ?_
        exact hb (a := fun j ↦ if j.1 = 0 then x₀ else y) ⟨hx₀, hy⟩ 1
  have hsc := A.op0_scott (.bary r) hPsub hPne hPdir ⟨u, hu₁, hu₂⟩ hPlub
  convert hsc using 1
  · ext q; constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨fun k ↦ if k.1 = 0 then x else y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p 0, hp.1, p 1, hp.2, ?_⟩
      have hp_eq : (fun k : Fin 2 ↦ if k.1 = 0 then p 0 else p 1) = p := by
        ext k; fin_cases k <;> rfl
      change A.op0 (.bary r) p (hPsub hp) =
        A.op0 (.bary r) (fun k : Fin 2 ↦ if k.1 = 0 then p 0 else p 1) _
      congr 1; exact hp_eq.symm
  · rfl

/-- Directed-supremum preservation for `kSMul A r` (`main.tex:896`). -/
theorem kSMul_dSup (A : ConsistentKegelspitze K) (r : unitInterval)
    {D : Set K} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) {a : K} (ha : IsLUB D a) :
    IsLUB ((kSMul A r) '' D) (kSMul A r a) := by
  have hconst : ScottContinuous (fun x : K ↦ (r, x)) := by
    intro E _ _ u hu
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨le_rfl, hu.1 hx⟩,
      fun ⟨s, v⟩ h ↦ ⟨?_, hu.2 fun x hx ↦ (h ⟨x, hx, rfl⟩).2⟩⟩
    obtain ⟨x₀, hx₀⟩ := ‹E.Nonempty›
    exact (h ⟨x₀, hx₀, rfl⟩).1
  exact (hconst.comp (kSMul_scottContinuous A)) hne hdir ha

omit [IsDcpo K] in
/-- `Set.Iic u` is directed-supremum closed in any dcpo. -/
theorem dirSupClosed_Iic (u : K) : DirSupClosed (Set.Iic u) :=
  fun _ hsub _ _ _ hlub ↦ hlub.2 fun _ hx ↦ hsub hx

/-- `Set.Iic u` is a dcpo. -/
instance instIsDcpoIic (u : K) : IsDcpo (Set.Iic u) :=
  isDcpo_subtype_of_dirSupClosed (dirSupClosed_Iic u)

/-- Principal-ideal totalization: for every consistent kegelspitze `A` on `K` and every `u : K`,
the principal ideal `Set.Iic u` carries a total dcpo kegelspitze structure (`DcpoAlgebra
kegelTheory (Set.Iic u)`). -/
noncomputable def principalIdealKegelspitze (A : ConsistentKegelspitze K) (u : K) :
    DcpoAlgebra kegelTheory (Set.Iic u) where
  op0
    | .zero, _ => ⟨kZero A, kZero_le A u⟩
    | .bary r, x => ⟨kBary A r (x 0).1 (x 1).1 ⟨u, (x 0).2, (x 1).2⟩,
        kBary_le_of_le A r (x 0).2 (x 1).2⟩
  op0_scott := fun f ↦ by
    cases f with
    | zero => exact fun _ hne _ _ _ ↦ ⟨by rintro _ ⟨_, _, rfl⟩; exact le_rfl,
        fun _ hu ↦ hu ⟨hne.some, hne.some_mem, rfl⟩⟩
    | bary r =>
      intro D hne hdir a hlub
      have hval : ScottContinuous (Subtype.val : Set.Iic u → K) :=
        scottContinuous_subtype_val_of_dirSupClosed (dirSupClosed_Iic u)
      have hDsub : (fun x : Fin 2 → Set.Iic u ↦ Subtype.val ∘ x) '' D ⊆
          upperConsistentBound.pred K := by
        rintro _ ⟨x, _, rfl⟩; exact ⟨u, (x 0).2, (x 1).2⟩
      have hDlub : IsLUB ((fun x : Fin 2 → Set.Iic u ↦ Subtype.val ∘ x) '' D)
          (Subtype.val ∘ a) :=
        isLUB_pi.mpr fun k ↦ by
          have hk := hval (hne.image fun x : Fin 2 → Set.Iic u ↦ x k)
            (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h k)) (isLUB_pi.mp hlub k)
          convert hk using 1
          · ext y; simp only [mem_image, Function.comp_apply, exists_exists_and_eq_and]
          · rfl
      have hsc := A.op0_scott (.bary r) hDsub (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ h k ↦ h k)) ⟨u, (a 0).2, (a 1).2⟩ hDlub
      have harg : ∀ x : Fin 2 → Set.Iic u,
          (fun k : Fin 2 ↦ if k.1 = 0 then (x 0).1 else (x 1).1) = Subtype.val ∘ x := by
        intro x; ext k; fin_cases k <;> rfl
      refine ⟨by
        rintro _ ⟨x, hx, rfl⟩
        change kBary A r (x 0).1 (x 1).1 ⟨u, (x 0).2, (x 1).2⟩ ≤
          kBary A r (a 0).1 (a 1).1 ⟨u, (a 0).2, (a 1).2⟩
        have hmem := hsc.1 ⟨Subtype.val ∘ x, ⟨x, hx, rfl⟩, rfl⟩
        simpa only [kBary, harg x, harg a] using hmem,
        fun b hb ↦ ?_⟩
      change kBary A r (a 0).1 (a 1).1 ⟨u, (a 0).2, (a 1).2⟩ ≤ b.1
      have hbound : A.op0 (.bary r) (Subtype.val ∘ a) ⟨u, (a 0).2, (a 1).2⟩ ≤ b.1 := by
        refine hsc.2 ?_
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxb : kBary A r (x 0).1 (x 1).1 ⟨u, (x 0).2, (x 1).2⟩ ≤ b.1 := hb ⟨x, hx, rfl⟩
        simpa only [kBary, harg x] using hxb
      simpa only [kBary, harg a] using hbound
  op1
    | .smul, x =>
      ⟨kSMul A (x.param ⟨0, by decide⟩ PUnit.unit rfl) (x.carrier ⟨1, by decide⟩ rfl).1,
       (kSMul_le_self A _ _).trans (x.carrier ⟨1, by decide⟩ rfl).2⟩
  op1_scott := fun g ↦ by
    cases g
    intro D hne hdir a hlub
    have hval : ScottContinuous (Subtype.val : Set.Iic u → K) :=
      scottContinuous_subtype_val_of_dirSupClosed (dirSupClosed_Iic u)
    have hmap := Op1Input.map_scottContinuous (S := kegelSignature) (g := .smul) hval hne hdir hlub
    have hsc := A.op1_scott .smul (hne.image _)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦
        Op1Input.map_mono (S := kegelSignature) (g := .smul) (h := Subtype.val)
          (fun _ _ hle ↦ hle) h)) hmap
    have heq : ∀ x : Op1Input kegelSignature (Set.Iic u) .smul,
        kegelSmulInput (x.param ⟨0, by decide⟩ PUnit.unit rfl) (x.carrier ⟨1, by decide⟩ rfl).1 =
          x.map Subtype.val := by
      intro x; ext k m hk
      · have hk0 : k = ⟨0, by decide⟩ := by
          fin_cases k
          · rfl
          · simp [kegelSignature] at hk
        subst hk0; cases hk; rfl
      · have hk1 : k = ⟨1, by decide⟩ := by
          fin_cases k
          · simp [kegelSignature] at m
          · rfl
        subst hk1; rfl
    refine ⟨by
      rintro _ ⟨x, hx, rfl⟩
      change kSMul A _ _ ≤ kSMul A _ _
      simp only [kSMul, heq x, heq a]
      exact hsc.1 ⟨x.map Subtype.val, ⟨x, hx, rfl⟩, rfl⟩,
      fun b hb ↦ ?_⟩
    change kSMul A _ _ ≤ b.1
    simp only [kSMul, heq a]
    refine hsc.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxb : kSMul A (x.param ⟨0, by decide⟩ PUnit.unit rfl)
        (x.carrier ⟨1, by decide⟩ rfl).1 ≤ b.1 := hb ⟨x, hx, rfl⟩
    simpa only [kSMul, heq x] using hxb
  obeys_laws := by
    let op0' : ∀ f : kegelSignature.Op0, (Fin (kegelSignature.arity0 f) → Set.Iic u) → Set.Iic u
      | .zero, _ => ⟨kZero A, kZero_le A u⟩
      | .bary r, x => ⟨kBary A r (x 0).1 (x 1).1 ⟨u, (x 0).2, (x 1).2⟩,
          kBary_le_of_le A r (x 0).2 (x 1).2⟩
    let op1' : ∀ g : kegelSignature.Op1, Op1Input kegelSignature (Set.Iic u) g → Set.Iic u
      | .smul, x =>
        ⟨kSMul A (x.param ⟨0, by decide⟩ PUnit.unit rfl) (x.carrier ⟨1, by decide⟩ rfl).1,
         (kSMul_le_self A _ _).trans (x.carrier ⟨1, by decide⟩ rfl).2⟩
    have heval : ∀ (ρ : ℕ → Set.Iic u) (t : DTerm kegelSignature),
        EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ) t
          (evalTotal op0' op1' ρ t).1 := by
      intro ρ t
      induction t with
      | var n => exact .var n
      | op0 f args ih =>
        cases f with
        | zero =>
          change EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ)
            (.op0 .zero args) (kZero A)
          have hargs : args = Fin.elim0 := funext fun k ↦ k.elim0
          rw [hargs]
          exact kEval_zero A (Subtype.val ∘ ρ)
        | bary r =>
          have hargs : args = fun k : Fin 2 ↦ if k.1 = 0 then args 0 else args 1 := by
            ext k; fin_cases k <;> rfl
          have hb : ∃ u_1, (evalTotal op0' op1' ρ (args 0)).1 ≤ u_1 ∧
              (evalTotal op0' op1' ρ (args 1)).1 ≤ u_1 :=
            ⟨u, (evalTotal op0' op1' ρ (args 0)).2, (evalTotal op0' op1' ρ (args 1)).2⟩
          have hres := kEval_bary A (Subtype.val ∘ ρ) (r := r) (ih 0) (ih 1) hb
          change EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ)
            (.op0 (.bary r) args)
            (kBary A r (evalTotal op0' op1' ρ (args 0)).1 (evalTotal op0' op1' ρ (args 1)).1 hb)
          simpa only [kegelBaryTerm, ← hargs] using hres
      | op1 g pvals subs ih =>
        cases g
        have hp : pvals = fun _ _ _ ↦ pvals ⟨0, by decide⟩ PUnit.unit rfl := by
          funext k m hk
          have hk0 : k = ⟨0, by decide⟩ := by
            fin_cases k
            · rfl
            · simp [kegelSignature] at hk
          subst hk0; cases hk; rfl
        have hs : subs = fun _ _ ↦ subs ⟨1, by decide⟩ rfl := by
          funext k hk
          have hk1 : k = ⟨1, by decide⟩ := by
            fin_cases k
            · simp [kegelSignature] at hk
            · rfl
          subst hk1; rfl
        have hres := kEval_smul A (Subtype.val ∘ ρ) (r := pvals ⟨0, by decide⟩ PUnit.unit rfl)
          (ih ⟨1, by decide⟩ rfl)
        change EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ)
          (.op1 .smul pvals subs)
          (kSMul A (pvals ⟨0, by decide⟩ PUnit.unit rfl)
            (evalTotal op0' op1' ρ (subs ⟨1, by decide⟩ rfl)).1)
        simpa only [kegelSmulTerm, ← hp, ← hs] using hres
    intro l hl ρ
    cases l with
    | eq e₁ e₂ =>
      apply Subtype.ext
      exact kLaw_eq A hl (Subtype.val ∘ ρ) (heval ρ e₁) (heval ρ e₂)
    | le e₁ e₂ =>
      have hd : DerivesLe kegelTheory e₁ e₂ := by
        simpa [DTerm.subst_var] using DerivesLe.law_le (T := kegelTheory) hl DTerm.var
      exact A.skipped_laws hd (Subtype.val ∘ ρ) (heval ρ e₁) (heval ρ e₂)


/-- Every total term evaluation in `principalIdealKegelspitze A u` witnesses `EvalRel` in `A`. -/
theorem principalIdealKegelspitze_evalRel (A : ConsistentKegelspitze K) (u : K)
    (ρ : ℕ → Set.Iic u) (t : DTerm kegelSignature) :
    EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ) t
      (evalTotal (principalIdealKegelspitze A u).op0 (principalIdealKegelspitze A u).op1 ρ t).1 :=
  by
  induction t with
  | var n => exact .var n
  | op0 f args ih =>
    cases f with
    | zero =>
      change EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ)
        (.op0 .zero args) (kZero A)
      have hargs : args = Fin.elim0 := funext fun k ↦ k.elim0
      rw [hargs]
      exact kEval_zero A (Subtype.val ∘ ρ)
    | bary r =>
      have hargs : args = fun k : Fin 2 ↦ if k.1 = 0 then args 0 else args 1 := by
        ext k; fin_cases k <;> rfl
      have hb : ∃ u_1,
          (evalTotal (principalIdealKegelspitze A u).op0
            (principalIdealKegelspitze A u).op1 ρ (args 0)).1 ≤ u_1 ∧
          (evalTotal (principalIdealKegelspitze A u).op0
            (principalIdealKegelspitze A u).op1 ρ (args 1)).1 ≤ u_1 :=
        ⟨u, (evalTotal (principalIdealKegelspitze A u).op0
            (principalIdealKegelspitze A u).op1 ρ (args 0)).2,
          (evalTotal (principalIdealKegelspitze A u).op0
            (principalIdealKegelspitze A u).op1 ρ (args 1)).2⟩
      have hres := kEval_bary A (Subtype.val ∘ ρ) (r := r) (ih 0) (ih 1) hb
      change EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ)
        (.op0 (.bary r) args)
        (kBary A r
          (evalTotal (principalIdealKegelspitze A u).op0
            (principalIdealKegelspitze A u).op1 ρ (args 0)).1
          (evalTotal (principalIdealKegelspitze A u).op0
            (principalIdealKegelspitze A u).op1 ρ (args 1)).1 hb)
      simpa only [kegelBaryTerm, ← hargs] using hres
  | op1 g pvals subs ih =>
    cases g
    have hp : pvals = fun _ _ _ ↦ pvals ⟨0, by decide⟩ PUnit.unit rfl := by
      funext k m hk
      have hk0 : k = ⟨0, by decide⟩ := by
        fin_cases k
        · rfl
        · simp [kegelSignature] at hk
      subst hk0; cases hk; rfl
    have hs : subs = fun _ _ ↦ subs ⟨1, by decide⟩ rfl := by
      funext k hk
      have hk1 : k = ⟨1, by decide⟩ := by
        fin_cases k
        · simp [kegelSignature] at hk
        · rfl
      subst hk1; rfl
    have hres := kEval_smul A (Subtype.val ∘ ρ) (r := pvals ⟨0, by decide⟩ PUnit.unit rfl)
      (ih ⟨1, by decide⟩ rfl)
    change EvalRel kegelOrderBoundSystem A.op0 A.op1 (Subtype.val ∘ ρ)
      (.op1 .smul pvals subs)
      (kSMul A (pvals ⟨0, by decide⟩ PUnit.unit rfl)
        (evalTotal (principalIdealKegelspitze A u).op0
          (principalIdealKegelspitze A u).op1 ρ (subs ⟨1, by decide⟩ rfl)).1)
    simpa only [kegelSmulTerm, ← hp, ← hs] using hres

end ConsistentKegelspitze

/-! ### 3. Total Kegelspitze Operations and Core Equational Laws -/

section TotalKegelspitzeLaws

variable {M : Type u} [PartialOrder M] [IsDcpo M]

/-- Zero element `0` of a total dcpo kegelspitze. -/
@[expose] def tZero (B : DcpoAlgebra kegelTheory M) : M :=
  B.op0 .zero Fin.elim0

/-- Barycentric operation `x +_r y` of a total dcpo kegelspitze. -/
@[expose] def tBary (B : DcpoAlgebra kegelTheory M) (r : unitInterval) (x y : M) : M :=
  B.op0 (.bary r) (fun k : Fin 2 ↦ if k.1 = 0 then x else y)

/-- Scalar multiplication `r ⋆ x` of a total dcpo kegelspitze. -/
@[expose] def tSMul (B : DcpoAlgebra kegelTheory M) (r : unitInterval) (x : M) : M :=
  B.op1 .smul (kegelSmulInput r x)

/-- Evaluation of `tZero` on `principalIdealKegelspitze`. -/
theorem tZero_principalIdeal {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) (u : K) :
    (tZero (principalIdealKegelspitze A u)).1 = kZero A := by rfl

/-- Evaluation of `tBary` on `principalIdealKegelspitze`. -/
theorem tBary_principalIdeal {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) (u : K) (r : unitInterval) (x y : Set.Iic u) :
    (tBary (principalIdealKegelspitze A u) r x y).1 =
      kBary A r x.1 y.1 ⟨u, x.2, y.2⟩ := by rfl

/-- Evaluation of `tSMul` on `principalIdealKegelspitze`. -/
theorem tSMul_principalIdeal {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) (u : K) (r : unitInterval) (x : Set.Iic u) :
    (tSMul (principalIdealKegelspitze A u) r x).1 = kSMul A r x.1 := by rfl

/-- Evaluation of `tZero` on `subprobValuationAlgebra`. -/
theorem tZero_subprobValuation {L : Type u} [PartialOrder L] [IsDcpo L] :
    tZero (subprobValuationAlgebra L) = subprobZero := by rfl

/-- Evaluation of `tBary` on `subprobValuationAlgebra`. -/
theorem tBary_subprobValuation {L : Type u} [PartialOrder L] [IsDcpo L]
    (r : unitInterval) (μ₁ μ₂ : SubprobValuation L) :
    tBary (subprobValuationAlgebra L) r μ₁ μ₂ = subprobBary r μ₁ μ₂ := by rfl

/-- Evaluation of `tSMul` on `subprobValuationAlgebra`. -/
theorem tSMul_subprobValuation {L : Type u} [PartialOrder L] [IsDcpo L]
    (r : unitInterval) (μ : SubprobValuation L) :
    tSMul (subprobValuationAlgebra L) r μ = subprobSMul r μ := by rfl

/-- Total evaluation of `kegelZeroTerm`. -/
theorem evalTotal_kegelZero (B : DcpoAlgebra kegelTheory M) (ρ : ℕ → M) :
    evalTotal B.op0 B.op1 ρ kegelZeroTerm = tZero B := by
  simp only [kegelZeroTerm, evalTotal_op0, tZero]
  congr 1; ext k; exact k.elim0

/-- Total evaluation of `kegelBaryTerm`. -/
theorem evalTotal_kegelBary (B : DcpoAlgebra kegelTheory M) (ρ : ℕ → M)
    (r : unitInterval) (t₁ t₂ : DTerm kegelSignature) :
    evalTotal B.op0 B.op1 ρ (kegelBaryTerm r t₁ t₂) =
      tBary B r (evalTotal B.op0 B.op1 ρ t₁) (evalTotal B.op0 B.op1 ρ t₂) := by
  simp only [kegelBaryTerm, evalTotal_op0, tBary]
  congr 1; ext k; fin_cases k <;> rfl

/-- Total evaluation of `kegelSmulTerm`. -/
theorem evalTotal_kegelSmul (B : DcpoAlgebra kegelTheory M) (ρ : ℕ → M)
    (r : unitInterval) (t : DTerm kegelSignature) :
    evalTotal B.op0 B.op1 ρ (kegelSmulTerm r t) = tSMul B r (evalTotal B.op0 B.op1 ρ t) := by
  simp only [kegelSmulTerm, evalTotal_op1, tSMul, kegelSmulInput]

/-- Law (1): `x +_1 y = x`. -/
theorem tBary_one (B : DcpoAlgebra kegelTheory M) (x y : M) :
    tBary B 1 x y = x := by
  have h := B.obeys_laws (l := .eq (kegelBaryTerm 1 (.var 0) (.var 1)) (.var 0))
    (Or.inl (Or.inl (by simp))) (fun n ↦ if n = 0 then x else y)
  simpa [evalTotal_kegelBary, evalTotal_var] using h

/-- Law (2): `x +_r x = x`. -/
theorem tBary_id (B : DcpoAlgebra kegelTheory M) (r : unitInterval) (x : M) :
    tBary B r x x = x := by
  have h := B.obeys_laws (l := .eq (kegelBaryTerm r (.var 0) (.var 0)) (.var 0))
    (Or.inl (Or.inr ⟨r, Or.inl rfl⟩)) (fun _ ↦ x)
  simpa [evalTotal_kegelBary, evalTotal_var] using h

/-- Law (3): `x +_r y = y +_{1 - r} x`. -/
theorem tBary_comm (B : DcpoAlgebra kegelTheory M) (r : unitInterval) (x y : M) :
    tBary B r x y = tBary B (uiSymm r) y x := by
  have h := B.obeys_laws
    (l := .eq (kegelBaryTerm r (.var 0) (.var 1)) (kegelBaryTerm (uiSymm r) (.var 1) (.var 0)))
    (Or.inl (Or.inr ⟨r, Or.inr (Or.inl rfl)⟩)) (fun n ↦ if n = 0 then x else y)
  simpa [evalTotal_kegelBary, evalTotal_var] using h

/-- Law (4): `(x +_r y) +_s z = x +_{rs} (y +_{(s - rs)/(1 - rs)} z)` for `r * s < 1`. -/
theorem tBary_assoc (B : DcpoAlgebra kegelTheory M) (r s : unitInterval)
    (hrs : r.1 * s.1 < 1) (x y z : M) :
    tBary B s (tBary B r x y) z =
      tBary B (uiMul r s) x (tBary B (kegelAssocCoeff r s hrs) y z) := by
  have h := B.obeys_laws
    (l := .eq (kegelBaryTerm s (kegelBaryTerm r (.var 0) (.var 1)) (.var 2))
      (kegelBaryTerm (uiMul r s) (.var 0)
        (kegelBaryTerm (kegelAssocCoeff r s hrs) (.var 1) (.var 2))))
    (Or.inr ⟨r, s, Or.inr (Or.inr ⟨hrs, rfl⟩)⟩)
    (fun n ↦ if n = 0 then x else if n = 1 then y else z)
  simpa [evalTotal_kegelBary, evalTotal_var] using h

/-- Law (5): `r ⋆ x = x +_r 0`. -/
theorem tSMul_eq_bary_zero (B : DcpoAlgebra kegelTheory M) (r : unitInterval) (x : M) :
    tSMul B r x = tBary B r x (tZero B) := by
  have h := B.obeys_laws
    (l := .eq (kegelSmulTerm r (.var 0)) (kegelBaryTerm r (.var 0) kegelZeroTerm))
    (Or.inl (Or.inr ⟨r, Or.inr (Or.inr (Or.inl rfl))⟩)) (fun _ ↦ x)
  simpa [evalTotal_kegelSmul, evalTotal_kegelBary, evalTotal_kegelZero, evalTotal_var] using h

/-- Law (6a): `0 ⋆ x = 0`. -/
theorem tSMul_zero (B : DcpoAlgebra kegelTheory M) (x : M) :
    tSMul B 0 x = tZero B := by
  have h := B.obeys_laws (l := .eq (kegelSmulTerm 0 (.var 0)) kegelZeroTerm)
    (Or.inl (Or.inl (by simp))) (fun _ ↦ x)
  simpa [evalTotal_kegelSmul, evalTotal_kegelZero, evalTotal_var] using h

/-- Law (6b): `r ⋆ 0 = 0`. -/
theorem tSMul_zero_right (B : DcpoAlgebra kegelTheory M) (r : unitInterval) :
    tSMul B r (tZero B) = tZero B := by
  have h := B.obeys_laws (l := .eq (kegelSmulTerm r kegelZeroTerm) kegelZeroTerm)
    (Or.inl (Or.inr ⟨r, Or.inr (Or.inr (Or.inr rfl))⟩)) (fun _ ↦ tZero B)
  simpa [evalTotal_kegelSmul, evalTotal_kegelZero] using h

/-- Law (7): `1 ⋆ x = x`. -/
theorem tSMul_one (B : DcpoAlgebra kegelTheory M) (x : M) :
    tSMul B 1 x = x := by
  have h := B.obeys_laws (l := .eq (kegelSmulTerm 1 (.var 0)) (.var 0))
    (Or.inl (Or.inl (by simp))) (fun _ ↦ x)
  simpa [evalTotal_kegelSmul, evalTotal_var] using h

/-- Law (8): `(r * s) ⋆ x = r ⋆ (s ⋆ x)`. -/
theorem tSMul_mul (B : DcpoAlgebra kegelTheory M) (r s : unitInterval) (x : M) :
    tSMul B (uiMul r s) x = tSMul B r (tSMul B s x) := by
  have h := B.obeys_laws
    (l := .eq (kegelSmulTerm (uiMul r s) (.var 0))
      (kegelSmulTerm r (kegelSmulTerm s (.var 0))))
    (Or.inr ⟨r, s, Or.inl rfl⟩) (fun _ ↦ x)
  simpa [evalTotal_kegelSmul, evalTotal_var] using h

/-- Derived law: `x +_0 y = y`. -/
theorem tBary_zero (B : DcpoAlgebra kegelTheory M) (x y : M) :
    tBary B 0 x y = y := by
  rw [tBary_comm]
  have h1 : uiSymm 0 = 1 := Subtype.ext (by simp [uiSymm])
  rw [h1, tBary_one]

/-- Derived law: `0 +_r y = (1 - r) ⋆ y`. -/
theorem tBary_zero_left (B : DcpoAlgebra kegelTheory M) (r : unitInterval) (y : M) :
    tBary B r (tZero B) y = tSMul B (uiSymm r) y := by
  rw [tBary_comm, ← tSMul_eq_bary_zero]

/-- Joint Scott continuity of `tSMul B`. -/
theorem tSMul_scottContinuous (B : DcpoAlgebra kegelTheory M) :
    ScottContinuous (fun p : unitInterval × M ↦ tSMul B p.1 p.2) :=
  kegelSmulInput_scottContinuous.comp (B.op1_scott .smul)

/-- Joint Scott continuity of `tBary B r`. -/
theorem tBary_scottContinuous (B : DcpoAlgebra kegelTheory M) (r : unitInterval) :
    ScottContinuous (fun p : M × M ↦ tBary B r p.1 p.2) := by
  have hpair : ScottContinuous (fun p : M × M ↦ (fun k : Fin 2 ↦ if k.1 = 0 then p.1 else p.2)) :=
    by
    intro D _ _ ⟨a, b⟩ hab
    have hlub := isLUB_prod.mp hab
    refine ⟨by
      rintro _ ⟨p, hp, rfl⟩ k
      fin_cases k
      · exact (hab.1 hp).1
      · exact (hab.1 hp).2,
      fun u hu k ↦ ?_⟩
    fin_cases k
    · exact hlub.1.2 (by rintro _ ⟨p, hp, rfl⟩; exact hu ⟨p, hp, rfl⟩ 0)
    · exact hlub.2.2 (by rintro _ ⟨p, hp, rfl⟩; exact hu ⟨p, hp, rfl⟩ 1)
  exact hpair.comp (B.op0_scott (.bary r))

/-- Monotonicity of `tSMul`. -/
theorem tSMul_mono (B : DcpoAlgebra kegelTheory M) {r₁ r₂ : unitInterval} {x₁ x₂ : M}
    (hr : r₁ ≤ r₂) (hx : x₁ ≤ x₂) : tSMul B r₁ x₁ ≤ tSMul B r₂ x₂ :=
  (B.op1_scott .smul).monotone (kegelSmulInput_le_iff.mpr ⟨hr, hx⟩)

/-- Monotonicity of `tBary`. -/
theorem tBary_mono (B : DcpoAlgebra kegelTheory M) (r : unitInterval) {x₁ x₂ y₁ y₂ : M}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : tBary B r x₁ y₁ ≤ tBary B r x₂ y₂ :=
  (B.op0_scott (.bary r)).monotone fun k ↦ by fin_cases k <;> assumption

/-- `0 ≤ x` in any total dcpo kegelspitze. -/
theorem tZero_le (B : DcpoAlgebra kegelTheory M) (x : M) : tZero B ≤ x := by
  calc tZero B = tSMul B 0 x := (tSMul_zero B x).symm
    _ ≤ tSMul B 1 x := tSMul_mono B (by change (0 : ℝ) ≤ 1; norm_num) le_rfl
    _ = x := tSMul_one B x

/-- Core barycentric-scaling identity in any total kegelspitze:
`(s₁ ⋆ x) +_t (s₂ ⋆ y) = s ⋆ (x +_{t s₁ / s} y)` where `s = t s₁ + (1 - t) s₂ > 0`. -/
theorem tBary_smul_smul (B : DcpoAlgebra kegelTheory M) (t s₁ s₂ : unitInterval)
    (hspos : 0 < t.1 * s₁.1 + (1 - t.1) * s₂.1) (x y : M) :
    let s : unitInterval :=
      ⟨t.1 * s₁.1 + (1 - t.1) * s₂.1, le_of_lt hspos,
       by nlinarith [t.2.1, t.2.2, s₁.2.2, s₂.2.2]⟩
    let p : unitInterval :=
      ⟨t.1 * s₁.1 / s.1, div_nonneg (mul_nonneg t.2.1 s₁.2.1) (le_of_lt hspos),
       (div_le_one hspos).mpr (by
         change t.1 * s₁.1 ≤ t.1 * s₁.1 + (1 - t.1) * s₂.1
         nlinarith [t.2.2, s₂.2.1])⟩
    tBary B t (tSMul B s₁ x) (tSMul B s₂ y) = tSMul B s (tBary B p x y) := by
  intro s p
  by_cases ht0 : t.1 = 0
  · have ht : t = 0 := Subtype.ext ht0
    have hs : s = s₂ := Subtype.ext (by simp [s, ht0])
    have hp : p = 0 := Subtype.ext (by simp [p, ht0])
    rw [ht, hs, hp, tBary_zero, tBary_zero]
  · by_cases ht1 : t.1 = 1
    · have ht : t = 1 := Subtype.ext ht1
      have hs : s = s₁ := Subtype.ext (by simp [s, ht1])
      have hp : p = 1 := Subtype.ext (by
        have hs1ne : s₁.1 ≠ 0 := by intro h; rw [ht1, h] at hspos; linarith
        change t.1 * s₁.1 / (t.1 * s₁.1 + (1 - t.1) * s₂.1) = 1
        simp [ht1, hs1ne])
      rw [ht, hs, hp, tBary_one, tBary_one]
    · by_cases hs1 : s₁.1 = 0
      · have hs1' : s₁ = 0 := Subtype.ext hs1
        have hp : p = 0 := Subtype.ext (by simp [p, hs1])
        have hseq : s = uiMul (uiSymm t) s₂ := Subtype.ext (by simp [s, uiMul, uiSymm, hs1])
        rw [hs1', hp, hseq, tSMul_zero, tBary_zero_left, tBary_zero, tSMul_mul]
      · by_cases hs2 : s₂.1 = 0
        · have hs2' : s₂ = 0 := Subtype.ext hs2
          have hp : p = 1 := Subtype.ext (by
            have hne : t.1 * s₁.1 ≠ 0 := mul_ne_zero ht0 hs1
            change t.1 * s₁.1 / (t.1 * s₁.1 + (1 - t.1) * s₂.1) = 1
            simp [hs2, hne])
          have hseq : s = uiMul t s₁ := Subtype.ext (by simp [s, uiMul, hs2])
          rw [hs2', hp, hseq, tSMul_zero, ← tSMul_eq_bary_zero, tBary_one, tSMul_mul]
        · have ht_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
          have hrs1 : s₁.1 * t.1 < 1 := by nlinarith [s₁.2.2, t.2.1]
          have hps : p.1 * s.1 < 1 := by
            have hmul : p.1 * s.1 = t.1 * s₁.1 := div_mul_cancel₀ _ (ne_of_gt hspos)
            rw [hmul]; linarith
          have hmul_eq : uiMul s₁ t = uiMul p s := Subtype.ext (by
            change s₁.1 * t.1 = p.1 * s.1
            have hmul : p.1 * s.1 = t.1 * s₁.1 := div_mul_cancel₀ _ (ne_of_gt hspos)
            linarith)
          have hcoeff_eq : uiMul (uiSymm (kegelAssocCoeff s₁ t hrs1)) s₂ =
              kegelAssocCoeff p s hps := Subtype.ext (by
            change (1 - (t.1 - s₁.1 * t.1) / (1 - s₁.1 * t.1)) * s₂.1 =
              (s.1 - p.1 * s.1) / (1 - p.1 * s.1)
            have hmul : p.1 * s.1 = t.1 * s₁.1 := div_mul_cancel₀ _ (ne_of_gt hspos)
            have h1 : 1 - s₁.1 * t.1 ≠ 0 := ne_of_gt (by linarith)
            rw [hmul]
            have hsdef : s.1 = t.1 * s₁.1 + (1 - t.1) * s₂.1 := rfl
            rw [hsdef]
            have h2 : 1 - t.1 * s₁.1 ≠ 0 := ne_of_gt (by linarith)
            field_simp [h1, h2]
            ring)
          calc tBary B t (tSMul B s₁ x) (tSMul B s₂ y)
              = tBary B t (tBary B s₁ x (tZero B)) (tSMul B s₂ y) := by
                  rw [tSMul_eq_bary_zero]
            _ = tBary B (uiMul s₁ t) x
                  (tBary B (kegelAssocCoeff s₁ t hrs1) (tZero B) (tSMul B s₂ y)) :=
                  tBary_assoc B s₁ t hrs1 x (tZero B) (tSMul B s₂ y)
            _ = tBary B (uiMul s₁ t) x
                  (tSMul B (uiMul (uiSymm (kegelAssocCoeff s₁ t hrs1)) s₂) y) := by
                  rw [tBary_zero_left, ← tSMul_mul]
            _ = tBary B (uiMul p s) x (tBary B (kegelAssocCoeff p s hps) y (tZero B)) := by
                  rw [hmul_eq, hcoeff_eq, tSMul_eq_bary_zero]
            _ = tBary B s (tBary B p x y) (tZero B) := (tBary_assoc B p s hps x y (tZero B)).symm
            _ = tSMul B s (tBary B p x y) := (tSMul_eq_bary_zero B s _).symm

end TotalKegelspitzeLaws

end Papers.arxiv_2503_06036
