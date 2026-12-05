module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown, Ricardo Suárez, "Algebraic
   structures arising from the finite condensation on linear orders", arXiv:2505.01936,
   https://arxiv.org/abs/2505.01936, DOI: https://doi.org/10.1007/s11083-026-09738-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Ordinal.Exponential
public import Papers.arxiv_2505_01936.LeftRegularBand

/-!
# Ordinal Endomorphisms Arising from the Finite Condensation

Formalizes lexicographic multiplication on ordinals (`lexMul`), ordinal monotonicity laws,
ordinal finite condensation (`condenseOrd`) and finite-condensation
multiplication (`timesFOrd`), the ordinal endomorphisms `phiLeft` and `phiRight` indexed by the
left regular band `BasisRON = {1, ω}`, the 4-case composition behavior on `BasisRON`, and the
equivalence between iterating `phiLeft oneRON` and iterating the finite condensation quotient.

## Main declarations

- `lexMul`, `lexMul_def`, `lexMul_zero_left`, `lexMul_zero_right`, `lexMul_one_left`,
  `lexMul_one_right`, `lexMul_assoc`, `add_lexMul`, `ordToOrderType_lexMul`, `lexMul_two_left`,
  `lexMul_natCast_succ`, `lexMul_two_omega0`, `lexMul_omega0_two`,
  `lexMul_two_omega0_ne_omega0_two`
- `ordinal_add_lt_add_right`, `ordinal_add_le_add_left`,
  `not_lexMul_lt_lexMul_left_unconditional`, `lexMul_lt_lexMul_of_pos_right`,
  `lexMul_le_lexMul_right`, `lexMul_mono_right`, `lexMul_le_lexMul_of_lt_right`,
  `lexMul_le_lexMul_left`, `lexMul_mono_left`
- `condenseOrd`, `condenseOrd_def`, `ordToOrderType_condenseOrd`, `condenseOrd_zero`,
  `condenseOrd_one`, `condenseOrd_omega0`, `condenseOrd_natCast_add_one`,
  `condenseOrd_natCast_succ`, `condenseOrd_le_self`,
  `nonempty_orderEmbedding_finiteCondensationQuot_of_initialSeg`, `condenseOrd_mono`,
  `condenseOrd_le_condenseOrd`, `condenseOrd_omega0_sq`
- `timesFOrd`, `timesFOrd_def`, `ordToOrderType_timesFOrd`, `timesFOrd_zero_left`,
  `timesFOrd_zero_right`, `timesFOrd_one_left`, `timesFOrd_one_right`, `timesFOrd_omega0_right`,
  `timesFOrd_le_timesFOrd_left`, `timesFOrd_le_timesFOrd_right`, `timesFOrd_omega0_left_mono`
- `basisRONToOrdinal`, `basisRONToOrdinal_oneRON`, `basisRONToOrdinal_omegaRON`,
  `basisRONToOrdinal_eq_cases`, `ordToOrderType_basisRONToOrdinal`, `phiLeft`, `phiLeft_def`,
  `phiLeft_apply`, `phiLeft_oneRON`, `phiLeft_omegaRON`, `ordToOrderType_phiLeft`, `phiRight`,
  `phiRight_def`, `phiRight_apply`, `phiRight_oneRON`, `phiRight_omegaRON`,
  `ordToOrderType_phiRight`
- `phiRight_omegaRON_strictMono`, `phiRight_omegaRON_lt`, `phiRight_omegaRON_eq_id`,
  `erratum_phiLeft_oneRON_literal_rhs`, `phiLeft_oneRON_eq_phiRight_oneRON`,
  `phiLeft_oneRON_eq_phiRight_oneRON_hom`, `phi_oneRON_lt_mono`, `phiLeft_omegaRON_le_of_lt`,
  `phiLeft_omegaRON_monotone`
- `omegaRON_mul_omegaRON`, `omegaRON_mul_oneRON`, `oneRON_mul_omegaRON`, `oneRON_mul_oneRON`,
  `phiRight_mul_omegaRON_omegaRON`, `phiRight_mul_omegaRON_omegaRON_hom`,
  `phiRight_mul_omegaRON_oneRON`, `phiRight_mul_omegaRON_oneRON_hom`,
  `phiRight_mul_oneRON_omegaRON`, `phiRight_mul_oneRON_omegaRON_hom`,
  `phiRight_mul_oneRON_oneRON_omega0_sq_ne`, `exists_phiRight_mul_oneRON_oneRON_ne`,
  `phiRight_mul_oneRON_oneRON_ne_comp`
- `iterFiniteCondensationQuot`, `iterFiniteCondensationQuot_zero`,
  `iterFiniteCondensationQuot_succ`, `type_iterFiniteCondensationQuot_zero`,
  `type_iterFiniteCondensationQuot_succ`, `type_iterFiniteCondensationQuot_eq_iterate`,
  `iterCondenseType`, `iterCondenseTypeEquiv`, `instLinearOrderIterCondenseType`,
  `instWellFoundedLTIterCondenseType`, `iterCondenseTypeZeroOrderIso`,
  `iterCondenseTypeSuccOrderIso`,
  `type_iterCondenseType_zero`, `type_iterCondenseType_succ`,
  `ordToOrderType_iterate_phiLeft_oneRON`,
  `nonempty_orderIso_iterCondenseType_iterate_phiLeft_oneRON`,
  `iterate_phiLeft_oneRON_eq_iterate_phiRight_oneRON`,
  `iterate_phiLeft_oneRON_eq_type_iterCondenseType`, `iterate_phiLeft_oneRON_two_omega0_sq`

## Source correspondence

- `linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`):
  - Section 2 (`\label{d: linear order multiplication}`, L180–188): `lexMul`,
    `ordToOrderType_lexMul`, `lexMul_two_omega0`, `lexMul_omega0_two`,
    `lexMul_two_omega0_ne_omega0_two`.
  - Section 2 (`\label{monotonicity}`, L194–204): `ordinal_add_lt_add_right`,
    `ordinal_add_le_add_left`, `lexMul_lt_lexMul_of_pos_right`, `lexMul_le_lexMul_of_lt_right`.
  - Section 4 (L338–343): `condenseOrd`, `timesFOrd`, `basisRONToOrdinal`, `phiLeft`, `phiRight`.
  - Section 4 (`\label{timesf by omega on right is the identity}`, L344–354): `phiRight_omegaRON`,
    `phiRight_omegaRON_lt`, `phiRight_omegaRON_eq_id`.
  - Section 4 (`\label{finite condensation is weakly order-preserving}`, L366–374):
    `condenseOrd_mono`, `phiLeft_oneRON_eq_phiRight_oneRON`, `phi_oneRON_lt_mono`.
  - Section 4 (`\label{phi left by omega is an endomorphism}`, L378–387):
    `timesFOrd_omega0_left_mono`, `phiLeft_omegaRON_le_of_lt`, `phiLeft_omegaRON_monotone`.
  - Section 4 (L389–422, composition behavior on `R^ON`): `phiRight_mul_omegaRON_omegaRON`,
    `phiRight_mul_omegaRON_oneRON`, `phiRight_mul_oneRON_omegaRON`,
    `phiRight_mul_oneRON_oneRON_omega0_sq_ne`, `exists_phiRight_mul_oneRON_oneRON_ne`.
  - Section 4 (`\label{iterating the phi 1 map}`, L425–441): `iterFiniteCondensationQuot`,
    `iterCondenseType`, `ordToOrderType_iterate_phiLeft_oneRON`,
    `nonempty_orderIso_iterCondenseType_iterate_phiLeft_oneRON`,
    `iterate_phiLeft_oneRON_eq_type_iterCondenseType`.

## Formalization Notes

- `\label{monotonicity}` item (3) (L199): states `β < γ → β α < γ α` (for lexicographic
  multiplication) without requiring `0 < α`; falsified at `α = 0, β = 0, γ = 1`
  (`not_lexMul_lt_lexMul_left_unconditional`) and repaired under `0 < α`
  (`lexMul_lt_lexMul_of_pos_right`).
- `\label{finite condensation is weakly order-preserving}` (L367): writes
  `\phi^F_l(1)(\alpha) = \phi^F_r(1)(\alpha) \leq \phi^F_r(1)(\beta) = \phi^F_l(1)(\alpha)`
  with `\alpha` instead of `\beta` at the right endpoint; the literal equality fails at
  `α = 0, β = 1` (`erratum_phiLeft_oneRON_literal_rhs`) and holds with `phiLeft oneRON β`
  (`phi_oneRON_lt_mono`).
- Case 4 display (L418): minor notation typo `\phi^R_r(1)` in place of `\phi^F_r(1)`.
-/

public section

namespace Papers.arxiv_2505_01936

universe u

section LexicographicMultiplication

/-- Lexicographic multiplication `lexMul α β` on ordinals (`α` copies of `β`), defined as
`β * α` because Mathlib's `Ordinal` multiplication is antilexicographic. -/
noncomputable def lexMul (α β : Ordinal.{u}) : Ordinal.{u} := β * α

/-- Definitional formula for `lexMul`. -/
theorem lexMul_def (α β : Ordinal.{u}) : lexMul α β = β * α := by rfl

/-- Left multiplication by `0` under `lexMul` gives `0`. -/
@[simp, grind =] theorem lexMul_zero_left (α : Ordinal.{u}) : lexMul 0 α = 0 := by
  rw [lexMul_def, mul_zero]

/-- Right multiplication by `0` under `lexMul` gives `0`. -/
@[simp, grind =] theorem lexMul_zero_right (α : Ordinal.{u}) : lexMul α 0 = 0 := by
  rw [lexMul_def, zero_mul]

/-- Left multiplication by `1` under `lexMul` is the identity. -/
@[simp, grind =] theorem lexMul_one_left (α : Ordinal.{u}) : lexMul 1 α = α := by
  rw [lexMul_def, mul_one]

/-- Right multiplication by `1` under `lexMul` is the identity. -/
@[simp, grind =] theorem lexMul_one_right (α : Ordinal.{u}) : lexMul α 1 = α := by
  rw [lexMul_def, one_mul]

/-- Associativity of lexicographic multiplication on ordinals. -/
@[simp, grind =]
theorem lexMul_assoc (α β γ : Ordinal.{u}) :
    lexMul (lexMul α β) γ = lexMul α (lexMul β γ) := by
  rw [lexMul_def, lexMul_def, lexMul_def, lexMul_def, mul_assoc]

/-- Right distributivity of addition over `lexMul`:
`lexMul (α + β) γ = lexMul α γ + lexMul β γ`. -/
@[simp, grind =]
theorem add_lexMul (α β γ : Ordinal.{u}) :
    lexMul (α + β) γ = lexMul α γ + lexMul β γ := by
  rw [lexMul_def, left_distrib, ← lexMul_def, ← lexMul_def]

/-- `ordToOrderType` sends `lexMul α β` to
`orderTypeLexMul (ordToOrderType α) (ordToOrderType β)`. -/
@[simp, grind =] theorem ordToOrderType_lexMul (α β : Ordinal.{u}) :
    ordToOrderType (lexMul α β) = orderTypeLexMul (ordToOrderType α) (ordToOrderType β) := by
  rw [lexMul_def, ordToOrderType_mul_comm]

/-- Left multiplication by `2` under `lexMul` doubles on the right: `lexMul 2 α = α + α`. -/
theorem lexMul_two_left (α : Ordinal.{u}) : lexMul (2 : Ordinal.{u}) α = α + α := by
  rw [lexMul_def, Ordinal.mul_two]

/-- Natural successor step in the first argument of `lexMul`. -/
theorem lexMul_natCast_succ (n : ℕ) (α : Ordinal.{u}) :
    lexMul ((n + 1 : ℕ) : Ordinal.{u}) α = lexMul (n : Ordinal.{u}) α + α := by
  rw [lexMul_def, Nat.cast_succ, mul_add_one, ← lexMul_def]

/-- Concrete check: `lexMul 2 ω = ω + ω`. -/
theorem lexMul_two_omega0 :
    lexMul (2 : Ordinal.{u}) Ordinal.omega0 = Ordinal.omega0 + Ordinal.omega0 :=
  lexMul_two_left Ordinal.omega0

/-- Concrete check: `lexMul ω 2 = ω`. -/
theorem lexMul_omega0_two : lexMul Ordinal.omega0 (2 : Ordinal.{u}) = Ordinal.omega0 := by
  rw [lexMul_def]
  refine le_antisymm ?_ (Ordinal.le_mul_right _ (by simp))
  rw [Ordinal.mul_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
  intro b hb
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb
  change ((2 : ℕ) : Ordinal.{u}) * (n : Ordinal.{u}) ≤ Ordinal.omega0
  rw [← Ordinal.natCast_mul]
  exact (Ordinal.natCast_lt_omega0 (2 * n)).le

/-- Non-commutativity of `lexMul`: `lexMul 2 ω = ω + ω ≠ ω = lexMul ω 2`. -/
theorem lexMul_two_omega0_ne_omega0_two :
    lexMul (2 : Ordinal.{u}) Ordinal.omega0 ≠ lexMul Ordinal.omega0 (2 : Ordinal.{u}) := by
  rw [lexMul_two_omega0, lexMul_omega0_two]
  exact ne_of_gt (lt_add_of_pos_right Ordinal.omega0 Ordinal.omega0_pos)

/-- Strict right monotonicity of ordinal addition: `β < γ → α + β < α + γ`. -/
theorem ordinal_add_lt_add_right (α : Ordinal.{u}) {β γ : Ordinal.{u}} (hβγ : β < γ) :
    α + β < α + γ := add_lt_add_right hβγ α

/-- Weak left monotonicity of ordinal addition: `β < γ → β + α ≤ γ + α`. -/
theorem ordinal_add_le_add_left (α : Ordinal.{u}) {β γ : Ordinal.{u}} (hβγ : β < γ) :
    β + α ≤ γ + α := add_le_add_left hβγ.le α

/-- Counterexample showing strict left monotonicity of `lexMul` fails unconditionally when the
right factor is `0` (`α = 0, β = 0, γ = 1`). -/
theorem not_lexMul_lt_lexMul_left_unconditional :
    ∃ α β γ : Ordinal.{u}, β < γ ∧ ¬ (lexMul β α < lexMul γ α) :=
  ⟨0, 0, 1, zero_lt_one, by simp⟩

/-- Sharp strict left monotonicity of `lexMul`: if `0 < α` and `β < γ`, then
`lexMul β α < lexMul γ α`. -/
theorem lexMul_lt_lexMul_of_pos_right {α β γ : Ordinal.{u}} (hα : 0 < α) (hβγ : β < γ) :
    lexMul β α < lexMul γ α := by
  rw [lexMul_def, lexMul_def]; exact mul_lt_mul_of_pos_left hβγ hα

/-- Weak right monotonicity of `lexMul` under `≤`. -/
theorem lexMul_le_lexMul_right (α : Ordinal.{u}) {β γ : Ordinal.{u}} (hβγ : β ≤ γ) :
    lexMul α β ≤ lexMul α γ := by
  rw [lexMul_def, lexMul_def]; exact mul_le_mul_left hβγ α

/-- `lexMul α` is monotone in its second argument. -/
theorem lexMul_mono_right (α : Ordinal.{u}) : Monotone (lexMul α) :=
  fun _ _ h ↦ lexMul_le_lexMul_right α h

/-- Weak right monotonicity of `lexMul` from strict inequality:
`β < γ → lexMul α β ≤ lexMul α γ`. -/
theorem lexMul_le_lexMul_of_lt_right (α : Ordinal.{u}) {β γ : Ordinal.{u}} (hβγ : β < γ) :
    lexMul α β ≤ lexMul α γ := lexMul_le_lexMul_right α hβγ.le

/-- Weak left monotonicity of `lexMul` under `≤`. -/
theorem lexMul_le_lexMul_left {α β : Ordinal.{u}} (hαβ : α ≤ β) (γ : Ordinal.{u}) :
    lexMul α γ ≤ lexMul β γ := by
  rw [lexMul_def, lexMul_def]; exact mul_le_mul_right hαβ γ

/-- `fun α ↦ lexMul α γ` is monotone in its first argument. -/
theorem lexMul_mono_left (γ : Ordinal.{u}) : Monotone (fun α ↦ lexMul α γ) :=
  fun _ _ h ↦ lexMul_le_lexMul_left h γ

end LexicographicMultiplication

section OrdinalCondensationAndTimesF

/-- The finite condensation `condenseOrd α` of an ordinal `α`, defined as the ordinal order type
of `FiniteCondensationQuot α.ToType`. -/
noncomputable def condenseOrd (α : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.type (α := FiniteCondensationQuot α.ToType) (· < ·)

/-- Definitional formula for `condenseOrd`. -/
theorem condenseOrd_def (α : Ordinal.{u}) :
    condenseOrd α = Ordinal.type (α := FiniteCondensationQuot α.ToType) (· < ·) := by rfl

/-- `ordToOrderType` intertwines `condenseOrd` and `orderTypeCondense`. -/
@[simp, grind =] theorem ordToOrderType_condenseOrd (α : Ordinal.{u}) :
    ordToOrderType (condenseOrd α) = orderTypeCondense (ordToOrderType α) := by
  rw [condenseOrd_def, ordToOrderType_type, ordToOrderType_def, orderTypeCondense_type]

/-- The finite condensation of `0` is `0`. -/
@[simp, grind =] theorem condenseOrd_zero : condenseOrd (0 : Ordinal.{u}) = 0 := by
  apply ordToOrderType_injective
  rw [ordToOrderType_condenseOrd, ordToOrderType_zero, orderTypeCondense_zero]

/-- The finite condensation of `1` is `1`. -/
@[simp, grind =] theorem condenseOrd_one : condenseOrd (1 : Ordinal.{u}) = 1 := by
  apply ordToOrderType_injective
  rw [ordToOrderType_condenseOrd, ordToOrderType_one, orderTypeCondense_one]

/-- The finite condensation of `ω` is `1`. -/
@[simp, grind =] theorem condenseOrd_omega0 : condenseOrd (Ordinal.omega0 : Ordinal.{u}) = 1 := by
  apply ordToOrderType_injective
  rw [ordToOrderType_condenseOrd, ordToOrderType_omega0, orderTypeCondense_omega0,
    ordToOrderType_one]

/-- Every positive finite ordinal `(n : Ordinal.{u}) + 1` condenses to `1`. -/
@[simp, grind =] theorem condenseOrd_natCast_add_one (n : ℕ) :
    condenseOrd ((n : Ordinal.{u}) + 1) = 1 := by
  rw [← Nat.cast_add_one]
  apply ordToOrderType_injective
  rw [ordToOrderType_condenseOrd, ordToOrderType_natCast, orderTypeCondense_type,
    ordToOrderType_one]
  obtain ⟨e⟩ := nonempty_orderIso_punit_finiteCondensationQuot_of_finite.{u, 0}
    (L := ULift.{u} (Fin (n + 1))) ⟨⟨0⟩⟩ inferInstance
  exact OrderType.type_eq_one.mpr ⟨e.toEquiv.unique⟩

/-- Every positive finite ordinal `(n + 1 : ℕ)` condenses to `1`. -/
theorem condenseOrd_natCast_succ (n : ℕ) : condenseOrd ((n + 1 : ℕ) : Ordinal.{u}) = 1 := by
  rw [Nat.cast_add_one, condenseOrd_natCast_add_one]

/-- For any ordinal `α`, `condenseOrd α ≤ α`. -/
theorem condenseOrd_le_self (α : Ordinal.{u}) : condenseOrd α ≤ α := by
  obtain ⟨e⟩ := nonempty_orderEmbedding_condensationQuot_self α.ToType (finiteCondensationSetoid _)
  have hle : Ordinal.type (α := FiniteCondensationQuot α.ToType) (· < ·) ≤
      Ordinal.type (α := α.ToType) (· < ·) :=
    Ordinal.type_le_iff'.mpr ⟨e.ltEmbedding⟩
  simpa [condenseOrd_def, Ordinal.type_toType] using hle

private lemma finiteCondensationSetoid_initialSeg_iff {L M : Type u} [LinearOrder L]
    [LinearOrder M] (i : L ≤i M) (x y : L) :
    (finiteCondensationSetoid M).r (i x) (i y) ↔ (finiteCondensationSetoid L).r x y := by
  rw [finiteCondensationSetoid_iff, finiteCondensationSetoid_iff]
  have himg : i '' Set.uIcc x y = Set.uIcc (i x) (i y) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_uIcc] at hw ⊢
      rcases hw with ⟨hxw, hwy⟩ | ⟨hyw, hwx⟩
      · exact Or.inl ⟨i.toOrderEmbedding.monotone hxw, i.toOrderEmbedding.monotone hwy⟩
      · exact Or.inr ⟨i.toOrderEmbedding.monotone hyw, i.toOrderEmbedding.monotone hwx⟩
    · intro hz
      have hmax : z ≤ i (max x y) := by
        rcases Set.mem_uIcc.mp hz with ⟨_, hzy⟩ | ⟨_, hzx⟩
        · exact hzy.trans (i.toOrderEmbedding.monotone (le_max_right x y))
        · exact hzx.trans (i.toOrderEmbedding.monotone (le_max_left x y))
      obtain ⟨w, rfl⟩ : z ∈ Set.range i := by
        rcases lt_or_eq_of_le hmax with hlt | heq
        · exact i.mem_range_of_rel hlt
        · exact ⟨max x y, heq.symm⟩
      refine ⟨w, Set.mem_uIcc.mpr ?_, rfl⟩
      rcases Set.mem_uIcc.mp hz with ⟨hxw, hwy⟩ | ⟨hyw, hwx⟩
      · exact Or.inl ⟨i.toOrderEmbedding.le_iff_le.mp hxw, i.toOrderEmbedding.le_iff_le.mp hwy⟩
      · exact Or.inr ⟨i.toOrderEmbedding.le_iff_le.mp hyw, i.toOrderEmbedding.le_iff_le.mp hwx⟩
  rw [← himg]
  exact Set.finite_image_iff i.toOrderEmbedding.injective.injOn

/-- An initial segment embedding `i : L ≤i M` induces an order embedding
`FiniteCondensationQuot L ↪o FiniteCondensationQuot M`. -/
theorem nonempty_orderEmbedding_finiteCondensationQuot_of_initialSeg {L M : Type u}
    [LinearOrder L] [LinearOrder M] (i : L ≤i M) :
    Nonempty (FiniteCondensationQuot L ↪o FiniteCondensationQuot M) := by
  have hrel := finiteCondensationSetoid_initialSeg_iff i
  let f : FiniteCondensationQuot L → FiniteCondensationQuot M :=
    CondensationQuot.lift (fun x ↦ finiteCondensationMap M (i x)) fun _ _ h ↦ by
      simp only [finiteCondensationMap_apply]
      exact CondensationQuot.sound ((hrel _ _).mpr h)
  refine ⟨OrderEmbedding.ofStrictMono f fun p q hpq ↦ ?_⟩
  induction p using CondensationQuot.ind with | h x =>
  induction q using CondensationQuot.ind with | h y =>
  have hpq' : finiteCondensationMap L x < finiteCondensationMap L y := by
    simpa only [finiteCondensationMap_apply] using hpq
  have hlt : x < y :=
    (finiteCondensationMap_lt_iff.mp hpq') x ((finiteCondensationSetoid L).refl x) y
      ((finiteCondensationSetoid L).refl y)
  have hnot : ¬ (finiteCondensationSetoid L).r x y := fun h ↦
    lt_irrefl x
      ((finiteCondensationMap_lt_iff.mp hpq') x ((finiteCondensationSetoid L).refl x) x h)
  have hnot' : ¬ (finiteCondensationSetoid M).r (i x) (i y) := fun h ↦
    hnot ((hrel x y).mp h)
  dsimp only [f]
  rw [CondensationQuot.lift_mk, CondensationQuot.lift_mk]
  exact finiteCondensationMap_lt_iff.mpr fun u hu v hv ↦
    IsCondensation.lt_of_not_rel (i.toOrderEmbedding.monotone hlt.le) hnot' hu hv

/-- Finite condensation on ordinals is weakly order-preserving (`Monotone condenseOrd`). -/
theorem condenseOrd_mono : Monotone condenseOrd.{u} := by
  intro α β hαβ
  have hle : Ordinal.type (α := α.ToType) (· < ·) ≤ Ordinal.type (α := β.ToType) (· < ·) := by
    simpa [Ordinal.type_toType] using hαβ
  obtain ⟨i⟩ := Ordinal.type_le_iff.mp hle
  obtain ⟨e⟩ := nonempty_orderEmbedding_finiteCondensationQuot_of_initialSeg i
  rw [condenseOrd_def, condenseOrd_def, Ordinal.type_le_iff']
  exact ⟨e.ltEmbedding⟩

/-- Pointwise monotonicity of `condenseOrd`: `α ≤ β → condenseOrd α ≤ condenseOrd β`. -/
theorem condenseOrd_le_condenseOrd {α β : Ordinal.{u}} (h : α ≤ β) :
    condenseOrd α ≤ condenseOrd β := condenseOrd_mono h

/-- Multiplication modulo the finite condensation on ordinals:
`timesFOrd α β = condenseOrd (lexMul α β)`. -/
noncomputable def timesFOrd (α β : Ordinal.{u}) : Ordinal.{u} := condenseOrd (lexMul α β)

/-- Definitional formula for `timesFOrd`. -/
theorem timesFOrd_def (α β : Ordinal.{u}) :
    timesFOrd α β = condenseOrd (lexMul α β) := by rfl

/-- `ordToOrderType` intertwines `timesFOrd` and `orderTypeTimesF`. -/
@[simp, grind =] theorem ordToOrderType_timesFOrd (α β : Ordinal.{u}) :
    ordToOrderType (timesFOrd α β) =
      orderTypeTimesF (ordToOrderType α) (ordToOrderType β) := by
  rw [timesFOrd_def, ordToOrderType_condenseOrd, ordToOrderType_lexMul, orderTypeTimesF_def]

/-- Left absorption by `0` under `timesFOrd`. -/
@[simp, grind =] theorem timesFOrd_zero_left (α : Ordinal.{u}) : timesFOrd 0 α = 0 := by
  rw [timesFOrd_def, lexMul_zero_left, condenseOrd_zero]

/-- Right absorption by `0` under `timesFOrd`. -/
@[simp, grind =] theorem timesFOrd_zero_right (α : Ordinal.{u}) : timesFOrd α 0 = 0 := by
  rw [timesFOrd_def, lexMul_zero_right, condenseOrd_zero]

/-- Left multiplication by `1` under `timesFOrd` equals `condenseOrd`. -/
@[simp, grind =] theorem timesFOrd_one_left (α : Ordinal.{u}) :
    timesFOrd 1 α = condenseOrd α := by rw [timesFOrd_def, lexMul_one_left]

/-- Right multiplication by `1` under `timesFOrd` equals `condenseOrd`. -/
@[simp, grind =] theorem timesFOrd_one_right (α : Ordinal.{u}) :
    timesFOrd α 1 = condenseOrd α := by rw [timesFOrd_def, lexMul_one_right]

/-- Right multiplication by `ω` modulo the finite condensation is the identity on ordinals. -/
@[simp, grind =] theorem timesFOrd_omega0_right (α : Ordinal.{u}) :
    timesFOrd α Ordinal.omega0 = α := by
  apply ordToOrderType_injective
  rw [ordToOrderType_timesFOrd, ordToOrderType_omega0, orderTypeTimesF_omega0]

/-- Weak monotonicity of `timesFOrd` in its left argument. -/
theorem timesFOrd_le_timesFOrd_left {α β : Ordinal.{u}} (h : α ≤ β) (γ : Ordinal.{u}) :
    timesFOrd α γ ≤ timesFOrd β γ := condenseOrd_mono (lexMul_le_lexMul_left h γ)

/-- Weak monotonicity of `timesFOrd` in its right argument. -/
theorem timesFOrd_le_timesFOrd_right (α : Ordinal.{u}) {β γ : Ordinal.{u}} (h : β ≤ γ) :
    timesFOrd α β ≤ timesFOrd α γ := condenseOrd_mono (lexMul_le_lexMul_right α h)

/-- Left multiplication by `ω` modulo the finite condensation is monotone on ordinals. -/
theorem timesFOrd_omega0_left_mono : Monotone (fun α : Ordinal.{u} ↦ timesFOrd Ordinal.omega0 α) :=
  fun _ _ h ↦ timesFOrd_le_timesFOrd_right Ordinal.omega0 h

/-- Concrete calculation: `condenseOrd (ω ^ 2) = ω`. -/
@[simp, grind =] theorem condenseOrd_omega0_sq :
    condenseOrd ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) = Ordinal.omega0 := by
  have hsq : (Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}) =
      lexMul Ordinal.omega0 Ordinal.omega0 := by
    rw [← Nat.cast_two, Ordinal.opow_natCast, sq, lexMul_def]
  rw [hsq, ← timesFOrd_def, timesFOrd_omega0_right]

end OrdinalCondensationAndTimesF

section OrdinalEndomorphisms

/-- Canonical embedding of the ordinal left regular band `BasisRON = {1, ω}` into `Ordinal.{u}`,
sending `oneRON ↦ 1` and `omegaRON ↦ ω`. -/
noncomputable def basisRONToOrdinal (x : BasisRON.{u}) : Ordinal.{u} := by
  classical exact if x = oneRON then 1 else Ordinal.omega0

/-- `basisRONToOrdinal oneRON = 1`. -/
@[simp, grind =] theorem basisRONToOrdinal_oneRON :
    basisRONToOrdinal (oneRON : BasisRON.{u}) = 1 := by
  classical simp [basisRONToOrdinal]

/-- `basisRONToOrdinal omegaRON = ω`. -/
@[simp, grind =] theorem basisRONToOrdinal_omegaRON :
    basisRONToOrdinal (omegaRON : BasisRON.{u}) = Ordinal.omega0 := by
  classical simp [basisRONToOrdinal, omegaRON_ne_oneRON]

/-- Characterization of `basisRONToOrdinal` by cases on `BasisRON`. -/
theorem basisRONToOrdinal_eq_cases (x : BasisRON.{u}) :
    (x = oneRON ∧ basisRONToOrdinal x = 1) ∨
      (x = omegaRON ∧ basisRONToOrdinal x = Ordinal.omega0) := by
  rcases BasisRON.eq_cases x with rfl | rfl
  · exact Or.inl ⟨rfl, basisRONToOrdinal_oneRON⟩
  · exact Or.inr ⟨rfl, basisRONToOrdinal_omegaRON⟩

/-- `ordToOrderType` recovers the underlying `OrderType` of `x : BasisRON`. -/
@[simp, grind =] theorem ordToOrderType_basisRONToOrdinal (x : BasisRON.{u}) :
    ordToOrderType (basisRONToOrdinal x) = x.1.val := by
  rcases BasisRON.eq_cases x with rfl | rfl <;> simp

/-- Left action `\phi^F_l : R^ON → (Ordinal →o Ordinal)` sending `x` to `α ↦ x ·_F α`. -/
noncomputable def phiLeft (x : BasisRON.{u}) : Ordinal.{u} →o Ordinal.{u} where
  toFun α := timesFOrd (basisRONToOrdinal x) α
  monotone' _ _ h := timesFOrd_le_timesFOrd_right (basisRONToOrdinal x) h

/-- Definitional characterization of `phiLeft`. -/
theorem phiLeft_def (x : BasisRON.{u}) :
    phiLeft x =
      ⟨fun α ↦ timesFOrd (basisRONToOrdinal x) α,
        fun _ _ h ↦ timesFOrd_le_timesFOrd_right (basisRONToOrdinal x) h⟩ := by rfl

/-- Pointwise evaluation formula for `phiLeft`. -/
theorem phiLeft_apply (x : BasisRON.{u}) (α : Ordinal.{u}) :
    phiLeft x α = timesFOrd (basisRONToOrdinal x) α := by rfl

/-- Evaluation of `phiLeft` at `oneRON`: `phiLeft oneRON α = condenseOrd α`. -/
@[simp, grind =] theorem phiLeft_oneRON (α : Ordinal.{u}) :
    phiLeft oneRON α = condenseOrd α := by
  rw [phiLeft_apply, basisRONToOrdinal_oneRON, timesFOrd_one_left]

/-- Evaluation of `phiLeft` at `omegaRON`: `phiLeft omegaRON α = timesFOrd ω α`. -/
@[simp, grind =] theorem phiLeft_omegaRON (α : Ordinal.{u}) :
    phiLeft omegaRON α = timesFOrd Ordinal.omega0 α := by
  rw [phiLeft_apply, basisRONToOrdinal_omegaRON]

/-- `ordToOrderType` sends `phiLeft x α` to
`orderTypeTimesF x.1.val (ordToOrderType α)`. -/
@[simp, grind =] theorem ordToOrderType_phiLeft (x : BasisRON.{u}) (α : Ordinal.{u}) :
    ordToOrderType (phiLeft x α) =
      orderTypeTimesF x.1.val (ordToOrderType α) := by
  rw [phiLeft_apply, ordToOrderType_timesFOrd, ordToOrderType_basisRONToOrdinal]

/-- Right action `\phi^F_r : R^ON → (Ordinal →o Ordinal)` sending `x` to `α ↦ α ·_F x`. -/
noncomputable def phiRight (x : BasisRON.{u}) : Ordinal.{u} →o Ordinal.{u} where
  toFun α := timesFOrd α (basisRONToOrdinal x)
  monotone' _ _ h := timesFOrd_le_timesFOrd_left h (basisRONToOrdinal x)

/-- Definitional characterization of `phiRight`. -/
theorem phiRight_def (x : BasisRON.{u}) :
    phiRight x =
      ⟨fun α ↦ timesFOrd α (basisRONToOrdinal x),
        fun _ _ h ↦ timesFOrd_le_timesFOrd_left h (basisRONToOrdinal x)⟩ := by rfl

/-- Pointwise evaluation formula for `phiRight`. -/
theorem phiRight_apply (x : BasisRON.{u}) (α : Ordinal.{u}) :
    phiRight x α = timesFOrd α (basisRONToOrdinal x) := by rfl

/-- Evaluation of `phiRight` at `oneRON`: `phiRight oneRON α = condenseOrd α`. -/
@[simp, grind =] theorem phiRight_oneRON (α : Ordinal.{u}) :
    phiRight oneRON α = condenseOrd α := by
  rw [phiRight_apply, basisRONToOrdinal_oneRON, timesFOrd_one_right]

/-- Evaluation of `phiRight` at `omegaRON`: `phiRight omegaRON α = α`. -/
@[simp, grind =] theorem phiRight_omegaRON (α : Ordinal.{u}) : phiRight omegaRON α = α := by
  rw [phiRight_apply, basisRONToOrdinal_omegaRON, timesFOrd_omega0_right]

/-- `ordToOrderType` sends `phiRight x α` to
`orderTypeTimesF (ordToOrderType α) x.1.val`. -/
@[simp, grind =] theorem ordToOrderType_phiRight (x : BasisRON.{u}) (α : Ordinal.{u}) :
    ordToOrderType (phiRight x α) =
      orderTypeTimesF (ordToOrderType α) x.1.val := by
  rw [phiRight_apply, ordToOrderType_timesFOrd, ordToOrderType_basisRONToOrdinal]

/-- `phiRight omegaRON` is strictly monotone on ordinals. -/
theorem phiRight_omegaRON_strictMono : StrictMono (phiRight (omegaRON : BasisRON.{u})) :=
  fun _ _ h ↦ by simpa using h

/-- For ordinals `α < β`, `phiRight omegaRON α < phiRight omegaRON β`. -/
theorem phiRight_omegaRON_lt {α β : Ordinal.{u}} (h : α < β) :
    phiRight omegaRON α < phiRight omegaRON β := phiRight_omegaRON_strictMono h

/-- As an order homomorphism on `Ordinal.{u}`, `phiRight omegaRON` equals `OrderHom.id`. -/
theorem phiRight_omegaRON_eq_id :
    (phiRight (omegaRON : BasisRON.{u}) : Ordinal.{u} →o Ordinal.{u}) = OrderHom.id :=
  OrderHom.ext _ _ (funext phiRight_omegaRON)

/-- Counterexample to the literal RHS typo in `\label{finite condensation is weakly
order-preserving}` (`phiRight oneRON β = phiLeft oneRON α`): at `α = 0, β = 1`,
`phiRight oneRON 1 = 1 ≠ 0 = phiLeft oneRON 0`. -/
theorem erratum_phiLeft_oneRON_literal_rhs :
    ∃ α β : Ordinal.{u}, α < β ∧ phiRight oneRON β ≠ phiLeft oneRON α :=
  ⟨0, 1, zero_lt_one, by simp⟩

/-- `phiLeft oneRON` and `phiRight oneRON` agree pointwise on all ordinals. -/
theorem phiLeft_oneRON_eq_phiRight_oneRON (α : Ordinal.{u}) :
    phiLeft oneRON α = phiRight oneRON α := by simp

/-- `phiLeft oneRON` and `phiRight oneRON` coincide as `OrderHom` endomorphisms. -/
theorem phiLeft_oneRON_eq_phiRight_oneRON_hom :
    (phiLeft (oneRON : BasisRON.{u}) : Ordinal.{u} →o Ordinal.{u}) = phiRight oneRON :=
  OrderHom.ext _ _ (funext phiLeft_oneRON_eq_phiRight_oneRON)

/-- Corrected form of `\label{finite condensation is weakly order-preserving}`:
if `α < β`, then
`phiLeft oneRON α = phiRight oneRON α ≤ phiRight oneRON β = phiLeft oneRON β`. -/
theorem phi_oneRON_lt_mono {α β : Ordinal.{u}} (h : α < β) :
    phiLeft oneRON α = phiRight oneRON α ∧
      phiRight oneRON α ≤ phiRight oneRON β ∧
      phiRight oneRON β = phiLeft oneRON β :=
  ⟨phiLeft_oneRON_eq_phiRight_oneRON α, (phiRight oneRON).monotone h.le,
    (phiLeft_oneRON_eq_phiRight_oneRON β).symm⟩

/-- `phiLeft omegaRON` preserves `≤` from strict inequality:
`α < β → phiLeft omegaRON α ≤ phiLeft omegaRON β`. -/
theorem phiLeft_omegaRON_le_of_lt {α β : Ordinal.{u}} (h : α < β) :
    phiLeft omegaRON α ≤ phiLeft omegaRON β :=
  (phiLeft omegaRON).monotone h.le

/-- `phiLeft omegaRON` is monotone on ordinals. -/
theorem phiLeft_omegaRON_monotone : Monotone (phiLeft (omegaRON : BasisRON.{u})) :=
  (phiLeft omegaRON).monotone

/-- `omegaRON * omegaRON = omegaRON` in `BasisRON`. -/
@[simp, grind =] theorem omegaRON_mul_omegaRON :
    (omegaRON : BasisRON.{u}) * omegaRON = omegaRON := Subtype.ext (by simp)

/-- `omegaRON * oneRON = oneRON` in `BasisRON`. -/
@[simp, grind =] theorem omegaRON_mul_oneRON :
    (omegaRON : BasisRON.{u}) * oneRON = oneRON := Subtype.ext (by simp)

/-- `oneRON * omegaRON = oneRON` in `BasisRON`. -/
@[simp, grind =] theorem oneRON_mul_omegaRON :
    (oneRON : BasisRON.{u}) * omegaRON = oneRON := Subtype.ext (by simp)

/-- `oneRON * oneRON = oneRON` in `BasisRON`. -/
@[simp, grind =] theorem oneRON_mul_oneRON :
    (oneRON : BasisRON.{u}) * oneRON = oneRON := Subtype.ext (by simp)

/-- Case 1 of composition on `R^ON`: `phiRight (ω ·_F ω)(α) = phiRight ω (phiRight ω α)`. -/
theorem phiRight_mul_omegaRON_omegaRON (α : Ordinal.{u}) :
    phiRight (omegaRON * omegaRON) α = phiRight omegaRON (phiRight omegaRON α) := by simp

/-- Bundled Case 1: `phiRight (ω ·_F ω) = phiRight ω ∘o phiRight ω`. -/
theorem phiRight_mul_omegaRON_omegaRON_hom :
    (phiRight ((omegaRON : BasisRON.{u}) * omegaRON) : Ordinal.{u} →o Ordinal.{u}) =
      (phiRight omegaRON).comp (phiRight omegaRON) :=
  OrderHom.ext _ _ (funext phiRight_mul_omegaRON_omegaRON)

/-- Case 2 of composition on `R^ON`: `phiRight (ω ·_F 1)(α) = phiRight ω (phiRight 1 α)`. -/
theorem phiRight_mul_omegaRON_oneRON (α : Ordinal.{u}) :
    phiRight (omegaRON * oneRON) α = phiRight omegaRON (phiRight oneRON α) := by simp

/-- Bundled Case 2: `phiRight (ω ·_F 1) = phiRight ω ∘o phiRight 1`. -/
theorem phiRight_mul_omegaRON_oneRON_hom :
    (phiRight ((omegaRON : BasisRON.{u}) * oneRON) : Ordinal.{u} →o Ordinal.{u}) =
      (phiRight omegaRON).comp (phiRight oneRON) :=
  OrderHom.ext _ _ (funext phiRight_mul_omegaRON_oneRON)

/-- Case 3 of composition on `R^ON`: `phiRight (1 ·_F ω)(α) = phiRight 1 (phiRight ω α)`. -/
theorem phiRight_mul_oneRON_omegaRON (α : Ordinal.{u}) :
    phiRight (oneRON * omegaRON) α = phiRight oneRON (phiRight omegaRON α) := by simp

/-- Bundled Case 3: `phiRight (1 ·_F ω) = phiRight 1 ∘o phiRight ω`. -/
theorem phiRight_mul_oneRON_omegaRON_hom :
    (phiRight ((oneRON : BasisRON.{u}) * omegaRON) : Ordinal.{u} →o Ordinal.{u}) =
      (phiRight oneRON).comp (phiRight omegaRON) :=
  OrderHom.ext _ _ (funext phiRight_mul_oneRON_omegaRON)

/-- Explicit witness for Case 4 failure at `(1, 1)`:
`phiRight (1 ·_F 1) (ω ^ 2) = ω ≠ 1 = phiRight 1 (phiRight 1 (ω ^ 2))`. -/
theorem phiRight_mul_oneRON_oneRON_omega0_sq_ne :
    phiRight (oneRON * oneRON) ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) ≠
      phiRight oneRON (phiRight oneRON ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}))) := by
  simp [Ordinal.one_lt_omega0.ne']

/-- Case 4 of composition on `R^ON`: `phiRight` fails to preserve the product `1 ·_F 1`. -/
theorem exists_phiRight_mul_oneRON_oneRON_ne :
    ∃ α : Ordinal.{u}, phiRight (oneRON * oneRON) α ≠ phiRight oneRON (phiRight oneRON α) :=
  ⟨(Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}), phiRight_mul_oneRON_oneRON_omega0_sq_ne⟩

/-- Bundled Case 4 failure: `phiRight (1 ·_F 1) ≠ phiRight 1 ∘o phiRight 1`. -/
theorem phiRight_mul_oneRON_oneRON_ne_comp :
    (phiRight ((oneRON : BasisRON.{u}) * oneRON) : Ordinal.{u} →o Ordinal.{u}) ≠
      (phiRight oneRON).comp (phiRight oneRON) := fun h ↦
  phiRight_mul_oneRON_oneRON_omega0_sq_ne (DFunLike.congr_fun h _)

end OrdinalEndomorphisms

section IteratedCondensation

/-- Iterated finite condensation quotient of a linear order `L : Type u`, bundled in
`LinOrd.{u}` (`0 ↦ LinOrd.of L`, `n + 1 ↦ LinOrd.of (FiniteCondensationQuot (iter n))`). -/
noncomputable def iterFiniteCondensationQuot (L : Type u) [LinearOrder L] :
    ℕ → LinOrd.{u}
  | 0 => LinOrd.of L
  | n + 1 => LinOrd.of (FiniteCondensationQuot (iterFiniteCondensationQuot L n).carrier)

/-- Base case of `iterFiniteCondensationQuot`:
`iterFiniteCondensationQuot L 0 = LinOrd.of L`. -/
theorem iterFiniteCondensationQuot_zero (L : Type u) [LinearOrder L] :
    iterFiniteCondensationQuot L 0 = LinOrd.of L := by rfl

/-- Step formula for `iterFiniteCondensationQuot` at `n + 1`. -/
theorem iterFiniteCondensationQuot_succ (L : Type u) [LinearOrder L] (n : ℕ) :
    iterFiniteCondensationQuot L (n + 1) =
      LinOrd.of (FiniteCondensationQuot (iterFiniteCondensationQuot L n).carrier) := by rfl

/-- Order type of `(iterFiniteCondensationQuot L 0).carrier` equals `OrderType.type L`. -/
@[simp] theorem type_iterFiniteCondensationQuot_zero (L : Type u) [LinearOrder L] :
    OrderType.type (iterFiniteCondensationQuot L 0).carrier = OrderType.type L := by
  rw [iterFiniteCondensationQuot_zero]

/-- Order type of `(iterFiniteCondensationQuot L (n + 1)).carrier` equals
`orderTypeCondense (OrderType.type (iterFiniteCondensationQuot L n).carrier)`. -/
@[simp] theorem type_iterFiniteCondensationQuot_succ (L : Type u) [LinearOrder L] (n : ℕ) :
    OrderType.type (iterFiniteCondensationQuot L (n + 1)).carrier =
      orderTypeCondense (OrderType.type (iterFiniteCondensationQuot L n).carrier) := by
  rw [iterFiniteCondensationQuot_succ, orderTypeCondense_type]

/-- Order type of the `n`-th iterated finite condensation quotient equals
`orderTypeCondense^[n] (OrderType.type L)`. -/
theorem type_iterFiniteCondensationQuot_eq_iterate (L : Type u) [LinearOrder L] (n : ℕ) :
    OrderType.type (iterFiniteCondensationQuot L n).carrier =
      orderTypeCondense^[n] (OrderType.type L) := by
  induction n with
  | zero => exact type_iterFiniteCondensationQuot_zero L
  | succ n ih => rw [Function.iterate_succ_apply', type_iterFiniteCondensationQuot_succ, ih]

/-- The `n`-th iterated finite condensation carrier of an ordinal `α : Ordinal.{u}`. -/
noncomputable def iterCondenseType (α : Ordinal.{u}) (n : ℕ) : Type u :=
  (iterFiniteCondensationQuot α.ToType n).carrier

/-- Canonical equivalence identifying `iterCondenseType α n` with
`(iterFiniteCondensationQuot α.ToType n).carrier`. -/
noncomputable def iterCondenseTypeEquiv (α : Ordinal.{u}) (n : ℕ) :
    iterCondenseType α n ≃ (iterFiniteCondensationQuot α.ToType n).carrier :=
  Equiv.refl _

/-- Canonical linear order on `iterCondenseType α n`. -/
noncomputable instance instLinearOrderIterCondenseType (α : Ordinal.{u}) (n : ℕ) :
    LinearOrder (iterCondenseType α n) :=
  LinearOrder.lift' (iterCondenseTypeEquiv α n) (iterCondenseTypeEquiv α n).injective

private noncomputable def linOrdOrderIsoOfEq {A B : LinOrd.{u}} (h : A = B) :
    A.carrier ≃o B.carrier := by
  subst h; exact OrderIso.refl _

private noncomputable def iterCondenseTypeToCarrierOrderIso (α : Ordinal.{u}) (n : ℕ) :
    iterCondenseType α n ≃o (iterFiniteCondensationQuot α.ToType n).carrier where
  toEquiv := iterCondenseTypeEquiv α n
  map_rel_iff' := Iff.rfl

/-- Order isomorphism identifying `iterCondenseType α 0` with `α.ToType`. -/
noncomputable def iterCondenseTypeZeroOrderIso (α : Ordinal.{u}) :
    iterCondenseType α 0 ≃o α.ToType :=
  (iterCondenseTypeToCarrierOrderIso α 0).trans
    (linOrdOrderIsoOfEq (iterFiniteCondensationQuot_zero α.ToType))

/-- Order isomorphism identifying `iterCondenseType α (n + 1)` with
`FiniteCondensationQuot (iterCondenseType α n)`. -/
noncomputable def iterCondenseTypeSuccOrderIso (α : Ordinal.{u}) (n : ℕ) :
    iterCondenseType α (n + 1) ≃o FiniteCondensationQuot (iterCondenseType α n) :=
  ((iterCondenseTypeToCarrierOrderIso α (n + 1)).trans
    (linOrdOrderIsoOfEq (iterFiniteCondensationQuot_succ α.ToType n))).trans
      (finiteCondensationQuotCongr (iterCondenseTypeToCarrierOrderIso α n).symm)

/-- `iterCondenseType α n` inherits well-foundedness (`WellFoundedLT`) from `α.ToType`. -/
noncomputable instance instWellFoundedLTIterCondenseType (α : Ordinal.{u}) (n : ℕ) :
    WellFoundedLT (iterCondenseType α n) := by
  induction n with
  | zero =>
    let e := iterCondenseTypeZeroOrderIso α
    exact Subrelation.wf (fun h ↦ e.lt_iff_lt.mpr h) (InvImage.wf e wellFounded_lt)
  | succ n ih =>
    let e := iterCondenseTypeSuccOrderIso α n
    let _ : WellFoundedLT (FiniteCondensationQuot (iterCondenseType α n)) :=
      @instWellFoundedLTFiniteCondensationQuot (iterCondenseType α n) _ ih
    exact Subrelation.wf (fun h ↦ e.lt_iff_lt.mpr h) (InvImage.wf e wellFounded_lt)

/-- Order type of `iterCondenseType α 0` equals `ordToOrderType α`. -/
@[simp] theorem type_iterCondenseType_zero (α : Ordinal.{u}) :
    OrderType.type (iterCondenseType α 0) = ordToOrderType α := by
  rw [OrderType.type_congr (iterCondenseTypeZeroOrderIso α), ordToOrderType_def]

/-- Order type of `iterCondenseType α (n + 1)` equals
`orderTypeCondense (OrderType.type (iterCondenseType α n))`. -/
@[simp] theorem type_iterCondenseType_succ (α : Ordinal.{u}) (n : ℕ) :
    OrderType.type (iterCondenseType α (n + 1)) =
      orderTypeCondense (OrderType.type (iterCondenseType α n)) := by
  rw [OrderType.type_congr (iterCondenseTypeSuccOrderIso α n), orderTypeCondense_type]

/-- Iterating `phiLeft oneRON` on an ordinal `α` yields the same linear order type as the
`n`-th iterated finite condensation quotient `iterCondenseType α n`. -/
theorem ordToOrderType_iterate_phiLeft_oneRON (α : Ordinal.{u}) (n : ℕ) :
    ordToOrderType ((phiLeft oneRON)^[n] α) =
      OrderType.type (iterCondenseType α n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', phiLeft_oneRON, ordToOrderType_condenseOrd, ih,
      type_iterCondenseType_succ]

/-- For every `n : ℕ` and ordinal `α`, the `n`-th iterated finite condensation of `α` is
order-isomorphic to `((phiLeft oneRON)^[n] α).ToType`. -/
theorem nonempty_orderIso_iterCondenseType_iterate_phiLeft_oneRON (α : Ordinal.{u}) (n : ℕ) :
    Nonempty (iterCondenseType α n ≃o ((phiLeft oneRON)^[n] α).ToType) := by
  rw [← OrderType.type_eq_type, ← ordToOrderType_def, ordToOrderType_iterate_phiLeft_oneRON]

/-- Iterating `phiLeft oneRON` and `phiRight oneRON` agree for all `n : ℕ`. -/
theorem iterate_phiLeft_oneRON_eq_iterate_phiRight_oneRON (α : Ordinal.{u}) (n : ℕ) :
    (phiLeft oneRON)^[n] α = (phiRight oneRON)^[n] α := by
  rw [phiLeft_oneRON_eq_phiRight_oneRON_hom]

/-- The `n`-th iterate `(phiLeft oneRON)^[n] α` equals
`Ordinal.type (α := iterCondenseType α n) (· < ·)`. -/
theorem iterate_phiLeft_oneRON_eq_type_iterCondenseType (α : Ordinal.{u}) (n : ℕ) :
    (phiLeft oneRON)^[n] α = Ordinal.type (α := iterCondenseType α n) (· < ·) := by
  apply ordToOrderType_injective
  rw [ordToOrderType_iterate_phiLeft_oneRON, ordToOrderType_type]

/-- Concrete check of iterated finite condensation: `(phiLeft oneRON)^[2] (ω ^ 2) = 1`. -/
theorem iterate_phiLeft_oneRON_two_omega0_sq :
    (phiLeft oneRON)^[2] ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) = 1 := by
  simp [Function.iterate_succ_apply']

end IteratedCondensation

end Papers.arxiv_2505_01936
