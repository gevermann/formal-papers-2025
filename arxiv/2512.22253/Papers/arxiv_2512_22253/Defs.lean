module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Asghar Rahimi, Hasan
   Haddadzadeh, "A New Class of Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals",
   arXiv:2512.22253 (v1), https://arxiv.org/abs/2512.22253. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.UnitInterval

/-!
# Core Definitions for Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals

Shared type and structure definitions for the formalization of `arXiv:2512.22253v1`: fuzzy numbers,
`α`-level sets, quasinorms, ordered intervals `O(ℝ)`, general fuzzy inner product and fuzzy norm
triples, simplified two-sided boundedness regimes, and induced fuzzy norms.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22253

open scoped InnerProductSpace

/-- A fuzzy number on `ℝ` is a membership function `u : ℝ → [0, 1]` (`unitInterval`). -/
abbrev FuzzyNumber : Type := ℝ → unitInterval

/-- The `α`-level set `[u]_α = {x ∈ ℝ | u(x) ≥ α}` of a fuzzy number `u` at level
`α ∈ (0, 1]`. -/
@[expose] def levelSet (u : FuzzyNumber) (α : Set.Ioc (0 : ℝ) 1) : Set ℝ :=
  {x : ℝ | α.1 ≤ (u x).1}

lemma levelSet_def (u : FuzzyNumber) (α : Set.Ioc (0 : ℝ) 1) :
    levelSet u α = {x : ℝ | α.1 ≤ (u x).1} :=
  rfl

@[simp]
lemma mem_levelSet_iff (u : FuzzyNumber) (α : Set.Ioc (0 : ℝ) 1) (x : ℝ) :
    x ∈ levelSet u α ↔ α.1 ≤ (u x).1 :=
  Iff.rfl

/-- A quasinorm on a real vector space `X` (Definition 2.2) is a nonnegative function `q : X → ℝ`
vanishing only at `0`, satisfying `q (a • f) = |a| * q f`, and obeying `q (f + g) ≤ M * (q f + q g)`
for some constant `M > 0`. -/
class IsQuasinorm (X : Type*) [AddCommGroup X] [Module ℝ X] (q : X → ℝ) : Prop where
  /-- Nonnegativity of the quasinorm. -/
  nonneg : ∀ f : X, 0 ≤ q f
  /-- Definiteness: `q f = 0 ↔ f = 0`. -/
  eq_zero_iff : ∀ f : X, q f = 0 ↔ f = 0
  /-- Absolute homogeneity under real scalar multiplication. -/
  smul_eq : ∀ (a : ℝ) (f : X), q (a • f) = |a| * q f
  /-- Quasi-triangle inequality with modulus `M > 0`. -/
  quasi_triangle : ∃ M : ℝ, 0 < M ∧ ∀ f g : X, q (f + g) ≤ M * (q f + q g)

/-- The ordered interval `[a, b]_o ⊆ ℝ` associated to endpoints `a, b ∈ ℝ`:
`[a, b]` when `a ≤ b` and `[b, a]` otherwise. -/
@[expose] def orderedInterval (a b : ℝ) : Set ℝ :=
  if a ≤ b then Set.Icc a b else Set.Icc b a

lemma orderedInterval_def (a b : ℝ) :
    orderedInterval a b = if a ≤ b then Set.Icc a b else Set.Icc b a :=
  rfl

/-- The collection `O(ℝ) = { [a, b]_o | a, b ∈ ℝ }` of all ordered intervals on `ℝ`. -/
@[ext]
structure OrderedInterval : Type where
  /-- The underlying closed subset of `ℝ`. -/
  carrier : Set ℝ
  /-- Witness that `carrier` has the form `[a, b]_o` for some `a, b ∈ ℝ`. -/
  exists_endpoints : ∃ a b : ℝ, carrier = orderedInterval a b

namespace OrderedInterval

/-- Construct an element `[a, b]_o ∈ O(ℝ)` from endpoints `a, b ∈ ℝ`. -/
@[expose] def mkOfEndpoints (a b : ℝ) : OrderedInterval where
  carrier := orderedInterval a b
  exists_endpoints := ⟨a, b, rfl⟩

lemma mkOfEndpoints_carrier (a b : ℝ) :
    (mkOfEndpoints a b).carrier = orderedInterval a b :=
  rfl

/-- Crisp ordered interval `\tilde{a}_o = [a, a]_o`. -/
@[expose] def crisp (a : ℝ) : OrderedInterval :=
  mkOfEndpoints a a

/-- The partial order relation `[a, b]_o ⪰ [c, d]_o` on `O(ℝ)` defined by
`min a b ≥ min c d` and `max a b ≥ max c d` (expressed via `sInf` and `sSup` on `O(ℝ)`). -/
@[expose] noncomputable def ge (I J : OrderedInterval) : Prop :=
  sInf J.carrier ≤ sInf I.carrier ∧ sSup J.carrier ≤ sSup I.carrier

lemma ge_def (I J : OrderedInterval) :
    ge I J ↔ sInf J.carrier ≤ sInf I.carrier ∧ sSup J.carrier ≤ sSup I.carrier :=
  Iff.rfl

end OrderedInterval

/-- A fuzzy inner product triple `(⟪·, ·⟫_α, ⟪·, ·⟫', ⟪·, ·⟫'')` on an inner product space `X`
over `𝕜` (`ℝ` or `ℂ`) relative to a fuzzy number `𝒦` and positive level bounds `A_α, B_α > 0`. -/
structure FuzzyInnerProduct (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    [instPrimaryGroup : NormedAddCommGroup X] [instPrimary : InnerProductSpace 𝕜 X] where
  /-- The `α`-level fuzzy inner product map `(0, 1] × X × X → ℂ`. -/
  fip : Set.Ioc (0 : ℝ) 1 → X → X → ℂ
  /-- The governing fuzzy number `𝒦 : ℝ → [0, 1]`. -/
  membership : FuzzyNumber
  /-- Lower endpoint factor `A_α > 0`. -/
  lowerBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Upper endpoint factor `B_α > 0`. -/
  upperBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Positivity of `A_α`. -/
  lowerBound_pos : ∀ α : Set.Ioc (0 : ℝ) 1, 0 < lowerBound α
  /-- Positivity of `B_α`. -/
  upperBound_pos : ∀ α : Set.Ioc (0 : ℝ) 1, 0 < upperBound α
  /-- Underlying normed group structure for the second classical inner product `⟪·, ·⟫''`. -/
  secondNormed : NormedAddCommGroup X
  /-- Second classical inner product `⟪·, ·⟫''` on `X`. -/
  secondInner : @InnerProductSpace 𝕜 X _ secondNormed.toSeminormedAddCommGroup
  /-- Addition compatibility: the second inner product shares `+` with the primary space. -/
  second_add_eq : ∀ x y : X,
    @Add.add X secondNormed.toAddCommGroup.toAddSemigroup.toAdd x y =
      @Add.add X instPrimaryGroup.toAddCommGroup.toAddSemigroup.toAdd x y
  /-- Scalar multiplication compatibility: the second inner product shares `•`. -/
  second_smul_eq : ∀ (c : 𝕜) (x : X),
    @SMul.smul 𝕜 X secondInner.toNormedSpace.toSMul c x =
      @SMul.smul 𝕜 X instPrimary.toNormedSpace.toSMul c x
  /-- Level-set equivalence `𝒦(|⟪x, y⟫_α|) ≥ α ↔ |⟪x, y⟫_α| ∈ [A_α |⟪x, y⟫'|, B_α |⟪x, y⟫''|]_o`. -/
  membership_iff : ∀ (α : Set.Ioc (0 : ℝ) 1) (x y : X),
    ‖fip α x y‖ ∈ levelSet membership α ↔
      ‖fip α x y‖ ∈ orderedInterval
        (lowerBound α *
          @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X instPrimary.toInner x y))
        (upperBound α * @Norm.norm 𝕜 ‹RCLike 𝕜›.toNorm (@inner 𝕜 X secondInner.toInner x y))

/-- A fuzzy norm triple `(‖·‖_α, ‖·‖', ‖·‖'')` on a normed space `X` over `𝕜` relative to a
fuzzy number `𝒦` and positive level bounds `C_α, D_α > 0`. -/
structure FuzzyNorm (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    [instPrimaryNorm : NormedAddCommGroup X] [instPrimarySpace : NormedSpace 𝕜 X] where
  /-- The `α`-level fuzzy norm map `(0, 1] × X → ℂ`. -/
  fnorm : Set.Ioc (0 : ℝ) 1 → X → ℂ
  /-- The governing fuzzy number `𝒦 : ℝ → [0, 1]`. -/
  membership : FuzzyNumber
  /-- Lower endpoint factor `C_α > 0`. -/
  lowerBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Upper endpoint factor `D_α > 0`. -/
  upperBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Positivity of `C_α`. -/
  lowerBound_pos : ∀ α : Set.Ioc (0 : ℝ) 1, 0 < lowerBound α
  /-- Positivity of `D_α`. -/
  upperBound_pos : ∀ α : Set.Ioc (0 : ℝ) 1, 0 < upperBound α
  /-- Underlying normed group structure for the second classical norm `‖·‖''`. -/
  secondNormed : NormedAddCommGroup X
  /-- Normed space structure for `‖·‖''`. -/
  secondNormedSpace : @NormedSpace 𝕜 X _ secondNormed.toSeminormedAddCommGroup
  /-- Addition compatibility: the second norm shares `+` with the primary vector space. -/
  second_add_eq : ∀ x y : X,
    @Add.add X secondNormed.toAddCommGroup.toAddSemigroup.toAdd x y =
      @Add.add X instPrimaryNorm.toAddCommGroup.toAddSemigroup.toAdd x y
  /-- Scalar multiplication compatibility: the second norm shares `•`. -/
  second_smul_eq : ∀ (c : 𝕜) (x : X),
    @SMul.smul 𝕜 X secondNormedSpace.toSMul c x =
      @SMul.smul 𝕜 X instPrimarySpace.toSMul c x
  /-- Level-set equivalence `𝒦(|‖x‖_α|) ≥ α ↔ |‖x‖_α| ∈ [C_α ‖x‖', D_α ‖x‖'']_o`. -/
  membership_iff : ∀ (α : Set.Ioc (0 : ℝ) 1) (x : X),
    ‖fnorm α x‖ ∈ levelSet membership α ↔
      ‖fnorm α x‖ ∈ orderedInterval
        (lowerBound α * @norm X instPrimaryNorm.toNorm x)
        (upperBound α * @norm X secondNormed.toNorm x)

/-- A fuzzy inner product in the simplified two-sided regime
`A_α |⟪x, y⟫'| ≤ |⟪x, y⟫_α| ≤ B_α |⟪x, y⟫'|` with `0 < A_α ≤ B_α`. -/
structure SimpleFuzzyInnerProduct (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] where
  /-- The `α`-level fuzzy inner product map `(0, 1] × X × X → ℂ`. -/
  fip : Set.Ioc (0 : ℝ) 1 → X → X → ℂ
  /-- Lower bound factor `A_α > 0`. -/
  lowerBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Upper bound factor `B_α ≥ A_α`. -/
  upperBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Positivity of `A_α`. -/
  lowerBound_pos : ∀ α : Set.Ioc (0 : ℝ) 1, 0 < lowerBound α
  /-- Ordering `A_α ≤ B_α`. -/
  lower_le_upper : ∀ α : Set.Ioc (0 : ℝ) 1, lowerBound α ≤ upperBound α
  /-- Lower two-sided bound `A_α |⟪x, y⟫'| ≤ |⟪x, y⟫_α|`. -/
  lower_le : ∀ (α : Set.Ioc (0 : ℝ) 1) (x y : X),
    lowerBound α * ‖⟪x, y⟫_𝕜‖ ≤ ‖fip α x y‖
  /-- Upper two-sided bound `|⟪x, y⟫_α| ≤ B_α |⟪x, y⟫'|`. -/
  upper_le : ∀ (α : Set.Ioc (0 : ℝ) 1) (x y : X),
    ‖fip α x y‖ ≤ upperBound α * ‖⟪x, y⟫_𝕜‖

/-- A fuzzy norm in the simplified two-sided regime
`C_α ‖x‖' ≤ |‖x‖_α| ≤ D_α ‖x‖'` with `0 < C_α ≤ D_α`. -/
structure SimpleFuzzyNorm (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The `α`-level fuzzy norm map `(0, 1] × X → ℂ`. -/
  fnorm : Set.Ioc (0 : ℝ) 1 → X → ℂ
  /-- Lower bound factor `C_α > 0`. -/
  lowerBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Upper bound factor `D_α ≥ C_α`. -/
  upperBound : Set.Ioc (0 : ℝ) 1 → ℝ
  /-- Positivity of `C_α`. -/
  lowerBound_pos : ∀ α : Set.Ioc (0 : ℝ) 1, 0 < lowerBound α
  /-- Ordering `C_α ≤ D_α`. -/
  lower_le_upper : ∀ α : Set.Ioc (0 : ℝ) 1, lowerBound α ≤ upperBound α
  /-- Lower two-sided bound `C_α ‖x‖' ≤ |‖x‖_α|`. -/
  lower_le : ∀ (α : Set.Ioc (0 : ℝ) 1) (x : X),
    lowerBound α * ‖x‖ ≤ ‖fnorm α x‖
  /-- Upper two-sided bound `|‖x‖_α| ≤ D_α ‖x‖'`. -/
  upper_le : ∀ (α : Set.Ioc (0 : ℝ) 1) (x : X),
    ‖fnorm α x‖ ≤ upperBound α * ‖x‖

/-- The induced fuzzy norm `‖x‖_α = √(⟪x, x⟫_α)` of a fuzzy inner product `⟪·, ·⟫_α`. -/
@[expose] noncomputable def inducedFuzzyNorm {X : Type*} (fip : Set.Ioc (0 : ℝ) 1 → X → X → ℂ)
    (α : Set.Ioc (0 : ℝ) 1) (x : X) : ℂ :=
  (fip α x x) ^ ((2 : ℂ)⁻¹)

lemma inducedFuzzyNorm_def {X : Type*} (fip : Set.Ioc (0 : ℝ) 1 → X → X → ℂ)
    (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    inducedFuzzyNorm fip α x = (fip α x x) ^ ((2 : ℂ)⁻¹) :=
  rfl

/-- Induced fuzzy number `𝒦'(t) = 𝒦(t²)` for `t ≥ 0` (and `0` for `t < 0`). -/
@[expose] noncomputable def inducedFuzzyNumber (u : FuzzyNumber) : FuzzyNumber :=
  fun t : ℝ ↦ if 0 ≤ t then u (t ^ 2) else 0

lemma inducedFuzzyNumber_def (u : FuzzyNumber) (t : ℝ) :
    inducedFuzzyNumber u t = if 0 ≤ t then u (t ^ 2) else 0 :=
  rfl

end Papers.arxiv_2512_22253
