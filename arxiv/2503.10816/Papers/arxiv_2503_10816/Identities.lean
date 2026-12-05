module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.EquationalLaws

/-!
# Structural Implications Among Equational Identities in §4 and Remark 5.3

This module formalizes the equational and quasi-equational implications among weak distributive,
weak commutative, and weak absorption laws on `IUband` and `IMonoid` proved in §§4.1–4.5 and
Remark 5.3 of `arXiv:2503.10816` (*On the structure and theory of McCarthy algebras*).

## Main declarations

- **Weak distributive, commutative, and absorption lemmas (§§4.1–4.3)**:
  `mul_add_eq_of_add_one_eq`, `not_forall_mul_add_eq_mul_of_oneAt_eq`,
  `forall_mul_add_eq_mul_of_oneAt_eq_iff_one_eq_zero`, `mul_add_eq_of_oneAt_eq`,
  `add_mul_eq_of_zeroAt_eq`, `instHasLocalUnitsOfIsLeftDistributiveIUband`,
  `instIsLocallyComplementedOfIsLeftDivisible`, `isLocallyComplemented_iff_isLeftDivisible`,
  `isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition`,
  `instIsLeftRegularSemigroupOfLeftDistributiveDecomposition`, `oneAt_mul_mul_eq_mul_add_mul`,
  `zeroAt_add_add_eq_add_mul_add`, `instIsLeftDivisibleOfIsRightParadistributive`,
  `instIsRightOrthodistributiveOfIsRightParadistributive`,
  `instIsLeftRegularSemigroupOfHasLocalComm`, `instHasLocalUnitCommOfHasLocalComm`,
  `instIsLeftBoundedIUbandOfHasLeftAbsorption`, `hasLeftAbsorption_iff_isLeftBoundedIUband`.
- **Left-distributivity, left-divisibility, coherence (§§4.4–4.5), and Remark 5.3**:
  `instHasUnitCoherenceOfLeftDistributiveDecompositionComm`,
  `instHasDramaticConjugationOfLeftDistributiveDecompositionComm`,
  `instHasLeftCoherenceOfLeftDistributiveDecompositionComm`, `zeroAt_oneAt`, `oneAt_zeroAt`,
  `leftDistributive_localUnitComm_localComm_wkComm_tfae`, `instIsRightParadistributiveOfLD`,
  `instIsLeftParacommutativeOfLD`, `instHasLeftOrthocoherenceOfLD`,
  `instIsLeftOrthocommutativeOfLD`,
  `isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible`,
  `hasLeftAbsorption_iff_isLeftBoundedIUband_of_isLeftDivisible`,
  `instHasLocalUnitsOfDivisOrthodist`, `oneAt_mul_oneAt_compl`,
  `instHasLeftCoherenceOfDivisOrthodistBounded`,
  `instIsLeftRegularSemigroupOfDivisOrthodistBounded`, `hasLocalUnitComm_of_hasWkComm_of_divis`,
  `isLeftDistributiveIUband_of_localUnitComm_of_divis`,
  `divis_localUnitComm_localComm_wkComm_tfae`, `instIsBandOfHasLeftAbsorption`,
  `instIsBandOfIsLeftDivisible`, `instIsBandOfIsRightParadistributive`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{t:LDqe}` (ll. 690–692), `\label{t:ICabs}` (ll. 741–759), `\label{t:divisibility}`
  (ll. 785–801), `\label{t:localdecomp}` (ll. 804–816), `\label{t: LR2}` & `\label{eq:wk_terms}`
  (ll. 822–853), `\label{t:paradist}` (ll. 862–865), `\label{t:comAxs}` (ll. 895–914),
  `\label{t:leftbdd}` (ll. 937–948), `\label{t:coherence}`–`\label{rem: 1x0-x0}` (ll. 962–1020),
  `\label{t:dist-comm-equiv}` (ll. 1030–1053), `\label{t:LDidens}` (ll. 1060–1144),
  `\label{t:bdddivis}` (ll. 1149–1158), `\label{t:diviscoh}` (ll. 1160–1210),
  `\label{t:divisLdist}` (ll. 1215–1279), Remark 5.3 (ll. 1428–1435).

## Source notes

- `\label{t:ICabs}` (l. 744): published `1_y = 1_z ⇒ xy + x = xz` omits `+ x` on the right-hand
  side (cf. l. 691); in `BooleanIUband Bool`, `x = 1, y = 0, z = 0` yields `1 ≠ 0`
  (`not_forall_mul_add_eq_mul_of_oneAt_eq`), and the unamended formula forces `1 = 0`
  (`forall_mul_add_eq_mul_of_oneAt_eq_iff_one_eq_zero`). The sharp form `xy + x = xz + x` is
  `mul_add_eq_of_oneAt_eq`.
-/

public section

namespace Papers.arxiv_2503_10816

open FirstOrder FirstOrder.Language

/-! ### Section 4: Weak Distributive, Weak Commutative, and Weak Absorption Lemmas (§4.1–§4.3) -/

section WeakDistributiveAndLocalUnits
/-- In any algebra `(S, *, +, 1)` where `1` is a right multiplicative unit and `*` left-distributes
over `+`, `y + 1 = z + 1` implies `x * y + x = x * z + x`. -/
theorem mul_add_eq_of_add_one_eq {S : Type*} [Mul S] [Add S] [One S]
    (hmul_one : ∀ a : S, a * 1 = a) (hmul_add : ∀ a b c : S, a * (b + c) = a * b + a * c)
    {x y z : S} (h : y + 1 = z + 1) : x * y + x = x * z + x := by
  calc x * y + x = x * y + x * 1 := by rw [hmul_one]
    _ = x * (y + 1) := (hmul_add x y 1).symm
    _ = x * z + x := by rw [h, hmul_add x z 1, hmul_one]
/-- Disproof of the unguarded quasi-identity `oneAt y = oneAt z → x * y + x = x * z` in general
left-distributive `IUband`s, witnessed by `BooleanIUband Bool` at `x = 1, y = 0, z = 0`. -/
theorem not_forall_mul_add_eq_mul_of_oneAt_eq :
    ¬ ∀ (M : Type) [IUband M] [IsLeftDistributiveIUband M] (x y z : M),
      oneAt y = oneAt z → x * y + x = x * z := by
  intro h
  have hf := congrArg BooleanIUband.ofBool (h (BooleanIUband Bool) 1 0 0 rfl)
  simp only [BooleanIUband.ofBool_add, BooleanIUband.ofBool_mul, BooleanIUband.ofBool_one,
    BooleanIUband.ofBool_zero, top_inf_eq, bot_sup_eq] at hf
  exact top_ne_bot hf
/-- Exact degeneracy characterization: `(∀ x y z, oneAt y = oneAt z → x * y + x = x * z)` holds
in a left-distributive `IUband` iff `(1 : M) = 0`. -/
theorem forall_mul_add_eq_mul_of_oneAt_eq_iff_one_eq_zero {M : Type*} [IUband M]
    [IsLeftDistributiveIUband M] :
    (∀ x y z : M, oneAt y = oneAt z → x * y + x = x * z) ↔ (1 : M) = 0 := by
  refine ⟨fun h ↦ by simpa only [one_mul, IMonoid.zero_add] using h 1 0 0 rfl, ?_⟩
  intro h10 x y z hyz
  have hy : y = z := by
    calc y = y + 0 := (IMonoid.add_zero y).symm
      _ = oneAt y := by rw [← h10, oneAt_def]
      _ = z := by rw [hyz, oneAt_def, h10, IMonoid.add_zero]
  subst hy
  calc x * y + x = x * (y + 1) := by rw [mul_add_of_leftDistributive, mul_one]
    _ = x * y := by rw [h10, IMonoid.add_zero]
/-- In any left-distributive `IUband`, `oneAt y = oneAt z` implies `x * y + x = x * z + x`. -/
theorem mul_add_eq_of_oneAt_eq {M : Type*} [IUband M] [IsLeftDistributiveIUband M]
    {x y z : M} (h : oneAt y = oneAt z) : x * y + x = x * z + x :=
  mul_add_eq_of_add_one_eq mul_one mul_add_of_leftDistributive h
/-- In any left-distributive `IUband`, `zeroAt y = zeroAt z` implies `(x + y) * x = (x + z) * x`.
-/
theorem add_mul_eq_of_zeroAt_eq {M : Type*} [IUband M] [IsLeftDistributiveIUband M]
    {x y z : M} (h : zeroAt y = zeroAt z) : (x + y) * x = (x + z) * x := by
  calc (x + y) * x = (x + y) * (x + 0) := by rw [IMonoid.add_zero]
    _ = x + zeroAt y := (add_mul_of_leftDistributive x y 0).symm
    _ = x + zeroAt z := by rw [h]
    _ = (x + z) * (x + 0) := add_mul_of_leftDistributive x z 0
    _ = (x + z) * x := by rw [IMonoid.add_zero]
/-- Every left-distributive `IUband` satisfies `HasLocalUnits`. -/
instance instHasLocalUnitsOfIsLeftDistributiveIUband {M : Type*} [IUband M]
    [IsLeftDistributiveIUband M] : HasLocalUnits M where
  oneAt_mul x := by
    have h01 : zeroAt (1 : M) = zeroAt (0 : M) := by simp only [zeroAt_one, zeroAt_zero]
    calc oneAt x * x = (x + 0) * x := add_mul_eq_of_zeroAt_eq h01
      _ = x := by rw [IMonoid.add_zero, IsBand.mul_self]
  mul_oneAt x := by
    calc x * oneAt x = x * x + x * 1 := mul_add_of_leftDistributive x x 1
      _ = x := by rw [IsBand.mul_self, mul_one, IUband.add_self]
end WeakDistributiveAndLocalUnits

section Section4WeakLaws
variable {M : Type*} [IUband M]
/-- Every left-divisible `IUband` is locally complemented. -/
instance instIsLocallyComplementedOfIsLeftDivisible [IsLeftDivisible M] :
    IsLocallyComplemented M :=
  isLocallyComplemented_iff_dual.mpr fun x ↦ by
    simpa only [zeroAt_def, botAt_def, IMonoid.add_zero] using
      IsLeftDivisible.mul_eq_mul_compl_add x 0
/-- In a left-distributive `IUband`, local complementation is equivalent to left-divisibility. -/
theorem isLocallyComplemented_iff_isLeftDivisible [IsLeftDistributiveIUband M] :
    IsLocallyComplemented M ↔ IsLeftDivisible M := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ inferInstance⟩
  calc x * y = botAt x + x * y := by
        rw [← zeroAt_eq_botAt_of_isLocallyComplemented, zeroAt_def,
          ← mul_add_of_leftDistributive, IMonoid.zero_add]
    _ = x * (xᶜ + y) := by rw [botAt_def, ← mul_add_of_leftDistributive]
/-- `IsRightOrthodistributive M ∧ IsLocallyComplemented M ↔ HasLeftDecomposition M`. -/
theorem isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition :
    (IsRightOrthodistributive M ∧ IsLocallyComplemented M) ↔ HasLeftDecomposition M := by
  refine ⟨fun ⟨ho, hc⟩ ↦ ⟨fun x y ↦ ?_⟩, fun hd ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩⟩
  · rw [@IsLocallyComplemented.oneAt_eq_topAt M _ hc x, topAt_def]
    exact @IsRightOrthodistributive.add_compl_mul M _ ho x y
  · have hc' : ∀ z : M, oneAt z = topAt z := fun z ↦ by
      simpa only [mul_one, topAt_def] using @HasLeftDecomposition.oneAt_mul_eq M _ hd z 1
    rw [← topAt_def, ← hc' x]
    exact @HasLeftDecomposition.oneAt_mul_eq M _ hd x y
  · simpa only [mul_one, topAt_def] using @HasLeftDecomposition.oneAt_mul_eq M _ hd x 1
/-- Any left-distributive `IUband` with left-decomposition is a left-regular semigroup. -/
instance instIsLeftRegularSemigroupOfLeftDistributiveDecomposition
    [IsLeftDistributiveIUband M] [HasLeftDecomposition M] : IsLeftRegularSemigroup M := by
  have hcomp : IsLocallyComplemented M :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have hdiv : IsLeftDivisible M := isLocallyComplemented_iff_isLeftDivisible.mp hcomp
  have hadd : ∀ a b : M, a + b = a + b * aᶜ := fun a b ↦ by
    calc a + b = a + b * 1 := by rw [mul_one]
      _ = (a + b) * (a + 1) := add_mul_of_leftDistributive a b 1
      _ = (a + b) * (a + aᶜ) := by rw [← oneAt_def, IsLocallyComplemented.oneAt_eq_topAt, topAt_def]
      _ = a + b * aᶜ := (add_mul_of_leftDistributive a b aᶜ).symm
  refine ⟨fun x y ↦ ?_⟩
  calc x * y * x = x * (xᶜ + y * x) := by rw [mul_assoc, IsLeftDivisible.mul_eq_mul_compl_add]
    _ = x * y := by
        have h1 := hadd xᶜ y; rw [IMonoid.compl_compl] at h1
        rw [← h1, ← IsLeftDivisible.mul_eq_mul_compl_add]
private lemma add_add_self_of_leftRegularDual {N : Type*} [IMonoid N]
    (hreg : IsLeftRegularSemigroup (DeMorganDual N)) (x y : N) : x + y + x = x + y :=
  congrArg DeMorganDual.ofDual <| @IsLeftRegularSemigroup.mul_mul_self (DeMorganDual N) _ hreg
    (DeMorganDual.toDual x) (DeMorganDual.toDual y)
/-- In a left-distributive `IUband` with left-decomposition, `oneAt x * y * x = x * y + y * x`. -/
theorem oneAt_mul_mul_eq_mul_add_mul [IsLeftDistributiveIUband M] [HasLeftDecomposition M]
    (x y : M) : oneAt x * y * x = x * y + y * x := by
  have hcomp : IsLocallyComplemented M :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have hdiv : IsLeftDivisible M := isLocallyComplemented_iff_isLeftDivisible.mp hcomp
  have hadd_reg : ∀ u v : M, u + v + u = u + v := add_add_self_of_leftRegularDual inferInstance
  calc oneAt x * y * x = x * y * x + xᶜ * y * x := by
        rw [mul_assoc, HasLeftDecomposition.oneAt_mul_eq, mul_assoc, mul_assoc]
    _ = x * y * x + (xᶜ * (y * x) + xᶜᶜ * (y * x)) := by
        rw [← hadd_reg (x * y * x) (xᶜ * y * x), IMonoid.add_assoc, IMonoid.compl_compl,
          mul_assoc, mul_assoc]
    _ = x * y + oneAt xᶜ * (y * x) := by
        rw [← HasLeftDecomposition.oneAt_mul_eq xᶜ (y * x), IsLeftRegularSemigroup.mul_mul_self]
    _ = x * y + ((xᶜ + yᶜ) * (xᶜ + 1)) * (y * x) := by
        rw [add_eq_add_compl_mul_of_isLeftDivisible (x * y), IMonoid.compl_mul, oneAt_def,
          mul_assoc]
    _ = x * y + y * x := by
        rw [← add_mul_of_leftDistributive xᶜ yᶜ 1, mul_one, ← IMonoid.compl_mul,
          ← add_eq_add_compl_mul_of_isLeftDivisible]
/-- In a left-distributive `IUband` with left-decomposition,
`zeroAt x + y + x = (x + y) * (y + x)`. -/
theorem zeroAt_add_add_eq_add_mul_add [IsLeftDistributiveIUband M] [HasLeftDecomposition M]
    (x y : M) : zeroAt x + y + x = (x + y) * (y + x) := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_add, IMonoid.compl_mul, compl_zeroAt] using
    oneAt_mul_mul_eq_mul_add_mul xᶜ yᶜ
/-- Every right-paradistributive `IMonoid` is left-divisible. -/
instance instIsLeftDivisibleOfIsRightParadistributive {N : Type*} [IMonoid N]
    [IsRightParadistributive N] : IsLeftDivisible N :=
  isLeftDivisible_iff_dual.mpr fun x y ↦ by
    calc x + y = x * 1 + xᶜ * y * 1 := by
          rw [← mul_one (x + y), IsRightParadistributive.add_mul_eq_mul_add_compl_mul]
      _ = x + xᶜ * y := by rw [mul_one, mul_one]
/-- Every right-paradistributive `IUband` is right-orthodistributive. -/
instance instIsRightOrthodistributiveOfIsRightParadistributive [IsRightParadistributive M] :
    IsRightOrthodistributive M :=
  ⟨fun x y ↦ by
    rw [IsRightParadistributive.add_mul_eq_mul_add_compl_mul, IsBand.mul_self]⟩
/-- Any `IUband` with `HasLocalComm` is a left-regular semigroup. -/
instance instIsLeftRegularSemigroupOfHasLocalComm [HasLocalComm M] : IsLeftRegularSemigroup M := by
  have hunit : ∀ z : M, oneAt z * z = z := fun z ↦ by
    calc oneAt z * z = oneAt z * (1 * z) := by rw [one_mul]
      _ = oneAt 1 * (z * 1) := HasLocalComm.oneAt_mul_mul_comm 1 z
      _ = z := by rw [oneAt_one, one_mul, mul_one]
  refine ⟨fun x y ↦ ?_⟩
  calc x * y * x = (oneAt x * x) * y * x := by rw [hunit]
    _ = oneAt x * ((x * y) * x) := by simp only [mul_assoc]
    _ = oneAt (x * y) * ((x * x) * y) := by
        rw [HasLocalComm.oneAt_mul_mul_comm (x * y) x, mul_assoc]
    _ = x * y := by rw [IsBand.mul_self, hunit]
/-- Any `IUband` with `HasLocalComm` satisfies `HasLocalUnitComm`. -/
instance instHasLocalUnitCommOfHasLocalComm [HasLocalComm M] : HasLocalUnitComm M := by
  have hadd_reg : ∀ u v : M, u + v + u = u + v := add_add_self_of_leftRegularDual inferInstance
  refine hasLocalUnitComm_iff_dual.mpr fun x y ↦ ?_
  calc zeroAt x + zeroAt y
      = zeroAt (zeroAt x) + zeroAt y + zeroAt x := by rw [zeroAt_zeroAt, hadd_reg]
    _ = zeroAt (zeroAt y) + zeroAt x + zeroAt y :=
        zeroAt_add_add_comm_of_hasLocalComm (zeroAt x) (zeroAt y)
    _ = zeroAt y + zeroAt x := by rw [zeroAt_zeroAt, hadd_reg]
/-- Any `IUband` with `HasLeftAbsorption` is left-bounded. -/
instance instIsLeftBoundedIUbandOfHasLeftAbsorption [HasLeftAbsorption M] :
    IsLeftBoundedIUband M :=
  ⟨fun x ↦ by simpa only [IMonoid.zero_add] using HasLeftAbsorption.mul_add_self 0 x⟩
/-- In a left-distributive `IUband`, `HasLeftAbsorption M ↔ IsLeftBoundedIUband M`. -/
theorem hasLeftAbsorption_iff_isLeftBoundedIUband [IsLeftDistributiveIUband M] :
    HasLeftAbsorption M ↔ IsLeftBoundedIUband M := by
  refine ⟨fun _ ↦ inferInstance, fun hb ↦ hasLeftAbsorption_iff_dual.mpr fun x y ↦ ?_⟩
  calc x + x * y = x * 1 + x * y := by rw [mul_one]
    _ = x * (1 + y) := (mul_add_of_leftDistributive x 1 y).symm
    _ = x := by rw [one_add_of_isLeftBoundedIUband y, mul_one]
end Section4WeakLaws

/-! ### Section 5: Focusing on Left-Distributivity (§4.4) and Left-Divisibility (§4.5) -/

section LeftDistributiveCoherence
variable {M : Type*} [IUband M]
/-- A left-distributive `IUband` with left-decomposition and local-unit commutativity satisfies
unit-coherence. -/
instance instHasUnitCoherenceOfLeftDistributiveDecompositionComm
    [IsLeftDistributiveIUband M] [HasLeftDecomposition M] [HasLocalUnitComm M] :
    HasUnitCoherence M := by
  have hcomp : IsLocallyComplemented M :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have h1 : ∀ x : M, oneAt x * oneAt xᶜ = oneAt x := fun x ↦ by
    calc oneAt x * oneAt xᶜ = x * (xᶜ + 1) + xᶜ := by
          rw [HasLeftDecomposition.oneAt_mul_eq, HasLocalUnits.mul_oneAt]; rfl
      _ = zeroAt x + x + xᶜ := by
          rw [mul_add_of_leftDistributive, mul_one, ← botAt_def,
            ← zeroAt_eq_botAt_of_isLocallyComplemented]
      _ = oneAt x := by
          rw [zeroAt_add_of_hasLocalUnits, ← topAt_def, ← IsLocallyComplemented.oneAt_eq_topAt]
  refine hasUnitCoherence_iff_oneAt_compl.mpr fun x ↦ ?_
  calc oneAt x = oneAt x * oneAt xᶜ := (h1 x).symm
    _ = oneAt xᶜ * oneAt x := HasLocalUnitComm.oneAt_mul_comm x xᶜ
    _ = oneAt xᶜ := by simpa only [IMonoid.compl_compl] using h1 xᶜ
/-- A left-distributive `IUband` with left-decomposition and local-unit commutativity satisfies
dramatic conjugation. -/
instance instHasDramaticConjugationOfLeftDistributiveDecompositionComm
    [IsLeftDistributiveIUband M] [HasLeftDecomposition M] [HasLocalUnitComm M] :
    HasDramaticConjugation M :=
  ⟨fun x y ↦ by
    have hcomp : IsLocallyComplemented M :=
      (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
        inferInstance).2
    calc x * y * xᶜ = x * (y * xᶜ * x) := by
          rw [mul_assoc, ← IsLeftRegularSemigroup.mul_mul_self x (y * xᶜ), mul_assoc]
      _ = x * y * zeroAt x := by
          simp only [mul_assoc, compl_mul_self, ← zeroAt_eq_botAt_of_isLocallyComplemented,
            ← zeroAt_eq_zeroAt_compl_of_hasUnitCoherence]
      _ = zeroAt (x * y) := by
          rw [zeroAt_def, ← mul_assoc, IsLeftRegularSemigroup.mul_mul_self, zeroAt_def]⟩
/-- A left-distributive `IUband` with left-decomposition and local-unit commutativity satisfies
left-coherence. -/
instance instHasLeftCoherenceOfLeftDistributiveDecompositionComm
    [IsLeftDistributiveIUband M] [HasLeftDecomposition M] [HasLocalUnitComm M] :
    HasLeftCoherence M := by
  have hcomp : IsLocallyComplemented M :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have hdiv : IsLeftDivisible M := isLocallyComplemented_iff_isLeftDivisible.mp hcomp
  refine ⟨fun x y ↦ ?_⟩
  calc zeroAt x + y
      = zeroAt x + oneAt x * y := by
          rw [add_eq_add_compl_mul_of_isLeftDivisible (zeroAt x) y,
            ← HasUnitCoherence.oneAt_eq_compl_zeroAt]
    _ = (zeroAt x + (x + 1)) * (zeroAt x + y) := add_mul_of_leftDistributive _ _ _
    _ = oneAt x * (zeroAt xᶜ + y) := by
        rw [← IMonoid.add_assoc, zeroAt_add_of_hasLocalUnits, ← oneAt_def,
          ← zeroAt_eq_zeroAt_compl_of_hasUnitCoherence]
    _ = oneAt x * ((oneAt x)ᶜ + y) := by
        rw [zeroAt_eq_compl_oneAt_of_hasUnitCoherence,
          ← (@hasUnitCoherence_iff_oneAt_compl M _).mp inferInstance x]
    _ = oneAt x * y := (IsLeftDivisible.mul_eq_mul_compl_add (oneAt x) y).symm
/-- In any `IUband` with left-decomposition and unit-coherence, `zeroAt (oneAt x) = zeroAt x`. -/
@[simp] theorem zeroAt_oneAt [HasLeftDecomposition M] [HasUnitCoherence M] (x : M) :
    zeroAt (oneAt x) = zeroAt x := by
  calc zeroAt (oneAt x) = zeroAt x + zeroAt xᶜ := HasLeftDecomposition.oneAt_mul_eq x 0
    _ = zeroAt x := by rw [← zeroAt_eq_zeroAt_compl_of_hasUnitCoherence, IUband.add_self]
/-- In any `IUband` with left-decomposition and unit-coherence, `oneAt (zeroAt x) = oneAt x`. -/
@[simp] theorem oneAt_zeroAt [HasLeftDecomposition M] [HasUnitCoherence M] (x : M) :
    oneAt (zeroAt x) = oneAt x := IMonoid.compl_injective <| by
  simpa only [compl_oneAt, compl_zeroAt] using zeroAt_oneAt xᶜ
/-- In a left-distributive `IUband` with left-decomposition, `HasLocalUnitComm M`,
`HasLocalComm M`, and `HasWkComm M` are equivalent. -/
theorem leftDistributive_localUnitComm_localComm_wkComm_tfae
    [IsLeftDistributiveIUband M] [HasLeftDecomposition M] :
    List.TFAE [HasLocalUnitComm M, HasLocalComm M, HasWkComm M] := by
  have hadd_reg : ∀ u v : M, u + v + u = u + v := add_add_self_of_leftRegularDual inferInstance
  tfae_have 2 → 3 := fun hc ↦ ⟨fun x y ↦ by
    calc x * y + y * x = oneAt x * y * x := (oneAt_mul_mul_eq_mul_add_mul x y).symm
      _ = y * x + x * y := by
          rw [mul_assoc, (@HasLocalComm.oneAt_mul_mul_comm M _ hc x y).symm, ← mul_assoc,
            oneAt_mul_mul_eq_mul_add_mul]⟩
  tfae_have 3 → 2 := fun hw ↦ ⟨fun x y ↦ by
    calc oneAt y * (x * y) = x * y + y * x := by
          rw [← mul_assoc, oneAt_mul_mul_eq_mul_add_mul, (@HasWkComm.mul_add_comm M _ hw x y)]
      _ = oneAt x * (y * x) := by rw [← oneAt_mul_mul_eq_mul_add_mul, mul_assoc]⟩
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_have 1 → 3 := fun hlu ↦ ⟨fun x y ↦ by
    have hcoh : HasLeftCoherence M := inferInstance
    calc x * y + y * x = oneAt x * (oneAt y * y * x) := by
          rw [HasLocalUnits.oneAt_mul, ← mul_assoc, oneAt_mul_mul_eq_mul_add_mul]
      _ = oneAt y * (oneAt x * (y * x)) := by
          rw [mul_assoc (oneAt y) y x, ← mul_assoc (oneAt x),
            @HasLocalUnitComm.oneAt_mul_comm M _ hlu x y, mul_assoc]
      _ = (zeroAt y + x * y) + y * x := by
          rw [← HasLeftCoherence.zeroAt_add_eq_oneAt_mul, ← mul_assoc,
            oneAt_mul_mul_eq_mul_add_mul, IMonoid.add_assoc]
      _ = y * x + x * y := by
          rw [HasLeftCoherence.zeroAt_add_eq_oneAt_mul, ← mul_assoc,
            oneAt_mul_mul_eq_mul_add_mul, hadd_reg]⟩
  tfae_finish
/-- Equivalence `HasLocalUnitComm M ↔ HasLocalComm M` under left-distributivity and
left-decomposition. -/
theorem hasLocalUnitComm_iff_hasLocalComm_of_leftDist [IsLeftDistributiveIUband M]
    [HasLeftDecomposition M] : HasLocalUnitComm M ↔ HasLocalComm M :=
  (leftDistributive_localUnitComm_localComm_wkComm_tfae (M := M)).out 1 2
/-- Equivalence `HasLocalComm M ↔ HasWkComm M` under left-distributivity and
left-decomposition. -/
theorem hasLocalComm_iff_hasWkComm_of_leftDist [IsLeftDistributiveIUband M]
    [HasLeftDecomposition M] : HasLocalComm M ↔ HasWkComm M :=
  (leftDistributive_localUnitComm_localComm_wkComm_tfae (M := M)).out 2 3
/-- Equivalence `HasLocalUnitComm M ↔ HasWkComm M` under left-distributivity and
left-decomposition. -/
theorem hasLocalUnitComm_iff_hasWkComm_of_leftDist [IsLeftDistributiveIUband M]
    [HasLeftDecomposition M] : HasLocalUnitComm M ↔ HasWkComm M :=
  (leftDistributive_localUnitComm_localComm_wkComm_tfae (M := M)).out 1 3
/-- Replacing `oneAt` by `topAt` in `HasLocalUnitComm` under `IsLocallyComplemented M`. -/
theorem hasLocalUnitComm_iff_topAt_mul [IsLocallyComplemented M] :
    HasLocalUnitComm M ↔
      (∀ x y : M, topAt x * oneAt y = oneAt y * topAt x) ∧
      (∀ x y : M, oneAt x * topAt y = topAt y * oneAt x) ∧
      (∀ x y : M, topAt x * topAt y = topAt y * topAt x) := by
  simp only [← IsLocallyComplemented.oneAt_eq_topAt]
  exact ⟨fun h ↦ ⟨h.oneAt_mul_comm, h.oneAt_mul_comm, h.oneAt_mul_comm⟩, fun ⟨h₁, _, _⟩ ↦ ⟨h₁⟩⟩
/-- Replacing `oneAt` by `topAt` in `HasLocalComm` under `IsLocallyComplemented M`. -/
theorem hasLocalComm_iff_topAt_mul [IsLocallyComplemented M] :
    HasLocalComm M ↔
      (∀ x y : M, topAt y * (x * y) = oneAt x * (y * x)) ∧
      (∀ x y : M, oneAt y * (x * y) = topAt x * (y * x)) ∧
      (∀ x y : M, topAt y * (x * y) = topAt x * (y * x)) := by
  simp only [← IsLocallyComplemented.oneAt_eq_topAt]
  exact ⟨fun h ↦ ⟨h.oneAt_mul_mul_comm, h.oneAt_mul_mul_comm, h.oneAt_mul_mul_comm⟩,
    fun ⟨h₁, _, _⟩ ↦ ⟨h₁⟩⟩
/-- A left-distributive, left-bounded `IUband` with left-decomposition and local-unit
commutativity is left-paracommutative. -/
instance instIsLeftParacommutativeOfLD [IsLeftDistributiveIUband M] [IsLeftBoundedIUband M]
    [HasLeftDecomposition M] [HasLocalUnitComm M] : IsLeftParacommutative M := by
  have hcomp : IsLocallyComplemented M :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have hdiv : IsLeftDivisible M := isLocallyComplemented_iff_isLeftDivisible.mp hcomp
  have habs : HasLeftAbsorption M := hasLeftAbsorption_iff_isLeftBoundedIUband.mpr inferInstance
  have hcoh : HasLeftCoherence M := inferInstance
  refine ⟨fun x y ↦ ?_⟩
  have h1 : oneAt x = oneAt xᶜ := (@hasUnitCoherence_iff_oneAt_compl M _).mp inferInstance x
  calc x * y = zeroAt xᶜ + x * y := by
        rw [HasLeftCoherence.zeroAt_add_eq_oneAt_mul, ← h1, ← mul_assoc, HasLocalUnits.oneAt_mul]
    _ = (xᶜ + xᶜᶜ * y) * (x + x * y) := by
        rw [zeroAt_add_eq_of_hasLeftDecomposition, IMonoid.compl_compl]
    _ = (xᶜ + y) * x := by
        rw [← add_eq_add_compl_mul_of_isLeftDivisible xᶜ y, add_mul_self_of_hasLeftAbsorption]
/-- A left-distributive, left-bounded `IUband` with left-decomposition and local-unit
commutativity satisfies left-orthocoherence. -/
instance instHasLeftOrthocoherenceOfLD [IsLeftDistributiveIUband M] [IsLeftBoundedIUband M]
    [HasLeftDecomposition M] [HasLocalUnitComm M] : HasLeftOrthocoherence M := by
  have hcomp : IsLocallyComplemented M :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have hdiv : IsLeftDivisible M := isLocallyComplemented_iff_isLeftDivisible.mp hcomp
  have habs : HasLeftAbsorption M := hasLeftAbsorption_iff_isLeftBoundedIUband.mpr inferInstance
  have hpara : IsLeftParacommutative M := inferInstance
  refine ⟨fun x y z ↦ Eq.symm ?_⟩
  calc (xᶜ + y) * (x + z)
      = x * y + (xᶜ + y) * z := by
          rw [mul_add_of_leftDistributive, ← IsLeftParacommutative.mul_eq_compl_add_mul]
    _ = x * y + ((xᶜ + yᶜ) * (xᶜ + y)) * z := by
        rw [add_eq_add_compl_mul_of_isLeftDivisible (x * y) ((xᶜ + y) * z),
          IMonoid.compl_mul, mul_assoc]
    _ = x * y + ((xᶜ + yᶜ) * (xᶜ + 0)) * z := by
        rw [← add_mul_of_leftDistributive, compl_mul_self,
          ← zeroAt_eq_botAt_of_isLocallyComplemented, zeroAt_def,
          ← add_mul_of_leftDistributive xᶜ yᶜ 0]
    _ = x * y + xᶜ * z := by
        rw [IMonoid.add_zero, mul_assoc, ← IMonoid.compl_mul,
          ← add_eq_add_compl_mul_of_isLeftDivisible]
/-- A left-distributive, left-bounded `IUband` with left-decomposition and local-unit
commutativity is left-orthocommutative. -/
instance instIsLeftOrthocommutativeOfLD [IsLeftDistributiveIUband M] [IsLeftBoundedIUband M]
    [HasLeftDecomposition M] [HasLocalUnitComm M] : IsLeftOrthocommutative M := by
  have hpara : IsLeftParacommutative M := inferInstance
  have hcoh : HasLeftCoherence M := inferInstance
  have hucoh : HasUnitCoherence M := inferInstance
  have hlcomm : HasLocalComm M := hasLocalUnitComm_iff_hasLocalComm_of_leftDist.mp inferInstance
  have hhelper : ∀ a b c : M, a * b + aᶜ * c = zeroAt (a * b) + aᶜ * c + a * b := fun a b c ↦ by
    calc a * b + aᶜ * c
        = ((aᶜ + bᶜ) * aᶜ) * c + a * b := by
            rw [add_eq_compl_mul_add_of_isLeftParacommutative, IMonoid.compl_mul, mul_assoc]
      _ = oneAt (a * b) * (aᶜ * c) + a * b := by
          rw [add_mul_eq_of_zeroAt_eq (zeroAt_oneAt bᶜ).symm, oneAt_def, ← IMonoid.add_assoc,
            ← oneAt_def, mul_assoc, ← IMonoid.compl_mul,
            (@hasUnitCoherence_iff_oneAt_compl M _).mp inferInstance (a * b)]
      _ = zeroAt (a * b) + aᶜ * c + a * b := by
          rw [← HasLeftCoherence.zeroAt_add_eq_oneAt_mul]
  refine ⟨fun x y z ↦ ?_⟩
  calc x * y + xᶜ * z = zeroAt (xᶜ * z) + x * y + xᶜ * z := by
        rw [hhelper x y z, zeroAt_add_add_comm_of_hasLocalComm]
    _ = xᶜ * z + x * y := by simpa only [IMonoid.compl_compl] using (hhelper xᶜ z y).symm
/-- A left-distributive, left-bounded `IUband` with left-decomposition and local-unit
commutativity is right-paradistributive. -/
instance instIsRightParadistributiveOfLD [IsLeftDistributiveIUband M] [IsLeftBoundedIUband M]
    [HasLeftDecomposition M] [HasLocalUnitComm M] : IsRightParadistributive M := by
  have hcomp : IsLocallyComplemented M :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have hoco : HasLeftOrthocoherence M := inferInstance
  have hocm : IsLeftOrthocommutative M := inferInstance
  have hcoh : HasLeftCoherence M := inferInstance
  refine ⟨fun x y z ↦ Eq.symm ?_⟩
  calc x * z + xᶜ * y * z
      = (x + y * z) * (xᶜ + z) := by
          rw [mul_assoc, HasLeftOrthocoherence.mul_add_compl_mul,
            add_mul_compl_add_comm_of_isLeftOrthocommutative]
    _ = (x + y) * (zeroAt x + z) := by
        rw [add_mul_of_leftDistributive, mul_assoc, ← zeroAt_add_eq_of_hasLeftDecomposition]
    _ = (((x + y) * oneAt x) * (x + y)) * z := by
        rw [HasLeftCoherence.zeroAt_add_eq_oneAt_mul, ← mul_assoc,
          @IsLeftRegularSemigroup.mul_mul_self M _ inferInstance (x + y) (oneAt x)]
    _ = (x + y) * z := by
        rw [mul_assoc (x + y) (oneAt x) (x + y), ← HasLeftCoherence.zeroAt_add_eq_oneAt_mul,
          ← IMonoid.add_assoc, zeroAt_add_of_hasLocalUnits, IsBand.mul_self]
end LeftDistributiveCoherence

section LeftDivisibleProperties
variable {M : Type*} [IUband M]
/-- In a left-divisible `IUband`, right-orthodistributivity is equivalent to left-decomposition.
-/
theorem isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible [IsLeftDivisible M] :
    IsRightOrthodistributive M ↔ HasLeftDecomposition M := by
  have hcomp : IsLocallyComplemented M := inferInstance
  rw [← isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition]
  exact ⟨fun h ↦ ⟨h, hcomp⟩, fun ⟨h, _⟩ ↦ h⟩
/-- In a left-divisible `IUband`, left-absorption is equivalent to left-boundedness. -/
theorem hasLeftAbsorption_iff_isLeftBoundedIUband_of_isLeftDivisible [IsLeftDivisible M] :
    HasLeftAbsorption M ↔ IsLeftBoundedIUband M := by
  refine ⟨fun _ ↦ inferInstance, fun hb ↦ ⟨fun x y ↦ ?_⟩⟩
  have hcx : xᶜ + 1 = xᶜ + x := by
    simpa only [IMonoid.compl_compl, mul_one] using add_eq_add_compl_mul_of_isLeftDivisible xᶜ 1
  calc x * (x + y) = x * ((xᶜ + x) + y) := by
        rw [IsLeftDivisible.mul_eq_mul_compl_add, IMonoid.add_assoc]
    _ = x * (xᶜ + (1 + y)) := by
        rw [compl_add_self, ← IsLocallyComplemented.oneAt_eq_topAt, oneAt_def, IMonoid.add_assoc]
    _ = x := by
        rw [one_add_of_isLeftBoundedIUband y, hcx,
          ← IsLeftDivisible.mul_eq_mul_compl_add x x, IsBand.mul_self]
/-- A left-divisible, right-orthodistributive `IUband` satisfies `HasLocalUnits`. -/
instance instHasLocalUnitsOfDivisOrthodist [IsLeftDivisible M] [IsRightOrthodistributive M] :
    HasLocalUnits M := by
  have hdecomp : HasLeftDecomposition M :=
    isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible.mp inferInstance
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · calc oneAt x * x = x * x + xᶜ * x := HasLeftDecomposition.oneAt_mul_eq x x
      _ = x := by
          rw [IsBand.mul_self, ← add_eq_add_compl_mul_of_isLeftDivisible, IUband.add_self]
  · have hcx : xᶜ + x = xᶜ + 1 := by
      simpa only [IMonoid.compl_compl, mul_one] using
        (add_eq_add_compl_mul_of_isLeftDivisible xᶜ 1).symm
    calc x * oneAt x = x * ((xᶜ + x) + 1) := by
          rw [IsLeftDivisible.mul_eq_mul_compl_add x (oneAt x), oneAt_def, IMonoid.add_assoc]
      _ = x := by
          rw [hcx, IMonoid.add_assoc, IUband.add_self,
            ← IsLeftDivisible.mul_eq_mul_compl_add x 1, mul_one]
/-- In a left-divisible, right-orthodistributive `IUband`, `oneAt x * oneAt xᶜ = oneAt x`. -/
theorem oneAt_mul_oneAt_compl [IsLeftDivisible M] [IsRightOrthodistributive M] (x : M) :
    oneAt x * oneAt xᶜ = oneAt x := by
  have hdecomp : HasLeftDecomposition M :=
    isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible.mp inferInstance
  calc oneAt x * oneAt xᶜ = (x + xᶜ * 1) + 1 := by
        rw [HasLeftDecomposition.oneAt_mul_eq, oneAt_def,
          ← IsLeftDivisible.mul_eq_mul_compl_add x 1, mul_one,
          ← add_eq_add_compl_mul_of_isLeftDivisible x (xᶜ + 1), mul_one, IMonoid.add_assoc]
    _ = oneAt x := by
        rw [← add_eq_add_compl_mul_of_isLeftDivisible x 1, IMonoid.add_assoc, IUband.add_self,
          oneAt_def]
/-- A left-divisible, right-orthodistributive, left-bounded `IUband` satisfies
`HasLeftCoherence`. -/
instance instHasLeftCoherenceOfDivisOrthodistBounded [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] : HasLeftCoherence M := by
  have hdecomp : HasLeftDecomposition M :=
    isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible.mp inferInstance
  refine ⟨fun x y ↦ ?_⟩
  calc zeroAt x + y
      = zeroAt x * y + (zeroAt x)ᶜ * y := by
          rw [add_eq_add_compl_mul_of_isLeftDivisible (zeroAt x) y, zeroAt_def, mul_assoc,
            IsLeftBoundedIUband.zero_mul]
    _ = (oneAt x * oneAt xᶜ) * y := by
        rw [← HasLeftDecomposition.oneAt_mul_eq (zeroAt x) y, oneAt_def,
          zeroAt_add_eq_of_hasLeftDecomposition x 1, ← oneAt_def, ← oneAt_def]
    _ = oneAt x * y := by rw [oneAt_mul_oneAt_compl]
/-- A left-divisible, right-orthodistributive, left-bounded `IUband` is a left-regular semigroup.
-/
instance instIsLeftRegularSemigroupOfDivisOrthodistBounded [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] : IsLeftRegularSemigroup M := by
  have habs : HasLeftAbsorption M :=
    hasLeftAbsorption_iff_isLeftBoundedIUband_of_isLeftDivisible.mpr inferInstance
  refine ⟨fun x y ↦ ?_⟩
  have h : x * y = x * (xᶜ + x * y) := by
    calc x * y = x * (x * y) := by rw [← mul_assoc, IsBand.mul_self]
      _ = x * (xᶜ + x * y) := IsLeftDivisible.mul_eq_mul_compl_add x (x * y)
  calc x * y * x
      = (x * x) * (y * x) := by rw [IsBand.mul_self, mul_assoc]
    _ = x * (x * ((xᶜ + x * y) * x)) := by
        rw [mul_assoc x x (y * x), ← mul_assoc x y x]
        conv_lhs => arg 2; arg 1; rw [h]
        rw [mul_assoc x (xᶜ + x * y) x]
    _ = x * ((xᶜ + x * y) * (x + x * y)) := by
        rw [← mul_assoc x x ((xᶜ + x * y) * x), IsBand.mul_self,
          add_mul_self_of_hasLeftAbsorption]
    _ = x * (xᶜ + (xᶜ * x + x * y)) := by
        have hro := (mul_compl_add_of_rightOrthodistributive xᶜ (x * y)).symm
        rw [IMonoid.compl_compl] at hro
        rw [hro, ← IsLeftDivisible.mul_eq_mul_compl_add]
    _ = x * y := by
        rw [← IMonoid.add_assoc, add_mul_self_of_hasLeftAbsorption,
          ← IsLeftDivisible.mul_eq_mul_compl_add, ← mul_assoc, IsBand.mul_self]
/-- In a left-divisible, right-orthodistributive, left-bounded `IUband`, `HasWkComm` implies
`HasLocalUnitComm`. -/
theorem hasLocalUnitComm_of_hasWkComm_of_divis [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] [HasWkComm M] : HasLocalUnitComm M := by
  have hcoh : HasLeftCoherence M := inferInstance
  have hadd_reg : ∀ u v : M, u + v + u = u + v := add_add_self_of_leftRegularDual inferInstance
  refine hasLocalUnitComm_iff_dual.mpr fun x y ↦ ?_
  have hstar : zeroAt x + oneAt y * zeroAt x = oneAt y * zeroAt x + zeroAt x := by
    calc zeroAt x + oneAt y * zeroAt x
        = zeroAt x * oneAt y + oneAt y * zeroAt x := by
            rw [zeroAt_def, mul_assoc, IsLeftBoundedIUband.zero_mul]
      _ = oneAt y * zeroAt x + zeroAt x := by
            rw [HasWkComm.mul_add_comm, zeroAt_def, mul_assoc, IsLeftBoundedIUband.zero_mul]
  calc zeroAt x + zeroAt y
      = zeroAt x + (zeroAt y + zeroAt x) := by
          rw [← hadd_reg (zeroAt x) (zeroAt y), IMonoid.add_assoc]
    _ = zeroAt x + oneAt y * zeroAt x := by
        congr 1; exact HasLeftCoherence.zeroAt_add_eq_oneAt_mul y (zeroAt x)
    _ = oneAt y * zeroAt x + zeroAt x := hstar
    _ = zeroAt y + zeroAt x + zeroAt x := by rw [HasLeftCoherence.zeroAt_add_eq_oneAt_mul]
    _ = zeroAt y + zeroAt x := by rw [IMonoid.add_assoc, IUband.add_self]
/-- In a left-divisible, right-orthodistributive, left-bounded `IUband`, `HasLocalUnitComm`
implies `IsLeftDistributiveIUband`. -/
theorem isLeftDistributiveIUband_of_localUnitComm_of_divis [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] [HasLocalUnitComm M] :
    IsLeftDistributiveIUband M := by
  have hdecomp : HasLeftDecomposition M :=
    isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible.mp inferInstance
  have hcoh : HasLeftCoherence M := inferInstance
  have hadd_reg : ∀ u v : M, u + v + u = u + v := add_add_self_of_leftRegularDual inferInstance
  have habs : HasLeftAbsorption M :=
    hasLeftAbsorption_iff_isLeftBoundedIUband_of_isLeftDivisible.mpr inferInstance
  have hucoh : HasUnitCoherence M := hasUnitCoherence_iff_oneAt_compl.mpr fun x ↦ by
    calc oneAt x = oneAt xᶜ * oneAt x := by
          rw [← HasLocalUnitComm.oneAt_mul_comm, oneAt_mul_oneAt_compl]
      _ = oneAt xᶜ := by simpa only [IMonoid.compl_compl] using oneAt_mul_oneAt_compl xᶜ
  have hpara : IsLeftParacommutative M := ⟨fun x y ↦ by
    calc x * y = zeroAt xᶜ + x * y := by
          rw [← zeroAt_eq_zeroAt_compl_of_hasUnitCoherence,
            HasLeftCoherence.zeroAt_add_eq_oneAt_mul, ← mul_assoc, HasLocalUnits.oneAt_mul]
      _ = (xᶜ + y) * x := by
          rw [zeroAt_add_eq_of_hasLeftDecomposition, IMonoid.compl_compl]
          have hcx : xᶜ + x * y = xᶜ + y := by
            simpa only [IMonoid.compl_compl] using
              (add_eq_add_compl_mul_of_isLeftDivisible xᶜ y).symm
          rw [hcx, add_mul_self_of_hasLeftAbsorption]⟩
  refine ⟨fun x y z ↦ ?_⟩
  have hdiv2 : xᶜ + y + z = xᶜ + x * y + x * z := by
    have hy : xᶜ + y = xᶜ + x * y := by
      simpa only [IMonoid.compl_compl] using add_eq_add_compl_mul_of_isLeftDivisible xᶜ y
    have hz : xᶜ + z = xᶜ + x * z := by
      simpa only [IMonoid.compl_compl] using add_eq_add_compl_mul_of_isLeftDivisible xᶜ z
    calc xᶜ + y + z = (xᶜ + y + xᶜ) + z := by rw [hadd_reg]
      _ = (xᶜ + y) + (xᶜ + z) := IMonoid.add_assoc _ _ _
      _ = xᶜ + x * y + x * z := by rw [hy, hz, ← IMonoid.add_assoc, hadd_reg]
  calc x * (y + z)
      = (xᶜ + (x * y + x * z)) * (x + (x * y + x * z)) := by
          have hxabs : x + (x * y + x * z) = x := by
            rw [← IMonoid.add_assoc, add_mul_self_of_hasLeftAbsorption,
              add_mul_self_of_hasLeftAbsorption]
          rw [IsLeftParacommutative.mul_eq_compl_add_mul, ← IMonoid.add_assoc, hdiv2,
            IMonoid.add_assoc]
          conv_lhs => rhs; rw [← hxabs]
    _ = zeroAt x + (x * y + x * z) := by
        have hzd := (zeroAt_add_eq_of_hasLeftDecomposition xᶜ (x * y + x * z)).symm
        rw [IMonoid.compl_compl] at hzd
        rw [hzd, ← zeroAt_eq_zeroAt_compl_of_hasUnitCoherence]
    _ = x * y + x * z := by
        rw [← IMonoid.add_assoc, HasLeftCoherence.zeroAt_add_eq_oneAt_mul, ← mul_assoc,
          HasLocalUnits.oneAt_mul]
/-- In a left-divisible, right-orthodistributive, left-bounded `IUband`, `HasLocalUnitComm M`,
`HasLocalComm M`, and `HasWkComm M` are equivalent. -/
theorem divis_localUnitComm_localComm_wkComm_tfae [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] :
    List.TFAE [HasLocalUnitComm M, HasLocalComm M, HasWkComm M] := by
  have hdecomp : HasLeftDecomposition M :=
    isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible.mp inferInstance
  tfae_have 1 → 2 := fun h ↦ by
    have : IsLeftDistributiveIUband M :=
      @isLeftDistributiveIUband_of_localUnitComm_of_divis M _ _ _ _ h
    exact (hasLocalUnitComm_iff_hasLocalComm_of_leftDist (M := M)).mp h
  tfae_have 2 → 3 := fun h ↦ by
    have hlu : HasLocalUnitComm M := inferInstance
    have : IsLeftDistributiveIUband M :=
      @isLeftDistributiveIUband_of_localUnitComm_of_divis M _ _ _ _ hlu
    exact (hasLocalComm_iff_hasWkComm_of_leftDist (M := M)).mp h
  tfae_have 3 → 1 := fun h ↦ @hasLocalUnitComm_of_hasWkComm_of_divis M _ _ _ _ h
  tfae_finish
/-- Equivalence `HasLocalUnitComm M ↔ HasLocalComm M` under left-divisibility,
right-orthodistributivity, and left-boundedness. -/
theorem hasLocalUnitComm_iff_hasLocalComm_of_divis [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] :
    HasLocalUnitComm M ↔ HasLocalComm M :=
  (divis_localUnitComm_localComm_wkComm_tfae (M := M)).out 1 2
/-- Equivalence `HasLocalComm M ↔ HasWkComm M` under left-divisibility,
right-orthodistributivity, and left-boundedness. -/
theorem hasLocalComm_iff_hasWkComm_of_divis [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] :
    HasLocalComm M ↔ HasWkComm M :=
  (divis_localUnitComm_localComm_wkComm_tfae (M := M)).out 2 3
/-- Equivalence `HasLocalUnitComm M ↔ HasWkComm M` under left-divisibility,
right-orthodistributivity, and left-boundedness. -/
theorem hasLocalUnitComm_iff_hasWkComm_of_divis [IsLeftDivisible M]
    [IsRightOrthodistributive M] [IsLeftBoundedIUband M] :
    HasLocalUnitComm M ↔ HasWkComm M :=
  (divis_localUnitComm_localComm_wkComm_tfae (M := M)).out 1 3
end LeftDivisibleProperties

section Remark53
variable {M : Type*} [IMonoid M]
/-- Any `IMonoid` satisfying `HasLeftAbsorption` is an idempotent monoid. -/
instance instIsBandOfHasLeftAbsorption [HasLeftAbsorption M] : IsBand M :=
  ⟨fun x ↦ IMonoid.compl_injective <| by
    calc (x * x)ᶜ = xᶜ + xᶜ * (xᶜ + xᶜ) := by rw [IMonoid.compl_mul, HasLeftAbsorption.mul_add_self]
      _ = xᶜ := add_mul_self_of_hasLeftAbsorption xᶜ (xᶜ + xᶜ)⟩
/-- Any `IMonoid` satisfying `IsLeftDivisible` is an idempotent monoid. -/
instance instIsBandOfIsLeftDivisible [IsLeftDivisible M] : IsBand M :=
  ⟨fun x ↦ by
    have h1 : xᶜ + 1 = xᶜ + x := by
      simpa only [IMonoid.compl_compl, mul_one] using add_eq_add_compl_mul_of_isLeftDivisible xᶜ 1
    calc x * x = x * (xᶜ + 1) := by rw [IsLeftDivisible.mul_eq_mul_compl_add x x, ← h1]
      _ = x := by rw [← IsLeftDivisible.mul_eq_mul_compl_add x 1, mul_one]⟩
/-- Any `IMonoid` satisfying `IsRightParadistributive` is an idempotent monoid. -/
instance instIsBandOfIsRightParadistributive [IsRightParadistributive M] : IsBand M :=
  @instIsBandOfIsLeftDivisible M _ (@instIsLeftDivisibleOfIsRightParadistributive M _ _)
end Remark53

end Papers.arxiv_2503_10816
