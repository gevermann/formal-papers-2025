module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youzhi Zhang, "Co-opetition Equilibrium in
   Adversarial Team Games with Heterogeneous Utilities", arXiv:2512.18989,
   https://arxiv.org/abs/2512.18989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18989.Existence
public import CslibFrontier.GameTheory.Bimatrix.PPAD
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
public import Mathlib.NumberTheory.Real.Irrational
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduction from Two-Player Games to Three-Player Zero-Sum Adversarial Team Games

Formalizes Theorem 2 (`\label{reductionfromzpto30p}`, `main.tex:630-672`) and the complexity
results around Corollary 2 (`\label{theorem_ppda}`, `main.tex:682-689`):

1. **Theorem 2 (real-valued)**: `dummyTeamExtension` embeds any two-player `BimatrixGame` into a
   three-player zero-sum adversarial team game by adding a single-action dummy team player with
   utility `u₁ = -(u₂ + u₃)`, giving an exact equivalence between two-player Nash equilibria and
   three-player CoEs (`isNash_iff_isCoE_dummyTeamExtension`), with team utility `u_T = -u₃`.
2. **Polynomial-time search reduction (Corollary 2 hardness step)**: lifts Theorem 2 to encoded
   rational games `ThreePlayerZeroSumCode` and proves an unconditional Turing-machine
   polynomial-time search reduction `SearchReducible encBimatrix encThreePlayerZeroSum
   BimatrixCode.BimatrixNash ThreePlayerZeroSumCoE`, together with mutual equivalence and `PPAD`
   membership on the dummy-player subclass `DummyThreePlayerZeroSumCoE` (via
   `BimatrixCode.BimatrixNash_mem_PPAD`).
3. **Exact-rational non-totality / irrationality disproof (Corollary 2 formalization note)**:
   constructs a concrete `2 × 2 × 2` integer-payoff zero-sum adversarial team game
   `irrationalCoEGame` whose every CoE satisfies `3 * (x_3 0)^2 + 4 * (x_3 0) - 1 = 0`, hence has
   irrational adversary probability `(√7 - 2) / 3`. Consequently, exact rational CoE on general
   three-player zero-sum adversarial team games is not total (`¬IsTotalSearch`) and does not belong
   to `PPAD`.

## Main definitions

* `Papers.arxiv_2512_18989.dummyTeamExtension`: Theorem 2 zero-sum three-player reduction.
* `Papers.arxiv_2512_18989.ThreePlayerZeroSumCode`,
  `Papers.arxiv_2512_18989.encThreePlayerZeroSum`,
  `Papers.arxiv_2512_18989.ThreePlayerZeroSumCoE`,
  `Papers.arxiv_2512_18989.DummyThreePlayerZeroSumCoE`: encoded rational three-player zero-sum
  games and CoE search problems.
* `Papers.arxiv_2512_18989.irrationalCoEGame`,
  `Papers.arxiv_2512_18989.irrationalCoECode`: `2 × 2 × 2` integer zero-sum game with unique
  irrational CoE.

## Main results

* `Papers.arxiv_2512_18989.isNash_iff_isCoE_dummyTeamExtension`: **Theorem 2**.
* `Papers.arxiv_2512_18989.bimatrixNash_searchReducible_threePlayerZeroSumCoE`: polynomial-time
  search reduction from `BimatrixNash` to `ThreePlayerZeroSumCoE`.
* `Papers.arxiv_2512_18989.dummyThreePlayerZeroSumCoE_mem_PPAD`: exact rational CoE on
  dummy-player three-player zero-sum games lies in `PPAD`.
* `Papers.arxiv_2512_18989.irrationalCoEGame_coe_irrational`,
  `Papers.arxiv_2512_18989.not_isTotalSearch_threePlayerZeroSumCoE`,
  `Papers.arxiv_2512_18989.threePlayerZeroSumCoE_notMem_PPAD`: disproof of exact-rational
  totality / `PPAD`-membership for general three-player zero-sum CoE.
-/

public section

namespace Papers.arxiv_2512_18989

open Cslib.GameTheory Cslib.Complexity Finset Function Matrix Turing.MultiTapeTM
  ComputableInPolyTime

universe v

/-! ### Theorem 2 (`\label{reductionfromzpto30p}`, `main.tex:630-672`) -/

/-- Action sets for the two-player team in Theorem 2: player `0` (player 1 in `main.tex`) is a
dummy player with a single action `PUnit`, and player `1` (player 2 in `main.tex`) has actions
`A₂`. -/
abbrev dummyTeamActions (A₂ : Type v) : Fin 2 → Type v
  | ⟨0, _⟩ => PUnit
  | ⟨1, _⟩ => A₂

instance instFintypeDummyTeamActions {A₂ : Type v} [Fintype A₂] :
    ∀ i : Fin 2, Fintype (dummyTeamActions A₂ i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype PUnit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype A₂)

instance instDecidableEqDummyTeamActions {A₂ : Type v} [DecidableEq A₂] :
    ∀ i : Fin 2, DecidableEq (dummyTeamActions A₂ i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq PUnit)
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq A₂)

instance instNonemptyDummyTeamActions {A₂ : Type v} [Nonempty A₂] :
    ∀ i : Fin 2, Nonempty (dummyTeamActions A₂ i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty PUnit)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty A₂)

/-- Construct a joint team action `(a₁, a₂)` from `a₂ : A₂` and the unique dummy action `a₁`. -/
def dummyTeamAction {A₂ : Type v} (a₂ : A₂) : ∀ i : Fin 2, dummyTeamActions A₂ i
  | ⟨0, _⟩ => PUnit.unit
  | ⟨1, _⟩ => a₂

@[simp]
theorem dummyTeamAction_one {A₂ : Type v} (a₂ : A₂) :
    dummyTeamAction a₂ 1 = a₂ := by rfl

/-- Equivalence between joint team actions in the dummy-player team and actions of player 2. -/
def dummyTeamEquiv (A₂ : Type v) : (∀ i : Fin 2, dummyTeamActions A₂ i) ≃ A₂ where
  toFun aT := aT 1
  invFun := dummyTeamAction
  left_inv aT := by
    funext i
    match i with
    | ⟨0, _⟩ => exact Subsingleton.elim _ _
    | ⟨1, _⟩ => rfl
  right_inv _ := rfl

@[simp]
theorem dummyTeamEquiv_apply {A₂ : Type v} (aT : ∀ i : Fin 2, dummyTeamActions A₂ i) :
    dummyTeamEquiv A₂ aT = aT 1 := by rfl

@[simp]
theorem dummyTeamEquiv_symm_apply {A₂ : Type v} (a₂ : A₂) :
    (dummyTeamEquiv A₂).symm a₂ = dummyTeamAction a₂ := by rfl

/-- Lift a mixed strategy `x₂ : A₂ → ℝ` of player 2 to a team correlated strategy
`x_T(a₁, a₂) = x₂(a₂)` (`main.tex:633`). -/
def liftTeamStrategy {A₂ : Type v} (x₂ : A₂ → ℝ) :
    (∀ i : Fin 2, dummyTeamActions A₂ i) → ℝ :=
  fun aT ↦ x₂ (aT 1)

/-- Evaluation formula for `liftTeamStrategy`. -/
theorem liftTeamStrategy_apply {A₂ : Type v} (x₂ : A₂ → ℝ)
    (aT : ∀ i : Fin 2, dummyTeamActions A₂ i) :
    liftTeamStrategy x₂ aT = x₂ (aT 1) := by rfl

/-- Project a team correlated strategy on `dummyTeamActions A₂` to player 2's strategy. -/
def projTeamStrategy {A₂ : Type v} (xT : (∀ i : Fin 2, dummyTeamActions A₂ i) → ℝ) : A₂ → ℝ :=
  fun a₂ ↦ xT (dummyTeamAction a₂)

/-- Evaluation formula for `projTeamStrategy`. -/
theorem projTeamStrategy_apply {A₂ : Type v}
    (xT : (∀ i : Fin 2, dummyTeamActions A₂ i) → ℝ) (a₂ : A₂) :
    projTeamStrategy xT a₂ = xT (dummyTeamAction a₂) := by rfl

theorem liftTeamStrategy_projTeamStrategy {A₂ : Type v}
    (xT : (∀ i : Fin 2, dummyTeamActions A₂ i) → ℝ) :
    liftTeamStrategy (projTeamStrategy xT) = xT := by
  funext aT
  rw [liftTeamStrategy_apply, projTeamStrategy_apply]
  exact congrArg xT ((dummyTeamEquiv A₂).left_inv aT)

theorem isMixedStrategy_liftTeamStrategy_iff {A₂ : Type v} [Fintype A₂] (x₂ : A₂ → ℝ) :
    IsMixedStrategy (liftTeamStrategy x₂) ↔ IsMixedStrategy x₂ := by
  rw [isMixedStrategy_iff, isMixedStrategy_iff]
  have hsum : ∑ aT : ∀ i : Fin 2, dummyTeamActions A₂ i, liftTeamStrategy x₂ aT = ∑ a₂, x₂ a₂ := by
    rw [← (dummyTeamEquiv A₂).symm.sum_comp]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    simp [liftTeamStrategy_apply]
  rw [hsum]
  constructor
  · rintro ⟨hnn, hs⟩
    exact ⟨fun a₂ ↦ by simpa [liftTeamStrategy_apply] using hnn (dummyTeamAction a₂), hs⟩
  · rintro ⟨hnn, hs⟩
    exact ⟨fun aT ↦ hnn (aT 1), hs⟩

/-- **Theorem 2 construction (`main.tex:637`)**: given a two-player game `G₂`, construct the
three-player zero-sum adversarial team game `G_T` with dummy team player `0` (`A₁ = PUnit`,
`u₁ = -(u₂ + u₃)`), team player `1` (`u₂ = G₂.A`), and adversary (`u₃ = G₂.B`). -/
def dummyTeamExtension {A₂ A₃ : Type v} (G₂ : BimatrixGame A₂ A₃) :
    AdversarialTeamGame (Fin 2) (dummyTeamActions A₂) A₃ where
  teamUtility
    | ⟨0, _⟩, aT, a₃ => -(G₂.A (aT 1) a₃ + G₂.B (aT 1) a₃)
    | ⟨1, _⟩, aT, a₃ => G₂.A (aT 1) a₃
  advUtility aT a₃ := G₂.B (aT 1) a₃

/-- The three-player game `dummyTeamExtension G₂` is zero-sum (`main.tex:637`). -/
theorem dummyTeamExtension_isZeroSum {A₂ A₃ : Type v} (G₂ : BimatrixGame A₂ A₃) :
    (dummyTeamExtension G₂).IsZeroSum := by
  rw [AdversarialTeamGame.isZeroSum_iff]
  intro aT a₃
  rw [AdversarialTeamGame.teamTotalUtility_apply, Fin.sum_univ_two]
  dsimp [dummyTeamExtension]
  ring

theorem dummyTeamExtension_expectedAdvUtility {A₂ A₃ : Type v} [Fintype A₂] [Fintype A₃]
    (G₂ : BimatrixGame A₂ A₃) (x₂ : A₂ → ℝ) (x₃ : A₃ → ℝ) :
    (dummyTeamExtension G₂).expectedAdvUtility (liftTeamStrategy x₂) x₃ = G₂.payoff₂ x₂ x₃ := by
  rw [AdversarialTeamGame.expectedAdvUtility_eq, BimatrixGame.payoff₂_eq_dotProduct,
    ← (dummyTeamEquiv A₂).symm.sum_comp]
  simp only [dummyTeamEquiv_symm_apply, liftTeamStrategy_apply, dummyTeamAction_one,
    dummyTeamExtension, dotProduct, Matrix.vecMul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₃ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  ring

/-- In `dummyTeamExtension G₂`, the team's expected total utility equals `-G₂.payoff₂ x₂ x₃`
(`main.tex:773,1293`). -/
theorem dummyTeamExtension_expectedTeamTotalUtility {A₂ A₃ : Type v} [Fintype A₂] [Fintype A₃]
    (G₂ : BimatrixGame A₂ A₃) (x₂ : A₂ → ℝ) (x₃ : A₃ → ℝ) :
    (dummyTeamExtension G₂).expectedTeamTotalUtility (liftTeamStrategy x₂) x₃ =
      -G₂.payoff₂ x₂ x₃ := by
  have h := (dummyTeamExtension_isZeroSum G₂).expectedAdvUtility_eq_neg (liftTeamStrategy x₂) x₃
  rw [dummyTeamExtension_expectedAdvUtility] at h
  linarith

private theorem teamDevGain_eq_zero_of_subsingleton {T : Type*} {A : T → Type v} {B : Type v}
    [Fintype T] [DecidableEq T] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype B]
    (G : AdversarialTeamGame T A B) (i : T) (hsub : ∀ x y : A i, x = y)
    (ai ai' : A i) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.teamDevGain i ai ai' xT xn = 0 := by
  have ha : ai = ai' := hsub ai ai'
  subst ha
  rw [AdversarialTeamGame.teamDevGain_eq]
  refine Finset.sum_eq_zero fun aT _ ↦ ?_
  have haT : aT i = ai := hsub _ _
  rw [← haT, Function.update_eq_self, sub_self, mul_zero]

/-- **Theorem 2 (`\label{reductionfromzpto30p}`, `main.tex:630-672`)**: `(x₂, x₃)` is a Nash
equilibrium of the two-player game `G₂` if and only if `(liftTeamStrategy x₂, x₃)` is a
Co-opetition Equilibrium of the three-player zero-sum adversarial team game
`dummyTeamExtension G₂`. -/
theorem isNash_iff_isCoE_dummyTeamExtension {A₂ A₃ : Type v}
    [Fintype A₂] [DecidableEq A₂] [Fintype A₃]
    (G₂ : BimatrixGame A₂ A₃) (x₂ : A₂ → ℝ) (x₃ : A₃ → ℝ) :
    G₂.IsNash x₂ x₃ ↔ (dummyTeamExtension G₂).IsCoE (liftTeamStrategy x₂) x₃ := by
  have hadv : G₂.IsBestResponse₂ x₃ x₂ ↔
      (dummyTeamExtension G₂).IsAdvBestResponse (liftTeamStrategy x₂) x₃ := by
    rw [AdversarialTeamGame.isAdvBestResponse_iff_pure, BimatrixGame.isBestResponse₂_iff_le_payoff₂]
    refine and_congr_right fun _ ↦ forall_congr' fun a₃ ↦ ?_
    rw [dummyTeamExtension_expectedAdvUtility, AdversarialTeamGame.expectedAdvUtilityPure_eq,
      ← (dummyTeamEquiv A₂).symm.sum_comp]
    simp only [dummyTeamEquiv_symm_apply, liftTeamStrategy_apply, dummyTeamAction_one,
      dummyTeamExtension, Matrix.vecMul, dotProduct]
  have hdev1 : ∀ a₂ a₂' : A₂,
      (dummyTeamExtension G₂).teamDevGain 1 a₂ a₂' (liftTeamStrategy x₂) x₃ =
        x₂ a₂ * ((G₂.A *ᵥ x₃) a₂ - (G₂.A *ᵥ x₃) a₂') := fun a₂ a₂' ↦ by
    rw [AdversarialTeamGame.teamDevGain_eq, Finset.sum_filter, ← (dummyTeamEquiv A₂).symm.sum_comp]
    simp only [dummyTeamEquiv_symm_apply, dummyTeamAction_one, liftTeamStrategy_apply]
    rw [Finset.sum_ite_eq' Finset.univ a₂]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    have hupd : Function.update (dummyTeamAction a₂) (1 : Fin 2) a₂' = dummyTeamAction a₂' := by
      funext i
      match i with
      | ⟨0, _⟩ => exact Subsingleton.elim _ _
      | ⟨1, _⟩ => simp [Function.update, dummyTeamAction]
    rw [hupd]
    simp only [AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, dummyTeamExtension,
      dummyTeamAction_one, Matrix.mulVec, dotProduct]
    congr 1 <;> exact Finset.sum_congr rfl fun a₃ _ ↦ mul_comm _ _
  have hdev0 : ∀ a₁ a₁' : dummyTeamActions A₂ 0,
      (dummyTeamExtension G₂).teamDevGain 0 a₁ a₁' (liftTeamStrategy x₂) x₃ = 0 := fun a₁ a₁' ↦
    teamDevGain_eq_zero_of_subsingleton (dummyTeamExtension G₂) 0
      (fun x y ↦ Subsingleton.elim (α := PUnit) x y) a₁ a₁' _ _
  rw [BimatrixGame.isNash_iff, AdversarialTeamGame.isCoE_iff_and, AdversarialTeamGame.isTeamCE_iff,
    isMixedStrategy_liftTeamStrategy_iff, hadv]
  refine and_congr_left fun _ ↦ ?_
  rw [BimatrixGame.isBestResponse₁_iff]
  refine and_congr_right fun hx₂ ↦ ?_
  constructor
  · intro hbr
    rw [Fin.forall_fin_two]
    refine ⟨fun ai ai' ↦ by rw [hdev0 ai ai'], fun ai ai' ↦ ?_⟩
    rw [hdev1 ai ai']
    rcases eq_or_lt_of_le (hx₂.nonneg ai) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hp := BimatrixGame.isPureBestResponse₁_iff.1 (hbr ai hpos) ai'
      exact mul_nonneg hpos.le (sub_nonneg.2 hp)
  · intro hce a₂ ha₂
    rw [BimatrixGame.isPureBestResponse₁_iff]
    intro a₂'
    have h := hce 1 a₂ a₂'
    rw [hdev1 a₂ a₂'] at h
    have hsub : 0 ≤ (G₂.A *ᵥ x₃) a₂ - (G₂.A *ᵥ x₃) a₂' :=
      nonneg_of_mul_nonneg_right h ha₂
    linarith

/-! ### Encoded three-player zero-sum games and polynomial-time search reduction (Corollary 2) -/

/-- An explicitly presented three-player zero-sum adversarial team game with rational payoffs
and at least one action for player 1 (`dim1 = extra.length + 1`): `head` gives the `m × n`
payoff matrices `(u₂, u₃)` for player 1's action `0`, `extra` gives the matrices for actions
`1, ..., k - 1`, and `u₁ = -(u₂ + u₃)` by zero-sumness. -/
@[ext]
structure ThreePlayerZeroSumCode where
  /-- Payoff slices `(u₂(i, ·, ·), u₃(i, ·, ·))` for player 1's actions `i ≥ 1`. -/
  extra : List BimatrixCode
  /-- Payoff slice `(u₂(0, ·, ·), u₃(0, ·, ·))` for player 1's action `0`. -/
  head : BimatrixCode
deriving DecidableEq, Repr

/-- Canonical binary encoding of `ThreePlayerZeroSumCode` via `encPair (encList encBimatrix)
encBimatrix`. -/
enc_structure encThreePlayerZeroSum : ThreePlayerZeroSumCode where
  extra : (encList encBimatrix),
  head : encBimatrix

/-- Action family `(Fin k, Fin m)` for a two-player team of a three-player game. -/
abbrev threePlayerActions (k m : ℕ) : Fin 2 → Type
  | ⟨0, _⟩ => Fin k
  | ⟨1, _⟩ => Fin m

instance instFintypeThreePlayerActions {k m : ℕ} :
    ∀ i : Fin 2, Fintype (threePlayerActions k m i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin k))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin m))

instance instDecidableEqThreePlayerActions {k m : ℕ} :
    ∀ i : Fin 2, DecidableEq (threePlayerActions k m i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin k))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin m))

namespace ThreePlayerZeroSumCode

/-- Number of pure actions of team player 1 (`≥ 1`). -/
abbrev dim1 (c : ThreePlayerZeroSumCode) : ℕ := c.extra.length + 1

/-- Every `ThreePlayerZeroSumCode` has at least one action for player 1 (`dim1 ≥ 1`). -/
theorem dim1_pos (c : ThreePlayerZeroSumCode) : 0 < c.dim1 :=
  Nat.succ_pos _

/-- Number of pure actions of team player 2. -/
abbrev dim2 (c : ThreePlayerZeroSumCode) : ℕ := c.head.rows

/-- Number of pure actions of the adversary (player 3). -/
abbrev dim3 (c : ThreePlayerZeroSumCode) : ℕ := c.head.cols

/-- Payoff slice for player 1's action `i : Fin c.dim1`. -/
@[expose] def slice (c : ThreePlayerZeroSumCode) (i : Fin c.dim1) : BimatrixCode :=
  if i.1 = 0 then c.head else c.extra.getD (i.1 - 1) c.head

/-- Decidable well-formedness check for `ThreePlayerZeroSumCode`. -/
@[expose] def wellFormedB (c : ThreePlayerZeroSumCode) : Bool :=
  c.head.wellFormedB &&
    c.extra.all (fun s ↦ s.wellFormedB && decide (s.rows = c.dim2) && decide (s.cols = c.dim3))

/-- Well-formedness predicate: every slice is a nonempty rectangular `dim2 × dim3` bimatrix. -/
@[expose] def WellFormed (c : ThreePlayerZeroSumCode) : Prop :=
  c.head.WellFormed ∧
    ∀ s ∈ c.extra, s.WellFormed ∧ s.rows = c.dim2 ∧ s.cols = c.dim3

theorem wellFormed_iff_wellFormedB (c : ThreePlayerZeroSumCode) :
    c.WellFormed ↔ c.wellFormedB = true := by
  simp only [WellFormed, wellFormedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    BimatrixCode.wellFormed_iff_wellFormedB, and_assoc]

/-- Rational payoff of player 2 at `(i, j, l)`. -/
@[expose] def pay2 (c : ThreePlayerZeroSumCode) (i : Fin c.dim1) (j : Fin c.dim2)
    (l : Fin c.dim3) : ℚ :=
  (((c.slice i).matA.getD j.1 []).getD l.1 0)

/-- Rational payoff of player 3 (the adversary) at `(i, j, l)`. -/
@[expose] def pay3 (c : ThreePlayerZeroSumCode) (i : Fin c.dim1) (j : Fin c.dim2)
    (l : Fin c.dim3) : ℚ :=
  (((c.slice i).matB.getD j.1 []).getD l.1 0)

/-- The real-valued three-player zero-sum adversarial team game represented by `c`. -/
noncomputable def toGame (c : ThreePlayerZeroSumCode) :
    AdversarialTeamGame (Fin 2) (threePlayerActions c.dim1 c.dim2) (Fin c.dim3) where
  teamUtility
    | ⟨0, _⟩, aT, l => -((c.pay2 (aT 0) (aT 1) l : ℝ) + (c.pay3 (aT 0) (aT 1) l : ℝ))
    | ⟨1, _⟩, aT, l => (c.pay2 (aT 0) (aT 1) l : ℝ)
  advUtility aT l := (c.pay3 (aT 0) (aT 1) l : ℝ)

/-- Every encoded `ThreePlayerZeroSumCode` represents a zero-sum adversarial team game. -/
theorem toGame_isZeroSum (c : ThreePlayerZeroSumCode) : c.toGame.IsZeroSum := by
  rw [AdversarialTeamGame.isZeroSum_iff]
  intro aT l
  rw [AdversarialTeamGame.teamTotalUtility_apply, Fin.sum_univ_two]
  dsimp [toGame]
  ring

/-- Row-major real correlated team strategy vector extracted from a flat rational list `x`. -/
def teamStrategyVec {k m : ℕ} (x : List ℚ) :
    (∀ i : Fin 2, threePlayerActions k m i) → ℝ :=
  fun aT ↦ (x.getD ((aT 0).1 * m + (aT 1).1) 0 : ℝ)

/-- Exact rational Co-opetition Equilibrium condition on `(x, y)` for `c`. -/
def IsRationalCoE (c : ThreePlayerZeroSumCode) (x y : List ℚ) : Prop :=
  x.length = c.dim1 * c.dim2 ∧ y.length = c.dim3 ∧
    (∀ q ∈ x, 0 ≤ q) ∧ x.sum = 1 ∧
    (∀ q ∈ y, 0 ≤ q) ∧ y.sum = 1 ∧
    c.toGame.IsCoE (teamStrategyVec x) (BimatrixCode.strategyVec y)

/-- The exact rational Co-opetition Equilibrium search problem for three-player zero-sum
adversarial team games (`main.tex:682-689`). -/
def ThreePlayerZeroSumCoE (c : ThreePlayerZeroSumCode) (w : List Bool) : Prop :=
  if c.wellFormedB then
    w.length ≤ BimatrixCode.witnessPoly.eval ((encThreePlayerZeroSum c).length - 1) ∧
      ∃ s : StrategyPair, w = encWitness s ∧ c.IsRationalCoE s.x s.y
  else w = []

/-- Embedding a two-player `BimatrixCode` as a dummy-player `ThreePlayerZeroSumCode`
(`extra = []`, `head = c`). -/
abbrev ofBimatrix (c : BimatrixCode) : ThreePlayerZeroSumCode := ⟨[], c⟩

/-- `ofBimatrix c` is well-formed if and only if `c` is well-formed. -/
theorem wellFormed_ofBimatrix_iff (c : BimatrixCode) :
    (ofBimatrix c).WellFormed ↔ c.WellFormed := by
  simp [ofBimatrix, WellFormed]

theorem length_encThreePlayerZeroSum_ofBimatrix (c : BimatrixCode) :
    (encThreePlayerZeroSum (ofBimatrix c)).length = 1 + (encBimatrix c).length := by
  change (encPair (encList encBimatrix) encBimatrix ([], c)).length = 1 + (encBimatrix c).length
  rw [length_encPair]
  dsimp only
  have hnil : (encList encBimatrix ([] : List BimatrixCode)).length = 0 := rfl
  rw [hnil]

@[fun_prop]
theorem computableInPolyTime_ofBimatrix :
    ComputableInPolyTime ofBimatrix encBimatrix encThreePlayerZeroSum := by
  change ComputableInPolyTime (fun c : BimatrixCode ↦ (⟨[], c⟩ : ThreePlayerZeroSumCode))
    encBimatrix encThreePlayerZeroSum
  fun_prop

/-- Equivalence between `IsRationalNash` of `c` and `BimatrixGame.IsNash` of `c.toGame` for
canonical rational mixed strategy lists. -/
private theorem isRationalNash_iff_toGame_isNash (c : BimatrixCode) (x y : List ℚ)
    (hxlen : x.length = c.rows) (hylen : y.length = c.cols)
    (hxnn : ∀ q ∈ x, 0 ≤ q) (hxsum : x.sum = 1)
    (hynn : ∀ q ∈ y, 0 ≤ q) (hysum : y.sum = 1) :
    c.IsRationalNash x y ↔
      c.toGame.IsNash (BimatrixCode.strategyVec x) (BimatrixCode.strategyVec y) := by
  refine ⟨BimatrixCode.IsRationalNash.toGame_isNash, fun hnash ↦ ?_⟩
  refine ⟨hxlen, hylen, hxnn, hxsum, hynn, hysum, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hbr1 := (BimatrixGame.isNash_iff.1 hnash).1.le_payoff₁ i
    rw [BimatrixGame.payoff₁_eq_dotProduct] at hbr1
    rw [← Rat.cast_le (K := ℝ)]
    simpa only [BimatrixCode.strategyVec_apply, BimatrixCode.toGame, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, mul_assoc] using hbr1
  · have hbr2 := (BimatrixGame.isNash_iff.1 hnash).2.le_payoff₂ j
    rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct_comm (BimatrixCode.strategyVec y)] at hbr2
    rw [← Rat.cast_le (K := ℝ)]
    have hcast :
        (((∑ i : Fin c.rows, x.getD i.1 0 * c.toMatB i j : ℚ) : ℝ)) ≤
        (((∑ i : Fin c.rows, ∑ b : Fin c.cols,
          x.getD i.1 0 * c.toMatB i b * y.getD b.1 0 : ℚ) : ℝ)) := by
      rw [Rat.cast_sum, Rat.cast_sum]
      simp_rw [Rat.cast_sum, Rat.cast_mul]
      rw [Finset.sum_comm]
      simpa only [BimatrixCode.strategyVec_apply, BimatrixCode.toGame, Matrix.vecMul, dotProduct,
        Matrix.map_apply, Finset.sum_mul, mul_assoc] using hbr2
    exact hcast

private abbrev ofBimatrixActionEquiv (c : BimatrixCode) :
    (∀ i : Fin 2, threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i) ≃
      (∀ i : Fin 2, dummyTeamActions (Fin c.rows) i) where
  toFun aT := dummyTeamAction (aT 1)
  invFun aT
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
    | ⟨1, _⟩ => aT 1
  left_inv aT := by
    funext i
    match i with
    | ⟨0, _⟩ => exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (aT 0).2)).symm
    | ⟨1, _⟩ => rfl
  right_inv aT := by
    funext i
    match i with
    | ⟨0, _⟩ => exact Subsingleton.elim _ _
    | ⟨1, _⟩ => rfl

/-- For `ofBimatrix c`, rational CoEs coincide identically with rational Nash equilibria of `c`. -/
theorem isRationalCoE_ofBimatrix_iff (c : BimatrixCode) (x y : List ℚ) :
    (ofBimatrix c).IsRationalCoE x y ↔ c.IsRationalNash x y := by
  have hlen1 : (ofBimatrix c).dim1 * (ofBimatrix c).dim2 = c.rows := by
    simp [dim1, dim2]
  -- Transport `IsCoE` between `Fin 1` and `PUnit` for player 1.
  let e := ofBimatrixActionEquiv c
  have hcoe_iff : (ofBimatrix c).toGame.IsCoE (teamStrategyVec x) (BimatrixCode.strategyVec y) ↔
      (dummyTeamExtension c.toGame).IsCoE (liftTeamStrategy (BimatrixCode.strategyVec x))
        (BimatrixCode.strategyVec y) := by
    have hvec : ∀ aT, teamStrategyVec (k := (ofBimatrix c).dim1) (m := (ofBimatrix c).dim2) x aT =
        liftTeamStrategy (BimatrixCode.strategyVec x) (e aT) := fun aT ↦ by
      have h0 : (aT 0).1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (aT 0).2)
      rw [teamStrategyVec, liftTeamStrategy_apply]
      change (x.getD ((aT 0).1 * (ofBimatrix c).dim2 + (aT 1).1) 0 : ℝ) =
        BimatrixCode.strategyVec x (dummyTeamAction (aT 1) 1)
      rw [h0, dummyTeamAction_one, BimatrixCode.strategyVec_apply]
      simp
    have hpay2 : ∀ (aT : ∀ i : Fin 2,
          threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i) l,
        (ofBimatrix c).pay2 (aT 0) (aT 1) l = c.toMatA (aT 1) l := fun aT l ↦ by
      simp [pay2, slice, ofBimatrix, BimatrixCode.toMatA]
    have hpay3 : ∀ (aT : ∀ i : Fin 2,
          threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i) l,
        (ofBimatrix c).pay3 (aT 0) (aT 1) l = c.toMatB (aT 1) l := fun aT l ↦ by
      simp [pay3, slice, ofBimatrix, BimatrixCode.toMatB]
    have hmix : IsMixedStrategy (teamStrategyVec (k := (ofBimatrix c).dim1)
        (m := (ofBimatrix c).dim2) x) ↔
        IsMixedStrategy (liftTeamStrategy (BimatrixCode.strategyVec (n := c.rows) x)) := by
      rw [isMixedStrategy_iff, isMixedStrategy_iff]
      have hs : ∑ aT, teamStrategyVec (k := (ofBimatrix c).dim1) (m := (ofBimatrix c).dim2) x aT =
          ∑ aT', liftTeamStrategy (BimatrixCode.strategyVec (n := c.rows) x) aT' := by
        rw [← e.sum_comp]
        exact Finset.sum_congr rfl fun aT _ ↦ hvec aT
      rw [hs]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun aT' ↦ by rw [← e.apply_symm_apply aT', ← hvec]; exact h1 _, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun aT ↦ by rw [hvec]; exact h1 _, h2⟩⟩
    have hadv_eq : ∀ xn, (ofBimatrix c).toGame.expectedAdvUtility (teamStrategyVec x) xn =
        (dummyTeamExtension c.toGame).expectedAdvUtility
          (liftTeamStrategy (BimatrixCode.strategyVec x)) xn := fun xn ↦ by
      rw [AdversarialTeamGame.expectedAdvUtility_eq, AdversarialTeamGame.expectedAdvUtility_eq,
        ← e.sum_comp]
      refine Finset.sum_congr rfl fun aT _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hvec aT]
      simp [toGame, dummyTeamExtension, hpay3, e, BimatrixCode.toGame]
    have hdev_eq :
        (∀ (i : Fin 2) (ai ai' : threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i),
          0 ≤ (ofBimatrix c).toGame.teamDevGain i ai ai' (teamStrategyVec x)
            (BimatrixCode.strategyVec y)) ↔
        (∀ (i : Fin 2) (ai ai' : dummyTeamActions (Fin c.rows) i),
          0 ≤ (dummyTeamExtension c.toGame).teamDevGain i ai ai'
            (liftTeamStrategy (BimatrixCode.strategyVec x)) (BimatrixCode.strategyVec y)) := by
      have h0_l : ∀ (a₁ a₁' : threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 0),
          (ofBimatrix c).toGame.teamDevGain 0 a₁ a₁' (teamStrategyVec x)
            (BimatrixCode.strategyVec y) = 0 := fun a₁ a₁' ↦
        teamDevGain_eq_zero_of_subsingleton (ofBimatrix c).toGame 0
          (fun u v ↦ Fin.ext (by have := u.2; have := v.2; simp [dim1] at *)) a₁ a₁' _ _
      have h0_r : ∀ (a₁ a₁' : dummyTeamActions (Fin c.rows) 0),
          (dummyTeamExtension c.toGame).teamDevGain 0 a₁ a₁'
            (liftTeamStrategy (BimatrixCode.strategyVec x)) (BimatrixCode.strategyVec y) = 0 :=
        fun a₁ a₁' ↦
          teamDevGain_eq_zero_of_subsingleton (dummyTeamExtension c.toGame) 0
            (fun u v ↦ Subsingleton.elim (α := PUnit) u v) a₁ a₁' _ _
      have h1_eq : ∀ (a₂ a₂' : Fin c.rows),
          (ofBimatrix c).toGame.teamDevGain 1 a₂ a₂' (teamStrategyVec x)
            (BimatrixCode.strategyVec y) =
          (dummyTeamExtension c.toGame).teamDevGain 1 a₂ a₂'
            (liftTeamStrategy (BimatrixCode.strategyVec x)) (BimatrixCode.strategyVec y) :=
        fun a₂ a₂' ↦ by
          rw [AdversarialTeamGame.teamDevGain_eq, AdversarialTeamGame.teamDevGain_eq,
            Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
          refine Finset.sum_congr rfl fun aT _ ↦ ?_
          have hcond : (e aT 1 = a₂) ↔ (aT 1 = a₂) := by simp [e]
          by_cases h : aT 1 = a₂
          · rw [ite_eq_left h, ite_eq_left (hcond.2 h), hvec aT]
            congr 1
            have hu : Function.update (e aT) (1 : Fin 2) a₂' =
                e (Function.update aT (1 : Fin 2) a₂') := by
              funext i
              match i with
              | ⟨0, _⟩ => exact Subsingleton.elim _ _
              | ⟨1, _⟩ => simp [e, Function.update]
            rw [hu]
            simp only [AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, toGame,
              dummyTeamExtension, hpay2, e, Equiv.coe_fn_mk, BimatrixCode.toGame,
              Matrix.map_apply, dummyTeamAction_one]
          · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h (hcond.1 hc))]
      constructor
      · intro hL
        rw [Fin.forall_fin_two]
        exact ⟨fun ai ai' ↦ by rw [h0_r ai ai'],
          fun ai ai' ↦ by rw [← h1_eq ai ai']; exact hL 1 ai ai'⟩
      · intro hR
        rw [Fin.forall_fin_two]
        exact ⟨fun ai ai' ↦ by rw [h0_l ai ai'],
          fun ai ai' ↦ by rw [h1_eq ai ai']; exact hR 1 ai ai'⟩
    rw [AdversarialTeamGame.isCoE_iff, AdversarialTeamGame.isCoE_iff, hmix, hdev_eq]
    simp_rw [hadv_eq]
  rw [IsRationalCoE, hlen1, hcoe_iff, ← isNash_iff_isCoE_dummyTeamExtension]
  constructor
  · rintro ⟨hxlen, hylen, hxnn, hxsum, hynn, hysum, hnash⟩
    exact (isRationalNash_iff_toGame_isNash c x y hxlen hylen hxnn hxsum hynn hysum).2 hnash
  · intro hrat
    exact ⟨hrat.1, hrat.2.1, hrat.2.2.1, hrat.2.2.2.1, hrat.2.2.2.2.1, hrat.2.2.2.2.2.1,
      hrat.toGame_isNash⟩

/-- On `ofBimatrix c`, `(ofBimatrix c).toGame` has a CoE with team total utility at least `u` iff
`c.toGame` has a Nash equilibrium with player-2 payoff at most `-u`. -/
theorem exists_isCoE_ofBimatrix_iff_exists_isNash (c : BimatrixCode) (u : ℝ) :
    (∃ xT xn, (ofBimatrix c).toGame.IsCoE xT xn ∧
        u ≤ (ofBimatrix c).toGame.expectedTeamTotalUtility xT xn) ↔
      (∃ x y, c.toGame.IsNash x y ∧ c.toGame.payoff₂ x y ≤ -u) := by
  let e := ofBimatrixActionEquiv c
  have hbridge : ∀ (xT : (∀ i : Fin 2,
        threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i) → ℝ) (xn : Fin c.cols → ℝ),
      ((ofBimatrix c).toGame.IsCoE xT xn ↔
        (dummyTeamExtension c.toGame).IsCoE (fun aT ↦ xT (e.symm aT)) xn) ∧
      (ofBimatrix c).toGame.expectedTeamTotalUtility xT xn =
        (dummyTeamExtension c.toGame).expectedTeamTotalUtility (fun aT ↦ xT (e.symm aT)) xn := by
    intro xT xn
    have hpay2 : ∀ (aT : ∀ i : Fin 2,
          threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i) l,
        (ofBimatrix c).pay2 (aT 0) (aT 1) l = c.toMatA (aT 1) l := fun aT l ↦ by
      simp [pay2, slice, ofBimatrix, BimatrixCode.toMatA]
    have hpay3 : ∀ (aT : ∀ i : Fin 2,
          threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i) l,
        (ofBimatrix c).pay3 (aT 0) (aT 1) l = c.toMatB (aT 1) l := fun aT l ↦ by
      simp [pay3, slice, ofBimatrix, BimatrixCode.toMatB]
    have hadv_eq : ∀ y : Fin c.cols → ℝ,
        (ofBimatrix c).toGame.expectedAdvUtility xT y =
          (dummyTeamExtension c.toGame).expectedAdvUtility (fun aT ↦ xT (e.symm aT)) y :=
      fun y ↦ by
        rw [AdversarialTeamGame.expectedAdvUtility_eq, AdversarialTeamGame.expectedAdvUtility_eq,
          ← e.sum_comp]
        refine Finset.sum_congr rfl fun aT _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [e.symm_apply_apply]
        simp [toGame, dummyTeamExtension, hpay3, e, BimatrixCode.toGame]
    have htot_eq :
        (ofBimatrix c).toGame.expectedTeamTotalUtility xT xn =
          (dummyTeamExtension c.toGame).expectedTeamTotalUtility (fun aT ↦ xT (e.symm aT)) xn := by
      have h1 := (toGame_isZeroSum (ofBimatrix c)).expectedAdvUtility_eq_neg xT xn
      have h2 := (dummyTeamExtension_isZeroSum c.toGame).expectedAdvUtility_eq_neg
        (fun aT ↦ xT (e.symm aT)) xn
      rw [hadv_eq xn] at h1
      linarith
    refine ⟨?_, htot_eq⟩
    have hmix : IsMixedStrategy xT ↔ IsMixedStrategy (fun aT ↦ xT (e.symm aT)) := by
      rw [isMixedStrategy_iff, isMixedStrategy_iff]
      have hs : ∑ aT, xT aT = ∑ aT', xT (e.symm aT') := by
        rw [← e.sum_comp]
        exact Finset.sum_congr rfl fun aT _ ↦ by simp
      rw [hs]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun aT' ↦ h1 _, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun aT ↦ by simpa using h1 (e aT), h2⟩⟩
    have h0_l : ∀ (a₁ a₁' : threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 0),
        (ofBimatrix c).toGame.teamDevGain 0 a₁ a₁' xT xn = 0 := fun a₁ a₁' ↦
      teamDevGain_eq_zero_of_subsingleton (ofBimatrix c).toGame 0
        (fun u v ↦ Fin.ext (by have := u.2; have := v.2; simp [dim1] at *)) a₁ a₁' _ _
    have h0_r : ∀ (a₁ a₁' : dummyTeamActions (Fin c.rows) 0),
        (dummyTeamExtension c.toGame).teamDevGain 0 a₁ a₁' (fun aT ↦ xT (e.symm aT)) xn = 0 :=
      fun a₁ a₁' ↦
        teamDevGain_eq_zero_of_subsingleton (dummyTeamExtension c.toGame) 0
          (fun u v ↦ Subsingleton.elim (α := PUnit) u v) a₁ a₁' _ _
    have h1_eq : ∀ (a₂ a₂' : Fin c.rows),
        (ofBimatrix c).toGame.teamDevGain 1 a₂ a₂' xT xn =
          (dummyTeamExtension c.toGame).teamDevGain 1 a₂ a₂' (fun aT ↦ xT (e.symm aT)) xn :=
      fun a₂ a₂' ↦ by
        rw [AdversarialTeamGame.teamDevGain_eq, AdversarialTeamGame.teamDevGain_eq,
          Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
        refine Finset.sum_congr rfl fun aT _ ↦ ?_
        have hcond : (e aT 1 = a₂) ↔ (aT 1 = a₂) := by simp [e]
        by_cases h : aT 1 = a₂
        · rw [ite_eq_left h, ite_eq_left (hcond.2 h), e.symm_apply_apply]
          congr 1
          have hu : Function.update (e aT) (1 : Fin 2) a₂' =
              e (Function.update aT (1 : Fin 2) a₂') := by
            funext i
            match i with
            | ⟨0, _⟩ => exact Subsingleton.elim _ _
            | ⟨1, _⟩ => simp [e, Function.update]
          rw [hu]
          simp only [AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, toGame,
            dummyTeamExtension, hpay2, e, Equiv.coe_fn_mk, BimatrixCode.toGame,
            Matrix.map_apply, dummyTeamAction_one]
        · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h (hcond.1 hc))]
    rw [AdversarialTeamGame.isCoE_iff, AdversarialTeamGame.isCoE_iff, hmix]
    simp_rw [hadv_eq, Fin.forall_fin_two]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, h1⟩
      exact ⟨fun a a' ↦ by rw [h0_r a a'], fun a a' ↦ by rw [← h1_eq a a']; exact h1 a a'⟩
    · rintro ⟨_, h1⟩
      exact ⟨fun a a' ↦ by rw [h0_l a a'], fun a a' ↦ by rw [h1_eq a a']; exact h1 a a'⟩
  constructor
  · rintro ⟨xT, xn, hcoe, hge⟩
    obtain ⟨hcoe_iff, htot_eq⟩ := hbridge xT xn
    have hcoe_ext := hcoe_iff.1 hcoe
    let x₂ := projTeamStrategy (fun aT ↦ xT (e.symm aT))
    have hlift : liftTeamStrategy x₂ = (fun aT ↦ xT (e.symm aT)) :=
      liftTeamStrategy_projTeamStrategy _
    rw [← hlift] at hcoe_ext htot_eq
    have hnash := (isNash_iff_isCoE_dummyTeamExtension c.toGame x₂ xn).2 hcoe_ext
    have htot := dummyTeamExtension_expectedTeamTotalUtility c.toGame x₂ xn
    refine ⟨x₂, xn, hnash, by linarith⟩
  · rintro ⟨x, y, hnash, hle⟩
    have hcoe_ext := (isNash_iff_isCoE_dummyTeamExtension c.toGame x y).1 hnash
    have htot_ext := dummyTeamExtension_expectedTeamTotalUtility c.toGame x y
    let xT : (∀ i : Fin 2, threePlayerActions (ofBimatrix c).dim1 (ofBimatrix c).dim2 i) → ℝ :=
      fun aT ↦ liftTeamStrategy x (e aT)
    have hfun : (fun aT ↦ xT (e.symm aT)) = liftTeamStrategy x := by
      funext aT; simp [xT]
    obtain ⟨hcoe_iff, htot_eq⟩ := hbridge xT y
    rw [hfun] at hcoe_iff htot_eq
    exact ⟨xT, y, hcoe_iff.2 hcoe_ext, by linarith⟩

/-- On `ofBimatrix c`, `ThreePlayerZeroSumCoE` is bit-for-bit identical to `BimatrixNash`. -/
theorem threePlayerZeroSumCoE_ofBimatrix_iff (c : BimatrixCode) (w : List Bool) :
    ThreePlayerZeroSumCoE (ofBimatrix c) w ↔ BimatrixCode.BimatrixNash c w := by
  have hwf : (ofBimatrix c).wellFormedB = c.wellFormedB := by
    simp [ofBimatrix, wellFormedB]
  have hlen : (encThreePlayerZeroSum (ofBimatrix c)).length - 1 = (encBimatrix c).length := by
    rw [length_encThreePlayerZeroSum_ofBimatrix]; omega
  simp only [ThreePlayerZeroSumCoE, BimatrixCode.BimatrixNash, hwf, hlen,
    isRationalCoE_ofBimatrix_iff]

/-- **Corollary 2 (polynomial-time search reduction from two-player Nash, `main.tex:682-689`)**:
`BimatrixNash` reduces in polynomial time (`SearchReducible`) to `ThreePlayerZeroSumCoE`. -/
theorem bimatrixNash_searchReducible_threePlayerZeroSumCoE :
    SearchReducible encBimatrix encThreePlayerZeroSum
      BimatrixCode.BimatrixNash ThreePlayerZeroSumCoE := by
  refine ⟨ofBimatrix, Prod.snd, computableInPolyTime_ofBimatrix,
    ComputableInPolyTime.snd encBimatrix encBits, ?_, ?_⟩
  · intro c hc
    rw [mem_searchDomain] at hc ⊢
    obtain ⟨w, hw⟩ := hc
    exact ⟨w, (threePlayerZeroSumCoE_ofBimatrix_iff c w).2 hw⟩
  · intro c w hw
    exact (threePlayerZeroSumCoE_ofBimatrix_iff c w).1 hw

/-- The dummy-player subclass of `ThreePlayerZeroSumCoE` (`extra = []`, matching the exact image
of Theorem 2's reduction). -/
def DummyThreePlayerZeroSumCoE (c : ThreePlayerZeroSumCode) (w : List Bool) : Prop :=
  if c.extra.isEmpty then ThreePlayerZeroSumCoE c w else w = []

/-- On dummy-player instances, `BimatrixNash` reduces to `DummyThreePlayerZeroSumCoE`. -/
theorem bimatrixNash_searchReducible_dummyThreePlayerZeroSumCoE :
    SearchReducible encBimatrix encThreePlayerZeroSum
      BimatrixCode.BimatrixNash DummyThreePlayerZeroSumCoE := by
  refine ⟨ofBimatrix, Prod.snd, computableInPolyTime_ofBimatrix,
    ComputableInPolyTime.snd encBimatrix encBits, ?_, ?_⟩
  · intro c hc
    rw [mem_searchDomain] at hc ⊢
    obtain ⟨w, hw⟩ := hc
    exact ⟨w, by simpa [DummyThreePlayerZeroSumCoE, ofBimatrix] using
      (threePlayerZeroSumCoE_ofBimatrix_iff c w).2 hw⟩
  · intro c w hw
    simp only [DummyThreePlayerZeroSumCoE, ofBimatrix, List.isEmpty_nil, ↓reduceIte] at hw
    exact (threePlayerZeroSumCoE_ofBimatrix_iff c w).1 hw

/-- Reverse polynomial-time search reduction: `DummyThreePlayerZeroSumCoE` reduces to
`BimatrixNash`. -/
theorem dummyThreePlayerZeroSumCoE_searchReducible_bimatrixNash :
    SearchReducible encThreePlayerZeroSum encBimatrix
      DummyThreePlayerZeroSumCoE BimatrixCode.BimatrixNash := by
  let f : ThreePlayerZeroSumCode → BimatrixCode :=
    fun c ↦ if c.extra.isEmpty then c.head else ⟨[], []⟩
  have hf : ComputableInPolyTime f encThreePlayerZeroSum encBimatrix := by
    change ComputableInPolyTime
      (fun c : ThreePlayerZeroSumCode ↦ if c.extra.isEmpty then c.head else ⟨[], []⟩)
      encThreePlayerZeroSum encBimatrix
    fun_prop
  refine SearchReducible.of_isTotalSearch BimatrixCode.BimatrixNash_isTotalSearch hf
    (ComputableInPolyTime.snd encThreePlayerZeroSum encBits) fun c w hw ↦ ?_
  by_cases hempty : c.extra.isEmpty = true
  · have hnil : c.extra = [] := List.isEmpty_iff.1 hempty
    have hc_eq : c = ofBimatrix c.head := by
      ext <;> simp [hnil]
    simp only [f, hempty, ↓reduceIte] at hw
    simp only [DummyThreePlayerZeroSumCoE, hempty, ↓reduceIte]
    rw [hc_eq]
    exact (threePlayerZeroSumCoE_ofBimatrix_iff c.head w).2 hw
  · have hfalse : c.extra.isEmpty = false := Bool.eq_false_iff.2 hempty
    simp only [f, hfalse, Bool.false_eq_true, ↓reduceIte] at hw
    have hwf : (⟨[], []⟩ : BimatrixCode).wellFormedB = false := rfl
    simp only [BimatrixCode.BimatrixNash, hwf, Bool.false_eq_true, ↓reduceIte] at hw
    simp only [DummyThreePlayerZeroSumCoE, hfalse, Bool.false_eq_true, ↓reduceIte, hw]

private theorem poly_nat_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- `DummyThreePlayerZeroSumCoE` belongs to `FNP`. -/
theorem dummyThreePlayerZeroSumCoE_mem_FNP :
    DummyThreePlayerZeroSumCoE ∈ FNP encThreePlayerZeroSum := by
  obtain ⟨⟨p, hp⟩, V, hV, hV_iff⟩ := mem_FNP.1 BimatrixCode.BimatrixNash_mem_FNP
  rw [mem_FNP]
  let V' : ThreePlayerZeroSumCode × List Bool → Bool :=
    fun cw ↦ if cw.1.extra.isEmpty then V (cw.1.head, cw.2) else cw.2.isEmpty
  have hV' : ComputableInPolyTime V' (encPair encThreePlayerZeroSum encBits) encBool := by
    have hproj : ComputableInPolyTime
        (fun cw : ThreePlayerZeroSumCode × List Bool ↦ (cw.1.head, cw.2))
        (encPair encThreePlayerZeroSum encBits) (encPair encBimatrix encBits) := by fun_prop
    have hVcomp : ComputableInPolyTime
        (fun cw : ThreePlayerZeroSumCode × List Bool ↦ V (cw.1.head, cw.2))
        (encPair encThreePlayerZeroSum encBits) encBool := hV.comp hproj
    have hemp : ComputableInPolyTime
        (fun cw : ThreePlayerZeroSumCode × List Bool ↦ cw.1.extra.isEmpty)
        (encPair encThreePlayerZeroSum encBits) encBool := by fun_prop
    have hnil : ComputableInPolyTime
        (fun cw : ThreePlayerZeroSumCode × List Bool ↦ cw.2.isEmpty)
        (encPair encThreePlayerZeroSum encBits) encBool := by fun_prop
    exact hemp.ite hVcomp hnil
  refine ⟨⟨p, fun c w hw ↦ ?_⟩, V', hV', fun c w ↦ ?_⟩
  · by_cases hempty : c.extra.isEmpty = true
    · have hnil : c.extra = [] := List.isEmpty_iff.1 hempty
      have hc_eq : c = ofBimatrix c.head := by ext <;> simp [hnil]
      have hlen_le : (encBimatrix c.head).length ≤ (encThreePlayerZeroSum c).length := by
        conv_rhs => rw [hc_eq, length_encThreePlayerZeroSum_ofBimatrix]
        omega
      simp only [DummyThreePlayerZeroSumCoE, hempty, ↓reduceIte] at hw
      rw [hc_eq, threePlayerZeroSumCoE_ofBimatrix_iff] at hw
      exact (hp c.head w hw).trans (poly_nat_eval_mono p hlen_le)
    · have hfalse : c.extra.isEmpty = false := Bool.eq_false_iff.2 hempty
      simp only [DummyThreePlayerZeroSumCoE, hfalse, Bool.false_eq_true, ↓reduceIte] at hw
      simp [hw]
  · by_cases hempty : c.extra.isEmpty = true
    · have hnil : c.extra = [] := List.isEmpty_iff.1 hempty
      have hc_eq : c = ofBimatrix c.head := by ext <;> simp [hnil]
      simp only [DummyThreePlayerZeroSumCoE, V', hempty, ↓reduceIte]
      conv_lhs => rw [hc_eq]
      rw [threePlayerZeroSumCoE_ofBimatrix_iff, hV_iff]
    · have hfalse : c.extra.isEmpty = false := Bool.eq_false_iff.2 hempty
      simp only [DummyThreePlayerZeroSumCoE, V', hfalse, Bool.false_eq_true, ↓reduceIte]
      simp [List.isEmpty_iff]

/-- Exact rational CoE on the dummy-player subclass of three-player zero-sum adversarial team
games lies in `PPAD` (via `BimatrixCode.BimatrixNash_mem_PPAD`). -/
theorem dummyThreePlayerZeroSumCoE_mem_PPAD :
    DummyThreePlayerZeroSumCoE ∈ PPAD encThreePlayerZeroSum :=
  dummyThreePlayerZeroSumCoE_searchReducible_bimatrixNash.mem_PPAD
    dummyThreePlayerZeroSumCoE_mem_FNP BimatrixCode.BimatrixNash_mem_PPAD

end ThreePlayerZeroSumCode

/-! ### Exact irrationality & non-totality of general three-player zero-sum CoE -/

/-- Concrete `2 × 2 × 2` integer-payoff zero-sum adversarial team game whose unique CoE has
irrational adversary probability `x_3(0) = (√7 - 2) / 3`. -/
def irrationalCoEGame : AdversarialTeamGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) where
  teamUtility i aT b :=
    if i = 0 then
      if b = 0 then
        if aT 0 = 0 then 2 else (if aT 1 = 0 then 0 else 2)
      else
        if aT 0 = 1 ∧ aT 1 = 1 then 1 else 0
    else
      if b = 0 then
        if aT 0 = 0 then 2 else (if aT 1 = 0 then -1 else -2)
      else
        if aT 0 = 0 ∧ aT 1 = 1 then 1 else 0
  advUtility aT b :=
    if b = 0 then
      if aT 0 = 0 then -4 else (if aT 1 = 0 then 1 else 0)
    else
      if aT 1 = 1 then -1 else 0

/-- `irrationalCoEGame` is zero-sum (`u₁ + u₂ + u₃ = 0`). -/
theorem irrationalCoEGame_isZeroSum : irrationalCoEGame.IsZeroSum := by
  rw [AdversarialTeamGame.isZeroSum_iff]
  intro aT b
  rw [AdversarialTeamGame.teamTotalUtility_apply, Fin.sum_univ_two]
  generalize h0 : aT 0 = u
  generalize h1 : aT 1 = v
  fin_cases u <;> fin_cases v <;> fin_cases b <;>
    simp [irrationalCoEGame, h0, h1] <;> norm_num

private def p2 (a b : Fin 2) : Fin 2 → Fin 2 := fun i ↦ if i = 0 then a else b

private theorem p2_zero (a b : Fin 2) : p2 a b 0 = a := by rfl

private theorem p2_one (a b : Fin 2) : p2 a b 1 = b := by rfl

private theorem irrationalCoEGame_sum_fin2 (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x : Fin 2 → Fin 2, f x =
      f (p2 0 0) + f (p2 0 1) + f (p2 1 0) + f (p2 1 1) := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun q ↦ p2 q.1 q.2
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk]
  ring

private theorem irrationalCoEGame_filter0 (a : Fin 2) (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 2 ↦ x 0 = a), f x =
      f (p2 a 0) + f (p2 a 1) := by
  rw [Finset.sum_filter, irrationalCoEGame_sum_fin2]
  fin_cases a <;> simp [p2_zero]

private theorem irrationalCoEGame_filter1 (b : Fin 2) (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 2 ↦ x 1 = b), f x =
      f (p2 0 b) + f (p2 1 b) := by
  rw [Finset.sum_filter, irrationalCoEGame_sum_fin2]
  fin_cases b <;> simp [p2_one]

/-- Every CoE `(x_T, x_3)` of `irrationalCoEGame` satisfies
`3 * (x_3 0)^2 + 4 * (x_3 0) - 1 = 0`. -/
theorem irrationalCoEGame_coe_quadratic {xT : (Fin 2 → Fin 2) → ℝ} {x3 : Fin 2 → ℝ}
    (hcoe : irrationalCoEGame.IsCoE xT x3) :
    3 * (x3 0) ^ 2 + 4 * (x3 0) - 1 = 0 := by
  set p00 := xT (p2 0 0)
  set p01 := xT (p2 0 1)
  set p10 := xT (p2 1 0)
  set p11 := xT (p2 1 1)
  set q0 := x3 0
  set q1 := x3 1
  have hp00 : 0 ≤ p00 := hcoe.isMixedStrategy_team.nonneg _
  have hp01 : 0 ≤ p01 := hcoe.isMixedStrategy_team.nonneg _
  have hp10 : 0 ≤ p10 := hcoe.isMixedStrategy_team.nonneg _
  have hp11 : 0 ≤ p11 := hcoe.isMixedStrategy_team.nonneg _
  have hpsum : p00 + p01 + p10 + p11 = 1 := by
    have h := hcoe.isMixedStrategy_team.sum_eq_one
    rw [irrationalCoEGame_sum_fin2] at h
    exact h
  have hq0 : 0 ≤ q0 := hcoe.isMixedStrategy_adv.nonneg 0
  have hq1 : 0 ≤ q1 := hcoe.isMixedStrategy_adv.nonneg 1
  have hqsum : q0 + q1 = 1 := by
    have h := hcoe.isMixedStrategy_adv.sum_eq_one
    rw [Fin.sum_univ_two] at h
    exact h
  -- Four team correlated-equilibrium inequalities.
  have hupd0 : ∀ a b a' : Fin 2, Function.update (p2 a b) 0 a' = p2 a' b := fun a b a' ↦ by
    funext i; fin_cases i <;> simp [Function.update, p2]
  have hupd1 : ∀ a b b' : Fin 2, Function.update (p2 a b) 1 b' = p2 a b' := fun a b b' ↦ by
    funext i; fin_cases i <;> simp [Function.update, p2]
  have hce1 : 0 ≤ p00 * (q0 * 2) + p01 * -q1 := by
    have h := hcoe.teamDevGain_nonneg 0 0 1
    rw [AdversarialTeamGame.teamDevGain_eq, irrationalCoEGame_filter0] at h
    simpa [hupd0, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, Fin.sum_univ_two,
      irrationalCoEGame, p2_zero, p2_one] using h
  have hce2 : 0 ≤ p10 * -(q0 * 2) + p11 * q1 := by
    have h := hcoe.teamDevGain_nonneg 0 1 0
    rw [AdversarialTeamGame.teamDevGain_eq, irrationalCoEGame_filter0] at h
    simpa [hupd0, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, Fin.sum_univ_two,
      irrationalCoEGame, p2_zero, p2_one] using h
  have hce3 : 0 ≤ p00 * -q1 + p10 * (q0 * -1 - q0 * -2) := by
    have h := hcoe.teamDevGain_nonneg 1 0 1
    rw [AdversarialTeamGame.teamDevGain_eq, irrationalCoEGame_filter1] at h
    simpa [hupd1, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, Fin.sum_univ_two,
      irrationalCoEGame, p2_zero, p2_one] using h
  have hce4 : 0 ≤ p01 * q1 + p11 * (q0 * -2 - q0 * -1) := by
    have h := hcoe.teamDevGain_nonneg 1 1 0
    rw [AdversarialTeamGame.teamDevGain_eq, irrationalCoEGame_filter1] at h
    simpa [hupd1, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq, Fin.sum_univ_two,
      irrationalCoEGame, p2_zero, p2_one] using h
  -- Normalized form of the 4 CE inequalities:
  have hineq1 : q1 * p01 ≤ 2 * q0 * p00 := by linarith
  have hineq2 : 2 * q0 * p10 ≤ q1 * p11 := by linarith
  have hineq3 : q1 * p00 ≤ q0 * p10 := by linarith
  have hineq4 : q0 * p11 ≤ q1 * p01 := by linarith
  -- Adversary best-response inequalities for pure actions 0 and 1.
  have hbr := (AdversarialTeamGame.isAdvBestResponse_iff_pure _).1 hcoe.isAdvBestResponse
  have hbr0 : -(p00 * 4) + -(p01 * 4) + p10 + p11 * q1 ≤
      -(p00 * q0 * 4) + (-(p01 * q0 * 4) + -(p01 * q1)) + p10 * q0 := by
    have h := hbr.2 0
    rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, AdversarialTeamGame.expectedAdvUtility_eq,
      irrationalCoEGame_sum_fin2, irrationalCoEGame_sum_fin2] at h
    simpa [Fin.sum_univ_two, irrationalCoEGame, p2_zero, p2_one] using h
  have hbr1 : -p01 + -p11 + p11 * q1 ≤
      -(p00 * q0 * 4) + (-(p01 * q0 * 4) + -(p01 * q1)) + p10 * q0 := by
    have h := hbr.2 1
    rw [AdversarialTeamGame.expectedAdvUtilityPure_eq, AdversarialTeamGame.expectedAdvUtility_eq,
      irrationalCoEGame_sum_fin2, irrationalCoEGame_sum_fin2] at h
    simpa [Fin.sum_univ_two, irrationalCoEGame, p2_zero, p2_one] using h
  -- Rule out q0 = 0 and q1 = 0.
  have hq0_pos : 0 < q0 := by
    by_contra h
    have hq0z : q0 = 0 := le_antisymm (not_lt.1 h) hq0
    have hq1o : q1 = 1 := by linarith
    have hp01z : p01 = 0 := by nlinarith
    have hp00z : p00 = 0 := by nlinarith
    nlinarith
  have hq1_pos : 0 < q1 := by
    by_contra h
    have hq1z : q1 = 0 := le_antisymm (not_lt.1 h) hq1
    have hq0o : q0 = 1 := by linarith
    have hp10z : p10 = 0 := by nlinarith
    have hp11z : p11 = 0 := by nlinarith
    nlinarith
  -- Cyclic chain of inequalities forces all four CE constraints to be tight.
  have hchain1 : q1 * q1 * p01 ≤ 2 * q0 * q1 * p00 := by
    have := mul_le_mul_of_nonneg_left hineq1 hq1; linarith
  have hchain2 : q0 * q1 * p11 ≤ q1 * q1 * p01 := by
    have := mul_le_mul_of_nonneg_left hineq4 hq1; linarith
  have hchain3 : 2 * q0 * q0 * p10 ≤ q0 * q1 * p11 := by
    have := mul_le_mul_of_nonneg_left hineq2 hq0; linarith
  have hchain4 : 2 * q0 * q1 * p00 ≤ 2 * q0 * q0 * p10 := by
    have := mul_le_mul_of_nonneg_left hineq3 (by linarith : 0 ≤ 2 * q0); linarith
  have heq_p01 : q1 * p01 = 2 * q0 * p00 := by
    have h : q1 * (q1 * p01) = q1 * (2 * q0 * p00) := by linarith
    exact mul_left_cancel₀ hq1_pos.ne' h
  have heq_p11 : q0 * p11 = 2 * q0 * p00 := by
    have h : q1 * (q0 * p11) = q1 * (2 * q0 * p00) := by linarith
    exact mul_left_cancel₀ hq1_pos.ne' h
  have heq_p10 : q0 * p10 = q1 * p00 := by
    have h : (2 * q0) * (q0 * p10) = (2 * q0) * (q1 * p00) := by linarith
    exact mul_left_cancel₀ (by linarith : 2 * q0 ≠ 0) h
  have hp11_eq : p11 = 2 * p00 := by
    have h : q0 * p11 = q0 * (2 * p00) := by linarith
    exact mul_left_cancel₀ hq0_pos.ne' h
  -- Adversary mixes strictly, so both pure actions give equal payoff.
  have hindiff : -4 * p00 - 3 * p01 + p10 + p11 = 0 := by
    have hle0 : q1 * (-4 * p00 - 3 * p01 + p10 + p11) ≤ 0 := by
      have hq1_eq : q1 = 1 - q0 := by linarith
      nlinarith [hbr0, hq1_eq]
    have hge0 : 0 ≤ q0 * (-4 * p00 - 3 * p01 + p10 + p11) := by
      have hq0_eq : q0 = 1 - q1 := by linarith
      nlinarith [hbr1, hq0_eq]
    have h1 : -4 * p00 - 3 * p01 + p10 + p11 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle0 hq1_pos
    have h2 : 0 ≤ -4 * p00 - 3 * p01 + p10 + p11 :=
      nonneg_of_mul_nonneg_right hge0 hq0_pos
    linarith
  -- Express `p00` via total probability `1` to show `p00 > 0`.
  have hp00_pos : 0 < p00 := by
    have htot : q0 * q1 = p00 * (1 + q0) := by
      calc q0 * q1 = q0 * q1 * (p00 + p01 + p10 + p11) := by rw [hpsum, mul_one]
        _ = q0 * q1 * p00 + q0 * (q1 * p01) + q1 * (q0 * p10) + q0 * q1 * p11 := by ring
        _ = q0 * q1 * p00 + q0 * (2 * q0 * p00) + q1 * (q1 * p00) + q0 * q1 * (2 * p00) := by
            rw [heq_p01, heq_p10, hp11_eq]
        _ = p00 * ((q0 + q1) ^ 2 + q0 * (q0 + q1)) := by ring
        _ = p00 * (1 + q0) := by rw [hqsum]; ring
    have hprod_pos : 0 < q0 * q1 := mul_pos hq0_pos hq1_pos
    nlinarith
  have hpoly : p00 * (3 * q0 ^ 2 + 4 * q0 - 1) = 0 := by
    have hq1_eq : q1 = 1 - q0 := by linarith
    have hcalc : -(q0 * q1 * (-4 * p00 - 3 * p01 + p10 + p11)) =
        p00 * (3 * q0 ^ 2 + 4 * q0 - 1) := by
      calc -(q0 * q1 * (-4 * p00 - 3 * p01 + p10 + p11))
          = 4 * q0 * q1 * p00 + 3 * q0 * (q1 * p01) - q1 * (q0 * p10) - q0 * q1 * p11 := by ring
        _ = 4 * q0 * q1 * p00 + 3 * q0 * (2 * q0 * p00) - q1 * (q1 * p00) -
              q0 * q1 * (2 * p00) := by
            rw [heq_p01, heq_p10, hp11_eq]
        _ = p00 * (3 * q0 ^ 2 + 4 * q0 - 1) := by rw [hq1_eq]; ring
    rw [← hcalc, hindiff, mul_zero, neg_zero]
  exact (mul_eq_zero.1 hpoly).resolve_left hp00_pos.ne'

/-- No rational number satisfies `3 * q^2 + 4 * q - 1 = 0`. -/
private theorem no_rat_root_3x2_4x_sub_1 (q : ℚ) :
    3 * (q : ℝ) ^ 2 + 4 * (q : ℝ) - 1 ≠ 0 := by
  intro h
  have hq : 3 * q ^ 2 + 4 * q - 1 = 0 := by exact_mod_cast h
  have hclear : 3 * (q.num : ℚ) ^ 2 + 4 * (q.num : ℚ) * (q.den : ℚ) - (q.den : ℚ) ^ 2 = 0 := by
    have hmul := congrArg (· * (q.den : ℚ) ^ 2) hq
    rw [zero_mul] at hmul
    have hqd : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    calc 3 * (q.num : ℚ) ^ 2 + 4 * (q.num : ℚ) * (q.den : ℚ) - (q.den : ℚ) ^ 2
        = (3 * q ^ 2 + 4 * q - 1) * (q.den : ℚ) ^ 2 := by
          rw [← hqd]; ring
      _ = 0 := hmul
  have hint : 3 * q.num ^ 2 + 4 * q.num * (q.den : ℤ) - (q.den : ℤ) ^ 2 = 0 := by
    exact_mod_cast hclear
  have hsq : (3 * q.num + 2 * (q.den : ℤ)) ^ 2 = 7 * (q.den : ℤ) ^ 2 := by linarith
  have hprime7 : Nat.Prime 7 := by decide
  have hnat : (3 * q.num + 2 * (q.den : ℤ)).natAbs ^ 2 = 7 * q.den ^ 2 := by
    have hcast : ((3 * q.num + 2 * (q.den : ℤ)).natAbs ^ 2 : ℤ) = (7 * q.den ^ 2 : ℤ) := by
      push_cast
      rw [sq_abs, hsq]
    exact_mod_cast hcast
  have h7_dvd_sq : 7 ∣ (3 * q.num + 2 * (q.den : ℤ)).natAbs ^ 2 := ⟨q.den ^ 2, hnat⟩
  have h7_dvd_lhs : 7 ∣ (3 * q.num + 2 * (q.den : ℤ)).natAbs := hprime7.dvd_of_dvd_pow h7_dvd_sq
  obtain ⟨k, hk⟩ := h7_dvd_lhs
  have h7_dvd_d2 : 7 ∣ q.den ^ 2 := ⟨k ^ 2, by
    have h1 : 7 * (7 * k ^ 2) = 7 * q.den ^ 2 := by
      calc 7 * (7 * k ^ 2) = (7 * k) ^ 2 := by ring
        _ = (3 * q.num + 2 * (q.den : ℤ)).natAbs ^ 2 := by rw [← hk]
        _ = 7 * q.den ^ 2 := hnat
    omega⟩
  have h7_dvd_d : 7 ∣ q.den := hprime7.dvd_of_dvd_pow h7_dvd_d2
  have h7_dvd_d_int : (7 : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.2 h7_dvd_d
  have h7_dvd_lhs_int : (7 : ℤ) ∣ 3 * q.num + 2 * (q.den : ℤ) :=
    Int.natCast_dvd.2 ⟨k, hk⟩
  have h7_dvd_3a : (7 : ℤ) ∣ 3 * q.num := by
    have hsub := dvd_sub h7_dvd_lhs_int (dvd_mul_of_dvd_right h7_dvd_d_int 2)
    simpa [add_sub_cancel_right] using hsub
  have h7_dvd_3a_nat : 7 ∣ 3 * q.num.natAbs := by
    have := Int.natCast_dvd.1 h7_dvd_3a
    simpa [Int.natAbs_mul] using this
  have h7_dvd_a : 7 ∣ q.num.natAbs :=
    (hprime7.dvd_mul.1 h7_dvd_3a_nat).resolve_left (by decide)
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h7_dvd_1 : 7 ∣ 1 := hcop ▸ Nat.dvd_gcd h7_dvd_a h7_dvd_d
  omega

/-- **Irrationality of exact CoE in three-player zero-sum games**: every CoE `(x_T, x_3)` of
`irrationalCoEGame` has irrational adversary probability `x_3 0`. -/
theorem irrationalCoEGame_coe_irrational {xT : (Fin 2 → Fin 2) → ℝ} {x3 : Fin 2 → ℝ}
    (hcoe : irrationalCoEGame.IsCoE xT x3) :
    Irrational (x3 0) := by
  rintro ⟨q, hq⟩
  exact no_rat_root_3x2_4x_sub_1 q (hq.symm ▸ irrationalCoEGame_coe_quadratic hcoe)

/-- Encoded `ThreePlayerZeroSumCode` instance representing `irrationalCoEGame`. -/
def irrationalCoECode : ThreePlayerZeroSumCode where
  head := { matA := [[2, 0], [2, 1]], matB := [[-4, 0], [-4, -1]] }
  extra := [{ matA := [[-1, 0], [-2, 0]], matB := [[1, 0], [0, -1]] }]

/-- `irrationalCoECode` is well-formed and admits no exact rational CoE witness. -/
theorem irrationalCoECode_no_solution :
    irrationalCoECode.WellFormed ∧
      ∀ w : List Bool, ¬ThreePlayerZeroSumCode.ThreePlayerZeroSumCoE irrationalCoECode w := by
  have hwfB : irrationalCoECode.wellFormedB = true := by decide
  refine ⟨(ThreePlayerZeroSumCode.wellFormed_iff_wellFormedB _).2 hwfB, fun w hw ↦ ?_⟩
  simp only [ThreePlayerZeroSumCode.ThreePlayerZeroSumCoE, hwfB, ↓reduceIte] at hw
  obtain ⟨_, s, _, hrat⟩ := hw
  have hcoe := hrat.2.2.2.2.2.2
  -- Transport `irrationalCoECode.toGame.IsCoE` to `irrationalCoEGame.IsCoE`.
  have hd1 : irrationalCoECode.dim1 = 2 := rfl
  have hd2 : irrationalCoECode.dim2 = 2 := rfl
  have hd3 : irrationalCoECode.dim3 = 2 := rfl
  let eB : Fin irrationalCoECode.dim3 ≃ Fin 2 := finCongr hd3
  let eA : (∀ i : Fin 2,
      threePlayerActions irrationalCoECode.dim1 irrationalCoECode.dim2 i) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun aT ↦ fun
        | ⟨0, _⟩ => Fin.cast hd1 (aT 0)
        | ⟨1, _⟩ => Fin.cast hd2 (aT 1)
      invFun := fun aT ↦ fun
        | ⟨0, _⟩ => Fin.cast hd1.symm (aT 0)
        | ⟨1, _⟩ => Fin.cast hd2.symm (aT 1)
      left_inv := fun aT ↦ by
        funext i
        match i with
        | ⟨0, _⟩ => ext; rfl
        | ⟨1, _⟩ => ext; rfl
      right_inv := fun aT ↦ by
        funext i
        match i with
        | ⟨0, _⟩ => ext; rfl
        | ⟨1, _⟩ => ext; rfl }
  let xT : (Fin 2 → Fin 2) → ℝ := fun aT ↦
    ThreePlayerZeroSumCode.teamStrategyVec s.x (eA.symm aT)
  let x3 : Fin 2 → ℝ := fun b ↦ BimatrixCode.strategyVec s.y (eB.symm b)
  have hcoe' : irrationalCoEGame.IsCoE xT x3 := by
    have heA0 : ∀ aT : Fin 2 → Fin 2, (eA.symm aT 0).1 = (aT 0).1 := fun _ ↦ rfl
    have heA1 : ∀ aT : Fin 2 → Fin 2, (eA.symm aT 1).1 = (aT 1).1 := fun _ ↦ rfl
    have heB : ∀ b : Fin 2, (eB.symm b).1 = b.1 := fun _ ↦ rfl
    have hgame : ∀ i (aT : Fin 2 → Fin 2) (b : Fin 2),
        irrationalCoECode.toGame.teamUtility i (eA.symm aT) (eB.symm b) =
          irrationalCoEGame.teamUtility i aT b := fun i aT b ↦ by
      generalize h0 : aT 0 = u
      generalize h1 : aT 1 = v
      fin_cases i
      · simp only [ThreePlayerZeroSumCode.toGame, ThreePlayerZeroSumCode.pay2,
          ThreePlayerZeroSumCode.pay3, ThreePlayerZeroSumCode.slice, heA0, heA1, heB, h0, h1]
        fin_cases u <;> fin_cases v <;> fin_cases b <;>
          simp [irrationalCoECode, irrationalCoEGame, h0, h1] <;> norm_num
      · simp only [ThreePlayerZeroSumCode.toGame, ThreePlayerZeroSumCode.pay2,
          ThreePlayerZeroSumCode.slice, heA0, heA1, heB, h0, h1]
        fin_cases u <;> fin_cases v <;> fin_cases b <;>
          simp [irrationalCoECode, irrationalCoEGame, h0, h1]
    have hadv_g : ∀ (aT : Fin 2 → Fin 2) (b : Fin 2),
        irrationalCoECode.toGame.advUtility (eA.symm aT) (eB.symm b) =
          irrationalCoEGame.advUtility aT b := fun aT b ↦ by
      generalize h0 : aT 0 = u
      generalize h1 : aT 1 = v
      simp only [ThreePlayerZeroSumCode.toGame, ThreePlayerZeroSumCode.pay3,
        ThreePlayerZeroSumCode.slice, heA0, heA1, heB, h0, h1]
      fin_cases u <;> fin_cases v <;> fin_cases b <;>
        simp [irrationalCoECode, irrationalCoEGame, h0, h1]
    rw [AdversarialTeamGame.isCoE_iff] at hcoe ⊢
    have hmix1 := isMixedStrategy_iff.1 hcoe.1
    have hmix2 := isMixedStrategy_iff.1 hcoe.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isMixedStrategy_iff]
      refine ⟨fun aT ↦ hmix1.1 (eA.symm aT), ?_⟩
      change ∑ aT : Fin 2 → Fin 2, ThreePlayerZeroSumCode.teamStrategyVec s.x (eA.symm aT) = 1
      rw [eA.symm.sum_comp]
      exact hmix1.2
    · rw [isMixedStrategy_iff]
      refine ⟨fun b ↦ hmix2.1 (eB.symm b), ?_⟩
      change ∑ b : Fin 2, BimatrixCode.strategyVec s.y (eB.symm b) = 1
      rw [eB.symm.sum_comp]
      exact hmix2.2
    · intro xn' hxn'
      let xn_c : Fin irrationalCoECode.dim3 → ℝ := fun b ↦ xn' (eB b)
      have hxn_c : IsMixedStrategy xn_c := by
        rw [isMixedStrategy_iff] at hxn' ⊢
        refine ⟨fun b ↦ hxn'.1 (eB b), ?_⟩
        change ∑ b : Fin irrationalCoECode.dim3, xn' (eB b) = 1
        rw [eB.sum_comp]
        exact hxn'.2
      have hle := hcoe.2.2.1 xn_c hxn_c
      have heq : ∀ (y : Fin irrationalCoECode.dim3 → ℝ),
          irrationalCoEGame.expectedAdvUtility xT (fun b ↦ y (eB.symm b)) =
            irrationalCoECode.toGame.expectedAdvUtility
              (ThreePlayerZeroSumCode.teamStrategyVec s.x) y := fun y ↦ by
        rw [AdversarialTeamGame.expectedAdvUtility_eq, AdversarialTeamGame.expectedAdvUtility_eq]
        rw [← eA.symm.sum_comp]
        refine Finset.sum_congr rfl fun aT _ ↦ ?_
        rw [← eB.symm.sum_comp]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hadv_g aT b]
      have h1 : (fun b ↦ xn_c (eB.symm b)) = xn' := by
        funext b; simp [xn_c]
      rw [← h1, heq xn_c]
      exact hle.trans_eq (heq (BimatrixCode.strategyVec s.y)).symm
    · rw [Fin.forall_fin_two]
      refine ⟨fun ai ai' ↦ ?_, fun ai ai' ↦ ?_⟩
      · have hle := hcoe.2.2.2 0 (Fin.cast hd1.symm ai) (Fin.cast hd1.symm ai')
        have heq_dev :
            irrationalCoEGame.teamDevGain 0 ai ai' xT x3 =
              irrationalCoECode.toGame.teamDevGain 0 (Fin.cast hd1.symm ai) (Fin.cast hd1.symm ai')
                (ThreePlayerZeroSumCode.teamStrategyVec s.x) (BimatrixCode.strategyVec s.y) := by
          rw [AdversarialTeamGame.teamDevGain_eq, AdversarialTeamGame.teamDevGain_eq,
            Finset.sum_filter, Finset.sum_filter, ← eA.symm.sum_comp]
          refine Finset.sum_congr rfl fun aT _ ↦ ?_
          have hcond : (eA.symm aT 0 = Fin.cast hd1.symm ai) ↔ aT 0 = ai := by
            simp [eA, Fin.ext_iff]
          by_cases h : aT 0 = ai
          · rw [ite_eq_left h, ite_eq_left (hcond.2 h)]
            congr 1
            have hu : Function.update (eA.symm aT) (0 : Fin 2) (Fin.cast hd1.symm ai') =
                eA.symm (Function.update aT 0 ai') := by
              funext j
              match j with
              | ⟨0, _⟩ => simp [Function.update, eA]
              | ⟨1, _⟩ => simp [Function.update, eA]
            rw [hu, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq]
            congr 1 <;>
              (rw [← eB.symm.sum_comp]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hgame])
          · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h (hcond.1 hc))]
        rw [heq_dev]
        exact hle
      · have hle := hcoe.2.2.2 1 (Fin.cast hd2.symm ai) (Fin.cast hd2.symm ai')
        have heq_dev :
            irrationalCoEGame.teamDevGain 1 ai ai' xT x3 =
              irrationalCoECode.toGame.teamDevGain 1 (Fin.cast hd2.symm ai) (Fin.cast hd2.symm ai')
                (ThreePlayerZeroSumCode.teamStrategyVec s.x) (BimatrixCode.strategyVec s.y) := by
          rw [AdversarialTeamGame.teamDevGain_eq, AdversarialTeamGame.teamDevGain_eq,
            Finset.sum_filter, Finset.sum_filter, ← eA.symm.sum_comp]
          refine Finset.sum_congr rfl fun aT _ ↦ ?_
          have hcond : (eA.symm aT 1 = Fin.cast hd2.symm ai) ↔ aT 1 = ai := by
            simp [eA, Fin.ext_iff]
          by_cases h : aT 1 = ai
          · rw [ite_eq_left h, ite_eq_left (hcond.2 h)]
            congr 1
            have hu : Function.update (eA.symm aT) (1 : Fin 2) (Fin.cast hd2.symm ai') =
                eA.symm (Function.update aT 1 ai') := by
              funext j
              match j with
              | ⟨0, _⟩ => simp [Function.update, eA]
              | ⟨1, _⟩ => simp [Function.update, eA]
            rw [hu, AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq,
              AdversarialTeamGame.expectedTeamUtilityMixedAdv_eq]
            congr 1 <;>
              (rw [← eB.symm.sum_comp]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hgame])
          · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h (hcond.1 hc))]
        rw [heq_dev]
        exact hle
  have hirr := irrationalCoEGame_coe_irrational hcoe'
  exact hirr ⟨s.y.getD 0 0, rfl⟩

/-- **Disproof of exact-rational totality (Corollary 2 formalization note)**:
`ThreePlayerZeroSumCoE` is not a total search problem over rational strategy profiles. -/
theorem not_isTotalSearch_threePlayerZeroSumCoE :
    ¬IsTotalSearch ThreePlayerZeroSumCode.ThreePlayerZeroSumCoE := by
  intro htot
  obtain ⟨w, hw⟩ := htot irrationalCoECode
  exact irrationalCoECode_no_solution.2 w hw

/-- **Disproof of exact-rational `PPAD` membership (Corollary 2 formalization note)**:
because exact rational CoE is not total on general three-player zero-sum adversarial team games,
`ThreePlayerZeroSumCoE ∉ PPAD encThreePlayerZeroSum`. -/
theorem threePlayerZeroSumCoE_notMem_PPAD :
    ThreePlayerZeroSumCode.ThreePlayerZeroSumCoE ∉ PPAD encThreePlayerZeroSum := by
  intro hppad
  have htfnp := PPAD_subset_TFNP hppad
  exact not_isTotalSearch_threePlayerZeroSumCoE (mem_TFNP.1 htfnp).2

end Papers.arxiv_2512_18989
