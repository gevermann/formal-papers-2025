module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import CslibFrontier.Foundations.Data.Nat.BinarySize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Arctic Auctions and Rational Convex Programs

Defines the Arctic Auction model (Definition 1, `def.arctic`), maximum bang per buck
(Definition 2, `def.bpb`), the Chen–Ye / Eisenberg–Gale-type convex program `(1)` (`eq.arctic`)
and its KKT conditions, rational-parameter Arctic Auctions (Note 1, `note: rational`), and
binary bit-size / Rational Convex Program definitions (Definition 3, `def.RCP`), directly
building on `Cslib.GameTheory.Market.LinearFisherMarket` and `Nat.size`.

## Main definitions

* `Papers.«arxiv-2511.21637».ArcticAuction`: Arctic Auction market on buyers `B` and unit-supply
  divisible goods `G`, with canonical embedding `toLinearFisherMarket`.
* `Papers.«arxiv-2511.21637».ArcticAuction.IsEquilibrium`: Arctic Auction competitive equilibrium
  (utility-maximizing bundles with returned money, market clearing, positive prices).
* `Papers.«arxiv-2511.21637».ArcticAuction.mbpb`, `ArcticAuction.IsMbpbGood`: maximum bang per
  buck `α_i = max_j (u_{ij} / p_j)` and mbpb goods.
* `Papers.«arxiv-2511.21637».ArcticAuction.convexObjective`,
  `ArcticAuction.IsPositiveUtilityPrimal`, `ArcticAuction.IsArcticKKT`: convex program `(1)` and
  its eight KKT conditions.
* `Papers.«arxiv-2511.21637».RatArcticAuction`, `ratBitSize`, `IsRationalConvexProgram`:
  rational-parameter model and Rational Convex Program (RCP) definition.

## References

* V. V. Vazirani, *Arctic Auctions, Linear Fisher Markets, and Rational Convex Programs*,
  arXiv:2511.21637.
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Finset

/-- An **Arctic Auction** (Definition 1, `def.arctic`, Klemperer) on buyer set `B` and divisible
good set `G` (one unit of each good w.l.o.g.): each buyer `i : B` has money `budget i ≥ 0` and
linear marginal utilities `utility i g ≥ 0` giving the upper bound on the price at which buyer `i`
is willing to buy good `g`. -/
@[ext]
structure ArcticAuction (B G : Type*) where
  /-- Initial money `m_i` of buyer `i`. -/
  budget : B → ℝ
  /-- Marginal utility `u_{ij}` of buyer `i` for one unit of good `j`. -/
  utility : B → G → ℝ
  /-- Buyer budgets are nonnegative. -/
  budget_nonneg : ∀ i : B, 0 ≤ budget i
  /-- Buyer utilities are nonnegative. -/
  utility_nonneg : ∀ (i : B) (g : G), 0 ≤ utility i g

namespace ArcticAuction

variable {B G : Type*}

/-- Canonical unit-supply `LinearFisherMarket` underlying an `ArcticAuction`. -/
def toLinearFisherMarket (M : ArcticAuction B G) : LinearFisherMarket B G :=
  LinearFisherMarket.unitSupply M.budget M.utility M.budget_nonneg M.utility_nonneg

@[simp]
theorem toLinearFisherMarket_budget (M : ArcticAuction B G) :
    M.toLinearFisherMarket.budget = M.budget :=
  LinearFisherMarket.unitSupply_budget _ _ _ _

@[simp]
theorem toLinearFisherMarket_supply (M : ArcticAuction B G) (g : G) :
    M.toLinearFisherMarket.supply g = 1 :=
  LinearFisherMarket.unitSupply_supply _ _ _ _ g

@[simp]
theorem toLinearFisherMarket_utility (M : ArcticAuction B G) :
    M.toLinearFisherMarket.utility = M.utility :=
  LinearFisherMarket.unitSupply_utility _ _ _ _

/-- Standard non-degeneracy assumptions of Definition 1 (`def.arctic`): every buyer has strictly
positive money and positive utility for some good, and every good is desired by some buyer. -/
structure IsNonDegenerate (M : ArcticAuction B G) : Prop where
  /-- Every buyer has strictly positive budget `m_i > 0`. -/
  budget_pos : ∀ i : B, 0 < M.budget i
  /-- Every buyer has positive utility for some good. -/
  buyer_nonsatiated : ∀ i : B, ∃ g : G, 0 < M.utility i g
  /-- Every good is desired by some buyer. -/
  good_desired : ∀ g : G, ∃ i : B, 0 < M.utility i g

theorem IsNonDegenerate.toLinearFisherMarket {M : ArcticAuction B G} (hnd : M.IsNonDegenerate) :
    M.toLinearFisherMarket.IsNonDegenerate where
  budget_pos i := by simpa only [toLinearFisherMarket_budget] using hnd.budget_pos i
  supply_pos g := by simpa only [toLinearFisherMarket_supply] using zero_lt_one
  buyer_nonsatiated i := by simpa only [toLinearFisherMarket_utility] using hnd.buyer_nonsatiated i
  good_desired g := by simpa only [toLinearFisherMarket_utility] using hnd.good_desired g

/-- Linear utility from goods alone: `w_i(x_i) = ∑ j ∈ G, u_{ij} x_{ij}`, reusing
`Cslib.GameTheory.Market.LinearFisherMarket.buyerUtility`. -/
def goodsUtility [Fintype G] (M : ArcticAuction B G) (x : B → G → ℝ) (i : B) : ℝ :=
  M.toLinearFisherMarket.buyerUtility x i

theorem goodsUtility_eq_sum [Fintype G] (M : ArcticAuction B G) (x : B → G → ℝ) (i : B) :
    M.goodsUtility x i = ∑ j : G, M.utility i j * x i j := by
  simp [goodsUtility, LinearFisherMarket.buyerUtility_eq, linearUtility_eq_sum]

theorem goodsUtility_nonneg [Fintype G] (M : ArcticAuction B G) {x : B → G → ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (i : B) : 0 ≤ M.goodsUtility x i := by
  rw [goodsUtility_eq_sum]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (M.utility_nonneg i j) (hx i j)

/-- Total utility of buyer `i` from good bundle `x_i` and returned money `s_i`:
`u_i(x, s_i) = w_i(x_i) + s_i` (Definition 1). -/
def totalUtility [Fintype G] (M : ArcticAuction B G) (x : B → G → ℝ) (s : B → ℝ) (i : B) : ℝ :=
  M.goodsUtility x i + s i

theorem totalUtility_eq_add [Fintype G] (M : ArcticAuction B G) (x : B → G → ℝ) (s : B → ℝ)
    (i : B) : M.totalUtility x s i = M.goodsUtility x i + s i := by rfl

theorem totalUtility_eq_sum [Fintype G] (M : ArcticAuction B G) (x : B → G → ℝ) (s : B → ℝ)
    (i : B) : M.totalUtility x s i = (∑ j : G, M.utility i j * x i j) + s i := by
  rw [totalUtility, goodsUtility_eq_sum]

/-- Worth (expenditure plus returned money) of buyer `i`'s bundle at prices `p`:
`∑ j ∈ G, p_j x_{ij} + s_i` (Definition 1). -/
def bundleWorth [Fintype G] (p : G → ℝ) (x_i : G → ℝ) (s_i : ℝ) : ℝ :=
  expenditure p x_i + s_i

theorem bundleWorth_eq_add [Fintype G] (p : G → ℝ) (x_i : G → ℝ) (s_i : ℝ) :
    bundleWorth p x_i s_i = expenditure p x_i + s_i := by rfl

theorem bundleWorth_eq_sum [Fintype G] (p : G → ℝ) (x_i : G → ℝ) (s_i : ℝ) :
    bundleWorth p x_i s_i = (∑ j : G, p j * x_i j) + s_i := by
  rw [bundleWorth, expenditure_eq_sum]

/-- Budget feasibility of a single buyer's bundle `(b, r)` at prices `p` and budget `m`:
nonnegative goods `b`, nonnegative returned money `r`, and total worth `≤ m`. -/
@[expose] def IsBuyerBudgetFeasible [Fintype G] (p : G → ℝ) (m : ℝ) (b : G → ℝ) (r : ℝ) : Prop :=
  (∀ j : G, 0 ≤ b j) ∧ 0 ≤ r ∧ bundleWorth p b r ≤ m

/-- Buyer `i`'s bundle `(x_i, s_i)` is utility-maximizing at prices `p` among all budget-feasible
bundles `(b, r)` with `b ≥ 0`, `r ≥ 0`, and `∑ j, p_j b_j + r ≤ m_i`. -/
@[expose] def IsUtilityMaximizing [Fintype G] (M : ArcticAuction B G) (p : G → ℝ) (i : B)
    (x_i : G → ℝ) (s_i : ℝ) : Prop :=
  IsBuyerBudgetFeasible p (M.budget i) x_i s_i ∧
    ∀ (b : G → ℝ) (r : ℝ), IsBuyerBudgetFeasible p (M.budget i) b r →
      linearUtility (M.utility i) b + r ≤ linearUtility (M.utility i) x_i + s_i

/-- **Arctic Auction Equilibrium** (Definition 1, `def.arctic`): positive prices `p`, nonnegative
allocation `x` and returned money `s` such that (1) every buyer gets a utility-maximizing bundle,
and (2) the market clears (every good is completely sold, `∑ i, x_{ij} = 1`, and every buyer's
money is either spent or returned, `∑ j, p_j x_{ij} + s_i = m_i`). -/
structure IsEquilibrium [Fintype B] [Fintype G] (M : ArcticAuction B G)
    (x : B → G → ℝ) (s : B → ℝ) (p : G → ℝ) : Prop where
  /-- All equilibrium prices are strictly positive. -/
  price_pos : ∀ j : G, 0 < p j
  /-- Each buyer receives a utility-maximizing bundle. -/
  buyer_opt : ∀ i : B, M.IsUtilityMaximizing p i (x i) (s i)
  /-- Every unit-supply good is completely sold. -/
  goods_clear : ∀ j : G, ∑ i : B, x i j = 1
  /-- Every buyer's money is completely spent on goods or returned. -/
  money_clear : ∀ i : B, bundleWorth p (x i) (s i) = M.budget i

/-- Bang-per-buck `u_{ij} / p_j` of buyer `i` for good `j`, reusing
`Cslib.GameTheory.Market.LinearFisherMarket.bangPerBuck`. -/
noncomputable def bangPerBuck (M : ArcticAuction B G) (p : G → ℝ) (i : B) (j : G) : ℝ :=
  M.toLinearFisherMarket.bangPerBuck p i j

theorem bangPerBuck_eq (M : ArcticAuction B G) (p : G → ℝ) (i : B) (j : G) :
    M.bangPerBuck p i j = M.utility i j / p j := by
  simpa only [bangPerBuck, toLinearFisherMarket_utility] using
    LinearFisherMarket.bangPerBuck_eq M.toLinearFisherMarket p i j

/-- **Maximum bang per buck** (`mbpb`, Definition 2, `def.bpb`) of buyer `i` at prices `p`:
`α_i = max_{j ∈ G} (u_{ij} / p_j)` (`0` if `G` is empty). -/
noncomputable def mbpb [Fintype G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) : ℝ :=
  if hG : (Finset.univ : Finset G).Nonempty then
    Finset.univ.sup' hG (fun j => M.bangPerBuck p i j)
  else 0

theorem mbpb_of_nonempty [Fintype G] [Nonempty G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) :
    M.mbpb p i = Finset.univ.sup' Finset.univ_nonempty (fun j => M.bangPerBuck p i j) := by
  simp [mbpb]

theorem bangPerBuck_le_mbpb [Fintype G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) (j : G) :
    M.bangPerBuck p i j ≤ M.mbpb p i := by
  have hG : (Finset.univ : Finset G).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [mbpb, dite_eq_left hG]
  exact Finset.le_sup' (fun k => M.bangPerBuck p i k) (Finset.mem_univ j)

theorem exists_mbpb_good [Fintype G] [Nonempty G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) :
    ∃ j : G, M.bangPerBuck p i j = M.mbpb p i := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty)
      (fun k => M.bangPerBuck p i k)
  exact ⟨j, by rw [mbpb_of_nonempty, hj]⟩

theorem mbpb_pos [Fintype G] (M : ArcticAuction B G) {p : G → ℝ} (hp : ∀ j, 0 < p j) {i : B}
    (hns : ∃ j : G, 0 < M.utility i j) : 0 < M.mbpb p i := by
  obtain ⟨j, hj⟩ := hns
  have hle := M.bangPerBuck_le_mbpb p i j
  rw [M.bangPerBuck_eq] at hle
  exact (div_pos hj (hp j)).trans_le hle

theorem mbpb_le_of_forall [Fintype G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) {c : ℝ}
    (hc0 : 0 ≤ c) (h : ∀ j : G, M.bangPerBuck p i j ≤ c) : M.mbpb p i ≤ c := by
  by_cases hG : (Finset.univ : Finset G).Nonempty
  · rw [mbpb, dite_eq_left hG]
    exact Finset.sup'_le hG _ fun j _ => h j
  · rw [mbpb, dite_eq_right hG]
    exact hc0

/-- Good `j` is a **maximum bang per buck (mbpb) good** for buyer `i` at prices `p`
(Definition 2, `def.bpb`). -/
@[expose] def IsMbpbGood [Fintype G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) (j : G) : Prop :=
  M.bangPerBuck p i j = M.mbpb p i

theorem isMbpbGood_iff [Fintype G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) (j : G) :
    M.IsMbpbGood p i j ↔ M.bangPerBuck p i j = M.mbpb p i := Iff.rfl

theorem isMbpbGood_iff_forall_le [Fintype G] (M : ArcticAuction B G) (p : G → ℝ) (i : B) (j : G) :
    M.IsMbpbGood p i j ↔ ∀ k : G, M.bangPerBuck p i k ≤ M.bangPerBuck p i j := by
  have hG : (Finset.univ : Finset G).Nonempty := ⟨j, Finset.mem_univ j⟩
  constructor
  · intro h k
    rw [h]
    exact M.bangPerBuck_le_mbpb p i k
  · intro h
    apply le_antisymm (M.bangPerBuck_le_mbpb p i j)
    simpa [mbpb, hG] using Finset.sup'_le hG (fun k => M.bangPerBuck p i k) (fun k _ => h k)

/-- The three equilibrium conditions of **Lemma 1** (`lem.facts`). -/
@[expose] def SatisfiesEquilibriumFacts [Fintype G] (M : ArcticAuction B G)
    (x : B → G → ℝ) (s : B → ℝ) (p : G → ℝ) : Prop :=
  (∀ i j, 0 < x i j → M.IsMbpbGood p i j ∧ p j ≤ M.utility i j ∧ 1 ≤ M.mbpb p i) ∧
  (∀ i, 0 < s i → (∃ j, 0 < x i j) →
    M.mbpb p i = 1 ∧ ∀ j, 0 < x i j → p j = M.utility i j) ∧
  (∀ i, (∀ j, x i j = 0) → (∀ j, M.utility i j ≤ p j) ∧ M.mbpb p i ≤ 1)

/-- Objective function of convex program `(1)` (`eq.arctic`, Chen et al.):
`∑ i ∈ B, m_i * log (w_i(x_i) + s_i) - ∑ i ∈ B, s_i`. -/
noncomputable def convexObjective [Fintype B] [Fintype G] (M : ArcticAuction B G)
    (x : B → G → ℝ) (s : B → ℝ) : ℝ :=
  (∑ i : B, M.budget i * Real.log (M.totalUtility x s i)) - ∑ i : B, s i

theorem convexObjective_eq [Fintype B] [Fintype G] (M : ArcticAuction B G)
    (x : B → G → ℝ) (s : B → ℝ) :
    M.convexObjective x s =
      (∑ i : B, M.budget i * Real.log (M.totalUtility x s i)) - ∑ i : B, s i := by rfl

/-- Primal feasibility for convex program `(1)` (`eq.arctic`): `x_{ij} ≥ 0`, `s_i ≥ 0`, and
`∑ i, x_{ij} ≤ 1` for all `j ∈ G` (with `s = ∑ i, s_i`). -/
@[expose] def IsPrimalFeasible [Fintype B] (x : B → G → ℝ) (s : B → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, 0 ≤ s i) ∧ ∀ j : G, ∑ i : B, x i j ≤ 1

/-- Effective positive-utility primal feasible domain for convex program `(1)` (`eq.arctic`), where
`w_i(x_i) + s_i > 0` for every buyer `i`. -/
@[expose] def IsPositiveUtilityPrimal [Fintype B] [Fintype G] (M : ArcticAuction B G)
    (x : B → G → ℝ) (s : B → ℝ) : Prop :=
  IsPrimalFeasible x s ∧ ∀ i : B, 0 < M.totalUtility x s i

/-- **KKT conditions `(1)`–`(8)`** for convex program `(1)` (`eq.arctic`) with primal variables
`(x, s)` (`s_tot = ∑ i, s i`) and dual variables `(p, lam)`. Note that conditions `(5)` and `(6)`
are stated in the division-safe equivalent form `m_i u_{ij} ≤ p_j (w_i(x_i) + s_i)` (which equals
`u_{ij} / p_j ≤ (w_i(x_i) + s_i) / m_i` whenever `p_j > 0` and `m_i > 0`). -/
structure IsArcticKKT [Fintype B] [Fintype G] (M : ArcticAuction B G)
    (x : B → G → ℝ) (s : B → ℝ) (p : G → ℝ) (lam : ℝ) : Prop where
  /-- Primal feasibility and strictly positive buyer utility `w_i(x_i) + s_i > 0`. -/
  primal : M.IsPositiveUtilityPrimal x s
  /-- KKT (1): `p_j ≥ 0`. -/
  price_nonneg : ∀ j : G, 0 ≤ p j
  /-- KKT (2): `p_j > 0 → ∑ i, x_{ij} = 1`. -/
  price_slackness : ∀ j : G, 0 < p j → ∑ i : B, x i j = 1
  /-- KKT (3): `1 - λ ≥ 0`. -/
  lam_le_one : lam ≤ 1
  /-- KKT (4): `s > 0 → λ = 1`, where `s = ∑ i, s_i`. -/
  sum_s_slackness : 0 < ∑ i : B, s i → lam = 1
  /-- KKT (5): `m_i u_{ij} ≤ p_j (w_i(x_i) + s_i)` (equivalently `u_{ij}/p_j ≤ (w_i+s_i)/m_i`). -/
  stationarity_x : ∀ i j, M.budget i * M.utility i j ≤ p j * M.totalUtility x s i
  /-- KKT (6): `x_{ij} > 0 → m_i u_{ij} = p_j (w_i(x_i) + s_i)`. -/
  slackness_x : ∀ i j, 0 < x i j → M.budget i * M.utility i j = p j * M.totalUtility x s i
  /-- KKT (7): `λ ≥ m_i / (w_i(x_i) + s_i)`. -/
  stationarity_s : ∀ i : B, M.budget i / M.totalUtility x s i ≤ lam
  /-- KKT (8): `s_i > 0 → λ = m_i / (w_i(x_i) + s_i)`. -/
  slackness_s : ∀ i : B, 0 < s i → lam = M.budget i / M.totalUtility x s i

end ArcticAuction

/-! ### Rational parameters and Rational Convex Programs (Note 1 and Definition 3) -/

/-- Binary bit-length of a rational number `q : ℚ`, measured as `|num(q)|.size + den(q).size`. -/
def ratBitSize (q : ℚ) : ℕ :=
  q.num.natAbs.size + q.den.size

theorem ratBitSize_eq (q : ℚ) : ratBitSize q = q.num.natAbs.size + q.den.size := by rfl

theorem ratBitSize_one : ratBitSize 1 = 2 := by decide

theorem ratBitSize_pos (q : ℚ) : 0 < ratBitSize q := by
  unfold ratBitSize
  have hden : 0 < q.den.size := Nat.size_pos.mpr q.pos
  omega

theorem ratBitSize_inv {q : ℚ} (hq : q ≠ 0) : ratBitSize q⁻¹ = ratBitSize q := by
  unfold ratBitSize
  have hprodQ : ((q⁻¹).num : ℚ) * (q.num : ℚ) = ((q⁻¹).den : ℚ) * (q.den : ℚ) := by
    calc ((q⁻¹).num : ℚ) * (q.num : ℚ)
        = (q⁻¹ * (q⁻¹).den) * (q * q.den) := by rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
      _ = (q⁻¹ * q) * (((q⁻¹).den : ℚ) * (q.den : ℚ)) := by ring
      _ = ((q⁻¹).den : ℚ) * (q.den : ℚ) := by rw [inv_mul_cancel₀ hq, one_mul]
  have hprodZ : (q⁻¹).num * q.num = ((q⁻¹).den : ℤ) * (q.den : ℤ) := by exact_mod_cast hprodQ
  have hnat : (q⁻¹).num.natAbs * q.num.natAbs = (q⁻¹).den * q.den := by
    have := congrArg Int.natAbs hprodZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hnum_dvd : (q⁻¹).num.natAbs ∣ q.den :=
    (q⁻¹).reduced.dvd_of_dvd_mul_left ⟨q.num.natAbs, hnat.symm⟩
  have hden_dvd : q.den ∣ (q⁻¹).num.natAbs :=
    q.reduced.symm.dvd_of_dvd_mul_right ⟨(q⁻¹).den, by nlinarith⟩
  have hnum_eq : (q⁻¹).num.natAbs = q.den := Nat.dvd_antisymm hnum_dvd hden_dvd
  have hden_eq : (q⁻¹).den = q.num.natAbs := by
    have hqden : q.den ≠ 0 := q.den_nz
    rw [hnum_eq] at hnat
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hqden) (by nlinarith)
  rw [hnum_eq, hden_eq, add_comm]

theorem ratBitSize_div_le (a b : ℤ) (hb : b ≠ 0) :
    ratBitSize ((a : ℚ) / (b : ℚ)) ≤ a.natAbs.size + b.natAbs.size := by
  unfold ratBitSize
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hnat : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
    have hqQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      calc (q.num : ℚ) * (b : ℚ)
          = (q * q.den) * (b : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (q * (b : ℚ)) * (q.den : ℚ) := by ring
        _ = (a : ℚ) * (q.den : ℚ) := by
            rw [show q * (b : ℚ) = (a : ℚ) from div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hb)]
    have hqZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hqQ
    have := congrArg Int.natAbs hqZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have h1 : q.num.natAbs ≤ a.natAbs := by
    rcases eq_or_ne a.natAbs 0 with ha | ha
    · have ha0 : a = 0 := Int.natAbs_eq_zero.mp ha
      have hq0 : q = 0 := by simp [q, ha0]
      simp [hq0]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero ha)
        (q.reduced.dvd_of_dvd_mul_right ⟨b.natAbs, hnat.symm⟩)
  have h2 : q.den ≤ b.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hb)
      (q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by nlinarith⟩)
  exact Nat.add_le_add (Nat.size_le_size h1) (Nat.size_le_size h2)

/-- An Arctic Auction with nonnegative rational parameters `m_i, u_{ij} ∈ ℚ₊`
(Note 1, `note: rational`). -/
@[ext]
structure RatArcticAuction (B G : Type*) where
  /-- Rational buyer budgets `m_i ∈ ℚ₊`. -/
  budget : B → ℚ
  /-- Rational buyer utilities `u_{ij} ∈ ℚ₊`. -/
  utility : B → G → ℚ
  /-- Budgets are nonnegative. -/
  budget_nonneg : ∀ i : B, 0 ≤ budget i
  /-- Utilities are nonnegative. -/
  utility_nonneg : ∀ (i : B) (g : G), 0 ≤ utility i g

namespace RatArcticAuction

variable {B G : Type*}

/-- Embed a rational-parameter Arctic Auction into `ArcticAuction B G` over `ℝ`. -/
def toArcticAuction (M : RatArcticAuction B G) : ArcticAuction B G where
  budget i := (M.budget i : ℝ)
  utility i j := (M.utility i j : ℝ)
  budget_nonneg i := Rat.cast_nonneg.mpr (M.budget_nonneg i)
  utility_nonneg i j := Rat.cast_nonneg.mpr (M.utility_nonneg i j)

@[simp]
theorem toArcticAuction_budget (M : RatArcticAuction B G) (i : B) :
    M.toArcticAuction.budget i = (M.budget i : ℝ) := by rfl

@[simp]
theorem toArcticAuction_utility (M : RatArcticAuction B G) (i : B) (j : G) :
    M.toArcticAuction.utility i j = (M.utility i j : ℝ) := by rfl

/-- Total binary encoding length of all parameters `(m_i, u_{ij})` of a rational Arctic Auction. -/
def inputBitSize [Fintype B] [Fintype G] (M : RatArcticAuction B G) : ℕ :=
  (∑ i : B, ratBitSize (M.budget i)) + ∑ i : B, ∑ j : G, ratBitSize (M.utility i j)

theorem inputBitSize_eq [Fintype B] [Fintype G] (M : RatArcticAuction B G) :
    M.inputBitSize =
      (∑ i : B, ratBitSize (M.budget i)) + ∑ i : B, ∑ j : G, ratBitSize (M.utility i j) := by rfl

theorem card_buyers_le_inputBitSize [Fintype B] [Fintype G] (M : RatArcticAuction B G) :
    Fintype.card B ≤ M.inputBitSize := by
  unfold inputBitSize
  have h1 : Fintype.card B ≤ ∑ i : B, ratBitSize (M.budget i) := by
    calc Fintype.card B = ∑ _i : B, 1 := by simp
      _ ≤ ∑ i : B, ratBitSize (M.budget i) := Finset.sum_le_sum fun i _ => ratBitSize_pos _
  omega

theorem card_pairs_le_inputBitSize [Fintype B] [Fintype G] (M : RatArcticAuction B G) :
    Fintype.card B * Fintype.card G ≤ M.inputBitSize := by
  unfold inputBitSize
  have h2 : Fintype.card B * Fintype.card G ≤
      ∑ i : B, ∑ j : G, ratBitSize (M.utility i j) := by
    calc Fintype.card B * Fintype.card G
        = ∑ _i : B, ∑ _j : G, 1 := by simp
      _ ≤ ∑ i : B, ∑ j : G, ratBitSize (M.utility i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ratBitSize_pos _
  omega

end RatArcticAuction

/-- **Rational Convex Program (RCP)** (Definition 3, `def.RCP`, Vazirani): a family of convex
programs parameterized by rational inputs `Inst` (with encoding length `inputSize : Inst → ℕ`)
and real decision variables `Var inst` (with rational-real embedding `embed : RatVar inst →
Var inst` and rational encoding length `ratSize : RatVar inst → ℕ`) is an RCP if there exists a
polynomial bound `C * (L + 1) ^ d` such that whenever an instance admits a finite optimal
solution, it admits a rational optimal solution whose encoding length is at most
`C * (inputSize inst + 1) ^ d`. -/
@[expose] def IsRationalConvexProgram {Inst : Type*}
    (inputSize : Inst → ℕ)
    (Var RatVar : Inst → Type*)
    (embed : ∀ inst, RatVar inst → Var inst)
    (ratSize : ∀ inst, RatVar inst → ℕ)
    (IsOptimal : ∀ inst, Var inst → Prop) : Prop :=
  ∃ C d : ℕ, ∀ inst : Inst,
    (∃ v : Var inst, IsOptimal inst v) →
      ∃ r : RatVar inst, IsOptimal inst (embed inst r) ∧
        ratSize inst r ≤ C * (inputSize inst + 1) ^ d

end Papers.arxiv_2511_21637
