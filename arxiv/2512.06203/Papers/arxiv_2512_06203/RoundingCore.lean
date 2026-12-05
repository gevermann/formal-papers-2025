module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Tranquilli, Naman Gupta, "Formal
   State-Machine Models for Uniswap v3 Concentrated-Liquidity AMMs: Priced Timed Automata,
   Finite-State Transducers, and Provable Rounding Bounds", arXiv:2512.06203,
   https://arxiv.org/abs/2512.06203. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Execution
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized Constant-Product Rounding Core and Virtual-Reserve Instantiation

This module formalizes Section 4 of Tranquilli and Gupta (`arXiv:2512.06203`):

- The single-tick discretized swap rules `swapX` ($X' = X + \delta$, $Y' = \lfloor XY / X' \rfloor$)
  and symmetric `swapY` ($Y' = Y + \delta$, $X' = \lfloor XY / Y' \rfloor$), together with exact
  equivalence to real-valued floor division `⌊(K : ℝ) / X'⌋₊` whenever the denominator is positive.
- **Lemma 1** (`lem:single-swap-bound`, `main.tex:241-256`): `single_swap_bound` (and real-floor
  form `single_swap_bound_real`, symmetric token-`B` form `single_swap_y_bound`, and exact
  sharpness witness).
- **Remark 1** (Multiple Swaps, `main.tex:287-297`): `multi_swap_product_lower_bound` and
  `multi_swap_bounded_deviation`.
- **Definition 4** (`def:rounding-core`, `main.tex:299-306`): `DiscretizedConstantProductCore` and
  its `Cslib.LTS` semantics (`toLTS`, plus bidirectional variant `BidirectionalRoundingCore`).
- **Theorem 1** (`thm:rounding-core-epsilon`, `main.tex:308-315`): `rounding_core_epsilon_slack`
  and its bidirectional generalization `BidirectionalRoundingCore.epsilon_slack`.
- **Section 4.4** (`main.tex:370-385`): continuous virtual reserves `contVirtualReserveX` /
  `contVirtualReserveY` ($X^* Y^* = L^2$), Q64.96 fixed-point discrete virtual reserves
  `discVirtualReserveX` / `discVirtualReserveY`, uniform reserve bounds, and instantiation of
  Lemma 1 and Theorem 1 on virtual reserves.
-/

public section

namespace Papers.arxiv_2512_06203

/-- Discretized fee-free token-`A` swap rule (`main.tex:228-232`):
`X' = X + δ`, `Y' = ⌊(X * Y) / X'⌋`. -/
def swapX (X Y δ : ℕ) : ℕ × ℕ :=
  (X + δ, (X * Y) / (X + δ))

/-- Symmetric discretized fee-free token-`B` swap rule (`main.tex:345`, `main.tex:648`):
`Y' = Y + δ`, `X' = ⌊(X * Y) / Y'⌋`. -/
def swapY (X Y δ : ℕ) : ℕ × ℕ :=
  ((X * Y) / (Y + δ), Y + δ)

/-- First coordinate of `swapX`. -/
@[simp]
theorem swapX_fst (X Y δ : ℕ) : (swapX X Y δ).1 = X + δ := by
  rfl

/-- Second coordinate of `swapX`. -/
@[simp]
theorem swapX_snd (X Y δ : ℕ) : (swapX X Y δ).2 = (X * Y) / (X + δ) := by
  rfl

/-- First coordinate of `swapY`. -/
@[simp]
theorem swapY_fst (X Y δ : ℕ) : (swapY X Y δ).1 = (X * Y) / (Y + δ) := by
  rfl

/-- Second coordinate of `swapY`. -/
@[simp]
theorem swapY_snd (X Y δ : ℕ) : (swapY X Y δ).2 = Y + δ := by
  rfl

/-- Natural-number division matches the real-valued floor `⌊(K : ℝ) / (d : ℝ)⌋₊` whenever
`0 < d`. -/
theorem nat_div_eq_floor_real {K d : ℕ} (hd : 0 < d) :
    K / d = ⌊(K : ℝ) / (d : ℝ)⌋₊ := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  symm
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg K) hd'.le)]
  constructor
  · rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self K d
  · rw [div_lt_iff₀ hd']
    have hlt : K < (K / d + 1) * d := by
      have hdiv := Nat.div_add_mod K d
      have hmod := Nat.mod_lt K hd
      nlinarith
    exact_mod_cast hlt

/-- The discretized `swapX` output reserve equals `⌊K / X'⌋₊` in `ℝ` for every `0 < X + δ`. -/
theorem swapX_snd_eq_floor {X Y δ : ℕ} (hpos : 0 < X + δ) :
    (swapX X Y δ).2 = ⌊((X * Y : ℕ) : ℝ) / ((X + δ : ℕ) : ℝ)⌋₊ :=
  nat_div_eq_floor_real hpos

/-- The discretized `swapY` output reserve equals `⌊K / Y'⌋₊` in `ℝ` for every `0 < Y + δ`. -/
theorem swapY_fst_eq_floor {X Y δ : ℕ} (hpos : 0 < Y + δ) :
    (swapY X Y δ).1 = ⌊((X * Y : ℕ) : ℝ) / ((Y + δ : ℕ) : ℝ)⌋₊ :=
  nat_div_eq_floor_real hpos

/-- A token-`A` swap never increases the counter-reserve `Y`: `Y' ≤ Y`. -/
theorem swapX_snd_le (X Y δ : ℕ) : (swapX X Y δ).2 ≤ Y := by
  simp only [swapX_snd]
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  · calc (X * Y) / (X + δ) ≤ (X * Y) / X :=
          Nat.div_le_div_left (Nat.le_add_right X δ) hX
      _ = Y := Nat.mul_div_cancel_left Y hX

/-- A token-`B` swap never increases the counter-reserve `X`: `X' ≤ X`. -/
theorem swapY_fst_le (X Y δ : ℕ) : (swapY X Y δ).1 ≤ X := by
  simp only [swapY_fst]
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  · calc (X * Y) / (Y + δ) ≤ (X * Y) / Y :=
          Nat.div_le_div_left (Nat.le_add_right Y δ) hY
      _ = X := Nat.mul_div_cancel X hY

/-- Core Euclidean-division bound for constant-product flooring: for `K = X * Y` and `X' = X + δ`,
`(K : ℤ) - X' ≤ X' * (K / X') ≤ K`. -/
private lemma mul_div_bounds_int (X Y δ : ℕ) :
    ((X * Y : ℕ) : ℤ) - ((X + δ : ℕ) : ℤ) ≤
      (((X + δ) * ((X * Y) / (X + δ)) : ℕ) : ℤ) ∧
    (((X + δ) * ((X * Y) / (X + δ)) : ℕ) : ℤ) ≤ ((X * Y : ℕ) : ℤ) := by
  set X' := X + δ
  set K := X * Y
  rcases Nat.eq_zero_or_pos X' with h0 | hpos
  · have hX : X = 0 := by omega
    have hK : K = 0 := by simp [K, hX]
    simp [h0, hK]
  · have hdiv : X' * (K / X') + K % X' = K := Nat.div_add_mod K X'
    have hmod : K % X' < X' := Nat.mod_lt K hpos
    have h1 : X' * (K / X') ≤ K := by omega
    have h2 : K < X' * (K / X') + X' := by omega
    constructor <;> omega

/-- **Lemma 1 (Single-Swap Constant-Product Bound, `lem:single-swap-bound`, `main.tex:241-256`)**:
For `(X, Y) ∈ ℕ²` with `K = X * Y` and `δ ∈ ℕ`, under `X' = X + δ` and `Y' = ⌊K / X'⌋`, the new
product `K' = X' * Y'` satisfies `K - X' ≤ K' ≤ K` (in `ℤ`, avoiding truncated subtraction) and
`|K' - K| ≤ X + δ`. -/
theorem single_swap_bound (X Y δ : ℕ) :
    let X' := (swapX X Y δ).1
    let Y' := (swapX X Y δ).2
    let K := X * Y
    let K' := X' * Y'
    ((K : ℤ) - (X' : ℤ) ≤ (K' : ℤ) ∧ (K' : ℤ) ≤ (K : ℤ)) ∧
    |(K' : ℤ) - (K : ℤ)| ≤ (X + δ : ℤ) := by
  have ⟨hlo, hhi⟩ := mul_div_bounds_int X Y δ
  simp only [swapX_fst, swapX_snd]
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  rw [abs_le]
  have hcast : ((X + δ : ℕ) : ℤ) = (X : ℤ) + (δ : ℤ) := Nat.cast_add X δ
  constructor <;> linarith

/-- Strict lower bound in the proof of Lemma 1 (`main.tex:275`): when `0 < X + δ`,
`K - X' < K' ≤ K`. -/
theorem single_swap_strict_lower {X Y δ : ℕ} (hpos : 0 < X + δ) :
    ((X * Y : ℕ) : ℤ) - ((X + δ : ℕ) : ℤ) <
      (((swapX X Y δ).1 * (swapX X Y δ).2 : ℕ) : ℤ) := by
  simp only [swapX_fst, swapX_snd]
  have hdiv : (X + δ) * ((X * Y) / (X + δ)) + (X * Y) % (X + δ) = X * Y :=
    Nat.div_add_mod (X * Y) (X + δ)
  have hmod : (X * Y) % (X + δ) < X + δ := Nat.mod_lt (X * Y) hpos
  omega

/-- Real-valued floor statement of Lemma 1 (`lem:single-swap-bound`, `main.tex:241-283`), directly
expressing `Y' = ⌊(X * Y : ℝ) / (X + δ : ℝ)⌋₊` with `0 < X + δ` guarding real division. -/
theorem single_swap_bound_real {X Y δ : ℕ} (hpos : 0 < X + δ) :
    let X' : ℕ := X + δ
    let K : ℕ := X * Y
    let Y' : ℕ := ⌊(K : ℝ) / (X' : ℝ)⌋₊
    let K' : ℕ := X' * Y'
    ((K : ℤ) - (X' : ℤ) ≤ (K' : ℤ) ∧ (K' : ℤ) ≤ (K : ℤ)) ∧
    |(K' : ℤ) - (K : ℤ)| ≤ (X + δ : ℤ) := by
  have hfl : (X * Y) / (X + δ) = ⌊((X * Y : ℕ) : ℝ) / ((X + δ : ℕ) : ℝ)⌋₊ :=
    nat_div_eq_floor_real hpos
  simpa only [swapX_fst, swapX_snd, hfl] using single_swap_bound X Y δ

/-- Symmetric token-`B` single-swap constant-product bound (`main.tex:345`, `main.tex:648`):
under `Y' = Y + δ`, `X' = ⌊K / Y'⌋`, the new product `K' = X' * Y'` satisfies
`K - Y' ≤ K' ≤ K` and `|K' - K| ≤ Y + δ`. -/
theorem single_swap_y_bound (X Y δ : ℕ) :
    let X' := (swapY X Y δ).1
    let Y' := (swapY X Y δ).2
    let K := X * Y
    let K' := X' * Y'
    ((K : ℤ) - (Y' : ℤ) ≤ (K' : ℤ) ∧ (K' : ℤ) ≤ (K : ℤ)) ∧
    |(K' : ℤ) - (K : ℤ)| ≤ (Y + δ : ℤ) := by
  have h := single_swap_bound Y X δ
  simpa only [swapX_fst, swapX_snd, swapY_fst, swapY_snd, Nat.mul_comm] using h

/-- Exactness / tightness of the single-swap bound: for `X = 1, Y = 5, δ = 2` (`X' = 3`),
`K = 5`, `K' = 3`, so `K - K' = 2 = X' - 1`, attaining the maximum possible integer remainder. -/
theorem single_swap_bound_sharp_witness :
    let p := swapX 1 5 2
    p = (3, 1) ∧ (1 * 5 : ℤ) - (p.1 * p.2 : ℤ) = (p.1 : ℤ) - 1 := by
  simp only [swapX]
  decide

/-- Iterated single-direction swap sequence starting from `(X, Y)` with inputs `δs`. -/
def runSwapX : ℕ × ℕ → List ℕ → ℕ × ℕ
  | st, [] => st
  | st, δ :: δs => runSwapX (swapX st.1 st.2 δ) δs

/-- List of post-swap `X`-reserves `[X₁, ..., Xₙ]` along a sequence of token-`A` swaps. -/
def swapXTraceX : ℕ × ℕ → List ℕ → List ℕ
  | _, [] => []
  | st, δ :: δs =>
      let st' := swapX st.1 st.2 δ
      st'.1 :: swapXTraceX st' δs

@[simp]
theorem runSwapX_nil (st : ℕ × ℕ) : runSwapX st [] = st := by
  rfl

@[simp]
theorem runSwapX_cons (st : ℕ × ℕ) (δ : ℕ) (δs : List ℕ) :
    runSwapX st (δ :: δs) = runSwapX (swapX st.1 st.2 δ) δs := by
  rfl

@[simp]
theorem swapXTraceX_nil (st : ℕ × ℕ) : swapXTraceX st [] = [] := by
  rfl

@[simp]
theorem swapXTraceX_cons (st : ℕ × ℕ) (δ : ℕ) (δs : List ℕ) :
    swapXTraceX st (δ :: δs) = (swapX st.1 st.2 δ).1 :: swapXTraceX (swapX st.1 st.2 δ) δs := by
  rfl

/-- Length of `swapXTraceX` equals the number of swap inputs. -/
theorem swapXTraceX_length (st : ℕ × ℕ) (δs : List ℕ) :
    (swapXTraceX st δs).length = δs.length := by
  induction δs generalizing st with
  | nil => rfl
  | cons δ δs ih =>
      simp only [swapXTraceX_cons, List.length_cons, ih]

/-- **Remark 1 (Multiple Swaps, `main.tex:287-291`)**: for a sequence of swaps with inputs
`δ₁, ..., δₙ` and intermediate `X`-reserves `X₁, ..., Xₙ`, the final product `Kₙ = Xₙ Yₙ` satisfies
`K₀ - ∑_{j=1}^n X_j ≤ Kₙ ≤ K₀`. -/
theorem multi_swap_product_lower_bound (st : ℕ × ℕ) (δs : List ℕ) :
    let stn := runSwapX st δs
    ((st.1 * st.2 : ℕ) : ℤ) - ((swapXTraceX st δs).sum : ℤ) ≤ ((stn.1 * stn.2 : ℕ) : ℤ) ∧
    ((stn.1 * stn.2 : ℕ) : ℤ) ≤ ((st.1 * st.2 : ℕ) : ℤ) := by
  induction δs generalizing st with
  | nil =>
      simp only [runSwapX_nil, swapXTraceX_nil, List.sum_nil, Nat.cast_zero, sub_zero, le_refl,
        and_self]
  | cons δ δs ih =>
      simp only [runSwapX_cons, swapXTraceX_cons, List.sum_cons, Nat.cast_add]
      have ⟨h1lo, h1hi⟩ := (single_swap_bound st.1 st.2 δ).1
      have ⟨h2lo, h2hi⟩ := ih (swapX st.1 st.2 δ)
      constructor <;> linarith

/-- **Remark 1 (Uniformly Bounded Multiple Swaps, `main.tex:292-295`)**: if every intermediate
reserve `X_j` satisfies `X_j ≤ B`, then `|Kₙ - K₀| ≤ n * B`. -/
theorem multi_swap_bounded_deviation (st : ℕ × ℕ) (δs : List ℕ) (B : ℕ)
    (hB : ∀ x ∈ swapXTraceX st δs, x ≤ B) :
    let stn := runSwapX st δs
    |((stn.1 * stn.2 : ℕ) : ℤ) - ((st.1 * st.2 : ℕ) : ℤ)| ≤
      ((δs.length * B : ℕ) : ℤ) := by
  have ⟨hlo, hhi⟩ := multi_swap_product_lower_bound st δs
  have hsum : (swapXTraceX st δs).sum ≤ δs.length * B := by
    calc (swapXTraceX st δs).sum
        ≤ (swapXTraceX st δs).length * B := List.sum_le_length_nsmul _ B hB
      _ = δs.length * B := by rw [swapXTraceX_length]
  have hsumZ : ((swapXTraceX st δs).sum : ℤ) ≤ ((δs.length * B : ℕ) : ℤ) :=
    Nat.cast_le.mpr hsum
  rw [abs_le]
  constructor <;> linarith

/-- **Definition 4 (Discretized Constant-Product Core, `def:rounding-core`, `main.tex:299-306`)**:
parameters fixing a uniform reserve bound `B` (`reserveBound`) and an input bound `maxInput` for
discretized single-direction swaps `X' = X + δ`, `Y' = ⌊(X * Y) / X'⌋` keeping `X' ≤ B`. -/
@[ext]
structure DiscretizedConstantProductCore where
  /-- Uniform upper bound `B` on the `X`-reserve across reachable states. -/
  reserveBound : ℕ
  /-- Upper bound on per-swap input amounts `δ`. -/
  maxInput : ℕ
  deriving DecidableEq

namespace DiscretizedConstantProductCore

/-- Product invariant `K = X * Y` of a reserve pair. -/
def productK (st : ℕ × ℕ) : ℕ :=
  st.1 * st.2

/-- Value of `productK`. -/
theorem productK_eq (st : ℕ × ℕ) : productK st = st.1 * st.2 := by
  rfl

/-- One admissible fee-free swap step in `core`: `δ ≤ maxInput`, `X' = X + δ ≤ reserveBound`,
and `Y' = ⌊(X * Y) / X'⌋`. -/
def Step (core : DiscretizedConstantProductCore) (st : ℕ × ℕ) (δ : ℕ) (st' : ℕ × ℕ) : Prop :=
  δ ≤ core.maxInput ∧ st.1 + δ ≤ core.reserveBound ∧ st' = swapX st.1 st.2 δ

/-- `Cslib.LTS` semantics of a discretized constant-product core. -/
def toLTS (core : DiscretizedConstantProductCore) : Cslib.LTS (ℕ × ℕ) ℕ where
  Tr := core.Step

/-- A single core step perturbs `K` downward by at most `core.reserveBound`. -/
theorem step_productK_bounds {core : DiscretizedConstantProductCore}
    {st st' : ℕ × ℕ} {δ : ℕ} (hstep : core.Step st δ st') :
    (productK st : ℤ) - (core.reserveBound : ℤ) ≤ (productK st' : ℤ) ∧
    (productK st' : ℤ) ≤ (productK st : ℤ) := by
  obtain ⟨_, hX', rfl⟩ := hstep
  have ⟨hlo, hhi⟩ := (single_swap_bound st.1 st.2 δ).1
  have hX'Z : ((st.1 + δ : ℕ) : ℤ) ≤ (core.reserveBound : ℤ) := Nat.cast_le.mpr hX'
  simp only [productK_eq, swapX_fst, swapX_snd] at hlo hhi ⊢
  constructor <;> linarith

/-- Along any multistep transition of `core.toLTS` of length `m`, `K₀ - m * B ≤ Kₘ ≤ K₀`. -/
theorem mTr_productK_bounds {core : DiscretizedConstantProductCore}
    {st₀ st : ℕ × ℕ} {δs : List ℕ} (hmtr : core.toLTS.MTr st₀ δs st) :
    (productK st₀ : ℤ) - ((δs.length * core.reserveBound : ℕ) : ℤ) ≤ (productK st : ℤ) ∧
    (productK st : ℤ) ≤ (productK st₀ : ℤ) := by
  induction hmtr with
  | refl =>
      simp only [List.length_nil, zero_mul, Nat.cast_zero, sub_zero, le_refl, and_self]
  | @stepL s1 δ s2 δs s3 htr _ ih =>
      have ⟨h1lo, h1hi⟩ := step_productK_bounds htr
      have ⟨h2lo, h2hi⟩ := ih
      simp only [List.length_cons, Nat.add_mul, one_mul, Nat.cast_add]
      exact ⟨by linarith [h1lo, h2lo], by linarith [h1hi, h2hi]⟩

/-- **Theorem 1 (Epsilon-Slack Constant-Product Core, `thm:rounding-core-epsilon`,
`main.tex:308-315`)**: for any finite execution of `core.toLTS` of length at most `n` starting
from `(X₀, Y₀)`, every intermediate state `ss[j]` (`j < ss.length`, hence `j ≤ n`) satisfies
`K₀ - n * B ≤ K_j ≤ K₀` and `|K_j - K₀| ≤ n * B`. -/
theorem rounding_core_epsilon_slack (core : DiscretizedConstantProductCore)
    {st₀ stEnd : ℕ × ℕ} {δs : List ℕ} {ss : List (ℕ × ℕ)} {n : ℕ}
    (hex : core.toLTS.Execution st₀ δs stEnd ss) (hlen : δs.length ≤ n)
    (j : ℕ) (hj : j < ss.length) :
    ((productK st₀ : ℕ) : ℤ) - ((n * core.reserveBound : ℕ) : ℤ) ≤
      (productK ss[j] : ℤ) ∧
    (productK ss[j] : ℤ) ≤ (productK st₀ : ℤ) ∧
    |(productK ss[j] : ℤ) - (productK st₀ : ℤ)| ≤ ((n * core.reserveBound : ℕ) : ℤ) := by
  have htake : core.toLTS.Execution st₀ (δs.take j) ss[j] (ss.take (j + 1)) := hex.take j hj
  have hmtr : core.toLTS.MTr st₀ (δs.take j) ss[j] := htake.to_mTr
  have ⟨hlo, hhi⟩ := mTr_productK_bounds hmtr
  have htlen : (δs.take j).length ≤ n := by
    rw [List.length_take]
    exact (Nat.min_le_right j δs.length).trans hlen
  have hmul : ((δs.take j).length * core.reserveBound : ℕ) ≤ n * core.reserveBound :=
    Nat.mul_le_mul_right core.reserveBound htlen
  have hmulZ : (((δs.take j).length * core.reserveBound : ℕ) : ℤ) ≤
      ((n * core.reserveBound : ℕ) : ℤ) := Nat.cast_le.mpr hmul
  refine ⟨by linarith, hhi, ?_⟩
  rw [abs_le]
  constructor <;> linarith

end DiscretizedConstantProductCore

/-- Direction label for bidirectional constant-product rounding-core swaps (`main.tex:345`,
Section 4.3 and Section 7.4). -/
inductive SwapDir where
  /-- Token-`A` input swap (`X' = X + δ`, `Y' = ⌊K / X'⌋`). -/
  | swapX (δ : ℕ)
  /-- Token-`B` input swap (`Y' = Y + δ`, `X' = ⌊K / Y'⌋`). -/
  | swapY (δ : ℕ)
  deriving DecidableEq

/-- Bidirectional discretized constant-product core with bounds `(Bx, By)` on reserves
(`main.tex:345`, `main.tex:358`, `main.tex:645`). -/
@[ext]
structure BidirectionalRoundingCore where
  /-- Upper bound `Bx` on the `X`-reserve. -/
  boundX : ℕ
  /-- Upper bound `By` on the `Y`-reserve. -/
  boundY : ℕ
  deriving DecidableEq

namespace BidirectionalRoundingCore

/-- Single admissible bidirectional swap step. -/
inductive Step (core : BidirectionalRoundingCore) : ℕ × ℕ → SwapDir → ℕ × ℕ → Prop where
  /-- Token-`A` swap keeping `X + δ ≤ Bx`. -/
  | swapX {X Y δ : ℕ} (hX : X + δ ≤ core.boundX) :
      Step core (X, Y) (.swapX δ) (swapX X Y δ)
  /-- Token-`B` swap keeping `Y + δ ≤ By`. -/
  | swapY {X Y δ : ℕ} (hY : Y + δ ≤ core.boundY) :
      Step core (X, Y) (.swapY δ) (swapY X Y δ)

/-- `Cslib.LTS` semantics of a bidirectional discretized constant-product core. -/
def toLTS (core : BidirectionalRoundingCore) : Cslib.LTS (ℕ × ℕ) SwapDir where
  Tr := core.Step

/-- Bidirectional epsilon-slack theorem: along any finite execution of length `≤ n`,
`|K_j - K₀| ≤ n * max Bx By` for every visited state `ss[j]`. -/
theorem epsilon_slack (core : BidirectionalRoundingCore)
    {st₀ stEnd : ℕ × ℕ} {μs : List SwapDir} {ss : List (ℕ × ℕ)} {n : ℕ}
    (hex : core.toLTS.Execution st₀ μs stEnd ss) (hlen : μs.length ≤ n)
    (j : ℕ) (hj : j < ss.length) :
    let B := max core.boundX core.boundY
    ((st₀.1 * st₀.2 : ℕ) : ℤ) - ((n * B : ℕ) : ℤ) ≤ ((ss[j].1 * ss[j].2 : ℕ) : ℤ) ∧
    ((ss[j].1 * ss[j].2 : ℕ) : ℤ) ≤ ((st₀.1 * st₀.2 : ℕ) : ℤ) ∧
    |((ss[j].1 * ss[j].2 : ℕ) : ℤ) - ((st₀.1 * st₀.2 : ℕ) : ℤ)| ≤ ((n * B : ℕ) : ℤ) := by
  set B : ℕ := max core.boundX core.boundY
  have hmtr : core.toLTS.MTr st₀ (μs.take j) ss[j] := (hex.take j hj).to_mTr
  have hbound : ∀ {a b : ℕ × ℕ} {ls : List SwapDir}, core.toLTS.MTr a ls b →
      ((a.1 * a.2 : ℕ) : ℤ) - ((ls.length * B : ℕ) : ℤ) ≤ ((b.1 * b.2 : ℕ) : ℤ) ∧
      ((b.1 * b.2 : ℕ) : ℤ) ≤ ((a.1 * a.2 : ℕ) : ℤ) := by
    intro a b ls hm
    induction hm with
    | refl =>
        simp only [List.length_nil, zero_mul, Nat.cast_zero, sub_zero, le_refl, and_self]
    | @stepL s1 μ s2 ls s3 htr _ ih =>
        have hstep : ((s1.1 * s1.2 : ℕ) : ℤ) - (B : ℤ) ≤ ((s2.1 * s2.2 : ℕ) : ℤ) ∧
            ((s2.1 * s2.2 : ℕ) : ℤ) ≤ ((s1.1 * s1.2 : ℕ) : ℤ) := by
          cases htr with
          | @swapX X Y δ hX =>
              have ⟨hlo, hhi⟩ := (single_swap_bound X Y δ).1
              have hle : ((X + δ : ℕ) : ℤ) ≤ (B : ℤ) :=
                Nat.cast_le.mpr (hX.trans (le_max_left _ _))
              simp only [swapX_fst, swapX_snd] at hlo hhi ⊢
              constructor <;> linarith
          | @swapY X Y δ hY =>
              have ⟨hlo, hhi⟩ := (single_swap_y_bound X Y δ).1
              have hle : ((Y + δ : ℕ) : ℤ) ≤ (B : ℤ) :=
                Nat.cast_le.mpr (hY.trans (le_max_right _ _))
              simp only [swapY_fst, swapY_snd] at hlo hhi ⊢
              constructor <;> linarith
        simp only [List.length_cons, Nat.add_mul, one_mul, Nat.cast_add]
        constructor <;> linarith
  have ⟨hlo, hhi⟩ := hbound hmtr
  have htlen : (μs.take j).length ≤ n := by
    rw [List.length_take]
    exact (Nat.min_le_right j μs.length).trans hlen
  have hmulZ : (((μs.take j).length * B : ℕ) : ℤ) ≤ ((n * B : ℕ) : ℤ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right _ htlen)
  refine ⟨by linarith, hhi, ?_⟩
  rw [abs_le]
  constructor <;> linarith

end BidirectionalRoundingCore

/-! ### Section 4.4: Concrete Virtual-Reserve and Fixed-Point Instantiation (`main.tex:370-385`) -/

/-- Continuous virtual token-`A` reserve `X*(P, L) = L / √P` (`main.tex:374`). -/
@[expose]
noncomputable def contVirtualReserveX (P L : ℝ) : ℝ :=
  L / Real.sqrt P

/-- Continuous virtual token-`B` reserve `Y*(P, L) = L * √P` (`main.tex:375`). -/
@[expose]
noncomputable def contVirtualReserveY (P L : ℝ) : ℝ :=
  L * Real.sqrt P

/-- At `P = 0`, the totalized continuous virtual reserve `X*(0, L)` is `0`. -/
@[simp]
theorem contVirtualReserveX_zero (L : ℝ) : contVirtualReserveX 0 L = 0 := by
  simp only [contVirtualReserveX, Real.sqrt_zero, div_zero]

/-- At `P = 0`, the continuous virtual reserve `Y*(0, L)` is `0`. -/
@[simp]
theorem contVirtualReserveY_zero (L : ℝ) : contVirtualReserveY 0 L = 0 := by
  simp only [contVirtualReserveY, Real.sqrt_zero, mul_zero]

/-- Exact continuous virtual-reserve invariant `X*(P, L) * Y*(P, L) = L²` for `P > 0`
(`main.tex:377`). -/
theorem contVirtualReserve_mul {P : ℝ} (hP : 0 < P) (L : ℝ) :
    contVirtualReserveX P L * contVirtualReserveY P L = L ^ 2 := by
  have hsqrt : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  simp only [contVirtualReserveX, contVirtualReserveY]
  field_simp [hsqrt]

/-- Uniswap v3 Q64.96 fixed-point scale factor `S = 2^96` (`main.tex:379`). -/
def q64x96Scale : ℕ :=
  2 ^ 96

/-- Discrete scaled virtual token-`A` reserve `X^virt = ⌊S * X*(P, L)⌋₊` (`main.tex:381`). -/
noncomputable def discVirtualReserveX (S : ℕ) (P L : ℝ) : ℕ :=
  ⌊(S : ℝ) * contVirtualReserveX P L⌋₊

/-- Discrete scaled virtual token-`B` reserve `Y^virt = ⌊S * Y*(P, L)⌋₊` (`main.tex:382`). -/
noncomputable def discVirtualReserveY (S : ℕ) (P L : ℝ) : ℕ :=
  ⌊(S : ℝ) * contVirtualReserveY P L⌋₊

/-- Uniform upper bound on `X^virt` whenever `0 < Pmin ≤ P` and `0 ≤ L ≤ Lmax` (`main.tex:384`). -/
theorem discVirtualReserveX_le {S : ℕ} {P Pmin L Lmax : ℝ}
    (hPmin : 0 < Pmin) (hP : Pmin ≤ P) (hL0 : 0 ≤ L) (hL : L ≤ Lmax) :
    discVirtualReserveX S P L ≤ discVirtualReserveX S Pmin Lmax := by
  simp only [discVirtualReserveX]
  apply Nat.floor_mono
  have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  apply mul_le_mul_of_nonneg_left _ hS
  simp only [contVirtualReserveX]
  have hsqrtPmin : 0 < Real.sqrt Pmin := Real.sqrt_pos.mpr hPmin
  have hsqrtLe : Real.sqrt Pmin ≤ Real.sqrt P := Real.sqrt_le_sqrt hP
  calc L / Real.sqrt P
      ≤ L / Real.sqrt Pmin := div_le_div_of_nonneg_left hL0 hsqrtPmin hsqrtLe
    _ ≤ Lmax / Real.sqrt Pmin := div_le_div_of_nonneg_right hL hsqrtPmin.le

/-- Uniform upper bound on `Y^virt` whenever `P ≤ Pmax` and `0 ≤ L ≤ Lmax` (`main.tex:384`). -/
theorem discVirtualReserveY_le {S : ℕ} {P Pmax L Lmax : ℝ}
    (hP : P ≤ Pmax) (hL0 : 0 ≤ L) (hL : L ≤ Lmax) :
    discVirtualReserveY S P L ≤ discVirtualReserveY S Pmax Lmax := by
  simp only [discVirtualReserveY]
  apply Nat.floor_mono
  have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  apply mul_le_mul_of_nonneg_left _ hS
  simp only [contVirtualReserveY]
  have hsqrtP : 0 ≤ Real.sqrt P := Real.sqrt_nonneg P
  have hsqrtLe : Real.sqrt P ≤ Real.sqrt Pmax := Real.sqrt_le_sqrt hP
  have hLmax0 : 0 ≤ Lmax := hL0.trans hL
  calc L * Real.sqrt P
      ≤ Lmax * Real.sqrt P := mul_le_mul_of_nonneg_right hL hsqrtP
    _ ≤ Lmax * Real.sqrt Pmax := mul_le_mul_of_nonneg_left hsqrtLe hLmax0

/-- Fixed-point virtual-reserve instantiation of Theorem 1 (`main.tex:384-385`): executing at most
`n` discretized swaps starting from `(X^virt, Y^virt)` with reserve bound `B` preserves the
virtual constant-product invariant within additive slack `n * B`. -/
theorem discVirtualReserve_epsilon_slack (S : ℕ) (P L : ℝ)
    (core : DiscretizedConstantProductCore)
    {stEnd : ℕ × ℕ} {δs : List ℕ} {ss : List (ℕ × ℕ)} {n : ℕ}
    (hex : core.toLTS.Execution (discVirtualReserveX S P L, discVirtualReserveY S P L)
      δs stEnd ss)
    (hlen : δs.length ≤ n) (j : ℕ) (hj : j < ss.length) :
    |(DiscretizedConstantProductCore.productK ss[j] : ℤ) -
      ((discVirtualReserveX S P L * discVirtualReserveY S P L : ℕ) : ℤ)| ≤
      ((n * core.reserveBound : ℕ) : ℤ) :=
  (core.rounding_core_epsilon_slack hex hlen j hj).2.2

/-- Non-vacuity witness for Definition 4 and Theorem 1: a concrete 2-swap execution in a
discretized constant-product core with `B = 10`, showing strict rounding drift `16 → 15 → 14`
within `ε = 2 * 10 = 20`. -/
theorem rounding_core_nonvacuity_witness :
    let core : DiscretizedConstantProductCore := ⟨10, 5⟩
    core.toLTS.Execution (4, 4) [1, 2] (7, 2) [(4, 4), (5, 3), (7, 2)] ∧
    |((7 * 2 : ℕ) : ℤ) - ((4 * 4 : ℕ) : ℤ)| = 2 ∧
    |((7 * 2 : ℕ) : ℤ) - ((4 * 4 : ℕ) : ℤ)| ≤ ((2 * core.reserveBound : ℕ) : ℤ) := by
  let core : DiscretizedConstantProductCore := ⟨10, 5⟩
  have h1 : core.Step (4, 4) 1 (5, 3) := ⟨by decide, by decide, by simp [swapX]⟩
  have h2 : core.Step (5, 3) 2 (7, 2) := ⟨by decide, by decide, by simp [swapX]⟩
  exact ⟨.stepL h1 (.stepL h2 (.refl _)), by decide, by decide⟩

end Papers.arxiv_2512_06203
