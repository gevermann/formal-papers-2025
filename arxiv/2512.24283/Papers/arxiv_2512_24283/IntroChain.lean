module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, Ilya I. Zavolokin,
   "On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle",
   arXiv:2512.24283, https://arxiv.org/abs/2512.24283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ChainContraction

/-!
# Introductory Chain Contraction and Contractions on Decreasing Chains of Metric Spaces

Formalization of Sections 1 and 2 of A. I. Bufetov and I. I. Zavolokin,
*On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle*
(`arXiv:2512.24283`, `Picard-301225.tex`, lines 107–198):

1. **Section 1 — Single-metric chain contraction**:
   - `Papers.«arxiv-2512.24283».introChain_existsUnique_fixedPt`: existence and uniqueness of a
     fixed point `p ∈ ⋂ n, H_sub n` for a self-map `T : H → H` on a nonempty complete metric
     space `H` that maps each closed subspace `H_sub n` (`H_sub 0 = Set.univ`, `Antitone H_sub`)
     into `H_sub (n + 1)` with Lipschitz constant `κ n ∈ (0, 1)`.
   - `Papers.«arxiv-2512.24283».introChain_dist_iterate_fixedPt_le`: the `n`-step contraction bound
     `dist ((T^[n]) x) p ≤ (∏ k ∈ Finset.range n, κ k) * dist x p`.
   - `Papers.«arxiv-2512.24283».CounterexampleSpace`, `counterexampleSub`, `counterexampleRate`,
     `counterexampleFun`, `counterexampleMap`, `coe_counterexampleMap`,
     `singleMetricChainContraction_counterexampleMap`, and
     `introChain_shifted_product_counterexample`: explicit piecewise-linear witness on `[-1, 1]`
     demonstrating that the shifted product `∏ k ∈ Finset.Ico 1 (n + 2), κ k` stated on line 127
     of `Picard-301225.tex` fails at `n = 1`, `x = 1` (`1 / 16 < 1 / 2`).
2. **Section 2 — Contractions on decreasing chains of metric spaces**:
   - `Papers.«arxiv-2512.24283».chainContraction_of_limsup_lt_one`: construction of
     `Metric.IsChainContraction` from the strict `EReal` limsup condition
     `limsup_j (α_{j+1} * κ_{j+1}) < 1`.
   - `Papers.«arxiv-2512.24283».chainContraction_existsUnique_fixedPt`: existence and uniqueness
     of a fixed point `x_inf ∈ ⋂ j, C.space j`.
   - `Papers.«arxiv-2512.24283».chainContraction_dist_fixedPt_iterate_le`: quantitative
     level-`j` convergence estimate in terms of the uniform tail series supremum
     `Metric.chainRateConst C rate`.
   - `Papers.«arxiv-2512.24283».chainContraction_tendsto_iterate`: convergence of iterates
     `P^[n] x` to `x_inf` in every level metric `C.space j`.
   - `Papers.«arxiv-2512.24283».chainContraction_tendsto_iterate_of_mem`: level-wise convergence
     of `(P^[n]) x` to `x_inf` inside `C.space j` for any `x ∈ C.space j`.
   - `Papers.«arxiv-2512.24283».chainContraction_factorial_rate_le`: factorial decay
     bound `dist x_inf (P^[n] x) ≤ Real.exp (α * L) * ((α * L) ^ n / n!) * dist (P x) x` at level
     `0` when `C.scale (j + 1) = α > 0` and `rate (j + 1) = L / (j + 1)` (`L ≥ 0`).

## Main declarations

- `Papers.«arxiv-2512.24283».introChain_existsUnique_fixedPt`
- `Papers.«arxiv-2512.24283».introChain_dist_iterate_fixedPt_le`
- `Papers.«arxiv-2512.24283».CounterexampleSpace`
- `Papers.«arxiv-2512.24283».counterexampleSub`
- `Papers.«arxiv-2512.24283».counterexampleRate`
- `Papers.«arxiv-2512.24283».counterexampleFun`
- `Papers.«arxiv-2512.24283».counterexampleFun_mem_Icc_one`
- `Papers.«arxiv-2512.24283».counterexampleMap`
- `Papers.«arxiv-2512.24283».coe_counterexampleMap`
- `Papers.«arxiv-2512.24283».singleMetricChainContraction_counterexampleMap`
- `Papers.«arxiv-2512.24283».introChain_shifted_product_counterexample`
- `Papers.«arxiv-2512.24283».chainContraction_of_limsup_lt_one`
- `Papers.«arxiv-2512.24283».chainContraction_existsUnique_fixedPt`
- `Papers.«arxiv-2512.24283».chainContraction_dist_fixedPt_iterate_le`
- `Papers.«arxiv-2512.24283».chainContraction_tendsto_iterate`
- `Papers.«arxiv-2512.24283».chainContraction_tendsto_iterate_of_mem`
- `Papers.«arxiv-2512.24283».chainContraction_factorial_rate_le`

## Source correspondence

- `Picard-301225.tex`:
  - Section 1 (lines 117–127): `introChain_existsUnique_fixedPt`,
    `introChain_dist_iterate_fixedPt_le`, `introChain_shifted_product_counterexample`.
  - Section 2, equations `\label{metrics}`, `\label{kappaineq}`, `\label{Scale spaces}`,
    `\label{Contractions}`, `\label{constant series}`, `\label{rate}`, and Lemma `\label{lem:1}`
    (lines 130–198): `chainContraction_of_limsup_lt_one`, `chainContraction_existsUnique_fixedPt`,
    `chainContraction_dist_fixedPt_iterate_le`, `chainContraction_tendsto_iterate`,
    `chainContraction_tendsto_iterate_of_mem`, `chainContraction_factorial_rate_le`.

## Formalization notes

- Statement discrepancy in `Picard-301225.tex` (`arXiv:2512.24283v1`), Section 1, line 127: for a
  sequence of contraction constants `κ_0, κ_1, … ∈ (0, 1)` on closed subspaces
  `H_0 = H ⊃ H_1 ⊃ H_2 ⊃ …` with `T(H_n) ⊆ H_{n+1}`, the `n`-step distance bound is
  `d(T^n x, p) ≤ κ_0 κ_1 ⋯ κ_{n-1} d(x, p)` (`introChain_dist_iterate_fixedPt_le`), whereas
  line 127 writes the shifted product `κ_1 ⋯ κ_{n+1}`. For `κ_0 = 3/4`, `κ_n = 1/4` (`n ≥ 1`), and
  `T(1) = 1/2`, the shifted product gives `1/16 < 1/2 = d(T(1), 0)` at `n = 1`
  (`introChain_shifted_product_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2512_24283

section Section1

/-- Existence and uniqueness of a fixed point `p ∈ ⋂ n, H_sub n` for a self-map `T : H → H` on a
nonempty complete metric space `H` satisfying the single-metric chain contraction hypotheses
`Metric.SingleMetricChainContraction H_sub T κ`. -/
theorem introChain_existsUnique_fixedPt {H : Type*} [MetricSpace H] [CompleteSpace H]
    [Nonempty H] {H_sub : ℕ → Set H} {T : H → H} {κ : ℕ → ℝ}
    (hT : Metric.SingleMetricChainContraction H_sub T κ) :
    ∃! p : H, Function.IsFixedPt T p ∧ p ∈ ⋂ n, H_sub n :=
  Metric.existsUnique_fixedPt_of_singleMetricChain hT

/-- Exact `n`-step quantitative contraction bound
`dist ((T^[n]) x) p ≤ (∏ k ∈ Finset.range n, κ k) * dist x p` for any fixed point `p` of a
single-metric chain contraction `T`. -/
theorem introChain_dist_iterate_fixedPt_le {H : Type*} [MetricSpace H]
    {H_sub : ℕ → Set H} {T : H → H} {κ : ℕ → ℝ}
    (hT : Metric.SingleMetricChainContraction H_sub T κ)
    {p : H} (hp : Function.IsFixedPt T p) (x : H) (n : ℕ) :
    dist ((T^[n]) x) p ≤ (∏ k ∈ Finset.range n, κ k) * dist x p :=
  Metric.dist_iterate_fixedPt_le_of_singleMetricChain hT hp x n

/-- Ambient complete metric space `[-1, 1] ⊂ ℝ` used for the Section 1 index-shift
counterexample. -/
abbrev CounterexampleSpace : Type := Set.Icc (-1 : ℝ) 1

/-- Decreasing chain of closed intervals in `CounterexampleSpace` with `counterexampleSub 0 = univ`
and `counterexampleSub (n + 1) = [-(1/2)^(n+1), (1/2)^(n+1)]`. -/
def counterexampleSub : ℕ → Set CounterexampleSpace
  | 0 => Set.univ
  | n + 1 =>
      {x : CounterexampleSpace |
        (x : ℝ) ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 1))) ((1 / 2 : ℝ) ^ (n + 1))}

/-- Contraction rate sequence `κ 0 = 3 / 4` and `κ (n + 1) = 1 / 4` on `counterexampleSub`. -/
noncomputable def counterexampleRate : ℕ → ℝ
  | 0 => 3 / 4
  | _ + 1 => 1 / 4

/-- Underlying piecewise-linear function on `ℝ` with slope `1 / 4` on `[-1 / 2, 1 / 2]` and
slope `3 / 4` outside `[-1 / 2, 1 / 2]`. -/
noncomputable def counterexampleFun (x : ℝ) : ℝ :=
  if x < -(1 / 2 : ℝ) then 3 / 4 * x + 1 / 4
  else if x ≤ 1 / 2 then 1 / 4 * x
  else 3 / 4 * x - 1 / 4

private lemma counterexampleFun_mem_Icc_half {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    counterexampleFun x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [Set.mem_Icc] at hx ⊢
  dsimp [counterexampleFun]
  split_ifs <;> constructor <;> linarith

/-- `counterexampleFun` maps `[-1, 1]` into `[-1, 1]`. -/
theorem counterexampleFun_mem_Icc_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    counterexampleFun x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := Set.mem_Icc.mp (counterexampleFun_mem_Icc_half hx)
  exact ⟨by linarith, by linarith⟩

private lemma counterexampleFun_eq_quarter_mul {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 1))) ((1 / 2 : ℝ) ^ (n + 1))) :
    counterexampleFun x = 1 / 4 * x := by
  rw [Set.mem_Icc] at hx
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  dsimp [counterexampleFun]
  split_ifs <;> linarith

private lemma counterexampleFun_lipschitz_three_quarters (x y : ℝ) :
    |counterexampleFun x - counterexampleFun y| ≤ 3 / 4 * |x - y| := by
  dsimp [counterexampleFun]
  by_cases hx1 : x < -(1 / 2 : ℝ) <;> by_cases hx2 : x ≤ (1 / 2 : ℝ) <;>
    by_cases hy1 : y < -(1 / 2 : ℝ) <;> by_cases hy2 : y ≤ (1 / 2 : ℝ) <;>
    simp only [hx1, hx2, hy1, hy2, ↓reduceIte] <;>
    rw [abs_le] <;>
    constructor <;>
    cases le_total x y with
    | inl hxy =>
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith
    | inr hyx =>
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      linarith

/-- Piecewise-linear self-map on `[-1, 1]` with slope `1 / 4` on `[-1 / 2, 1 / 2]` and slope
`3 / 4` on `[-1, -1 / 2]` and `[1 / 2, 1]`. -/
noncomputable def counterexampleMap (x : CounterexampleSpace) : CounterexampleSpace :=
  ⟨counterexampleFun x.1, counterexampleFun_mem_Icc_one x.2⟩

@[simp]
theorem coe_counterexampleMap (x : CounterexampleSpace) :
    (counterexampleMap x : ℝ) = counterexampleFun x.1 :=
  rfl

/-- Verification that `counterexampleMap` satisfies all single-metric chain contraction hypotheses
along `counterexampleSub` with rates `counterexampleRate`. -/
theorem singleMetricChainContraction_counterexampleMap :
    Metric.SingleMetricChainContraction counterexampleSub counterexampleMap counterexampleRate where
  space_zero := rfl
  antitone := by
    refine antitone_nat_of_succ_le fun n x hx ↦ ?_
    cases n with
    | zero => exact Set.mem_univ x
    | succ n =>
      change (x : ℝ) ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 2))) ((1 / 2 : ℝ) ^ (n + 2)) at hx
      change (x : ℝ) ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 1))) ((1 / 2 : ℝ) ^ (n + 1))
      rw [Set.mem_Icc] at hx ⊢
      have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (n + 1))
      exact ⟨(neg_le_neg hpow).trans hx.1, hx.2.trans hpow⟩
  isClosed n := by
    cases n with
    | zero => exact isClosed_univ
    | succ n => exact isClosed_Icc.preimage continuous_subtype_val
  rate_bounds n := by
    cases n <;> dsimp [counterexampleRate] <;> norm_num
  mapsTo n x hx := by
    cases n with
    | zero =>
      change counterexampleFun x.1 ∈ Set.Icc (-(1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ 1)
      rw [pow_one]
      exact counterexampleFun_mem_Icc_half x.2
    | succ n =>
      change (x : ℝ) ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 1))) ((1 / 2 : ℝ) ^ (n + 1)) at hx
      change counterexampleFun x.1 ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 2))) ((1 / 2 : ℝ) ^ (n + 2))
      rw [counterexampleFun_eq_quarter_mul hx, Set.mem_Icc]
      rw [Set.mem_Icc] at hx
      have hpow : (1 / 2 : ℝ) ^ (n + 2) = 1 / 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  dist_le n x hx y hy := by
    cases n with
    | zero =>
      change |counterexampleFun x.1 - counterexampleFun y.1| ≤ 3 / 4 * |x.1 - y.1|
      exact counterexampleFun_lipschitz_three_quarters x.1 y.1
    | succ n =>
      change (x : ℝ) ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 1))) ((1 / 2 : ℝ) ^ (n + 1)) at hx
      change (y : ℝ) ∈ Set.Icc (-((1 / 2 : ℝ) ^ (n + 1))) ((1 / 2 : ℝ) ^ (n + 1)) at hy
      change |counterexampleFun x.1 - counterexampleFun y.1| ≤ 1 / 4 * |x.1 - y.1|
      rw [counterexampleFun_eq_quarter_mul hx, counterexampleFun_eq_quarter_mul hy, ← mul_sub,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

/-- Counterexample to the shifted product inequality on line 127 of `Picard-301225.tex`: for
`x = 1` and `n = 1`, `(∏ k ∈ Finset.Ico 1 3, counterexampleRate k) * dist x 0 = 1 / 16 < 1 / 2 =
dist ((counterexampleMap^[1]) x) 0`, whereas `introChain_dist_iterate_fixedPt_le` gives the valid
bound `(∏ k ∈ Finset.range 1, counterexampleRate k) * dist x 0 = 3 / 4 ≥ 1 / 2`. -/
theorem introChain_shifted_product_counterexample :
    let x : CounterexampleSpace := ⟨1, by norm_num⟩
    let p : CounterexampleSpace := ⟨0, by norm_num⟩
    Metric.SingleMetricChainContraction counterexampleSub counterexampleMap counterexampleRate ∧
      Function.IsFixedPt counterexampleMap p ∧
      (∏ k ∈ Finset.Ico 1 3, counterexampleRate k) * dist x p <
        dist ((counterexampleMap^[1]) x) p := by
  dsimp only
  refine ⟨singleMetricChainContraction_counterexampleMap, ?_, ?_⟩
  · ext
    simp only [coe_counterexampleMap]
    norm_num [counterexampleFun]
  · have hprod : (∏ k ∈ Finset.Ico 1 3, counterexampleRate k) = 1 / 16 := by
      have hico : Finset.Ico 1 3 = {1, 2} := by decide
      rw [hico, Finset.prod_pair (by omega)]
      norm_num [counterexampleRate]
    have hdx : dist (⟨1, by norm_num⟩ : CounterexampleSpace) ⟨0, by norm_num⟩ = 1 := by
      change |(1 : ℝ) - 0| = 1
      norm_num
    have hdTx :
        dist ((counterexampleMap^[1]) (⟨1, by norm_num⟩ : CounterexampleSpace))
          ⟨0, by norm_num⟩ = 1 / 2 := by
      change |counterexampleFun 1 - 0| = 1 / 2
      norm_num [counterexampleFun]
    rw [hprod, hdx, hdTx]
    norm_num

end Section1

section Section2

/-- Construct a `Metric.IsChainContraction` along a decreasing chain `C` from step positivity,
level-advancing invariance, step Lipschitz bounds, and the strict `EReal` limsup criterion
`Filter.limsup (fun j ↦ ((C.scale (j + 1) * rate (j + 1) : ℝ) : EReal)) Filter.atTop < 1`. -/
theorem chainContraction_of_limsup_lt_one {X : Type*} {C : Metric.DecreasingChain X} {P : X → X}
    {rate : ℕ → ℝ} (hrate : ∀ j, 0 < rate (j + 1))
    (hmaps : ∀ j, Set.MapsTo P (C.space j) (C.space (j + 1)))
    (hdist : ∀ j (x y : C.space j),
      dist (⟨P x.1, hmaps j x.2⟩ : C.space (j + 1)) ⟨P y.1, hmaps j y.2⟩ ≤
        rate (j + 1) * dist x y)
    (hlim :
      Filter.limsup (fun j ↦ ((C.scale (j + 1) * rate (j + 1) : ℝ) : EReal)) Filter.atTop < 1) :
    Metric.IsChainContraction C P rate :=
  Metric.IsChainContraction.of_limsup_lt_one hrate hmaps hdist hlim

/-- Existence and uniqueness of a fixed point `x_inf ∈ ⋂ j, C.space j` for a chain contraction
`hP : Metric.IsChainContraction C P rate` on a nonempty ambient space `X`. -/
theorem chainContraction_existsUnique_fixedPt {X : Type*} [Nonempty X]
    {C : Metric.DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : Metric.IsChainContraction C P rate) :
    ∃! x_inf : X, Function.IsFixedPt P x_inf ∧ x_inf ∈ ⋂ j, C.space j := by
  refine ⟨hP.fixedPt, ⟨hP.isFixedPt_fixedPt, hP.fixedPt_mem_iInter⟩, ?_⟩
  rintro y ⟨hy, -⟩
  exact hP.eq_fixedPt_of_isFixedPt hy

/-- Quantitative level-`j` error estimate between the unique fixed point `hP.fixedPt` and the
`n`-th iterate `(P^[n]) x` (`j ≤ n`), controlled by `Metric.chainRateConst C rate`. -/
theorem chainContraction_dist_fixedPt_iterate_le {X : Type*} [Nonempty X]
    {C : Metric.DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : Metric.IsChainContraction C P rate) (x : X) {j n : ℕ} (hjn : j ≤ n) :
    dist (⟨hP.fixedPt, hP.fixedPt_mem_space j⟩ : C.space j) (hP.iteratePt hjn x) ≤
      Metric.chainRateConst C rate *
        (∏ k ∈ Finset.Ico j n, C.scale (k + 1) * rate (k + 1)) *
        dist (hP.iteratePt (Nat.le_succ j) x) (hP.iteratePt le_rfl x) :=
  hP.dist_fixedPt_iterate_le x hjn

/-- Convergence of the shifted iterates `hP.iteratePt (Nat.le_add_left j n) x` to the unique fixed
point `hP.fixedPt` in every level metric `C.space j`. -/
theorem chainContraction_tendsto_iterate {X : Type*} [Nonempty X]
    {C : Metric.DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : Metric.IsChainContraction C P rate) (x : X) (j : ℕ) :
    Filter.Tendsto (fun n ↦ hP.iteratePt (Nat.le_add_left j n) x)
      Filter.atTop (nhds ⟨hP.fixedPt, hP.fixedPt_mem_space j⟩) :=
  hP.tendsto_iteratePt x j

/-- For any `x ∈ C.space j`, the iterates `(P^[n]) x` remain in `C.space j` for all `n : ℕ`
and converge to `hP.fixedPt` in `C.space j` (Section 2, line 174). -/
theorem chainContraction_tendsto_iterate_of_mem {X : Type*} [Nonempty X]
    {C : Metric.DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : Metric.IsChainContraction C P rate) {j : ℕ} {x : X} (hx : x ∈ C.space j) :
    Filter.Tendsto
      (fun n ↦ (⟨(P^[n]) x,
        C.mem_of_le (Nat.le_add_right j n) (by
          induction n with
          | zero => simpa using hx
          | succ n ih => rw [Function.iterate_succ_apply']; exact hP.mapsTo (j + n) ih)⟩ :
        C.space j))
      Filter.atTop (nhds ⟨hP.fixedPt, hP.fixedPt_mem_space j⟩) := by
  rw [← Filter.tendsto_add_atTop_iff_nat j]
  convert hP.tendsto_iteratePt x j using 1
  funext n
  apply Subtype.ext
  rw [hP.coe_iteratePt, Nat.add_comm]

/-- Factorial convergence estimate at level `0` when `C.scale (j + 1) = α` (`0 < α`) and
`rate (j + 1) = L / (j + 1)` (`0 ≤ L`):
`dist x_inf (P^[n] x) ≤ Real.exp (α * L) * ((α * L) ^ n / n!) * dist (P x) x`. -/
theorem chainContraction_factorial_rate_le {X : Type*} [Nonempty X]
    {C : Metric.DecreasingChain X} {P : X → X} {rate : ℕ → ℝ}
    (hP : Metric.IsChainContraction C P rate) {α L : ℝ}
    (hscale : ∀ j, C.scale (j + 1) = α) (hrate : ∀ j, rate (j + 1) = L / (j + 1))
    (hα : 0 < α) (hL : 0 ≤ L) (x : X) (n : ℕ) :
    dist (⟨hP.fixedPt, hP.fixedPt_mem_space 0⟩ : C.space 0) (hP.iteratePt (Nat.zero_le n) x) ≤
      Real.exp (α * L) * ((α * L) ^ n / (n.factorial : ℝ)) *
        dist (hP.iteratePt (Nat.zero_le 1) x) (hP.iteratePt le_rfl x) :=
  hP.dist_fixedPt_iterate_factorial_le hscale hrate hα hL x n

end Section2

end Papers.arxiv_2512_24283
