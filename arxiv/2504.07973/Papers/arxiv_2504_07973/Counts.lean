module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import PaperLib.AlgebraicGeometry.EllipticCurve.CongruentNumberTrace
public import Papers.arxiv_2504_07973.Advancement
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.FieldTheory.Finite.Card

/-!
# Ratio Graph Correspondence and Population Formulas via $y^2 = x^3 - x$

This module formalizes Section 3 of Vargas (arXiv:2504.07973) together with the Frobenius trace
formula `\eqref{trace of frobenius formula}` and the resulting population theorems for
$T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$ and $S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$ when
$q \equiv 5 \bmod 8$:

1. **Ratio-graph correspondence**:
   `AGM.ratioOfNode`, `AGM.nodeOfUnitK`, `AGM.nodeSetEquivUnitsProdKSet`,
   `AGM.graph_adj_iff_kGraph_adj` ($(a_0, b_0) \mapsto (a_1, b_1)$ iff $2a_1 = a_0 + b_0$ and
   $b_0/a_0 \mapsto_k b_1/a_1$), `AGM.mem_advSet_iff_ratioOfNode_mem_kAdvSet`,
   `AGM.mem_backSet_iff_ratioOfNode_mem_kBackSet`, the bundled bijections
   `AGM.advInfSetEquivUnitsProdKAdvInfSet` and `AGM.backInfSetEquivUnitsProdKBackInfSet`, and the
   factorization $\lvert S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}\rvert =
   (q - 1)\lvert T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}\rvert$.
2. **Quartic characterization of $T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}$**:
   `AGM.kAdvInfSet_eq_isFourthPower_of_mod_eight_eq_five`.
3. **Congruent-number elliptic curve point count and trace formulas**:
   `AGM.frobeniusTrace_congruentNumberCurve_formula` (`\eqref{trace of frobenius formula}`),
   `AGM.four_mul_card_kAdvInfSet_of_mod_eight_eq_five` and
   `AGM.card_kAdvInfSet_of_mod_eight_eq_five`,
   `AGM.card_advInfSet_of_mod_eight_eq_five`, and
   `AGM.advInfSet_eq_empty_iff` / `AGM.kAdvInfSet_eq_empty_iff` (`\label{nonempty past 13}`, via
   Hasse's bound `WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card`).

## Main declarations

- `AGM.ratioOfNode`, `AGM.nodeOfUnitK`, `AGM.nodeSetEquivUnitsProdKSet`
- `AGM.graph_adj_iff_kGraph_adj`, `AGM.mem_advSet_iff_ratioOfNode_mem_kAdvSet`,
  `AGM.mem_backSet_iff_ratioOfNode_mem_kBackSet`,
  `AGM.mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet`,
  `AGM.mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet`, `AGM.mem_cycSet_iff_ratioOfNode_mem_kCycSet`
- `AGM.advInfSetEquivUnitsProdKAdvInfSet`, `AGM.backInfSetEquivUnitsProdKBackInfSet`,
  `AGM.card_advInfSet_eq_sub_one_mul_card_kAdvInfSet`
- `AGM.kAdvInfSet_eq_isFourthPower_of_mod_eight_eq_five`
- `AGM.frobeniusTrace_congruentNumberCurve_formula`,
  `AGM.four_mul_card_kAdvInfSet_of_mod_eight_eq_five`, `AGM.card_kAdvInfSet_of_mod_eight_eq_five`,
  `AGM.card_advInfSet_of_mod_eight_eq_five`, `AGM.advInfSet_eq_empty_iff`,
  `AGM.kAdvInfSet_eq_empty_iff`

## Source correspondence

- Compiled TeX source (`submission-with-bbl.tex`):
  - Section 1 (`\eqref{trace of frobenius formula}`):
    `AGM.frobeniusTrace_congruentNumberCurve_formula`.
  - Section 3: `AGM.graph_adj_iff_kGraph_adj`.
  - Section 3: `AGM.mem_advSet_iff_ratioOfNode_mem_kAdvSet`,
    `AGM.mem_backSet_iff_ratioOfNode_mem_kBackSet`,
    `AGM.advInfSetEquivUnitsProdKAdvInfSet`, `AGM.backInfSetEquivUnitsProdKBackInfSet`,
    `AGM.card_advInfSet_eq_sub_one_mul_card_kAdvInfSet`.
  - Section 3: `AGM.kAdvInfSet_eq_isFourthPower_of_mod_eight_eq_five`.
  - Section 3:
    `AGM.four_mul_card_kAdvInfSet_of_mod_eight_eq_five`,
    `AGM.card_kAdvInfSet_of_mod_eight_eq_five`.
  - Section 3: `AGM.card_advInfSet_of_mod_eight_eq_five`.
  - Section 3: `AGM.advInfSet_eq_empty_iff`,
    `AGM.kAdvInfSet_eq_empty_iff`, `AGM.advInfSet_nonempty_iff`, `AGM.kAdvInfSet_nonempty_iff`.

## Formalization Notes

None in the formalized theorem statements. (The indexing typos in `T_K^{\mathrm{adv}_n}`,
`T_K^{\mathrm{back}_n}`, `T_K^{\mathrm{adv}_\infty}`, `T_K^{\mathrm{back}_\infty}` on line 438 and
the misstated excluded point list for `y^2 = 2x(x^2 + 1)` on line 497 are documented and refuted in
the errata module; `AGM.card_kAdvInfSet_of_mod_eight_eq_five` directly proves the exact 7-point
excluded locus `{O, (0, 0), (1, ±2), (-1, ±2i), (±i, 0)}` without assuming `2` is a square.)
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

open Complex Finset WeierstrassCurve

namespace AGM

/-! ### Ratio Map and Ratio-Graph Correspondence -/

section RatioCorrespondence

/-- The ratio `b / a ∈ T_K` of a nontrivial AGM node `(a, b) ∈ S_K`. -/
def ratioOfNode {K : Type*} [Field K] (u : nodeSet K) : kSet K :=
  ⟨u.1.2 / u.1.1, by
    have hu := (mem_nodeSet_iff u.1).mp u.2
    refine ⟨div_ne_zero hu.2.1 hu.1, ?_, ?_⟩
    · intro h1
      rw [div_eq_one_iff_eq hu.1] at h1
      exact hu.2.2.2 (by linear_combination -h1)
    · intro hm1
      have hba : u.1.2 = -u.1.1 := by
        calc u.1.2 = (u.1.2 / u.1.1) * u.1.1 := (div_mul_cancel₀ u.1.2 hu.1).symm
          _ = -1 * u.1.1 := by rw [hm1]
          _ = -u.1.1 := by ring
      exact hu.2.2.1 (by linear_combination hba)⟩

@[simp]
theorem ratioOfNode_coe {K : Type*} [Field K] (u : nodeSet K) :
    (ratioOfNode u : K) = u.1.2 / u.1.1 := rfl

/-- Construct the nontrivial AGM node `(a, k * a) ∈ S_K` from a unit `a : Kˣ` and ratio
`k ∈ T_K`. -/
def nodeOfUnitK {K : Type*} [Field K] (a : Kˣ) (k : kSet K) : nodeSet K :=
  ⟨((a : K), k.1 * (a : K)), by
    have hk := (mem_kSet_iff k.1).mp k.2
    have ha0 : (a : K) ≠ 0 := a.ne_zero
    refine ⟨ha0, mul_ne_zero hk.1 ha0, ?_, ?_⟩
    · rw [show (a : K) + k.1 * (a : K) = (1 + k.1) * (a : K) by ring]
      exact mul_ne_zero (fun h ↦ hk.2.2 (by linear_combination h)) ha0
    · rw [show (a : K) - k.1 * (a : K) = (1 - k.1) * (a : K) by ring]
      exact mul_ne_zero (fun h ↦ hk.2.1 (by linear_combination -h)) ha0⟩

@[simp]
theorem nodeOfUnitK_fst {K : Type*} [Field K] (a : Kˣ) (k : kSet K) :
    (nodeOfUnitK a k).1.1 = (a : K) := rfl

@[simp]
theorem nodeOfUnitK_snd {K : Type*} [Field K] (a : Kˣ) (k : kSet K) :
    (nodeOfUnitK a k).1.2 = k.1 * (a : K) := rfl

@[simp]
theorem ratioOfNode_nodeOfUnitK {K : Type*} [Field K] (a : Kˣ) (k : kSet K) :
    ratioOfNode (nodeOfUnitK a k) = k := by
  ext
  simp [mul_div_cancel_right₀ k.1 a.ne_zero]

/-- Canonical bijection `S_K ≃ Kˣ × T_K` sending `(a, b)` to `(a, b / a)`. -/
def nodeSetEquivUnitsProdKSet (K : Type*) [Field K] : nodeSet K ≃ Kˣ × kSet K where
  toFun u := (Units.mk0 u.1.1 ((mem_nodeSet_iff u.1).mp u.2).1, ratioOfNode u)
  invFun p := nodeOfUnitK p.1 p.2
  left_inv u := by
    have ha0 : u.1.1 ≠ 0 := ((mem_nodeSet_iff u.1).mp u.2).1
    ext <;> simp [div_mul_cancel₀ _ ha0]
  right_inv p := by
    ext <;> simp

@[simp]
theorem nodeSetEquivUnitsProdKSet_apply_fst {K : Type*} [Field K] (u : nodeSet K) :
    ((nodeSetEquivUnitsProdKSet K u).1 : K) = u.1.1 := rfl

@[simp]
theorem nodeSetEquivUnitsProdKSet_apply_snd {K : Type*} [Field K] (u : nodeSet K) :
    (nodeSetEquivUnitsProdKSet K u).2 = ratioOfNode u := rfl

@[simp]
theorem nodeSetEquivUnitsProdKSet_symm_apply {K : Type*} [Field K] (p : Kˣ × kSet K) :
    (nodeSetEquivUnitsProdKSet K).symm p = nodeOfUnitK p.1 p.2 := rfl

/-- **Lemma `\ref{arrow biconditional}`**: for `(a₀, b₀), (a₁, b₁) ∈ S_K` over a field `K` with
`2 ≠ 0`, `(a₀, b₀) ↦ (a₁, b₁)` if and only if `2 * a₁ = a₀ + b₀` and `b₀ / a₀ ↦_k b₁ / a₁`. -/
theorem graph_adj_iff_kGraph_adj {K : Type*} [Field K] [NeZero (2 : K)] (u v : nodeSet K) :
    (graph K).Adj u v ↔
      2 * v.1.1 = u.1.1 + u.1.2 ∧ (kGraph K).Adj (ratioOfNode u) (ratioOfNode v) := by
  rw [graph_adj, step_iff, kGraph_adj, kStep_iff]
  have hu1 : u.1.1 ≠ 0 := ((mem_nodeSet_iff u.1).mp u.2).1
  have hv1 : v.1.1 ≠ 0 := ((mem_nodeSet_iff v.1).mp v.2).1
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  refine and_congr_right fun hsum ↦ ?_
  have h2v : (u.1.1 + u.1.2) ^ 2 = 4 * v.1.1 ^ 2 := by
    calc (u.1.1 + u.1.2) ^ 2 = (2 * v.1.1) ^ 2 := by rw [hsum]
      _ = 4 * v.1.1 ^ 2 := by ring
  have h1k : (1 + (u.1.2 / u.1.1)) ^ 2 = (u.1.1 + u.1.2) ^ 2 / u.1.1 ^ 2 := by
    rw [one_add_div hu1, div_pow]
  have hstep1 :
      (1 + (u.1.2 / u.1.1)) ^ 2 * (v.1.2 / v.1.1) ^ 2 =
        (4 * v.1.2 ^ 2) / u.1.1 ^ 2 := by
    rw [h1k, div_pow, div_mul_div_comm, h2v]
    have h4v : 4 * v.1.1 ^ 2 * v.1.2 ^ 2 = (4 * v.1.2 ^ 2) * v.1.1 ^ 2 := by ring
    rw [h4v, mul_div_mul_right _ _ (pow_ne_zero 2 hv1)]
  have h4k : 4 * (u.1.2 / u.1.1) = (4 * (u.1.1 * u.1.2)) / u.1.1 ^ 2 := by
    rw [show 4 * (u.1.1 * u.1.2) = (4 * u.1.2) * u.1.1 by ring, pow_two,
      mul_div_mul_right _ _ hu1, mul_div_assoc]
  constructor
  · intro hv2
    change (1 + u.1.2 / u.1.1) ^ 2 * (v.1.2 / v.1.1) ^ 2 = 4 * (u.1.2 / u.1.1)
    rw [hstep1, h4k, hv2]
  · intro hk
    change (1 + u.1.2 / u.1.1) ^ 2 * (v.1.2 / v.1.1) ^ 2 = 4 * (u.1.2 / u.1.1) at hk
    rw [hstep1, h4k, div_eq_div_iff (pow_ne_zero 2 hu1) (pow_ne_zero 2 hu1)] at hk
    exact mul_left_cancel₀ h4 (mul_right_cancel₀ (pow_ne_zero 2 hu1) hk)

/-- **Corollary `\ref{improved biconditional}` (advanceability part)**: a nontrivial node `u` is
`n`-times advanceable in `F_K` iff its ratio `b / a` is `n`-times advanceable in `G_K`. -/
theorem mem_advSet_iff_ratioOfNode_mem_kAdvSet {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (u : nodeSet K) :
    u ∈ advSet K n ↔ ratioOfNode u ∈ kAdvSet K n := by
  induction n generalizing u with
  | zero => simp
  | succ m ih =>
    rw [mem_advSet_succ_iff, mem_kAdvSet_succ_iff]
    constructor
    · rintro ⟨v, hv, huv⟩
      exact ⟨ratioOfNode v, (ih v).mp hv, ((graph_adj_iff_kGraph_adj u v).mp huv).2⟩
    · rintro ⟨k', hk', huk⟩
      have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
      have ha1 : (u.1.1 + u.1.2) / 2 ≠ 0 :=
        div_ne_zero ((mem_nodeSet_iff u.1).mp u.2).2.2.1 h2
      let v : nodeSet K := nodeOfUnitK (Units.mk0 ((u.1.1 + u.1.2) / 2) ha1) k'
      have hrv : ratioOfNode v = k' := ratioOfNode_nodeOfUnitK _ _
      have hv_adv : v ∈ advSet K m := (ih v).mpr (hrv ▸ hk')
      have huv : (graph K).Adj u v := by
        rw [graph_adj_iff_kGraph_adj]
        refine ⟨?_, hrv ▸ huk⟩
        change 2 * ((u.1.1 + u.1.2) / 2) = u.1.1 + u.1.2
        exact mul_div_cancel₀ _ h2
      exact ⟨v, hv_adv, huv⟩

/-- **Corollary `\ref{improved biconditional}` (backtrackability part)**: a nontrivial node `u` is
`n`-times backtrackable in `F_K` iff its ratio `b / a` is `n`-times backtrackable in `G_K`. -/
theorem mem_backSet_iff_ratioOfNode_mem_kBackSet {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (u : nodeSet K) :
    u ∈ backSet K n ↔ ratioOfNode u ∈ kBackSet K n := by
  induction n generalizing u with
  | zero => simp
  | succ m ih =>
    rw [mem_backSet_succ_iff, mem_kBackSet_succ_iff]
    constructor
    · rintro ⟨v, hv, hvu⟩
      exact ⟨ratioOfNode v, (ih v).mp hv, ((graph_adj_iff_kGraph_adj v u).mp hvu).2⟩
    · rintro ⟨k', hk', hku⟩
      have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
      have hu1 : u.1.1 ≠ 0 := ((mem_nodeSet_iff u.1).mp u.2).1
      have h1k : 1 + k'.1 ≠ 0 := fun h ↦ ((mem_kSet_iff k'.1).mp k'.2).2.2 (by linear_combination h)
      have ha0 : (2 * u.1.1) / (1 + k'.1) ≠ 0 := div_ne_zero (mul_ne_zero h2 hu1) h1k
      let v : nodeSet K := nodeOfUnitK (Units.mk0 ((2 * u.1.1) / (1 + k'.1)) ha0) k'
      have hrv : ratioOfNode v = k' := ratioOfNode_nodeOfUnitK _ _
      have hv_back : v ∈ backSet K m := (ih v).mpr (hrv ▸ hk')
      have hvu : (graph K).Adj v u := by
        rw [graph_adj_iff_kGraph_adj]
        refine ⟨?_, hrv ▸ hku⟩
        change 2 * u.1.1 = (2 * u.1.1) / (1 + k'.1) + k'.1 * ((2 * u.1.1) / (1 + k'.1))
        calc 2 * u.1.1 = (1 + k'.1) * ((2 * u.1.1) / (1 + k'.1)) := (mul_div_cancel₀ _ h1k).symm
          _ = (2 * u.1.1) / (1 + k'.1) + k'.1 * ((2 * u.1.1) / (1 + k'.1)) := by ring
      exact ⟨v, hv_back, hvu⟩

/-- Indefinite advanceability correspondence between `S_K^{\mathrm{adv}_\infty}` and
`T_K^{\mathrm{adv}_\infty}`. -/
theorem mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet {K : Type*} [Field K] [NeZero (2 : K)]
    (u : nodeSet K) :
    u ∈ advInfSet K ↔ ratioOfNode u ∈ kAdvInfSet K := by
  simp only [mem_advInfSet_iff, mem_kAdvInfSet_iff]
  exact forall_congr' fun n ↦ mem_advSet_iff_ratioOfNode_mem_kAdvSet n u

/-- Indefinite backtrackability correspondence between `S_K^{\mathrm{back}_\infty}` and
`T_K^{\mathrm{back}_\infty}`. -/
theorem mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet {K : Type*} [Field K] [NeZero (2 : K)]
    (u : nodeSet K) :
    u ∈ backInfSet K ↔ ratioOfNode u ∈ kBackInfSet K := by
  simp only [mem_backInfSet_iff, mem_kBackInfSet_iff]
  exact forall_congr' fun n ↦ mem_backSet_iff_ratioOfNode_mem_kBackSet n u

/-- Cyclic node correspondence between `S_K^{\mathrm{cyc}}` and `T_K^{\mathrm{cyc}}`. -/
theorem mem_cycSet_iff_ratioOfNode_mem_kCycSet {K : Type*} [Field K] [NeZero (2 : K)]
    (u : nodeSet K) :
    u ∈ cycSet K ↔ ratioOfNode u ∈ kCycSet K := by
  simp only [mem_cycSet_iff, mem_kCycSet_iff,
    mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet,
    mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet]

/-- Set-level statement of Corollary `\ref{improved biconditional}` for `S_K^{\mathrm{adv}_n}`. -/
theorem advSet_eq_image_kAdvSet {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    advSet K n = {u : nodeSet K | ratioOfNode u ∈ kAdvSet K n} := by
  ext u
  exact mem_advSet_iff_ratioOfNode_mem_kAdvSet n u

/-- Set-level statement of Corollary `\ref{improved biconditional}` for `S_K^{\mathrm{back}_n}`. -/
theorem backSet_eq_image_kBackSet {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    backSet K n = {u : nodeSet K | ratioOfNode u ∈ kBackSet K n} := by
  ext u
  exact mem_backSet_iff_ratioOfNode_mem_kBackSet n u

/-- Explicit equivalence `S_K^{\mathrm{adv}_n} ≃ Kˣ × T_K^{\mathrm{adv}_n}`. -/
def advSetEquivUnitsProdKAdvSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    advSet K n ≃ Kˣ × kAdvSet K n where
  toFun u :=
    (Units.mk0 u.1.1.1 ((mem_nodeSet_iff u.1.1).mp u.1.2).1,
      ⟨ratioOfNode u.1, (mem_advSet_iff_ratioOfNode_mem_kAdvSet n u.1).mp u.2⟩)
  invFun p :=
    ⟨nodeOfUnitK p.1 p.2.1,
      (mem_advSet_iff_ratioOfNode_mem_kAdvSet n _).mpr (by simp [p.2.2])⟩
  left_inv u := by
    have ha0 : u.1.1.1 ≠ 0 := ((mem_nodeSet_iff u.1.1).mp u.1.2).1
    ext <;> simp [div_mul_cancel₀ _ ha0]
  right_inv p := by
    ext <;> simp

/-- Explicit equivalence `S_K^{\mathrm{adv}_\infty} ≃ Kˣ × T_K^{\mathrm{adv}_\infty}`. -/
def advInfSetEquivUnitsProdKAdvInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    advInfSet K ≃ Kˣ × kAdvInfSet K where
  toFun u :=
    (Units.mk0 u.1.1.1 ((mem_nodeSet_iff u.1.1).mp u.1.2).1,
      ⟨ratioOfNode u.1, (mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet u.1).mp u.2⟩)
  invFun p :=
    ⟨nodeOfUnitK p.1 p.2.1,
      (mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet _).mpr (by simp [p.2.2])⟩
  left_inv u := by
    have ha0 : u.1.1.1 ≠ 0 := ((mem_nodeSet_iff u.1.1).mp u.1.2).1
    ext <;> simp [div_mul_cancel₀ _ ha0]
  right_inv p := by
    ext <;> simp

/-- Explicit equivalence `S_K^{\mathrm{back}_n} ≃ Kˣ × T_K^{\mathrm{back}_n}`. -/
def backSetEquivUnitsProdKBackSet (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    backSet K n ≃ Kˣ × kBackSet K n where
  toFun u :=
    (Units.mk0 u.1.1.1 ((mem_nodeSet_iff u.1.1).mp u.1.2).1,
      ⟨ratioOfNode u.1, (mem_backSet_iff_ratioOfNode_mem_kBackSet n u.1).mp u.2⟩)
  invFun p :=
    ⟨nodeOfUnitK p.1 p.2.1,
      (mem_backSet_iff_ratioOfNode_mem_kBackSet n _).mpr (by simp [p.2.2])⟩
  left_inv u := by
    have ha0 : u.1.1.1 ≠ 0 := ((mem_nodeSet_iff u.1.1).mp u.1.2).1
    ext <;> simp [div_mul_cancel₀ _ ha0]
  right_inv p := by
    ext <;> simp

/-- Explicit equivalence `S_K^{\mathrm{back}_\infty} ≃ Kˣ × T_K^{\mathrm{back}_\infty}`. -/
def backInfSetEquivUnitsProdKBackInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    backInfSet K ≃ Kˣ × kBackInfSet K where
  toFun u :=
    (Units.mk0 u.1.1.1 ((mem_nodeSet_iff u.1.1).mp u.1.2).1,
      ⟨ratioOfNode u.1, (mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet u.1).mp u.2⟩)
  invFun p :=
    ⟨nodeOfUnitK p.1 p.2.1,
      (mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet _).mpr (by simp [p.2.2])⟩
  left_inv u := by
    have ha0 : u.1.1.1 ≠ 0 := ((mem_nodeSet_iff u.1.1).mp u.1.2).1
    ext <;> simp [div_mul_cancel₀ _ ha0]
  right_inv p := by
    ext <;> simp

/-- Explicit equivalence `S_K^{\mathrm{cyc}} ≃ Kˣ × T_K^{\mathrm{cyc}}`. -/
def cycSetEquivUnitsProdKCycSet (K : Type*) [Field K] [NeZero (2 : K)] :
    cycSet K ≃ Kˣ × kCycSet K where
  toFun u :=
    (Units.mk0 u.1.1.1 ((mem_nodeSet_iff u.1.1).mp u.1.2).1,
      ⟨ratioOfNode u.1, (mem_cycSet_iff_ratioOfNode_mem_kCycSet u.1).mp u.2⟩)
  invFun p :=
    ⟨nodeOfUnitK p.1 p.2.1,
      (mem_cycSet_iff_ratioOfNode_mem_kCycSet _).mpr (by simp [p.2.2])⟩
  left_inv u := by
    have ha0 : u.1.1.1 ≠ 0 := ((mem_nodeSet_iff u.1.1).mp u.1.2).1
    ext <;> simp [div_mul_cancel₀ _ ha0]
  right_inv p := by
    ext <;> simp

/-- Cardinality factorization `|S_K^{\mathrm{adv}_\infty}| = |Kˣ| * |T_K^{\mathrm{adv}_\infty}|`
(Corollary `\ref{improved biconditional}`). -/
theorem card_advInfSet_eq_card_units_mul_card_kAdvInfSet (K : Type*) [Field K] [NeZero (2 : K)] :
    Nat.card (advInfSet K) = Nat.card Kˣ * Nat.card (kAdvInfSet K) := by
  rw [Nat.card_congr (advInfSetEquivUnitsProdKAdvInfSet K), Nat.card_prod]

/-- Over a field `F` with `2 ≠ 0`,
`|S_F^{\mathrm{adv}_\infty}| = (|F| - 1) * |T_F^{\mathrm{adv}_\infty}|`. -/
theorem card_advInfSet_eq_sub_one_mul_card_kAdvInfSet (F : Type*) [Field F] [NeZero (2 : F)] :
    Nat.card (advInfSet F) = (Nat.card F - 1) * Nat.card (kAdvInfSet F) := by
  rw [card_advInfSet_eq_card_units_mul_card_kAdvInfSet, Nat.card_units]

/-- Over a field `F` with `2 ≠ 0`,
`|S_F^{\mathrm{adv}_n}| = (|F| - 1) * |T_F^{\mathrm{adv}_n}|`. -/
theorem card_advSet_eq_sub_one_mul_card_kAdvSet (F : Type*) [Field F] [NeZero (2 : F)] (n : ℕ) :
    Nat.card (advSet F n) = (Nat.card F - 1) * Nat.card (kAdvSet F n) := by
  rw [Nat.card_congr (advSetEquivUnitsProdKAdvSet F n), Nat.card_prod, Nat.card_units]

/-- Over a field `F` with `2 ≠ 0`,
`|S_F^{\mathrm{back}_n}| = (|F| - 1) * |T_F^{\mathrm{back}_n}|`. -/
theorem card_backSet_eq_sub_one_mul_card_kBackSet (F : Type*) [Field F] [NeZero (2 : F)] (n : ℕ) :
    Nat.card (backSet F n) = (Nat.card F - 1) * Nat.card (kBackSet F n) := by
  rw [Nat.card_congr (backSetEquivUnitsProdKBackSet F n), Nat.card_prod, Nat.card_units]

/-- Over a field `F` with `2 ≠ 0`,
`|S_F^{\mathrm{back}_\infty}| = (|F| - 1) * |T_F^{\mathrm{back}_\infty}|`. -/
theorem card_backInfSet_eq_sub_one_mul_card_kBackInfSet (F : Type*) [Field F] [NeZero (2 : F)] :
    Nat.card (backInfSet F) = (Nat.card F - 1) * Nat.card (kBackInfSet F) := by
  rw [Nat.card_congr (backInfSetEquivUnitsProdKBackInfSet F), Nat.card_prod, Nat.card_units]

/-- Over a field `F` with `2 ≠ 0`,
`|S_F^{\mathrm{cyc}}| = (|F| - 1) * |T_F^{\mathrm{cyc}}|`. -/
theorem card_cycSet_eq_sub_one_mul_card_kCycSet (F : Type*) [Field F] [NeZero (2 : F)] :
    Nat.card (cycSet F) = (Nat.card F - 1) * Nat.card (kCycSet F) := by
  rw [Nat.card_congr (cycSetEquivUnitsProdKCycSet F), Nat.card_prod, Nat.card_units]

end RatioCorrespondence

/-! ### Explicit CM Frobenius Trace Formula for $y^2 = x^3 - x$ -/

section FrobeniusTraceFormula

/-- **Equation `\eqref{trace of frobenius formula}`**: over any finite field `F` of odd prime
characteristic `p` and order `p ^ t`, the Frobenius trace `a_{p^t}` of the congruent-number
elliptic curve `y² = x³ - x` satisfies `a_{p^t} = π^t + \overline{π}^t` in `ℂ`, where
`π = i√p` when `p ≡ 3 (mod 4)`, and `π = (-1)^{n+m}(2n + 1) + 2mi` when
`p ≡ 1 (mod 4)` and `p = 4m² + (2n + 1)²`. -/
theorem frobeniusTrace_congruentNumberCurve_formula (F : Type*) [Field F] [Finite F]
    {p t : ℕ} [Fact p.Prime] [CharP F p] (ht : Nat.card F = p ^ t) (hp2 : p ≠ 2) :
    (p % 4 = 3 →
      let π : ℂ := Complex.I * Real.sqrt p
      ((TauCeti.CurveX3SubX.curve F).frobeniusTrace : ℂ) = π ^ t + (star π) ^ t) ∧
    (∀ m n : ℕ, p % 4 = 1 → p = 4 * m ^ 2 + (2 * n + 1) ^ 2 →
      let π : ℂ := ((-1 : ℤ) ^ (n + m) * (2 * n + 1) : ℤ) + (2 * m : ℤ) * Complex.I
      ((TauCeti.CurveX3SubX.curve F).frobeniusTrace : ℂ) = π ^ t + (star π) ^ t) := by
  have _ := hp2
  refine ⟨fun hp3 ↦ WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_three hp3 ht,
    fun m n hp1 hpmn ↦
      WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_one hp1 ht hpmn⟩

end FrobeniusTraceFormula

/-! ### Population Formulas for $q \equiv 5 \pmod 8$ -/

section ModEightCounts

/-- **Corollary `\ref{T count}`**: for `q ≡ 5 (mod 8)`,
`T_{\mathbb{F}_q}^{\mathrm{adv}_\infty} =`
`\{k \in T_{\mathbb{F}_q} \mid 4 k (1 + k)^2 \text{ is a fourth power}\}`. -/
theorem kAdvInfSet_eq_isFourthPower_of_mod_eight_eq_five {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 8 = 5) :
    kAdvInfSet F = {k : kSet F | IsFourthPower (4 * k.1 * (1 + k.1) ^ 2)} := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  ext k
  have hu := mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet (nodeOfUnitK (1 : Fˣ) k)
  rw [ratioOfNode_nodeOfUnitK] at hu
  rw [← hu]
  have hS := Set.ext_iff.mp (advInfSet_eq_isFourthPower_four_mul_of_mod_eight_eq_five hq)
    (nodeOfUnitK (1 : Fˣ) k)
  simpa [nodeOfUnitK] using hS

private lemma badPair_injective {F : Type*} [Field F] {i : F} (hi2 : i ^ 2 = -1)
    (h2 : (2 : F) ≠ 0) :
    Function.Injective (fun a : Fin 7 ↦ match a with
      | ⟨0, _⟩ => ((0 : F), (0 : F))
      | ⟨1, _⟩ => (1, 2)
      | ⟨2, _⟩ => (1, -2)
      | ⟨3, _⟩ => (-1, 2 * i)
      | ⟨4, _⟩ => (-1, -(2 * i))
      | ⟨5, _⟩ => (i, 0)
      | ⟨6, _⟩ => (-i, 0)) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hi0 : i ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hi2
    exact one_ne_zero (neg_eq_zero.mp hi2.symm)
  have h1_ne_m1 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have h1_ne_i : (1 : F) ≠ i := fun h ↦ h2 (by
    have h1sq : (1 : F) ^ 2 = i ^ 2 := congrArg (· ^ 2) h
    rw [one_pow, hi2] at h1sq; linear_combination h1sq)
  have h1_ne_mi : (1 : F) ≠ -i := fun h ↦ h2 (by
    have h1sq : (1 : F) ^ 2 = (-i) ^ 2 := congrArg (· ^ 2) h
    rw [one_pow, neg_sq, hi2] at h1sq; linear_combination h1sq)
  have hm1_ne_i : (-1 : F) ≠ i := fun h ↦ h2 (by
    have h1sq : (-1 : F) ^ 2 = i ^ 2 := congrArg (· ^ 2) h
    rw [neg_one_sq, hi2] at h1sq; linear_combination h1sq)
  have hm1_ne_mi : (-1 : F) ≠ -i := fun h ↦ h1_ne_i (by linear_combination -h)
  have hi_ne_neg : i ≠ -i := fun h ↦ h2 (by
    have h2i : (2 : F) * i = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2i).resolve_right hi0)
  have h2_ne_m2 : (2 : F) ≠ -2 := fun h ↦ h4 (by linear_combination h)
  have h2i_ne_m2i : 2 * i ≠ -(2 * i) := fun h ↦ h4 (by
    have h4i : (4 : F) * i = 0 := by linear_combination h
    exact (mul_eq_zero.mp h4i).resolve_right hi0)
  intro a b hab
  have hfst : (match a with
      | ⟨0, _⟩ => ((0 : F), (0 : F)) | ⟨1, _⟩ => (1, 2) | ⟨2, _⟩ => (1, -2)
      | ⟨3, _⟩ => (-1, 2 * i) | ⟨4, _⟩ => (-1, -(2 * i))
      | ⟨5, _⟩ => (i, 0) | ⟨6, _⟩ => (-i, 0)).1 =
    (match b with
      | ⟨0, _⟩ => ((0 : F), (0 : F)) | ⟨1, _⟩ => (1, 2) | ⟨2, _⟩ => (1, -2)
      | ⟨3, _⟩ => (-1, 2 * i) | ⟨4, _⟩ => (-1, -(2 * i))
      | ⟨5, _⟩ => (i, 0) | ⟨6, _⟩ => (-i, 0)).1 := congrArg Prod.fst hab
  have hsnd : (match a with
      | ⟨0, _⟩ => ((0 : F), (0 : F)) | ⟨1, _⟩ => (1, 2) | ⟨2, _⟩ => (1, -2)
      | ⟨3, _⟩ => (-1, 2 * i) | ⟨4, _⟩ => (-1, -(2 * i))
      | ⟨5, _⟩ => (i, 0) | ⟨6, _⟩ => (-i, 0)).2 =
    (match b with
      | ⟨0, _⟩ => ((0 : F), (0 : F)) | ⟨1, _⟩ => (1, 2) | ⟨2, _⟩ => (1, -2)
      | ⟨3, _⟩ => (-1, 2 * i) | ⟨4, _⟩ => (-1, -(2 * i))
      | ⟨5, _⟩ => (i, 0) | ⟨6, _⟩ => (-i, 0)).2 := congrArg Prod.snd hab
  fin_cases a <;> fin_cases b <;> dsimp only at hfst hsnd <;> first
    | rfl
    | exact absurd hfst h1_ne_m1 | exact absurd hfst.symm h1_ne_m1
    | exact absurd hfst hi0 | exact absurd hfst.symm hi0
    | exact absurd hfst one_ne_zero | exact absurd hfst.symm one_ne_zero
    | exact absurd hfst (neg_ne_zero.mpr one_ne_zero)
    | exact absurd hfst.symm (neg_ne_zero.mpr one_ne_zero)
    | exact absurd hfst (neg_ne_zero.mpr hi0) | exact absurd hfst.symm (neg_ne_zero.mpr hi0)
    | exact absurd hfst h1_ne_i | exact absurd hfst.symm h1_ne_i
    | exact absurd hfst h1_ne_mi | exact absurd hfst.symm h1_ne_mi
    | exact absurd hfst hm1_ne_i | exact absurd hfst.symm hm1_ne_i
    | exact absurd hfst hm1_ne_mi | exact absurd hfst.symm hm1_ne_mi
    | exact absurd hfst hi_ne_neg | exact absurd hfst.symm hi_ne_neg
    | exact absurd hsnd h2_ne_m2 | exact absurd hsnd.symm h2_ne_m2
    | exact absurd hsnd h2i_ne_m2i | exact absurd hsnd.symm h2i_ne_m2i

private lemma card_e2Bad_eq_seven (F : Type*) [Field F]
    {i : F} (hi2 : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) :
    Nat.card {p : {q : F × F // q.2 ^ 2 = 2 * q.1 * (1 + q.1 ^ 2)} //
      p.1.1 ^ 2 = 0 ∨ p.1.1 ^ 2 = 1 ∨ p.1.1 ^ 2 = -1} = 7 := by
  let C := {q : F × F // q.2 ^ 2 = 2 * q.1 * (1 + q.1 ^ 2)}
  let CBad := {p : C // p.1.1 ^ 2 = 0 ∨ p.1.1 ^ 2 = 1 ∨ p.1.1 ^ 2 = -1}
  let badFun : Fin 7 → CBad
    | ⟨0, _⟩ => ⟨⟨(0, 0), by ring⟩, .inl (by ring)⟩
    | ⟨1, _⟩ => ⟨⟨(1, 2), by ring⟩, .inr (.inl (by ring))⟩
    | ⟨2, _⟩ => ⟨⟨(1, -2), by ring⟩, .inr (.inl (by ring))⟩
    | ⟨3, _⟩ => ⟨⟨(-1, 2 * i), by linear_combination 4 * hi2⟩, .inr (.inl (by ring))⟩
    | ⟨4, _⟩ => ⟨⟨(-1, -(2 * i)), by linear_combination 4 * hi2⟩, .inr (.inl (by ring))⟩
    | ⟨5, _⟩ => ⟨⟨(i, 0), by linear_combination -(2 * i) * hi2⟩, .inr (.inr hi2)⟩
    | ⟨6, _⟩ => ⟨⟨(-i, 0), by linear_combination (2 * i) * hi2⟩,
        .inr (.inr (by linear_combination hi2))⟩
  have hbij : Function.Bijective badFun := by
    constructor
    · intro a b hab
      apply badPair_injective hi2 h2
      have hpair : (badFun a).1.1 = (badFun b).1.1 := congrArg (fun p : CBad ↦ p.1.1) hab
      fin_cases a <;> fin_cases b <;> exact hpair
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, hbad⟩
      dsimp only at hbad
      rcases hbad with hx0 | hx1 | hxm1
      · have hx : x = 0 := sq_eq_zero_iff.mp hx0
        subst hx
        have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using hxy)
        subst hy
        exact ⟨0, rfl⟩
      · rcases sq_eq_one_iff.mp hx1 with rfl | rfl
        · have hy2 : y ^ 2 = 2 ^ 2 := by linear_combination hxy
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · have hy2 : y ^ 2 = (2 * i) ^ 2 := by linear_combination hxy - 4 * hi2
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
      · have hxsq : x ^ 2 = i ^ 2 := hxm1.trans hi2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hx | hx
        · cases hx
          have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination hxy + (2 * i) * hi2)
          cases hy
          exact ⟨5, rfl⟩
        · cases hx
          have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination hxy - (2 * i) * hi2)
          cases hy
          exact ⟨6, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective badFun hbij), Nat.card_fin]

private lemma card_e2Good_fiber_eq_four (F : Type*) [Field F]
    {i : F} (hi2 : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (k : {k : kSet F // IsFourthPower (4 * k.1 * (1 + k.1) ^ 2)}) :
    Nat.card {p : {q : {r : F × F // r.2 ^ 2 = 2 * r.1 * (1 + r.1 ^ 2)} //
        q.1.1 ^ 2 ≠ 0 ∧ q.1.1 ^ 2 ≠ 1 ∧ q.1.1 ^ 2 ≠ -1} // p.1.1.1 ^ 2 = k.1.1} = 4 := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hi0 : i ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hi2
    exact one_ne_zero (neg_eq_zero.mp hi2.symm)
  obtain ⟨w, hw⟩ := k.2
  have hk_ne : k.1.1 ≠ 0 ∧ k.1.1 ≠ 1 ∧ k.1.1 ≠ -1 := (mem_kSet_iff k.1.1).mp k.1.2
  have h1k : 1 + k.1.1 ≠ 0 := fun h ↦ hk_ne.2.2 (by linear_combination h)
  have h21k : 2 * (1 + k.1.1) ≠ 0 := mul_ne_zero h2 h1k
  have hw4_nz : w ^ 4 ≠ 0 := by
    rw [hw]; exact mul_ne_zero (mul_ne_zero h4 hk_ne.1) (pow_ne_zero 2 h1k)
  have hw_nz : w ≠ 0 := fun h ↦ hw4_nz (by rw [h, zero_pow (by decide)])
  let x₀ : F := w ^ 2 / (2 * (1 + k.1.1))
  have hx₀_sq : x₀ ^ 2 = k.1.1 := by
    have h4sq : 4 * (1 + k.1.1) ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 h1k)
    calc
      x₀ ^ 2 = w ^ 4 / (4 * (1 + k.1.1) ^ 2) := by dsimp [x₀]; rw [div_pow]; ring
      _ = (4 * k.1.1 * (1 + k.1.1) ^ 2) / (4 * (1 + k.1.1) ^ 2) := by rw [hw]
      _ = (k.1.1 * (4 * (1 + k.1.1) ^ 2)) / (4 * (1 + k.1.1) ^ 2) := by ring
      _ = k.1.1 := mul_div_cancel_right₀ _ h4sq
  have hx₀_nz : x₀ ≠ 0 := fun h ↦ hk_ne.1 (by rw [← hx₀_sq, h, zero_pow two_ne_zero])
  have hx₀_ne_neg : x₀ ≠ -x₀ := fun h ↦ h2 (by
    have h2x : (2 : F) * x₀ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2x).resolve_right hx₀_nz)
  have hw_ne_neg : w ≠ -w := fun h ↦ h2 (by
    have h2w : (2 : F) * w = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2w).resolve_right hw_nz)
  have hiw_ne_neg : i * w ≠ -(i * w) := fun h ↦ h2 (by
    have h2iw : (2 : F) * (i * w) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2iw).resolve_right (mul_ne_zero hi0 hw_nz))
  have h2x₀_eq : 2 * x₀ * (1 + x₀ ^ 2) = w ^ 2 := by
    rw [hx₀_sq]
    calc 2 * (w ^ 2 / (2 * (1 + k.1.1))) * (1 + k.1.1)
      _ = ((w ^ 2 / (2 * (1 + k.1.1))) * (2 * (1 + k.1.1))) := by ring
      _ = w ^ 2 := div_mul_cancel₀ _ h21k
  have hgood₀ : x₀ ^ 2 ≠ 0 ∧ x₀ ^ 2 ≠ 1 ∧ x₀ ^ 2 ≠ -1 := by rwa [hx₀_sq]
  have hgoodm₀ : (-x₀) ^ 2 ≠ 0 ∧ (-x₀) ^ 2 ≠ 1 ∧ (-x₀) ^ 2 ≠ -1 := by rwa [neg_sq, hx₀_sq]
  have heq2 : (i * w) ^ 2 = 2 * (-x₀) * (1 + (-x₀) ^ 2) := by
    calc (i * w) ^ 2 = -(w ^ 2) := by rw [mul_pow, hi2]; ring
      _ = 2 * (-x₀) * (1 + (-x₀) ^ 2) := by rw [← h2x₀_eq]; ring
  have heq3 : (-(i * w)) ^ 2 = 2 * (-x₀) * (1 + (-x₀) ^ 2) := by
    calc (-(i * w)) ^ 2 = (i * w) ^ 2 := neg_sq _
      _ = 2 * (-x₀) * (1 + (-x₀) ^ 2) := heq2
  let C := {r : F × F // r.2 ^ 2 = 2 * r.1 * (1 + r.1 ^ 2)}
  let CGood := {q : C // q.1.1 ^ 2 ≠ 0 ∧ q.1.1 ^ 2 ≠ 1 ∧ q.1.1 ^ 2 ≠ -1}
  let fibFun : Fin 4 → {p : CGood // p.1.1.1 ^ 2 = k.1.1}
    | ⟨0, _⟩ => ⟨⟨⟨(x₀, w), h2x₀_eq.symm⟩, hgood₀⟩, hx₀_sq⟩
    | ⟨1, _⟩ => ⟨⟨⟨(x₀, -w), by rw [neg_sq]; exact h2x₀_eq.symm⟩, hgood₀⟩, hx₀_sq⟩
    | ⟨2, _⟩ => ⟨⟨⟨(-x₀, i * w), heq2⟩, hgoodm₀⟩, (neg_sq x₀).trans hx₀_sq⟩
    | ⟨3, _⟩ => ⟨⟨⟨(-x₀, -(i * w)), heq3⟩, hgoodm₀⟩, (neg_sq x₀).trans hx₀_sq⟩
  have hbij : Function.Bijective fibFun := by
    constructor
    · intro a b hab
      have hfst : (fibFun a).1.1.1.1 = (fibFun b).1.1.1.1 :=
        congrArg (fun p : {p : CGood // p.1.1.1 ^ 2 = k.1.1} ↦ p.1.1.1.1) hab
      have hsnd : (fibFun a).1.1.1.2 = (fibFun b).1.1.1.2 :=
        congrArg (fun p : {p : CGood // p.1.1.1 ^ 2 = k.1.1} ↦ p.1.1.1.2) hab
      fin_cases a <;> fin_cases b <;> dsimp only [fibFun] at hfst hsnd <;> first
        | rfl
        | exact absurd hfst hx₀_ne_neg | exact absurd hfst.symm hx₀_ne_neg
        | exact absurd hsnd hw_ne_neg | exact absurd hsnd.symm hw_ne_neg
        | exact absurd hsnd hiw_ne_neg | exact absurd hsnd.symm hiw_ne_neg
    · rintro ⟨⟨⟨⟨x, y⟩, hxy⟩, hgood⟩, hpk⟩
      have hxsq : x ^ 2 = x₀ ^ 2 := hpk.trans hx₀_sq.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with rfl | rfl
      · have hy2 : y ^ 2 = w ^ 2 := hxy.trans h2x₀_eq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · have hy2 : y ^ 2 = (i * w) ^ 2 := by
          rw [mul_pow, hi2]
          calc y ^ 2 = 2 * (-x₀) * (1 + (-x₀) ^ 2) := hxy
            _ = -(2 * x₀ * (1 + x₀ ^ 2)) := by ring
            _ = -1 * w ^ 2 := by rw [h2x₀_eq]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective fibFun hbij), Nat.card_fin]

private lemma four_mul_card_kFourth_add_seven_eq_card_twoMul (F : Type*) [Field F] [Finite F]
    (hq1 : Nat.card F % 4 = 1) :
    4 * Nat.card {k : kSet F // IsFourthPower (4 * k.1 * (1 + k.1) ^ 2)} + 7 =
      Nat.card {p : F × F // p.2 ^ 2 = 2 * p.1 * (1 + p.1 ^ 2)} := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  obtain ⟨i, hi_sq⟩ := isSquare_neg_one_of_mod_four_eq_one hq1
  have hi2 : i ^ 2 = -1 := by linear_combination -hi_sq
  let C := {p : F × F // p.2 ^ 2 = 2 * p.1 * (1 + p.1 ^ 2)}
  let CGood := {p : C // p.1.1 ^ 2 ≠ 0 ∧ p.1.1 ^ 2 ≠ 1 ∧ p.1.1 ^ 2 ≠ -1}
  let CBad := {p : C // p.1.1 ^ 2 = 0 ∨ p.1.1 ^ 2 = 1 ∨ p.1.1 ^ 2 = -1}
  have hsplit : C ≃ CGood ⊕ CBad :=
    { toFun p :=
        if h : p.1.1 ^ 2 = 0 ∨ p.1.1 ^ 2 = 1 ∨ p.1.1 ^ 2 = -1 then
          Sum.inr ⟨p, h⟩
        else
          Sum.inl ⟨p, by push Not at h; exact h⟩
      invFun s := match s with | .inl p => p.1 | .inr p => p.1
      left_inv p := by dsimp only; split_ifs <;> rfl
      right_inv s := by
        rcases s with ⟨p, hp⟩ | ⟨p, hp⟩
        · have _ : ¬ (p.1.1 ^ 2 = 0 ∨ p.1.1 ^ 2 = 1 ∨ p.1.1 ^ 2 = -1) := by
            push Not; exact hp
          dsimp only; split_ifs; rfl
        · dsimp only; split_ifs; rfl }
  have hcard_bad : Nat.card CBad = 7 := card_e2Bad_eq_seven F hi2 h2
  let K4 := {k : kSet F // IsFourthPower (4 * k.1 * (1 + k.1) ^ 2)}
  let π : CGood → K4 := fun p ↦
    ⟨⟨p.1.1.1 ^ 2, p.2⟩, ⟨p.1.1.2, by
      calc p.1.1.2 ^ 4 = (p.1.1.2 ^ 2) ^ 2 := by ring
        _ = (2 * p.1.1.1 * (1 + p.1.1.1 ^ 2)) ^ 2 := by rw [p.1.2]
        _ = 4 * p.1.1.1 ^ 2 * (1 + p.1.1.1 ^ 2) ^ 2 := by ring⟩⟩
  have hcard_good : Nat.card CGood = 4 * Nat.card K4 := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv π).symm, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : (∑ k : K4, Fintype.card {p : CGood // π p = k}) = ∑ _k : K4, 4 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Nat.card_eq_fintype_card]
      have hfib_eq : {p : CGood // π p = k} ≃ {p : CGood // p.1.1.1 ^ 2 = k.1.1} :=
        { toFun p := ⟨p.1, congrArg (fun z : K4 ↦ z.1.1) p.2⟩
          invFun p := ⟨p.1, Subtype.ext (Subtype.ext p.2)⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      rw [Nat.card_congr hfib_eq]
      exact card_e2Good_fiber_eq_four F hi2 h2 k
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
      mul_comm]
  rw [Nat.card_congr hsplit, Nat.card_sum, hcard_good, hcard_bad]

variable {F : Type*} [Field F] [Finite F]

/-- **Theorem `\ref{Legendre elliptic curve counts}` (cleared-denominator form)**: for
`q ≡ 5 (mod 8)`, `4 * |T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}| = q - a_q - 7`, where `a_q` is
the Frobenius trace of `y² = x³ - x` over `\mathbb{F}_q`. -/
theorem four_mul_card_kAdvInfSet_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    (4 : ℤ) * (Nat.card (kAdvInfSet F) : ℤ) =
      (Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hsq1 : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  have hcard_curve := WeierstrassCurve.card_twoMulXOneAddXSq_eq_pointCount_curveX3SubX hsq1
  have htrace := (TauCeti.CurveX3SubX.curve F).frobeniusTrace_def
  have h4 := four_mul_card_kFourth_add_seven_eq_card_twoMul F (by omega)
  have heq : kAdvInfSet F = {k : kSet F | IsFourthPower (4 * k.1 * (1 + k.1) ^ 2)} :=
    kAdvInfSet_eq_isFourthPower_of_mod_eight_eq_five hq
  have hcard_k : Nat.card (kAdvInfSet F) =
      Nat.card {k : kSet F // IsFourthPower (4 * k.1 * (1 + k.1) ^ 2)} := by
    rw [heq]; rfl
  rw [← hcard_k] at h4
  omega

/-- **Theorem `\ref{Legendre elliptic curve counts}`**: for `q ≡ 5 (mod 8)`,
`|T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}| = (q - a_q - 7) / 4`, where `a_q` is the Frobenius
trace of `y² = x³ - x` over `\mathbb{F}_q`. -/
theorem card_kAdvInfSet_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    (Nat.card (kAdvInfSet F) : ℤ) =
      ((Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7) / 4 := by
  rw [← four_mul_card_kAdvInfSet_of_mod_eight_eq_five hq]
  omega

/-- Exact divisibility companion to Theorem `\ref{Legendre elliptic curve counts}`:
`4 ∣ (q - a_q - 7)` and `0 ≤ q - a_q - 7` whenever `q ≡ 5 (mod 8)`. -/
theorem four_dvd_sub_frobeniusTrace_sub_seven_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    (4 : ℤ) ∣ (Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7 ∧
      0 ≤ (Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7 := by
  have h := four_mul_card_kAdvInfSet_of_mod_eight_eq_five hq
  refine ⟨⟨Nat.card (kAdvInfSet F), by linear_combination -h⟩, by omega⟩

/-- **Corollary `\ref{SFqadvinfty population}`** (and Theorem `\ref{5mod8results}` part 3):
for `q ≡ 5 (mod 8)`, `|S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}| = (q - 1) * (q - a_q - 7) / 4`,
where `a_q` is the Frobenius trace of `y² = x³ - x` over `\mathbb{F}_q`. -/
theorem card_advInfSet_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    (Nat.card (advInfSet F) : ℤ) =
      ((Nat.card F : ℤ) - 1) *
        ((Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7) / 4 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hprod := card_advInfSet_eq_sub_one_mul_card_kAdvInfSet F
  have h4 := four_mul_card_kAdvInfSet_of_mod_eight_eq_five hq
  have hpos : 1 ≤ Nat.card F := Nat.card_pos
  have hcast : (Nat.card (advInfSet F) : ℤ) =
      ((Nat.card F : ℤ) - 1) * (Nat.card (kAdvInfSet F) : ℤ) := by
    rw [hprod, Nat.cast_mul, Int.ofNat_sub hpos, Nat.cast_one]
  rw [hcast, ← h4]
  have h4mul : ((Nat.card F : ℤ) - 1) * (4 * (Nat.card (kAdvInfSet F) : ℤ)) =
      4 * (((Nat.card F : ℤ) - 1) * (Nat.card (kAdvInfSet F) : ℤ)) := by ring
  rw [h4mul]
  omega

private lemma frobeniusTrace_curve_of_card_five (hcard : Nat.card F = 5) :
    (TauCeti.CurveX3SubX.curve F).frobeniusTrace = -2 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar, ⟨n, hn⟩, hp, hpow⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card, hcard] at hpow
  change 5 = p ^ n at hpow
  have hdvd : p ∣ 5 := hpow ▸ dvd_pow_self p hn.ne'
  rcases (Nat.dvd_prime Nat.prime_five).mp hdvd with h1 | rfl
  · exact absurd h1 hp.ne_one
  · have hn1 : n = 1 := by
      by_contra hne
      have hge2 : 2 ≤ n := by omega
      have h25 : 25 ≤ 5 ^ n :=
        (by decide : 25 = 5 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) hge2)
      rw [← hpow] at h25
      omega
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hG := WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_one_gaussianInt
      (F := F) (p := 5) (t := 1) (m := 1) (n := 0) (by decide)
      (by rw [pow_one]; exact hcard) (by decide)
    dsimp only at hG
    have hre := congrArg Zsqrtd.re hG
    change (TauCeti.CurveX3SubX.curve F).frobeniusTrace = _ at hre
    simpa using hre

private lemma frobeniusTrace_curve_of_card_thirteen (hcard : Nat.card F = 13) :
    (TauCeti.CurveX3SubX.curve F).frobeniusTrace = 6 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar, ⟨n, hn⟩, hp, hpow⟩ := FiniteField.card' F
  have hp13 : Nat.Prime 13 := by decide
  rw [← Nat.card_eq_fintype_card, hcard] at hpow
  change 13 = p ^ n at hpow
  have hdvd : p ∣ 13 := hpow ▸ dvd_pow_self p hn.ne'
  rcases (Nat.dvd_prime hp13).mp hdvd with h1 | rfl
  · exact absurd h1 hp.ne_one
  · have hn1 : n = 1 := by
      by_contra hne
      have hge2 : 2 ≤ n := by omega
      have h169 : 169 ≤ 13 ^ n :=
        (by decide : 169 = 13 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) hge2)
      rw [← hpow] at h169
      omega
    have _ : Fact (Nat.Prime 13) := ⟨hp13⟩
    have hG := WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_one_gaussianInt
      (F := F) (p := 13) (t := 1) (m := 1) (n := 1) (by decide)
      (by rw [pow_one]; exact hcard) (by decide)
    dsimp only at hG
    have hre := congrArg Zsqrtd.re hG
    change (TauCeti.CurveX3SubX.curve F).frobeniusTrace = _ at hre
    simpa using hre

/-- **Corollary `\ref{nonempty past 13}` (`T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` empty iff)**:
for `q ≡ 5 (mod 8)`, `T_{\mathbb{F}_q}^{\mathrm{adv}_\infty} = ∅` if and only if
`q = 5` or `q = 13`. -/
theorem kAdvInfSet_eq_empty_iff (hq : Nat.card F % 8 = 5) :
    kAdvInfSet F = ∅ ↔ Nat.card F = 5 ∨ Nat.card F = 13 := by
  classical
  let _ : Fintype (kAdvInfSet F) := Fintype.ofFinite _
  have h4 := four_mul_card_kAdvInfSet_of_mod_eight_eq_five hq
  constructor
  · intro hempty
    have hcard0 : Nat.card (kAdvInfSet F) = 0 := by
      rw [hempty]
      simp
    rw [hcard0] at h4
    by_contra hne
    push Not at hne
    have hge21 : 21 ≤ Nat.card F := by omega
    have hhasse : (TauCeti.CurveX3SubX.curve F).frobeniusTrace ^ 2 ≤ 4 * (Nat.card F : ℤ) :=
      (TauCeti.CurveX3SubX.curve F).frobeniusTrace_sq_le_four_mul_card
    have haq : (TauCeti.CurveX3SubX.curve F).frobeniusTrace = (Nat.card F : ℤ) - 7 := by omega
    rw [haq] at hhasse
    have hq_int : (21 : ℤ) ≤ Nat.card F := by exact_mod_cast hge21
    nlinarith
  · rintro (h5 | h13)
    · have htr := frobeniusTrace_curve_of_card_five h5
      rw [h5, htr] at h4
      have hcard0 : Nat.card (kAdvInfSet F) = 0 := by omega
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hcard0
      exact Set.eq_empty_of_isEmpty (kAdvInfSet F)
    · have htr := frobeniusTrace_curve_of_card_thirteen h13
      rw [h13, htr] at h4
      have hcard0 : Nat.card (kAdvInfSet F) = 0 := by omega
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hcard0
      exact Set.eq_empty_of_isEmpty (kAdvInfSet F)

/-- **Corollary `\ref{nonempty past 13}` (`S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` empty iff)**:
for `q ≡ 5 (mod 8)`, `S_{\mathbb{F}_q}^{\mathrm{adv}_\infty} = ∅` if and only if
`q = 5` or `q = 13`. -/
theorem advInfSet_eq_empty_iff (hq : Nat.card F % 8 = 5) :
    advInfSet F = ∅ ↔ Nat.card F = 5 ∨ Nat.card F = 13 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  rw [← kAdvInfSet_eq_empty_iff hq]
  constructor
  · intro hS
    ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hk
    have hu := (mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet (nodeOfUnitK (1 : Fˣ) k)).mpr
      (by simpa using hk)
    rw [hS] at hu
    exact hu
  · intro hT
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    have hk := (mem_advInfSet_iff_ratioOfNode_mem_kAdvInfSet u).mp hu
    rw [hT] at hk
    exact hk

/-- Nonemptiness version of Corollary `\ref{nonempty past 13}` for
`T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}`. -/
theorem kAdvInfSet_nonempty_iff (hq : Nat.card F % 8 = 5) :
    (kAdvInfSet F).Nonempty ↔ Nat.card F ≠ 5 ∧ Nat.card F ≠ 13 := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, kAdvInfSet_eq_empty_iff hq, not_or]

/-- Nonemptiness version of Corollary `\ref{nonempty past 13}` for
`S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}`. -/
theorem advInfSet_nonempty_iff (hq : Nat.card F % 8 = 5) :
    (advInfSet F).Nonempty ↔ Nat.card F ≠ 5 ∧ Nat.card F ≠ 13 := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, advInfSet_eq_empty_iff hq, not_or]

end ModEightCounts

end AGM

end Papers.arxiv_2504_07973

end
