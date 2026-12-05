module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.PathPersistence.PathComplex
public import PaperLib.AlgebraicTopology.PersistentHomology.PathPersistence.ElderPairing
public import PaperLib.AlgebraicTopology.PersistentHomology.PathPersistence.SplineBridge
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.BoundedVariation.TotalVariation

/-!
# Persistent-Homology Regularizers in 1D and 2D (`arXiv:2504.01360`, Section 4)

Formalization of the finite-dimensional and piecewise-linear persistent-homology regularization
potentials from Section 4 (*The PH-Gaussian prior*, `sn-article.tex`,
lines 1161–1208):
(1) 1D persistent-homology regularization potential $R_{1\mathrm{d}}$ (`\label{eqn19}`), nesting
chain order $\kappa_j$, Strategy II weights (`\label{strategy}`), uniform global upper bound,
exact 1D discrete and piecewise-linear TV reductions at $\alpha \equiv 1$, and Borel measurability
via order-pattern cell decomposition;
(2) 2D slice PH prior $R_{2\mathrm{d}}$ (Eq. (21), line 1201), uniform Strategy II bound, Borel
measurability, and exact 2D anisotropic discrete TV reduction.

## Main declarations

* `Papers.«arxiv-2504.01360».phAllPairs`, `Papers.«arxiv-2504.01360».card_phAllPairs_le`,
  `Papers.«arxiv-2504.01360».pairChainOrder`,
  `Papers.«arxiv-2504.01360».pairChainOrder_lt_card_phAllPairs`,
  `Papers.«arxiv-2504.01360».pairChainOrder_global`,
  `Papers.«arxiv-2504.01360».phStrategyTwoWeight`,
  `Papers.«arxiv-2504.01360».phStrategyTwoWeight_pos`,
  `Papers.«arxiv-2504.01360».strictAntiOn_phStrategyTwoFactor`,
  `Papers.«arxiv-2504.01360».phStrategyTwoWeight_lt_of_pers_lt`,
  `Papers.«arxiv-2504.01360».ph1DPotential`,
  `Papers.«arxiv-2504.01360».ph1DPotentialStrategyTwo`,
  `Papers.«arxiv-2504.01360».ph1DPotentialStrategyTwo_le`,
  `Papers.«arxiv-2504.01360».ph1DPotential_const_one_eq_mul_discreteTV`,
  `Papers.«arxiv-2504.01360».ph1DPotential_const_one_eq_mul_totalVariationOn`,
  `Papers.«arxiv-2504.01360».measurable_ph1DPotentialStrategyTwo`,
  `Papers.«arxiv-2504.01360».measurable_ph1DPotentialStrategyTwo_euclideanSpace`.
* `Papers.«arxiv-2504.01360».matrixRowSlice`, `Papers.«arxiv-2504.01360».matrixColSlice`,
  `Papers.«arxiv-2504.01360».discreteTV2D`,
  `Papers.«arxiv-2504.01360».discreteTV2D_eq_double_sum`,
  `Papers.«arxiv-2504.01360».ph2DPotential`,
  `Papers.«arxiv-2504.01360».ph2DPotentialStrategyTwo`,
  `Papers.«arxiv-2504.01360».ph2DPotentialStrategyTwo_le`,
  `Papers.«arxiv-2504.01360».ph2DPotential_const_one_eq_mul_discreteTV2D`,
  `Papers.«arxiv-2504.01360».measurable_ph2DPotentialStrategyTwo`.

## Source correspondence

* `sn-article.tex`, Section 4 (lines 1161–1208):
  * `\label{eqn19}`, `\label{strategy}`: `phAllPairs`, `pairChainOrder`, `phStrategyTwoWeight`,
    `ph1DPotential`, `ph1DPotentialStrategyTwo`, `ph1DPotential_const_one_eq_mul_discreteTV`,
    `ph1DPotential_const_one_eq_mul_totalVariationOn`.
  * Eq. (21) (line 1201): `matrixRowSlice`, `matrixColSlice`, `discreteTV2D`, `ph2DPotential`,
    `ph2DPotentialStrategyTwo`, `ph2DPotential_const_one_eq_mul_discreteTV2D`.

## Source notes

* `sn-article.tex` line 1201 (Eq. (21)) multiplies the row/column sum of $R_{1\mathrm{d}}$ by a
  second outer factor $\lambda$, yielding $\lambda^2\,\mathrm{TV}_{2\mathrm{d}}(Q)$ at
  $\alpha \equiv 1$ (`ph2DPotential_const_one_eq_mul_discreteTV2D`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open AlgebraicTopology MeasureTheory Set

/-! ### Section 1: 1D PH Prior `R_{1d}`, Strategy II `\label{strategy}`, & TV Reduction -/

section OneDimPHPrior

/-- Multiset $P(q) = P_+(q) + P_-(q) + \{(v, \tilde{v})\}$ of all persistence pairs
(`\label{eqn19}`). -/
def phAllPairs {n : ℕ} (q : Fin (n + 1) → ℝ) : Multiset (Fin (n + 1) × Fin (n + 1)) :=
  pathPosPairs q + pathNegPairs q + {(globalMinVertex q, globalMaxVertex q)}

theorem phAllPairs_def {n : ℕ} (q : Fin (n + 1) → ℝ) :
    phAllPairs q = pathPosPairs q + pathNegPairs q + {(globalMinVertex q, globalMaxVertex q)} := by
  rfl

private lemma isElderInteriorLocalMax_disjoint_neg {n : ℕ} (q : Fin (n + 1) → ℝ)
    [DecidablePred (IsElderInteriorLocalMax q)] [DecidablePred (IsElderInteriorLocalMax (-q))] :
    Disjoint (Finset.univ.filter (IsElderInteriorLocalMax q))
      (Finset.univ.filter (IsElderInteriorLocalMax (-q))) := by
  rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_filter] at h1 h2
  have ht_lt : t.1 < n := ((isElderInteriorLocalMax_def q t).mp h1.2).2.1
  have hq1 := ((isElderInteriorLocalMax_def q t).mp h1.2).2.2.2 ht_lt
  have hq2 := ((isElderInteriorLocalMax_def (-q) t).mp h2.2).2.2.2 ht_lt
  rw [elderLt_def] at hq1 hq2
  have hnot : ¬ (⟨t.1 + 1, by omega⟩ : Fin (n + 1)) < t := by change ¬ t.1 + 1 < t.1; omega
  rcases hq1 with hlt1 | ⟨_, hbad1⟩
  · rcases hq2 with hlt2 | ⟨_, hbad2⟩
    · simp only [Pi.neg_apply, neg_lt_neg_iff] at hlt2; linarith
    · exact hnot hbad2
  · exact hnot hbad1

/-- Upper bound `(phAllPairs q).card ≤ n + 1`. -/
theorem card_phAllPairs_le {n : ℕ} (q : Fin (n + 1) → ℝ) : (phAllPairs q).card ≤ n + 1 := by
  classical
  let sPos := Finset.univ.filter (IsElderInteriorLocalMax q)
  let sNeg := Finset.univ.filter (IsElderInteriorLocalMax (-q))
  have hpos_le : (pathPosPairs q).card ≤ sPos.card := by
    rw [pathPosPairs_def]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
      (by rw [Multiset.card_map, Finset.card_val])
  have hneg_le : (pathNegPairs q).card ≤ sNeg.card := by
    rw [pathNegPairs_def, Multiset.card_map, pathPosPairs_def]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
      (by rw [Multiset.card_map, Finset.card_val])
  have hsub : sPos ∪ sNeg ⊆ Finset.univ.erase (Fin.last n) := by
    intro t ht; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at ht
    rw [Finset.mem_erase]; refine ⟨fun hlast ↦ ?_, Finset.mem_univ _⟩
    have hlt_n : t.1 < n := by
      rcases ht with h | h
      · exact ((isElderInteriorLocalMax_def q t).mp h.2).2.1
      · exact ((isElderInteriorLocalMax_def (-q) t).mp h.2).2.1
    rw [hlast, Fin.val_last] at hlt_n; exact Nat.lt_irrefl n hlt_n
  have hsum_le : sPos.card + sNeg.card ≤ n := by
    rw [← Finset.card_union_of_disjoint (isElderInteriorLocalMax_disjoint_neg q)]
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel])
  rw [phAllPairs_def, Multiset.card_add, Multiset.card_add, Multiset.card_singleton]; omega

/-- Canonical nesting chain order $\kappa(p)$: count of pairs `p' ∈ phAllPairs q` enclosing the
value interval of `p` with strictly larger persistence. -/
def pairChainOrder {n : ℕ} (q : Fin (n + 1) → ℝ) (p : Fin (n + 1) × Fin (n + 1)) : ℕ := by
  classical
  exact ((phAllPairs q).filter fun p' ↦
    min (q p'.1) (q p'.2) ≤ min (q p.1) (q p.2) ∧
      max (q p.1) (q p.2) ≤ max (q p'.1) (q p'.2) ∧
      |q p.1 - q p.2| < |q p'.1 - q p'.2|).card

theorem pairChainOrder_def {n : ℕ} (q : Fin (n + 1) → ℝ) (p : Fin (n + 1) × Fin (n + 1)) :
    pairChainOrder q p =
      (by classical exact ((phAllPairs q).filter fun p' ↦
        min (q p'.1) (q p'.2) ≤ min (q p.1) (q p.2) ∧
          max (q p.1) (q p.2) ≤ max (q p'.1) (q p'.2) ∧
          |q p.1 - q p.2| < |q p'.1 - q p'.2|).card) := by rfl

/-- For every `p ∈ phAllPairs q`, `pairChainOrder q p < (phAllPairs q).card`. -/
theorem pairChainOrder_lt_card_phAllPairs {n : ℕ} (q : Fin (n + 1) → ℝ)
    {p : Fin (n + 1) × Fin (n + 1)} (hp : p ∈ phAllPairs q) :
    pairChainOrder q p < (phAllPairs q).card := by
  classical
  let P : Fin (n + 1) × Fin (n + 1) → Prop := fun p' ↦
    min (q p'.1) (q p'.2) ≤ min (q p.1) (q p.2) ∧
      max (q p.1) (q p.2) ≤ max (q p'.1) (q p'.2) ∧ |q p.1 - q p.2| < |q p'.1 - q p'.2|
  have hsum : (phAllPairs q).card =
      ((phAllPairs q).filter P).card + ((phAllPairs q).filter (fun p' ↦ ¬ P p')).card := by
    simpa [Multiset.card_add] using
      congrArg Multiset.card ((Multiset.filter_add_not P (phAllPairs q)).symm)
  have hpos : 0 < ((phAllPairs q).filter (fun p' ↦ ¬ P p')).card :=
    Multiset.card_pos_iff_exists_mem.mpr
      ⟨p, Multiset.mem_filter.mpr ⟨hp, fun h ↦ lt_irrefl _ h.2.2⟩⟩
  rw [pairChainOrder_def]; change ((phAllPairs q).filter P).card < (phAllPairs q).card; omega

/-- The global extremum pair `(globalMinVertex q, globalMaxVertex q)` has chain order `0`. -/
theorem pairChainOrder_global {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pairChainOrder q (globalMinVertex q, globalMaxVertex q) = 0 := by
  classical
  rw [pairChainOrder_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]; intro p' _ h
  have habs_p' : |q p'.1 - q p'.2| ≤ q (globalMaxVertex q) - q (globalMinVertex q) := by
    rw [abs_sub_le_iff]; constructor <;>
      linarith [q_globalMinVertex_le q p'.1, q_globalMinVertex_le q p'.2,
        q_le_globalMaxVertex q p'.1, q_le_globalMaxVertex q p'.2]
  have habs_g : |q (globalMinVertex q) - q (globalMaxVertex q)| =
      q (globalMaxVertex q) - q (globalMinVertex q) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (q_globalMinVertex_le q _))]
  linarith [h.2.2]

/-- Strategy II persistence weight (`\label{strategy}`, line 1185):
$\alpha_j(q) = (\kappa_j + 1)\theta / (1 + \beta |q(\tilde{x}_j) - q(x_j)|)$. -/
def phStrategyTwoWeight {n : ℕ} (θ β : ℝ) (q : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) × Fin (n + 1)) : ℝ :=
  ((pairChainOrder q p : ℝ) + 1) * θ * (1 / (1 + β * |q p.2 - q p.1|))

theorem phStrategyTwoWeight_def {n : ℕ} (θ β : ℝ) (q : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) × Fin (n + 1)) :
    phStrategyTwoWeight θ β q p =
      ((pairChainOrder q p : ℝ) + 1) * θ * (1 / (1 + β * |q p.2 - q p.1|)) := by rfl

@[simp, grind =]
theorem phStrategyTwoWeight_apply {n : ℕ} (θ β : ℝ) (q : Fin (n + 1) → ℝ)
    (p : Fin (n + 1) × Fin (n + 1)) :
    phStrategyTwoWeight θ β q p =
      ((pairChainOrder q p : ℝ) + 1) * θ * (1 / (1 + β * |q p.2 - q p.1|)) := by rfl

/-- Strict positivity of `Papers.«arxiv-2504.01360».phStrategyTwoWeight` for `0 < θ`, `0 ≤ β`. -/
theorem phStrategyTwoWeight_pos {n : ℕ} {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 ≤ β)
    (q : Fin (n + 1) → ℝ) (p : Fin (n + 1) × Fin (n + 1)) :
    0 < phStrategyTwoWeight θ β q p := by
  rw [phStrategyTwoWeight_apply]; have hden : 0 < 1 + β * |q p.2 - q p.1| := by positivity
  positivity

/-- Strict antitonicity of Strategy II weight factor in persistence `t ≥ 0` (`0 < θ`, `0 < β`). -/
theorem strictAntiOn_phStrategyTwoFactor (κ : ℕ) {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    StrictAntiOn (fun t : ℝ ↦ ((κ : ℝ) + 1) * θ * (1 / (1 + β * t))) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt; have ht₁_nn : 0 ≤ t₁ := ht₁
  exact mul_lt_mul_of_pos_left
    (one_div_lt_one_div_of_lt (by positivity : 0 < 1 + β * t₁) (by nlinarith)) (by positivity)

/-- At equal chain order, smaller persistence gives strictly larger Strategy II weight. -/
theorem phStrategyTwoWeight_lt_of_pers_lt {n : ℕ} {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    {q : Fin (n + 1) → ℝ} {p₁ p₂ : Fin (n + 1) × Fin (n + 1)}
    (hord : pairChainOrder q p₁ = pairChainOrder q p₂)
    (hlt : |q p₁.2 - q p₁.1| < |q p₂.2 - q p₂.1|) :
    phStrategyTwoWeight θ β q p₂ < phStrategyTwoWeight θ β q p₁ := by
  rw [phStrategyTwoWeight_apply, phStrategyTwoWeight_apply, hord]
  exact strictAntiOn_phStrategyTwoFactor (pairChainOrder q p₂) hθ hβ
    (abs_nonneg _) (abs_nonneg _) hlt

/-- 1D persistent homology regularization potential (`\label{eqn19}`). -/
def ph1DPotential {n : ℕ}
    (α : (Fin (n + 1) → ℝ) → Fin (n + 1) × Fin (n + 1) → ℝ) (lam : ℝ)
    (q : Fin (n + 1) → ℝ) : ℝ :=
  lam * ((phAllPairs q).map fun p ↦ α q p * |q p.1 - q p.2|).sum

theorem ph1DPotential_def {n : ℕ}
    (α : (Fin (n + 1) → ℝ) → Fin (n + 1) × Fin (n + 1) → ℝ) (lam : ℝ) (q : Fin (n + 1) → ℝ) :
    ph1DPotential α lam q = lam * ((phAllPairs q).map fun p ↦ α q p * |q p.1 - q p.2|).sum := by
  rfl

/-- Strategy II 1D PH regularization potential (`\label{eqn19}` + `\label{strategy}`). -/
def ph1DPotentialStrategyTwo {n : ℕ} (lam θ β : ℝ) (q : Fin (n + 1) → ℝ) : ℝ :=
  ph1DPotential (phStrategyTwoWeight θ β) lam q

theorem ph1DPotentialStrategyTwo_def {n : ℕ} (lam θ β : ℝ) (q : Fin (n + 1) → ℝ) :
    ph1DPotentialStrategyTwo lam θ β q = ph1DPotential (phStrategyTwoWeight θ β) lam q := by rfl

/-- Nonnegativity of `Papers.«arxiv-2504.01360».ph1DPotential`. -/
theorem ph1DPotential_nonneg {n : ℕ}
    {α : (Fin (n + 1) → ℝ) → Fin (n + 1) × Fin (n + 1) → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (q : Fin (n + 1) → ℝ) (hα : ∀ p ∈ phAllPairs q, 0 ≤ α q p) : 0 ≤ ph1DPotential α lam q := by
  rw [ph1DPotential_def]; refine mul_nonneg hlam (Multiset.sum_nonneg fun r hr ↦ ?_)
  rcases Multiset.mem_map.mp hr with ⟨p, hp, rfl⟩; exact mul_nonneg (hα p hp) (abs_nonneg _)

/-- Nonnegativity of `Papers.«arxiv-2504.01360».ph1DPotentialStrategyTwo`. -/
theorem ph1DPotentialStrategyTwo_nonneg {n : ℕ} {lam θ β : ℝ} (hlam : 0 ≤ lam)
    (hθ : 0 ≤ θ) (hβ : 0 ≤ β) (q : Fin (n + 1) → ℝ) : 0 ≤ ph1DPotentialStrategyTwo lam θ β q :=
  ph1DPotential_nonneg hlam q fun p _ ↦ by
    rw [phStrategyTwoWeight_apply]; have hden : 0 ≤ 1 + β * |q p.2 - q p.1| := by positivity
    positivity

/-- **Global uniform upper bound on Strategy II 1D PH prior**. -/
theorem ph1DPotentialStrategyTwo_le {n : ℕ} {lam θ β : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ)
    (hβ : 0 < β) (q : Fin (n + 1) → ℝ) :
    ph1DPotentialStrategyTwo lam θ β q ≤ lam * ((n : ℝ) + 1) ^ 2 * θ / β := by
  rw [ph1DPotentialStrategyTwo_def, ph1DPotential_def]
  have hcard : ((phAllPairs q).card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast card_phAllPairs_le q
  have hterm : ∀ p ∈ phAllPairs q,
      phStrategyTwoWeight θ β q p * |q p.1 - q p.2| ≤ ((n : ℝ) + 1) * θ / β := fun p hp ↦ by
    have hord : (pairChainOrder q p : ℝ) + 1 ≤ (n : ℝ) + 1 :=
      (by exact_mod_cast pairChainOrder_lt_card_phAllPairs q hp :
        (pairChainOrder q p : ℝ) + 1 ≤ (phAllPairs q).card).trans hcard
    have hden_pos : 0 < 1 + β * |q p.2 - q p.1| := by positivity
    have hfrac : |q p.2 - q p.1| / (1 + β * |q p.2 - q p.1|) ≤ 1 / β := by
      rw [div_le_div_iff₀ hden_pos hβ]; nlinarith [abs_nonneg (q p.2 - q p.1)]
    rw [phStrategyTwoWeight_apply, abs_sub_comm (q p.1) (q p.2)]
    calc ((pairChainOrder q p : ℝ) + 1) * θ * (1 / (1 + β * |q p.2 - q p.1|)) * |q p.2 - q p.1|
        = (((pairChainOrder q p : ℝ) + 1) * θ) *
            (|q p.2 - q p.1| / (1 + β * |q p.2 - q p.1|)) := by ring
      _ ≤ (((n : ℝ) + 1) * θ) * (1 / β) := mul_le_mul (mul_le_mul_of_nonneg_right hord hθ) hfrac
          (div_nonneg (abs_nonneg _) hden_pos.le) (by positivity)
      _ = ((n : ℝ) + 1) * θ / β := by ring
  have hsum_le :
      ((phAllPairs q).map fun p ↦ phStrategyTwoWeight θ β q p * |q p.1 - q p.2|).sum ≤
        ((phAllPairs q).card : ℝ) * (((n : ℝ) + 1) * θ / β) := by
    have h1 := Multiset.sum_le_card_nsmul _ (((n : ℝ) + 1) * θ / β) fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨p, hp, rfl⟩; exact hterm p hp
    simpa [Multiset.card_map, nsmul_eq_mul] using h1
  calc lam * ((phAllPairs q).map fun p ↦ phStrategyTwoWeight θ β q p * |q p.1 - q p.2|).sum
      ≤ lam * (((phAllPairs q).card : ℝ) * (((n : ℝ) + 1) * θ / β)) :=
        mul_le_mul_of_nonneg_left hsum_le hlam
    _ ≤ lam * (((n : ℝ) + 1) * (((n : ℝ) + 1) * θ / β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hlam
    _ = lam * ((n : ℝ) + 1) ^ 2 * θ / β := by ring

/-- **Exact discrete TV reduction at $\alpha \equiv 1$ (line 1188)**. -/
theorem ph1DPotential_const_one_eq_mul_discreteTV {n : ℕ} (lam : ℝ) (q : Fin (n + 1) → ℝ) :
    ph1DPotential (fun _ _ ↦ 1) lam q = lam * discreteTV q := by
  have hflip : ∀ m : Multiset (Fin (n + 1) × Fin (n + 1)),
      (m.map fun p ↦ (1 : ℝ) * |q p.1 - q p.2|) = m.map fun p ↦ |q p.2 - q p.1| := fun m ↦
    Multiset.map_congr rfl fun p _ ↦ by rw [one_mul, abs_sub_comm]
  rw [ph1DPotential_def, phAllPairs_def, Multiset.map_add, Multiset.map_add,
    Multiset.map_singleton, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton,
    hflip, hflip, one_mul, abs_sub_comm (q _)]
  have hrange : |q (globalMaxVertex q) - q (globalMinVertex q)| = discreteRange q := by
    rw [discreteRange_eq_sub_global, abs_of_nonneg (sub_nonneg.mpr (q_globalMinVertex_le q _))]
  rw [hrange, ← pathPersistenceDist_def, pathPersistenceDist_add_discreteRange_eq_discreteTV]

/-- **Exact continuum PL total-variation reduction at $\alpha \equiv 1$**. -/
theorem ph1DPotential_const_one_eq_mul_totalVariationOn {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (lam : ℝ) (q : Fin (n + 1) → ℝ) :
    ph1DPotential (fun _ _ ↦ 1) lam q =
      lam * (TauCeti.totalVariationOn volume ⟨Ioo (x 0) (x (Fin.last n)), isOpen_Ioo⟩
        (pathPLInterpolant x q)).toReal := by
  have htv_nn : 0 ≤ discreteTV q := by
    rw [discreteTV_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [totalVariationOn_pathPLInterpolant hx q, ENNReal.toReal_ofReal htv_nn,
    ph1DPotential_const_one_eq_mul_discreteTV]

private def cmpPattern {n : ℕ} (q : Fin (n + 1) → ℝ) : Fin (n + 1) × Fin (n + 1) → Bool :=
  fun p ↦ by classical exact decide (q p.1 < q p.2)

private lemma phAllPairs_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) : phAllPairs q₁ = phAllPairs q₂ := by
  rw [phAllPairs_def, phAllPairs_def, pathPosPairs_congr_of_lt_iff h,
    pathNegPairs_congr_of_lt_iff h, globalMinVertex_congr_of_lt_iff h,
    globalMaxVertex_congr_of_lt_iff h]

private lemma pairChainOrder_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (p : Fin (n + 1) × Fin (n + 1)) :
    pairChainOrder q₁ p = pairChainOrder q₂ p := by
  classical
  have hle : ∀ i j, q₁ i ≤ q₁ j ↔ q₂ i ≤ q₂ j := fun i j ↦ by
    rw [← not_lt, ← not_lt]; exact not_congr (h j i)
  rw [pairChainOrder_def, pairChainOrder_def, phAllPairs_congr_of_lt_iff h]
  congr 1; refine Multiset.filter_congr fun p' _ ↦ ?_
  have hmin_le : min (q₁ p'.1) (q₁ p'.2) ≤ min (q₁ p.1) (q₁ p.2) ↔
      min (q₂ p'.1) (q₂ p'.2) ≤ min (q₂ p.1) (q₂ p.2) := by simp only [min_le_iff, le_min_iff, hle]
  have hmax_le : max (q₁ p.1) (q₁ p.2) ≤ max (q₁ p'.1) (q₁ p'.2) ↔
      max (q₂ p.1) (q₂ p.2) ≤ max (q₂ p'.1) (q₂ p'.2) := by simp only [max_le_iff, le_max_iff, hle]
  have hmin_lt : min (q₁ p'.1) (q₁ p'.2) < min (q₁ p.1) (q₁ p.2) ↔
      min (q₂ p'.1) (q₂ p'.2) < min (q₂ p.1) (q₂ p.2) := by simp only [min_lt_iff, lt_min_iff, h]
  have hmax_lt : max (q₁ p.1) (q₁ p.2) < max (q₁ p'.1) (q₁ p'.2) ↔
      max (q₂ p.1) (q₂ p.2) < max (q₂ p'.1) (q₂ p'.2) := by simp only [max_lt_iff, lt_max_iff, h]
  have hgap : ∀ q : Fin (n + 1) → ℝ,
      min (q p'.1) (q p'.2) ≤ min (q p.1) (q p.2) → max (q p.1) (q p.2) ≤ max (q p'.1) (q p'.2) →
      (|q p.1 - q p.2| < |q p'.1 - q p'.2| ↔
        min (q p'.1) (q p'.2) < min (q p.1) (q p.2) ∨
          max (q p.1) (q p.2) < max (q p'.1) (q p'.2)) := fun q h1 h2 ↦ by
    rw [abs_sub_comm (q p.1) (q p.2), abs_sub_comm (q p'.1) (q p'.2),
      ← max_sub_min_eq_abs (q p.1) (q p.2), ← max_sub_min_eq_abs (q p'.1) (q p'.2)]
    constructor <;> intro hlt
    · by_contra hnot; push Not at hnot; linarith
    · rcases hlt with hlt | hlt <;> linarith
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hmin_le.mp h1, hmax_le.mp h2,
      (hgap q₂ (hmin_le.mp h1) (hmax_le.mp h2)).mpr
        (((hgap q₁ h1 h2).mp h3).imp hmin_lt.mp hmax_lt.mp)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨hmin_le.mpr h1, hmax_le.mpr h2,
      (hgap q₁ (hmin_le.mpr h1) (hmax_le.mpr h2)).mpr
        (((hgap q₂ h1 h2).mp h3).imp hmin_lt.mpr hmax_lt.mpr)⟩⟩

private lemma measurable_multiset_map_sum {α Ω : Type*} [MeasurableSpace Ω] (m : Multiset α)
    (f : α → Ω → ℝ) (hf : ∀ a ∈ m, Measurable (f a)) :
    Measurable (fun x ↦ (m.map fun a ↦ f a x).sum) := by
  induction m using Multiset.induction_on with
  | empty => simp [measurable_const]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))

/-- **Borel measurability of `Papers.«arxiv-2504.01360».ph1DPotentialStrategyTwo`** on
`Fin (n + 1) → ℝ`. -/
@[fun_prop]
theorem measurable_ph1DPotentialStrategyTwo (n : ℕ) (lam θ β : ℝ) :
    Measurable (ph1DPotentialStrategyTwo (n := n) lam θ β) := by
  classical
  let cell (π : Fin (n + 1) × Fin (n + 1) → Bool) : Set (Fin (n + 1) → ℝ) := {q | cmpPattern q = π}
  have hcell_meas : ∀ π, MeasurableSet (cell π) := fun π ↦ by
    have heq : cell π = ⋂ p : Fin (n + 1) × Fin (n + 1),
        if π p = true then {q : Fin (n + 1) → ℝ | q p.1 < q p.2}
        else {q : Fin (n + 1) → ℝ | ¬ q p.1 < q p.2} := by
      ext q; simp only [cell, mem_ofPred_eq, mem_iInter, funext_iff, cmpPattern]
      exact forall_congr' fun p ↦ by cases π p <;> simp [decide_eq_true_eq, decide_eq_false_iff_not]
    rw [heq]; refine MeasurableSet.iInter fun p ↦ ?_; split_ifs
    · exact measurableSet_lt (measurable_pi_apply p.1) (measurable_pi_apply p.2)
    · exact (measurableSet_lt (measurable_pi_apply p.1) (measurable_pi_apply p.2)).compl
  let piece (π : Fin (n + 1) × Fin (n + 1) → Bool) (q : Fin (n + 1) → ℝ) : ℝ :=
    if hne : (cell π).Nonempty then
      lam * ((phAllPairs hne.some).map fun p ↦
        (((pairChainOrder hne.some p : ℝ) + 1) * θ * (1 / (1 + β * |q p.2 - q p.1|))) *
          |q p.1 - q p.2|).sum
    else 0
  have hpiece_meas : ∀ π, Measurable (piece π) := fun π ↦ by
    dsimp only [piece]; split_ifs with hne
    · refine measurable_const.mul (measurable_multiset_map_sum _ _ fun p _ ↦ ?_)
      have hp1 : Measurable (fun q : Fin (n + 1) → ℝ ↦ q p.1) := measurable_pi_apply p.1
      have hp2 : Measurable (fun q : Fin (n + 1) → ℝ ↦ q p.2) := measurable_pi_apply p.2
      fun_prop
    · exact measurable_const
  have hdecomp : ph1DPotentialStrategyTwo (n := n) lam θ β =
      fun q ↦ ∑ π : Fin (n + 1) × Fin (n + 1) → Bool, (cell π).indicator (piece π) q := by
    ext q; rw [Finset.sum_eq_single (cmpPattern q)]
    · have hmem : q ∈ cell (cmpPattern q) := rfl
      have hne : (cell (cmpPattern q)).Nonempty := ⟨q, hmem⟩
      have hlt : ∀ i j, q i < q j ↔ hne.some i < hne.some j := fun i j ↦ by
        have hij := congrArg (fun f : Fin (n + 1) × Fin (n + 1) → Bool ↦ f (i, j)) hne.some_mem.symm
        simpa [cmpPattern, decide_eq_decide] using hij
      rw [indicator_of_mem hmem]; dsimp only [piece]
      rw [dite_eq_left hne, ph1DPotentialStrategyTwo_def, ph1DPotential_def,
        phAllPairs_congr_of_lt_iff hlt]
      congr 2; exact Multiset.map_congr rfl fun p _ ↦ by
        rw [phStrategyTwoWeight_apply, pairChainOrder_congr_of_lt_iff hlt p]
    · intro π _ hne_π
      exact indicator_of_notMem (fun (hq : cmpPattern q = π) ↦ hne_π hq.symm) _
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hdecomp]
  exact Finset.measurable_sum Finset.univ fun π _ ↦ (hpiece_meas π).indicator (hcell_meas π)

/-- Borel measurability of `ph1DPotentialStrategyTwo` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[fun_prop]
theorem measurable_ph1DPotentialStrategyTwo_euclideanSpace (n : ℕ) (lam θ β : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ph1DPotentialStrategyTwo lam θ β q.ofLp) :=
  (measurable_ph1DPotentialStrategyTwo n lam θ β).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurable

end OneDimPHPrior

/-! ### Section 2: 2D Slice PH Prior `R_{2d}` (Eq. (21), lines 1194–1208) -/

section TwoDimPHPrior

/-- Extract the `i`-th row slice `Fin (n + 1) → ℝ` of `Q`. -/
def matrixRowSlice {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (m + 1)) : Fin (n + 1) → ℝ := fun j ↦ Q i j

theorem matrixRowSlice_def {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (m + 1)) : matrixRowSlice Q i = fun j ↦ Q i j := by rfl

@[simp, grind =]
theorem matrixRowSlice_apply {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : matrixRowSlice Q i j = Q i j := by rfl

@[fun_prop]
theorem measurable_matrixRowSlice {m n : ℕ} (i : Fin (m + 1)) :
    Measurable (fun Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ ↦ matrixRowSlice Q i) :=
  measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := i) (j := j)

/-- Extract the `j`-th column slice `Fin (m + 1) → ℝ` of `Q`. -/
def matrixColSlice {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : Fin (m + 1) → ℝ := fun i ↦ Q i j

theorem matrixColSlice_def {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : matrixColSlice Q j = fun i ↦ Q i j := by rfl

@[simp, grind =]
theorem matrixColSlice_apply {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) (i : Fin (m + 1)) : matrixColSlice Q j i = Q i j := by rfl

@[fun_prop]
theorem measurable_matrixColSlice {m n : ℕ} (j : Fin (n + 1)) :
    Measurable (fun Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ ↦ matrixColSlice Q j) :=
  measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := j)

/-- Two-dimensional anisotropic discrete total variation of a matrix `Q`. -/
def discreteTV2D {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ i : Fin (m + 1), discreteTV (matrixRowSlice Q i) +
    ∑ j : Fin (n + 1), discreteTV (matrixColSlice Q j)

theorem discreteTV2D_def {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    discreteTV2D Q = ∑ i : Fin (m + 1), discreteTV (matrixRowSlice Q i) +
      ∑ j : Fin (n + 1), discreteTV (matrixColSlice Q j) := by rfl

/-- Double-sum coordinate formula for `Papers.«arxiv-2504.01360».discreteTV2D`. -/
theorem discreteTV2D_eq_double_sum {m n : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    discreteTV2D Q =
      ∑ i : Fin (m + 1), ∑ j : Fin n, |Q i j.succ - Q i j.castSucc| +
        ∑ j : Fin (n + 1), ∑ i : Fin m, |Q i.succ j - Q i.castSucc j| := by
  simp only [discreteTV2D_def, discreteTV_def, matrixRowSlice_apply, matrixColSlice_apply]

/-- Two-dimensional slice PH regularization potential (Eq. (21), line 1201). -/
def ph2DPotential {m n : ℕ}
    (α₁ : (Fin (n + 1) → ℝ) → Fin (n + 1) × Fin (n + 1) → ℝ)
    (α₂ : (Fin (m + 1) → ℝ) → Fin (m + 1) × Fin (m + 1) → ℝ)
    (lam : ℝ) (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  lam * (∑ i : Fin (m + 1), ph1DPotential α₁ lam (matrixRowSlice Q i) +
    ∑ j : Fin (n + 1), ph1DPotential α₂ lam (matrixColSlice Q j))

theorem ph2DPotential_def {m n : ℕ}
    (α₁ : (Fin (n + 1) → ℝ) → Fin (n + 1) × Fin (n + 1) → ℝ)
    (α₂ : (Fin (m + 1) → ℝ) → Fin (m + 1) × Fin (m + 1) → ℝ)
    (lam : ℝ) (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    ph2DPotential α₁ α₂ lam Q =
      lam * (∑ i : Fin (m + 1), ph1DPotential α₁ lam (matrixRowSlice Q i) +
        ∑ j : Fin (n + 1), ph1DPotential α₂ lam (matrixColSlice Q j)) := by rfl

/-- Strategy II 2D slice PH regularization potential. -/
def ph2DPotentialStrategyTwo {m n : ℕ} (lam θ β : ℝ)
    (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ph2DPotential (phStrategyTwoWeight θ β) (phStrategyTwoWeight θ β) lam Q

theorem ph2DPotentialStrategyTwo_def {m n : ℕ} (lam θ β : ℝ)
    (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    ph2DPotentialStrategyTwo lam θ β Q =
      ph2DPotential (phStrategyTwoWeight θ β) (phStrategyTwoWeight θ β) lam Q := by rfl

/-- Nonnegativity of `Papers.«arxiv-2504.01360».ph2DPotentialStrategyTwo`. -/
theorem ph2DPotentialStrategyTwo_nonneg {m n : ℕ} {lam θ β : ℝ} (hlam : 0 ≤ lam)
    (hθ : 0 ≤ θ) (hβ : 0 ≤ β) (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    0 ≤ ph2DPotentialStrategyTwo lam θ β Q := by
  rw [ph2DPotentialStrategyTwo_def, ph2DPotential_def]
  exact mul_nonneg hlam (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ ph1DPotentialStrategyTwo_nonneg hlam hθ hβ _)
    (Finset.sum_nonneg fun _ _ ↦ ph1DPotentialStrategyTwo_nonneg hlam hθ hβ _))

/-- **Global uniform upper bound on Strategy II 2D slice PH prior**. -/
theorem ph2DPotentialStrategyTwo_le {m n : ℕ} {lam θ β : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ)
    (hβ : 0 < β) (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    ph2DPotentialStrategyTwo lam θ β Q ≤
      lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) * (((m : ℝ) + 1) + ((n : ℝ) + 1)) * θ / β := by
  rw [ph2DPotentialStrategyTwo_def, ph2DPotential_def]
  have hrow : ∑ i : Fin (m + 1), ph1DPotentialStrategyTwo lam θ β (matrixRowSlice Q i) ≤
      ((m : ℝ) + 1) * (lam * ((n : ℝ) + 1) ^ 2 * θ / β) :=
    (Finset.sum_le_sum fun _ _ ↦ ph1DPotentialStrategyTwo_le hlam hθ hβ _).trans_eq
      (by simp [Finset.card_univ, Fintype.card_fin])
  have hcol : ∑ j : Fin (n + 1), ph1DPotentialStrategyTwo lam θ β (matrixColSlice Q j) ≤
      ((n : ℝ) + 1) * (lam * ((m : ℝ) + 1) ^ 2 * θ / β) :=
    (Finset.sum_le_sum fun _ _ ↦ ph1DPotentialStrategyTwo_le hlam hθ hβ _).trans_eq
      (by simp [Finset.card_univ, Fintype.card_fin])
  calc lam * (∑ i : Fin (m + 1), ph1DPotentialStrategyTwo lam θ β (matrixRowSlice Q i) +
          ∑ j : Fin (n + 1), ph1DPotentialStrategyTwo lam θ β (matrixColSlice Q j))
      ≤ lam * (((m : ℝ) + 1) * (lam * ((n : ℝ) + 1) ^ 2 * θ / β) +
          ((n : ℝ) + 1) * (lam * ((m : ℝ) + 1) ^ 2 * θ / β)) :=
        mul_le_mul_of_nonneg_left (add_le_add hrow hcol) hlam
    _ = lam ^ 2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) * (((m : ℝ) + 1) + ((n : ℝ) + 1)) * θ / β := by
        ring

/-- **Exact 2D anisotropic discrete TV reduction at $\alpha \equiv 1$** (Eq. (21), line 1201). -/
theorem ph2DPotential_const_one_eq_mul_discreteTV2D {m n : ℕ} (lam : ℝ)
    (Q : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    ph2DPotential (fun _ _ ↦ 1) (fun _ _ ↦ 1) lam Q = lam ^ 2 * discreteTV2D Q := by
  rw [ph2DPotential_def, discreteTV2D_def]
  simp_rw [ph1DPotential_const_one_eq_mul_discreteTV, ← Finset.mul_sum]; ring

/-- Borel measurability of `Papers.«arxiv-2504.01360».ph2DPotentialStrategyTwo`. -/
@[fun_prop]
theorem measurable_ph2DPotentialStrategyTwo (m n : ℕ) (lam θ β : ℝ) :
    Measurable (ph2DPotentialStrategyTwo (m := m) (n := n) lam θ β) := by
  rw [show ph2DPotentialStrategyTwo (m := m) (n := n) lam θ β =
      fun Q ↦ lam * (∑ i : Fin (m + 1), ph1DPotentialStrategyTwo lam θ β (matrixRowSlice Q i) +
        ∑ j : Fin (n + 1), ph1DPotentialStrategyTwo lam θ β (matrixColSlice Q j)) from rfl]
  exact measurable_const.mul
    ((Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_ph1DPotentialStrategyTwo n lam θ β).comp (measurable_matrixRowSlice i)).add
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_ph1DPotentialStrategyTwo m lam θ β).comp (measurable_matrixColSlice j)))

end TwoDimPHPrior

end Papers.arxiv_2504_01360
