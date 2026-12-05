module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.TowerExamples

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Explicit Branched $\mathbb{Z}_3$-Tower Example (§7, Example 2)

Formalizes Example 2 of Section 7 of Gambheera and Vallières
(`arXiv:2508.07373v1`) under standard Lean axioms on `TauCeti.SerreGraph`, constructing the
second branched $\mathbb{Z}_3$-tower revisited from Gambheera–Vallières (2024, §6) and proving:
- Base graph connectedness (`ex72_connected`), level connectedness for all $n \ge 0$
  (`ex72_levelGraph_connected`), and base invariants (`ex72_base_invariants`).
- Euler characteristic $\chi(X_n) = 3(-2 \cdot 3^{n-1} + 1)$ and $\mathrm{ord}_3(\chi(X_n)) = 1$
  for $n \ge 1$ (`ex72_eulerChar_levelGraph`).
- Rational derivative polynomial $Q_0(T) = \frac{4}{3} T - 2$ (`ex72_tcRatPoly`).
- Ramified layer $j = 1$ evaluation $h_{X_n}(1, \psi) = 5 \cdot 3^n$ and invariants
  $\lambda_1 = 2, \nu_1 = 0$ (`ex72_ram_layer1`).
- Unramified power series
  $g(T) = 1 - T^2 + T^3 - \cdots \in \mathbb{Z}_3\llbracket T \rrbracket$ with
  $\mu_{\mathrm{unr}} = \lambda_{\mathrm{unr}} = 0$ and unramified evaluations for
  $1 < j \le n$ (`ex72_unramifiedPowerSeries`, `ex72_unramified_eval`).
- Algebraic Iwasawa invariants
  $\mu(\mathrm{Pic}^0_\Lambda) = 0, \lambda(\mathrm{Pic}^0_\Lambda) = 2$ and exact
  spanning-tree formula $\mathrm{ord}_3(\kappa(X_n)) = 2n - 1$ for $n \ge 1$
  (`ex72_pic0Lambda_invariants`, `ex72_spanningTree_ord`).

## Main declarations

- **Example 7.2 ($p = 3$, $\mu = 0$)**: `ex72BaseGraph`, `ex72Tower`, `ex72_connected`,
  `ex72_levelGraph_connected`, `ex72_base_invariants`, `ex72_eulerChar_levelGraph`,
  `ex72_tcRatPoly`, `ex72_ram_layer1`, `ex72_unramifiedPowerSeries`, `ex72_unramified_eval`,
  `ex72_pic0Lambda_invariants`, `ex72_spanningTree_ord`.

## Source correspondence

- §7, Example 2 (`arXiv:2508.07373v1` lines 2132–2146): `ex72BaseGraph` through
  `ex72_spanningTree_ord`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ZpVoltageTower
noncomputable section
open Finset Polynomial TauCeti TauCeti.SerreGraph

/-! ### §0. Shared $3$-adic and Power Series Helpers for Examples 7.2 and 7.3 -/

section P3Helpers

/-- The alternating unramified series `3 - (1 + X) - (1 + X)⁻¹` over `ℤ_[3]` equals
`1 + ∑_{k ≥ 2} (-1)^{k-1} X^k` and is a unit in `ℤ_[3]⟦X⟧`. -/
private lemma ex72_series_formula :
    let g0 : ℤ_[3]⟦X⟧ := 3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
      PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3])
    g0 * (1 + PowerSeries.X) = 1 + PowerSeries.X - PowerSeries.X ^ 2 ∧
      (PowerSeries.coeff 0 g0 = 1 ∧ PowerSeries.coeff 1 g0 = 0 ∧
        ∀ k : ℕ, 2 ≤ k → PowerSeries.coeff k g0 = (-1 : ℤ_[3]) ^ (k - 1)) ∧
      IsUnit g0 := by
  set g0 : ℤ_[3]⟦X⟧ := 3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
    PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3])
  have hb1 : PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) = 1 + PowerSeries.X := by
    simpa only [Nat.cast_one, pow_one] using PowerSeries.binomialSeries_nat (A := ℤ_[3]) 1
  have hbm1 : PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) * (1 + PowerSeries.X) = 1 := by
    rw [← hb1, ← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]
  have hmul : g0 * (1 + PowerSeries.X) = 1 + PowerSeries.X - PowerSeries.X ^ 2 := by
    dsimp only [g0]
    rw [sub_mul, sub_mul, hb1, hbm1]
    ring
  have hcoeff_X_mul (f : ℤ_[3]⟦X⟧) (n : ℕ) :
      PowerSeries.coeff (n + 1) (f * PowerSeries.X) = PowerSeries.coeff n f := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single n]
    · simp [PowerSeries.coeff_X]
    · intro k hk hne
      rw [PowerSeries.coeff_X]
      split_ifs with hk1
      · exfalso; apply hne; rw [Finset.mem_range] at hk; omega
      · rw [mul_zero]
    · intro hn; exfalso; apply hn; rw [Finset.mem_range]; omega
  have hcoeff_X_zero (f : ℤ_[3]⟦X⟧) : PowerSeries.coeff 0 (f * PowerSeries.X) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.range_one, Finset.sum_singleton]
    simp [PowerSeries.coeff_X]
  have hc_eq (n : ℕ) :
      PowerSeries.coeff n g0 + (if n = 0 then 0 else PowerSeries.coeff (n - 1) g0) =
        PowerSeries.coeff n (1 + PowerSeries.X - PowerSeries.X ^ 2) := by
    have h := congrArg (PowerSeries.coeff n) hmul
    rcases n with _ | m
    · rw [mul_add, mul_one, map_add, hcoeff_X_zero, add_zero] at h
      simpa only [↓reduceIte, add_zero] using h
    · rw [mul_add, mul_one, map_add, hcoeff_X_mul] at h
      simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] using h
  have hc_rhs (n : ℕ) : PowerSeries.coeff n (1 + PowerSeries.X - PowerSeries.X ^ 2 : ℤ_[3]⟦X⟧) =
      (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0) := by
    rw [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hc0 : PowerSeries.coeff 0 g0 = 1 := by
    have h0 := (hc_eq 0).trans (hc_rhs 0)
    norm_num at h0
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  have hc1 : PowerSeries.coeff 1 g0 = 0 := by
    have h1 := (hc_eq 1).trans (hc_rhs 1)
    norm_num at h1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hc0, add_eq_right] at h1
    exact h1
  have hc2 : PowerSeries.coeff 2 g0 = (-1 : ℤ_[3]) ^ (2 - 1) := by
    have h2 := (hc_eq 2).trans (hc_rhs 2)
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_one_sub_one, hc1, add_zero,
      OfNat.ofNat_ne_one, zero_sub] at h2
    norm_num at h2 ⊢; exact h2
  have hge : ∀ k : ℕ, 2 ≤ k → PowerSeries.coeff k g0 = (-1 : ℤ_[3]) ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hc2
    | succ k hk ih =>
      have hstep := (hc_eq (k + 1)).trans (hc_rhs (k + 1))
      have hne0 : k + 1 ≠ 0 := by omega
      have hne1 : k + 1 ≠ 1 := by omega
      have hne2 : k + 1 ≠ 2 := by omega
      simp only [hne0, hne1, hne2, ↓reduceIte, Nat.add_sub_cancel, ih, add_zero, sub_zero] at hstep
      have hsum0 := eq_neg_of_add_eq_zero_left hstep
      rw [hsum0, show (k + 1 - 1 : ℕ) = (k - 1) + 1 by omega, pow_succ', neg_one_mul]
  have hunit : IsUnit g0 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff g0 = 1 := by
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc0
    rw [hcc]; exact isUnit_one
  exact ⟨hmul, ⟨hc0, hc1, hge⟩, hunit⟩

/-- Standard `3`-adic valuation helper `ord_3(3^a * b) = a` when `¬ (3 : ℤ) ∣ b` and `b ≠ 0`. -/
private lemma padicOrd_three_pow_mul_int (a : ℕ) {b : ℤ} (hb : b ≠ 0) (hndvd : ¬ (3 : ℤ) ∣ b) :
    padicOrd 3 ((3 : ℂ_[3]) ^ a * (b : ℂ_[3])) = ↑(a : ℝ) := by
  rw [padicOrd_mul, padicOrd_pow, show (3 : ℂ_[3]) = ((3 : ℕ) : ℂ_[3]) by norm_num,
    padicOrd_p, padicOrd_intCast_of_ne_zero 3 hb]
  have hv0 : padicValInt 3 b = 0 := by
    rw [padicValInt, multiplicity_eq_zero_of_not_dvd (fun h ↦ hndvd (Int.natCast_dvd.mpr h))]
  rw [hv0, Nat.cast_zero, WithTop.coe_zero, add_zero, nsmul_one]
  rfl

/-- Unramified evaluation at `u = 1` for a two-vertex tower with `maxRamExp = 1` (`1 < j ≤ n`). -/
private lemma two_vertex_fin2_unramified_eval_single {X : SerreGraph}
    [Fintype X.V] [DecidableEq X.V] [Fintype X.E] (T : ZpVoltageTower 3 X)
    (hmax_eq : T.maxRamExp = 1)
    {n j : ℕ} (hj : 1 < j) (hjn : j ≤ n) {ψ : DualChars ℂ_[3] (levelGroup 3 n)}
    (hψ : ψ ∈ levelCharsOfOrder ℂ_[3] 3 n j) :
    let _ := T.instFintypeLevelGraphE n
    (artinHChar ℂ_[3] (levelGroup 3 n) (T.levelGraph n) ψ).eval 1 =
      evalAtRootSubOne 3 T.unramifiedPowerSeries (ψ (Multiplicative.ofAdd 1) : ℂ_[3]) :=
  unr_i_eval_eq T (hmax_eq ▸ hj) hjn hψ

end P3Helpers

/-! ### §1. Example 7.2 ($p = 3$, $n_1 = k_2 = 1$, $\mu = 0$) -/

section Example72

/-- Base Serre graph `X` of Example 7.2: two vertices `0, 1`, one loop at `0` (`0 ↔ 1`), one
undirected bridge between `0` and `1` (`2 ↔ 3`), and one loop at `1` (`4 ↔ 5`). -/
abbrev ex72BaseGraph : SerreGraph where
  V := Fin 2
  E := Fin 6
  src | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
  rev | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  rev_rev := by decide
  rev_ne := by decide

/-- Branched $\mathbb{Z}_3$-tower data $(X, \mathcal{G}, \alpha)$ of Example 7.2:
$G_{v_0} = 1$, $G_{v_1} = 3\mathbb{Z}_3$, loop voltages $\pm 1$ at both vertices, bridge voltage
$0$. -/
def ex72Tower : ZpVoltageTower 3 ex72BaseGraph where
  𝒢 v := if v = 0 then ⊥ else Iwasawa.padicIntClosedLevel 3 1
  α | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => -1
  α_rev s := by fin_cases s <;> norm_num

private lemma ex72_valency :
    valency ex72BaseGraph 0 = 3 ∧ valency ex72BaseGraph 1 = 3 := by
  have h0 : outgoingDarts ex72BaseGraph 0 = {0, 1, 2} := by
    ext s; rw [mem_outgoingDarts]; fin_cases s <;> decide
  have h1 : outgoingDarts ex72BaseGraph 1 = {3, 4, 5} := by
    ext s; rw [mem_outgoingDarts]; fin_cases s <;> decide
  rw [valency_eq_card_outgoingDarts, valency_eq_card_outgoingDarts, h0, h1]
  exact ⟨by decide, by decide⟩

private lemma ex72_adjCount :
    adjCount ex72BaseGraph 0 0 = 2 ∧ adjCount ex72BaseGraph 0 1 = 1 ∧
      adjCount ex72BaseGraph 1 0 = 1 ∧ adjCount ex72BaseGraph 1 1 = 2 := by
  have hf00 : (Finset.univ.filter fun s : Fin 6 ↦
      ex72BaseGraph.src s = 0 ∧ ex72BaseGraph.tgt s = 0) = {0, 1} := by
    ext s; fin_cases s <;> decide
  have hf01 : (Finset.univ.filter fun s : Fin 6 ↦
      ex72BaseGraph.src s = 1 ∧ ex72BaseGraph.tgt s = 0) = {3} := by
    ext s; fin_cases s <;> decide
  have hf10 : (Finset.univ.filter fun s : Fin 6 ↦
      ex72BaseGraph.src s = 0 ∧ ex72BaseGraph.tgt s = 1) = {2} := by
    ext s; fin_cases s <;> decide
  have hf11 : (Finset.univ.filter fun s : Fin 6 ↦
      ex72BaseGraph.src s = 1 ∧ ex72BaseGraph.tgt s = 1) = {4, 5} := by
    ext s; fin_cases s <;> decide
  simp only [adjCount_def, hf00, hf01, hf10, hf11]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The base graph `ex72BaseGraph` is connected. -/
theorem ex72_connected : ex72BaseGraph.Connected :=
  baseGraph_connected_of_bridge 0 1 (fun v ↦ by fin_cases v <;> simp) 2 rfl rfl

/-- Every finite layer `ex72Tower.levelGraph n` ($n \ge 0$) is connected. -/
theorem ex72_levelGraph_connected (n : ℕ) : (ex72Tower.levelGraph n).Connected :=
  levelGraph_connected_of_loop_bridge ex72Tower 0 1 (fun v ↦ by fin_cases v <;> simp)
    0 rfl rfl rfl 2 rfl rfl rfl n

/-- Base invariants of Example 7.2: `eulerChar = -1`, `spanningTreeCount = 1`,
`ramifiedFinset = {1}`, `unramifiedFinset = {0}`, `ramExp 1 = 1`, and `maxRamExp = 1`. -/
theorem ex72_base_invariants :
    eulerChar ex72BaseGraph = -1 ∧ spanningTreeCount ex72BaseGraph = 1 ∧
      ex72Tower.ramifiedFinset = {1} ∧ ex72Tower.unramifiedFinset = {0} ∧
      (∀ hv : ex72Tower.𝒢 1 ≠ ⊥, ex72Tower.ramExp 1 hv = 1) ∧ ex72Tower.maxRamExp = 1 := by
  have hχ : eulerChar ex72BaseGraph = -1 := by
    have hV : Fintype.card ex72BaseGraph.V = 2 := by decide
    have hE6 : Fintype.card ex72BaseGraph.E = 6 := by decide
    have hE : Nat.card ex72BaseGraph.GeomEdge = 3 := by
      have h2 := two_mul_card_geomEdge ex72BaseGraph; omega
    rw [eul_form, hV, hE]; norm_num
  have hκ : spanningTreeCount ex72BaseGraph = 1 := by
    have hL := adjugate_laplacianMatrix_eq_spanningTreeCount ex72BaseGraph ℤ 0 0
    have hL' : (laplacianMatrix ex72BaseGraph ℤ).adjugate 0 0 =
        (laplacianMatrix ex72BaseGraph ℤ) 1 1 := by
      rw [Matrix.adjugate_fin_two]; rfl
    rw [hL', laplacianMatrix_apply, degMatrix_apply_eq, adjMatrix_apply_eq_adjCount,
      ex72_valency.2, ex72_adjCount.2.2.2] at hL
    norm_num at hL
    exact_mod_cast hL.symm
  have hram : ex72Tower.ramifiedFinset = {1} := by
    ext v; rw [ex72Tower.mem_ramifiedFinset]; fin_cases v
    · simp [ex72Tower]
    · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp [ex72Tower, Iwasawa.padicIntClosedLevel_ne_bot]⟩
  have hunr : ex72Tower.unramifiedFinset = {0} := by
    ext v; rw [ex72Tower.mem_unramifiedFinset]; fin_cases v
    · simp [ex72Tower]
    · simp [ex72Tower, Iwasawa.padicIntClosedLevel_ne_bot]
  have hk1 : ∀ hv : ex72Tower.𝒢 1 ≠ ⊥, ex72Tower.ramExp 1 hv = 1 := fun hv ↦
    (ex72Tower.eq_ramExp_of_𝒢_eq 1 hv (by simp [ex72Tower])).symm
  have hmax : ex72Tower.maxRamExp = 1 := by
    rw [ZpVoltageTower.maxRamExp_def]
    refine le_antisymm (Finset.sup_le fun ⟨v, hv⟩ _ ↦ ?_) ?_
    · have hv1 : v = 1 := by rw [hram, Finset.mem_singleton] at hv; exact hv
      subst hv1; rw [hk1 _]
    · have h1_mem : (1 : ex72BaseGraph.V) ∈ ex72Tower.ramifiedFinset := by
        rw [hram]; exact Finset.mem_singleton_self 1
      calc 1 = ex72Tower.ramExp 1 ((ex72Tower.mem_ramifiedFinset 1).mp h1_mem) := (hk1 _).symm
        _ ≤ _ := Finset.le_sup (f := fun v : ex72Tower.ramifiedFinset ↦
          ex72Tower.ramExp v.1 ((ex72Tower.mem_ramifiedFinset v.1).mp v.2))
          (Finset.mem_attach _ ⟨1, h1_mem⟩)
  exact ⟨hχ, hκ, hram, hunr, hk1, hmax⟩

/-- Euler characteristic and $3$-adic valuation in Example 7.2: for $n \ge 1$,
$\chi(X_n) = 3(-2 \cdot 3^{n-1} + 1)$ and $\mathrm{ord}_3(\chi(X_n)) = 1$. -/
theorem ex72_eulerChar_levelGraph {n : ℕ} (hn : 1 ≤ n) :
    eulerChar (ex72Tower.levelGraph n) = 3 * (-2 * (3 ^ (n - 1) : ℤ) + 1) ∧
      eulerChar (ex72Tower.levelGraph n) < 0 ∧
      padicOrd 3 (eulerChar (ex72Tower.levelGraph n) : ℂ_[3]) = ↑(1 : ℝ) := by
  have hχ_eq := eulerChar_levelGraph_eq ex72Tower ex72_connected
    (ex72_base_invariants.2.2.2.2.2.symm ▸ hn)
  have hram := ex72_base_invariants.2.2.1
  have hcard : ex72Tower.ramifiedFinset.card = 1 := by rw [hram, Finset.card_singleton]
  have h1_mem : (1 : ex72BaseGraph.V) ∈ ex72Tower.ramifiedFinset := by
    rw [hram]; exact Finset.mem_singleton_self 1
  have hsum : (∑ v ∈ ex72Tower.ramifiedFinset.attach,
      (3 : ℤ) ^ ex72Tower.ramExp v.1 ((ex72Tower.mem_ramifiedFinset v.1).mp v.2)) = 3 := by
    rw [Finset.sum_eq_single (⟨1, h1_mem⟩ : ex72Tower.ramifiedFinset)]
    · rw [ex72_base_invariants.2.2.2.2.1, pow_one]
    · intro v _ hv
      exfalso; apply hv; apply Subtype.ext
      have hv_mem : v.1 ∈ ({1} : Finset ex72BaseGraph.V) := hram ▸ v.2
      exact Finset.mem_singleton.mp hv_mem
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, h1_mem⟩) hnot
  rw [ex72_base_invariants.1, hcard] at hχ_eq
  have hχ_eq' : eulerChar (ex72Tower.levelGraph n) = (3 : ℤ) ^ n * (-1 - (1 : ℕ)) + 3 := by
    convert hχ_eq using 2
    exact hsum.symm
  have hpow : (3 ^ n : ℤ) = 3 * 3 ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hχ : eulerChar (ex72Tower.levelGraph n) = 3 * (-2 * (3 ^ (n - 1) : ℤ) + 1) := by
    rw [hχ_eq', hpow]; ring
  have hpow1 : (1 : ℤ) ≤ 3 ^ (n - 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.zero_le (n - 1))
  have hneg : eulerChar (ex72Tower.levelGraph n) < 0 := by rw [hχ]; nlinarith
  have hndvd : ¬ (3 : ℤ) ∣ (-2 * (3 ^ (n - 1) : ℤ) + 1) := fun hd ↦ by
    rcases eq_or_ne (n - 1) 0 with h0 | hpos
    · rw [h0, pow_zero] at hd; norm_num at hd
    · have h3dvd : (3 : ℤ) ∣ (-2 * (3 ^ (n - 1) : ℤ)) :=
        dvd_mul_of_dvd_right (dvd_pow_self 3 hpos) (-2)
      have h1 := dvd_sub hd h3dvd
      norm_num at h1
  have hord : padicOrd 3 (eulerChar (ex72Tower.levelGraph n) : ℂ_[3]) = ↑(1 : ℝ) := by
    have heq : (eulerChar (ex72Tower.levelGraph n) : ℂ_[3]) =
        (3 : ℂ_[3]) ^ 1 * ((-2 * (3 ^ (n - 1) : ℤ) + 1 : ℤ) : ℂ_[3]) := by
      rw [hχ, pow_one]; push_cast; ring
    have hne : (-2 * (3 ^ (n - 1) : ℤ) + 1 : ℤ) ≠ 0 := by nlinarith
    rw [heq]
    simpa using padicOrd_three_pow_mul_int 1 hne hndvd
  exact ⟨hχ, hneg, hord⟩

/-- For Example 7.2, $Q_0(T) = \frac{4}{3} T - 2$, so $h'_{X_n}(1, \psi_0) = 4 \cdot 3^{n-1} - 2$
for $n \ge 1$, $\lambda_0 = 0$, $\nu_0 = 0$, and $\mathrm{ord}_3(h'_{X_n}(1, \psi_0)) = 0$ for
$n \ge 1$. -/
theorem ex72_tcRatPoly :
    tcRatPoly ex72Tower = Polynomial.C (4 / 3 : ℚ) * Polynomial.X - 2 ∧
      (tcRatPoly ex72Tower).natTrailingDegree = 0 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        (Polynomial.derivative (artinHChar ℂ_[3] (levelGroup 3 n)
          (ex72Tower.levelGraph n) (1 : DualChars ℂ_[3] (levelGroup 3 n)))).eval 1 =
            4 * (3 : ℂ_[3]) ^ (n - 1) - 2 ∧
        padicOrd 3 ((Polynomial.derivative (artinHChar ℂ_[3] (levelGroup 3 n)
          (ex72Tower.levelGraph n) (1 : DualChars ℂ_[3] (levelGroup 3 n)))).eval 1) =
            ↑(0 : ℝ) := by
  have hQ0 : tcRatPoly ex72Tower = Polynomial.C (4 / 3 : ℚ) * Polynomial.X - 2 := by
    rw [tcRatPoly_explicit ex72Tower ex72_connected, ex72_base_invariants.2.1, Nat.cast_one,
      one_mul, Fin.sum_univ_two]
    have hcf0 : tcCfun ex72Tower 0 = 1 :=
      tcCfun_of_eq_bot ex72Tower (by simp [ex72Tower])
    have hcf1 : tcCfun ex72Tower 1 = Polynomial.C (1 / 3 : ℚ) * Polynomial.X := by
      rw [tcCfun_of_ne_bot ex72Tower (by simp [ex72Tower, Iwasawa.padicIntClosedLevel_ne_bot]),
        ex72_base_invariants.2.2.2.2.1]
      norm_num
    have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton, ex72_valency.1, ex72_valency.2,
      hcf0, hcf1]
    simp only [Nat.cast_ofNat, mul_one]
    have h3 : (3 : Polynomial ℚ) * (Polynomial.C (1 / 3 : ℚ) * Polynomial.X) = Polynomial.X := by
      rw [show (3 : Polynomial ℚ) = Polynomial.C 3 from rfl, ← mul_assoc, ← map_mul]
      norm_num
    have h4 : Polynomial.C (1 / 3 : ℚ) * Polynomial.X + Polynomial.X =
        Polynomial.C (4 / 3 : ℚ) * Polynomial.X := by
      rw [← add_one_mul (Polynomial.C (1 / 3 : ℚ)) Polynomial.X]
      congr 1; rw [← map_one Polynomial.C, ← map_add]; norm_num
    linear_combination h3 + h4
  have htd : (tcRatPoly ex72Tower).natTrailingDegree = 0 := by
    rw [hQ0]
    exact Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp))
  refine ⟨hQ0, htd, fun {n} hn ↦ ?_⟩
  have hev := tcRatPoly_map_eq_eval ex72Tower (ex72_base_invariants.2.2.2.2.2.symm ▸ hn)
  rw [hQ0, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat] at hev
  have h43 : (Rat.castHom ℂ_[3]) (4 / 3 : ℚ) * ((3 : ℕ) : ℂ_[3]) ^ n =
      4 * (3 : ℂ_[3]) ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
    have h3 : (3 : ℂ_[3]) ≠ 0 := by norm_num
    rw [Rat.coe_castHom, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Nat.cast_ofNat]
    field_simp [h3]
  rw [h43] at hev
  refine ⟨hev, ?_⟩
  have hval : 4 * (3 : ℂ_[3]) ^ (n - 1) - 2 =
      (3 : ℂ_[3]) ^ 0 * ((4 * (3 ^ (n - 1) : ℤ) - 2 : ℤ) : ℂ_[3]) := by
    rw [pow_zero, one_mul]; push_cast; ring
  have hpow1 : (1 : ℤ) ≤ 3 ^ (n - 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.zero_le (n - 1))
  have hne : (4 * (3 ^ (n - 1) : ℤ) - 2 : ℤ) ≠ 0 := by nlinarith
  have hndvd : ¬ (3 : ℤ) ∣ (4 * (3 ^ (n - 1) : ℤ) - 2 : ℤ) := fun hd ↦ by
    rcases eq_or_ne (n - 1) 0 with h0 | hpos
    · rw [h0, pow_zero] at hd; norm_num at hd
    · have h3dvd : (3 : ℤ) ∣ 4 * (3 ^ (n - 1) : ℤ) :=
        dvd_mul_of_dvd_right (dvd_pow_self 3 hpos) 4
      have h2 := dvd_sub h3dvd hd
      norm_num at h2
  rw [hev, hval]
  simpa using padicOrd_three_pow_mul_int 0 hne hndvd

private lemma ex72_ram_eval_aux {n : ℕ} (hn : 1 ≤ n)
    {ψ : DualChars ℂ_[3] (levelGroup 3 n)}
    (hψ : ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1) :
    let _ := ex72Tower.instFintypeLevelGraphE n
    (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1 =
      5 * (3 : ℂ_[3]) ^ n := by
  classical
  have hjn : 1 ≤ n := hn
  let eU : Fin 2 ≃ UnramifiedFor (ex72Tower.levelSubgroup n) ψ :=
    { toFun := fun v ↦ ⟨v, by
        fin_cases v
        · intro x hx
          rw [ex72Tower.levelSubgroup_eq_bot_of_eq_bot n (by simp [ex72Tower])] at hx
          rw [Subgroup.mem_bot.mp hx]; exact ψ.ker.one_mem
        · have hv1 : ex72Tower.𝒢 1 ≠ ⊥ := by simp [ex72Tower, Iwasawa.padicIntClosedLevel_ne_bot]
          have hk1 : ex72Tower.ramExp 1 hv1 = 1 := ex72_base_invariants.2.2.2.2.1 hv1
          change ex72Tower.levelSubgroup n (1 : ex72BaseGraph.V) ≤ ψ.ker
          rw [levelSubgroup_le_ker_iff ex72Tower hjn hψ hv1, hk1]⟩
      invFun := fun u ↦ u.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype (UnramifiedFor (ex72Tower.levelSubgroup n) ψ) := Fintype.ofEquiv (Fin 2) eU
  have hev := eval_one_artinHChar_voltage ℂ_[3] ex72BaseGraph (ex72Tower.levelSubgroup n)
    (ex72Tower.levelVoltage n) (ex72Tower.isVoltageAssignment_levelVoltage n) ψ
  set ζ : ℂ_[3] := (ψ (Multiplicative.ofAdd 1) : ℂ_[3])
  have hprim : IsPrimitiveRoot ζ 3 := by
    simpa only [pow_one] using (mem_levelCharsOfOrder_iff_isPrimitiveRoot n 1 ψ).mp hψ
  have hζ_pow : ζ ^ 3 ^ n = 1 := pow_level_of_isPrimitiveRoot hjn hprim
  have hζ_inv : ζ ^ (PadicInt.toZModPow n (-1 : ℤ_[3])).val = ζ⁻¹ :=
    zeta_inv_eq_sub_one_pow hζ_pow
  have hζ_1 : ζ ^ (PadicInt.toZModPow n (1 : ℤ_[3])).val = ζ := by
    have : Fact (1 < 3 ^ n) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
    rw [map_one, ZMod.val_one, pow_one]
  have hζ_0 : ζ ^ (PadicInt.toZModPow n (0 : ℤ_[3])).val = 1 := by simp
  have hζ_add : ζ + ζ⁻¹ = -1 := zeta_add_inv_of_isPrimitiveRoot_three hprim
  have hdet1 : (unramifiedVoltageDegMatrix ℂ_[3] ex72BaseGraph (ex72Tower.levelSubgroup n) ψ -
      (unramifiedVoltageAdjMatrix ℂ_[3] ex72BaseGraph (ex72Tower.levelSubgroup n) ψ
        (ex72Tower.levelVoltage n)).map (charAlgHom ψ)).det = 15 := by
    rw [← Matrix.det_submatrix_equiv_self eU, Matrix.det_fin_two]
    have hf00 : (Finset.univ.filter fun s : Fin 6 ↦
        ex72BaseGraph.src s = 0 ∧ ex72BaseGraph.tgt s = 0) = {0, 1} := by
      ext s; fin_cases s <;> decide
    have hf01 : (Finset.univ.filter fun s : Fin 6 ↦
        ex72BaseGraph.src s = 1 ∧ ex72BaseGraph.tgt s = 0) = {3} := by
      ext s; fin_cases s <;> decide
    have hf10 : (Finset.univ.filter fun s : Fin 6 ↦
        ex72BaseGraph.src s = 0 ∧ ex72BaseGraph.tgt s = 1) = {2} := by
      ext s; fin_cases s <;> decide
    have hf11 : (Finset.univ.filter fun s : Fin 6 ↦
        ex72BaseGraph.src s = 1 ∧ ex72BaseGraph.tgt s = 1) = {4, 5} := by
      ext s; fin_cases s <;> decide
    have hentry (u v : Fin 2) :
        (unramifiedVoltageDegMatrix ℂ_[3] ex72BaseGraph (ex72Tower.levelSubgroup n) ψ -
          (unramifiedVoltageAdjMatrix ℂ_[3] ex72BaseGraph (ex72Tower.levelSubgroup n) ψ
            (ex72Tower.levelVoltage n)).map (charAlgHom ψ)) (eU u) (eU v) =
        (if u = v then (valency ex72BaseGraph u : ℂ_[3]) else 0) -
          ∑ s ∈ Finset.univ.filter (fun s : Fin 6 ↦
              ex72BaseGraph.src s = v ∧ ex72BaseGraph.tgt s = u),
            ζ ^ (PadicInt.toZModPow n (ex72Tower.α s)).val := by
      rw [Matrix.sub_apply, Matrix.map_apply, unramifiedVoltageDegMatrix_apply,
        unramifiedVoltageAdjMatrix_apply, voltageAdjMatrix_apply, map_sum]
      congr 1
      · by_cases huv : u = v
        · subst huv; simp [degMatrix_apply_eq, eU]
        · have heU_ne : (eU u).1 ≠ (eU v).1 := fun h ↦ huv h
          rw [degMatrix_apply_ne ex72BaseGraph ℂ_[3] heU_ne, ite_eq_right (fun h ↦ absurd h huv)]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [charAlgHom_single, ZpVoltageTower.levelVoltage_def, levelChar_apply_eq_pow,
          toAdd_ofAdd, one_mul]
    simp only [Matrix.submatrix_apply, hentry, ex72_valency.1, ex72_valency.2, hf00, hf01, hf10,
      hf11]
    have hsum00 : (∑ x ∈ ({0, 1} : Finset (Fin 6)),
        ζ ^ (PadicInt.toZModPow n (ex72Tower.α x)).val) = -1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha0 : ex72Tower.α 0 = 1 := rfl
      have ha1 : ex72Tower.α 1 = -1 := rfl
      rw [ha0, ha1, hζ_1, hζ_inv, hζ_add]
    have hsum11 : (∑ x ∈ ({4, 5} : Finset (Fin 6)),
        ζ ^ (PadicInt.toZModPow n (ex72Tower.α x)).val) = -1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha4 : ex72Tower.α 4 = 1 := rfl
      have ha5 : ex72Tower.α 5 = -1 := rfl
      rw [ha4, ha5, hζ_1, hζ_inv, hζ_add]
    have ha2 : ex72Tower.α 2 = 0 := rfl
    have ha3 : ex72Tower.α 3 = 0 := rfl
    rw [Finset.sum_singleton, Finset.sum_singleton, hsum00, hsum11, ha2, ha3, hζ_0]
    norm_num
  have hdet2 : ((unramifiedVoltageNormMatrix ℂ_[3] ex72BaseGraph
        (ex72Tower.levelSubgroup n) ψ).map (charAlgHom ψ)).det = (3 : ℂ_[3]) ^ (n - 1) := by
    rw [det_unramifiedVoltageNormMatrix_map_charAlgHom,
      ← Fintype.prod_equiv eU
        (fun u : Fin 2 ↦ (Nat.card (ex72Tower.levelSubgroup n (eU u).1) : ℂ_[3]))
        (fun u : UnramifiedFor (ex72Tower.levelSubgroup n) ψ ↦
          (Nat.card (ex72Tower.levelSubgroup n u.1) : ℂ_[3])) (fun _ ↦ rfl),
      Fin.prod_univ_two]
    have hc0 : Nat.card (ex72Tower.levelSubgroup n (eU 0).1) = 1 := by
      change Nat.card (ex72Tower.levelSubgroup n 0) = 1
      exact ex72Tower.card_levelSubgroup_of_eq_bot n (by simp [ex72Tower])
    have hc1 : Nat.card (ex72Tower.levelSubgroup n (eU 1).1) = 3 ^ (n - 1) := by
      change Nat.card (ex72Tower.levelSubgroup n 1) = _
      have hv1 : ex72Tower.𝒢 1 ≠ ⊥ := by
        simp [ex72Tower, Iwasawa.padicIntClosedLevel_ne_bot]
      rw [ex72Tower.card_levelSubgroup_of_ne_bot hv1
        (by rw [ex72_base_invariants.2.2.2.2.1]; exact hn),
        ex72_base_invariants.2.2.2.2.1]
    rw [hc0, hc1, Nat.cast_one, one_mul, Nat.cast_pow]; norm_num
  change (artinHChar ℂ_[3] (levelGroup 3 n)
    (voltageGraph ex72BaseGraph (ex72Tower.levelSubgroup n)
      (ex72Tower.levelVoltage n) _) ψ).eval 1 = _
  rw [hev, hdet1, hdet2]
  have hpow : (3 : ℂ_[3]) ^ n = 3 * (3 : ℂ_[3]) ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  rw [hpow]; ring

/-- Layer `j = 1` in Example 7.2: $|\widehat{\Gamma}_n^{(1)}| = 2$,
$h_{X_n}(1, \psi) = 5 \cdot 3^n$ for $n \ge 1$, $\lambda_1 = 2$, $\nu_1 = 0$, and
$\mathrm{ord}_3(\prod_{\psi \in \widehat{\Gamma}_n^{(1)}} h_{X_n}(1, \psi)) = 2n$. -/
theorem ex72_ram_layer1 {n : ℕ} (hn : 1 ≤ n) :
    let _ := instFintypeDualCharsLevelGroup ℂ_[3] 3 n
    let _ := ex72Tower.instFintypeLevelGraphE n
    (levelCharsOfOrder ℂ_[3] 3 n 1).card = 2 ∧
      (∀ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
        (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1 =
          5 * (3 : ℂ_[3]) ^ n) ∧
      padicOrd 3 (∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
        (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1) =
          ↑((2 : ℝ) * n) := by
  classical
  have hcard : (levelCharsOfOrder ℂ_[3] 3 n 1).card = 2 := by
    rw [card_levelCharsOfOrder (K := ℂ_[3]) hn]; decide
  have heval : ∀ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
      (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1 =
        5 * (3 : ℂ_[3]) ^ n := fun _ hψ ↦ ex72_ram_eval_aux hn hψ
  have hord : padicOrd 3 (∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
      (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1) =
      ↑((2 : ℝ) * n) := by
    rw [Finset.prod_congr rfl heval, Finset.prod_const, hcard, mul_pow, ← pow_mul, padicOrd_mul]
    have h5 : padicOrd 3 ((5 : ℂ_[3]) ^ 2) = 0 := by
      rw [show (5 : ℂ_[3]) ^ 2 = ((25 : ℤ) : ℂ_[3]) by norm_num,
        padicOrd_intCast_of_ne_zero 3 (by norm_num)]
      have hv0 : padicValInt 3 25 = 0 := by
        rw [padicValInt, multiplicity_eq_zero_of_not_dvd (by decide)]
      rw [hv0]; simp
    have h3 : padicOrd 3 ((3 : ℂ_[3]) ^ (n * 2)) = ↑((2 : ℝ) * n) := by
      rw [padicOrd_pow, show (3 : ℂ_[3]) = ((3 : ℕ) : ℂ_[3]) by norm_num, padicOrd_p,
        ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    rw [h5, zero_add, h3]
  exact ⟨hcard, heval, hord⟩

/-- Unramified power series in Example 7.2:
$g(T) = 1 - T^2 + T^3 - \cdots \in \mathbb{Z}_3\llbracket T \rrbracket$, which is a unit with
$\mu_{\mathrm{unr}} = 0$ and $\lambda_{\mathrm{unr}} = 0$. -/
theorem ex72_unramifiedPowerSeries :
    ex72Tower.unramifiedPowerSeries =
        3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
          PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) ∧
      (PowerSeries.coeff 0 ex72Tower.unramifiedPowerSeries = 1 ∧
        PowerSeries.coeff 1 ex72Tower.unramifiedPowerSeries = 0 ∧
        ∀ k : ℕ, 2 ≤ k →
          PowerSeries.coeff k ex72Tower.unramifiedPowerSeries = (-1 : ℤ_[3]) ^ (k - 1)) ∧
      ex72Tower.unramifiedPowerSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3] ex72Tower.unramifiedPowerSeries = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[3] ex72Tower.unramifiedPowerSeries = 0 := by
  have hg : ex72Tower.unramifiedPowerSeries =
      3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
        PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) := by
    rw [ZpVoltageTower.unramifiedPowerSeries_def]
    have hu : Unique ex72Tower.UnrV :=
      ⟨⟨⟨0, by rw [ex72_base_invariants.2.2.2.1]; exact Finset.mem_singleton_self 0⟩⟩,
        fun ⟨v, hv⟩ ↦ Subtype.ext <| by
          rw [ex72_base_invariants.2.2.2.1, Finset.mem_singleton] at hv; exact hv⟩
    have hunr : ex72Tower.unramifiedFinset = {0} := ex72_base_invariants.2.2.2.1
    rw [Matrix.det_unique]
    have hdef : (default : ex72Tower.UnrV).1 = 0 :=
      Finset.mem_singleton.mp (hunr ▸ (default : ex72Tower.UnrV).2)
    rw [Matrix.sub_apply, ZpVoltageTower.unramifiedDegMatrix_def, Matrix.diagonal_apply_eq,
      ZpVoltageTower.unramifiedRhoAdjMatrix_apply, hdef, ex72_valency.1]
    have hf : (Finset.univ.filter fun s : Fin 6 ↦
        ex72BaseGraph.src s = 0 ∧ ex72BaseGraph.tgt s = 0) = {0, 1} := by
      ext s; fin_cases s <;> decide
    rw [hf, Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1} : Finset (Fin 6))),
      Finset.sum_singleton]
    have ha0 : ex72Tower.α 0 = 1 := rfl
    have ha1 : ex72Tower.α 1 = -1 := rfl
    rw [ha0, ha1]
    norm_num [sub_sub]
  obtain ⟨_, hcoeff, hunit⟩ := ex72_series_formula
  have hinv := two_vertex_unr_series_isUnit_and_invariants ex72Tower 0 _ hunit
    (by rw [hg, pow_zero, map_one, one_mul])
  rw [← hg] at hcoeff
  exact ⟨hg, hcoeff, hinv.1, hinv.2.1, hinv.2.2⟩

/-- For $1 < j \le n$ and $\psi \in \widehat{\Gamma}_n^{(j)}$ in Example 7.2,
$h_{X_n}(1, \psi) = g(\psi(\bar{1}) - 1)$ and $\mathrm{ord}_3(h_{X_n}(1, \psi)) = 0$. -/
theorem ex72_unramified_eval {n j : ℕ} (hj : 1 < j) (hjn : j ≤ n)
    {ψ : DualChars ℂ_[3] (levelGroup 3 n)}
    (hψ : ψ ∈ levelCharsOfOrder ℂ_[3] 3 n j) :
    let _ := ex72Tower.instFintypeLevelGraphE n
    (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1 =
        evalAtRootSubOne 3 ex72Tower.unramifiedPowerSeries (ψ (Multiplicative.ofAdd 1) : ℂ_[3]) ∧
      padicOrd 3 ((artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1) =
        ↑(0 : ℝ) := by
  have hev := two_vertex_fin2_unramified_eval_single ex72Tower ex72_base_invariants.2.2.2.2.2
    hj hjn hψ
  have hmax : ex72Tower.maxRamExp < j := by
    rw [ex72_base_invariants.2.2.2.2.2]; exact hj
  have hord := padicOrd_unramified_eval_one_of_lambda_zero ex72Tower
    ex72_unramifiedPowerSeries.2.2.1 0
    (by exact_mod_cast ex72_unramifiedPowerSeries.2.2.2.1)
    ex72_unramifiedPowerSeries.2.2.2.2 hmax hjn hψ
  dsimp only at hord ⊢
  exact ⟨hev, by convert hord; simp⟩

/-- Algebraic Iwasawa invariants of $\mathrm{Pic}^0_\Lambda$ in Example 7.2:
$\mu(\mathrm{Pic}^0_\Lambda) = 0$ and $\lambda(\mathrm{Pic}^0_\Lambda) = 2$. -/
theorem ex72_pic0Lambda_invariants :
    TauCeti.Iwasawa.muInvariant ℤ_[3] (Pic0Lambda ex72Tower) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (Pic0Lambda ex72Tower) = 2 := by
  have hmu := mu_Pic0Lambda_eq ex72Tower ex72_connected ex72_levelGraph_connected
  rw [ex72_unramifiedPowerSeries.2.2.2.1] at hmu
  have hlam := lambda_algebraic ex72Tower ex72_connected ex72_levelGraph_connected
  have hglam : ex72Tower.unramifiedPowerSeries.lambdaInvariant = 0 := by
    rw [← TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
      ex72_unramifiedPowerSeries.2.2.2.2]
  have hram := ex72_base_invariants.2.2.1
  have h1_mem : (1 : ex72BaseGraph.V) ∈ ex72Tower.ramifiedFinset := by
    rw [hram]; exact Finset.mem_singleton_self 1
  have hsum : (∑ v ∈ ex72Tower.ramifiedFinset.attach,
      (3 ^ ex72Tower.ramExp v.1 ((ex72Tower.mem_ramifiedFinset v.1).mp v.2) : ℤ)) = 3 := by
    rw [Finset.sum_eq_single (⟨1, h1_mem⟩ : ex72Tower.ramifiedFinset)]
    · rw [ex72_base_invariants.2.2.2.2.1, pow_one]
    · intro v _ hv
      exfalso; apply hv; apply Subtype.ext
      have hv_mem : v.1 ∈ ({1} : Finset ex72BaseGraph.V) := hram ▸ v.2
      exact Finset.mem_singleton.mp hv_mem
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, h1_mem⟩) hnot
  have hlam' : (TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (Pic0Lambda ex72Tower) : ℤ) =
      -1 + 0 + 3 := by
    rw [hlam, hglam, Nat.cast_zero, add_right_inj]; exact hsum
  exact ⟨hmu, by omega⟩

/-- Exact $3$-adic valuation of the spanning-tree count in Example 7.2: for every $n \ge 1$,
$\mathrm{ord}_3(\kappa(X_n)) = 2n - 1$. -/
theorem ex72_spanningTree_ord {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (spanningTreeCount (ex72Tower.levelGraph n)) = 2 * n - 1 ∧
      padicOrd 3 (spanningTreeCount (ex72Tower.levelGraph n) : ℂ_[3]) =
        ↑((2 * n - 1 : ℕ) : ℝ) := by
  classical
  have hsp := padicOrd_starting_pt_split ex72Tower (ex72_levelGraph_connected n)
    (ex72_base_invariants.2.2.2.2.2.symm ▸ hn)
  dsimp only at hsp
  have hord_neg2 : padicOrd 3 (-2 : ℂ_[3]) = 0 := by
    rw [padicOrd_neg, show (2 : ℂ_[3]) = ((2 : ℤ) : ℂ_[3]) by norm_num,
      padicOrd_intCast_of_ne_zero 3 (by norm_num)]
    have hv0 : padicValInt 3 2 = 0 := by
      rw [padicValInt, multiplicity_eq_zero_of_not_dvd (by decide)]
    rw [hv0]; simp
  have hIcc : Finset.Icc 1 ex72Tower.maxRamExp = {1} := by
    rw [ex72_base_invariants.2.2.2.2.2]; decide
  have hunr_ord := padicOrd_unramified_prod_eval_one ex72Tower
    ex72_unramifiedPowerSeries.2.2.1
    ex72_unramifiedPowerSeries.2.2.2.1 ex72_unramifiedPowerSeries.2.2.2.2
    (ex72_base_invariants.2.2.2.2.2.symm ▸ hn)
  have hunr0 : padicOrd 3 (∏ j ∈ Finset.Icc (ex72Tower.maxRamExp + 1) n,
      ∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n j,
        (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1) = 0 := by
    convert hunr_ord using 1; norm_num
  have htc : padicOrd 3 ((Polynomial.derivative (artinHChar ℂ_[3] (levelGroup 3 n)
      (ex72Tower.levelGraph n) (1 : DualChars ℂ_[3] (levelGroup 3 n)))).eval 1) = 0 := by
    convert (ex72_tcRatPoly.2.2 hn).2
  have hr1 : padicOrd 3 (∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
      (artinHChar ℂ_[3] (levelGroup 3 n) (ex72Tower.levelGraph n) ψ).eval 1) =
      ↑((2 : ℝ) * n) := by
    convert (ex72_ram_layer1 hn).2.2
  rw [hord_neg2, (ex72_eulerChar_levelGraph hn).2.2, zero_add, htc, zero_add,
    hIcc, Finset.sum_singleton, hr1, hunr0, add_zero] at hsp
  have hκ_eq : padicOrd 3 (spanningTreeCount (ex72Tower.levelGraph n) : ℂ_[3]) =
      ↑((2 * n - 1 : ℕ) : ℝ) := by
    let _ := ex72Tower.instFintypeLevelGraphV n
    let _ := ex72Tower.instFintypeLevelGraphE n
    obtain ⟨T₀⟩ := (ex72Tower.levelGraph n).exists_spanningTree (ex72_levelGraph_connected n)
    have hκ_pos : 0 < spanningTreeCount (ex72Tower.levelGraph n) := by
      rw [spanningTreeCount_def]; exact @Nat.card_pos (ex72Tower.levelGraph n).SpanningTree ⟨T₀⟩ _
    have hκ_ord := padicOrd_natCast_of_ne_zero 3 hκ_pos.ne'
    rw [hκ_ord, ← WithTop.coe_add, WithTop.coe_eq_coe] at hsp
    rw [hκ_ord, WithTop.coe_eq_coe]
    have hle : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  exact spanningTree_ord_conclude (ex72_levelGraph_connected n) (2 * n - 1) hκ_eq

end Example72

end
end Papers.arxiv_2508_07373
