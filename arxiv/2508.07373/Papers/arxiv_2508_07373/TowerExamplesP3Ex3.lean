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
# Explicit Branched $\mathbb{Z}_3$-Tower Example (§7, Example 3)

Formalizes Example 3 of Section 7 of Gambheera and Vallières
(`arXiv:2508.07373v1`) under standard Lean axioms on `TauCeti.SerreGraph`, constructing the third
branched $\mathbb{Z}_3$-tower revisited from Gambheera–Vallières (2024, §6) and proving:
- Base graph connectedness (`ex73_connected`), level connectedness for all $n \ge 0$
  (`ex73_levelGraph_connected`), and base invariants (`ex73_base_invariants`).
- Euler characteristics $\chi(X_n) = 3(-2 \cdot 3^n + 1)$ and $\mathrm{ord}_3(\chi(X_n)) = 1$ for
  $n \ge 1$ (`ex73_eulerChar_levelGraph`).
- Rational derivative polynomial $Q_0(T) = 12 T - 6$ (`ex73_tcRatPoly`).
- Ramified layer $j = 1$ evaluation $h_{X_n}(1, \psi) = 21 \cdot 3^n$ and invariants
  $\lambda_1 = 2, \nu_1 = 2$ (`ex73_ram_layer1`).
- Unramified power series
  $g(T) = 3 - 3T^2 + 3T^3 - \cdots \in \mathbb{Z}_3\llbracket T \rrbracket$ with
  $\mu_{\mathrm{unr}} = 1, \lambda_{\mathrm{unr}} = 0$, and unramified evaluations for
  $1 < j \le n$ (`ex73_unramifiedPowerSeries`, `ex73_unramified_eval`).
- Algebraic Iwasawa invariants
  $\mu(\mathrm{Pic}^0_\Lambda) = 1, \lambda(\mathrm{Pic}^0_\Lambda) = 2$, and exact spanning-tree
  formula $\mathrm{ord}_3(\kappa(X_n)) = 3^n + 2n - 1$ for $n \ge 1$ (`ex73_spanningTree_ord`).

## Main declarations

- **Example 7.3 ($p = 3$, $\mu = 1$)**: `ex73BaseGraph`, `ex73Tower`, `ex73_connected`,
  `ex73_levelGraph_connected`, `ex73_base_invariants`, `ex73_eulerChar_levelGraph`,
  `ex73_tcRatPoly`, `ex73_ram_layer1`, `ex73_unramifiedPowerSeries`, `ex73_unramified_eval`,
  `ex73_pic0Lambda_invariants`, `ex73_spanningTree_ord`.

## Source correspondence

- §7, Example 3 (`arXiv:2508.07373v1` lines 2147–2161): `ex73BaseGraph` through
  `ex73_spanningTree_ord`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ZpVoltageTower
noncomputable section
open Finset Polynomial TauCeti TauCeti.SerreGraph

/-! ### §1. Example 7.3 ($p = 3$, $n_1 = k_2 = 1$, $\mu = 1$) -/

section Example73

/-- Base Serre graph `X` of Example 7.3: two vertices `0, 1`, three loops at `0` (`0..5`), three
undirected bridges between `0` and `1` (`6..11`), and one loop at `1` (`12 ↔ 13`). -/
abbrev ex73BaseGraph : SerreGraph where
  V := Fin 2
  E := Fin 14
  src
    | 0 | 1 | 2 | 3 | 4 | 5 => 0
    | 6 | 8 | 10 => 0
    | 7 | 9 | 11 => 1
    | 12 | 13 => 1
  rev
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
    | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
    | 12 => 13 | 13 => 12
  rev_rev := by decide
  rev_ne := by decide

/-- Branched $\mathbb{Z}_3$-tower data $(X, \mathcal{G}, \alpha)$ of Example 7.3:
$G_{v_0} = 1$, $G_{v_1} = 3\mathbb{Z}_3$, loop voltages $\pm 1$ at both vertices, bridge voltages
$0$. -/
def ex73Tower : ZpVoltageTower 3 ex73BaseGraph where
  𝒢 v := if v = 0 then ⊥ else Iwasawa.padicIntClosedLevel 3 1
  α
    | 0 | 2 | 4 | 12 => 1
    | 1 | 3 | 5 | 13 => -1
    | 6 | 7 | 8 | 9 | 10 | 11 => 0
  α_rev s := by fin_cases s <;> norm_num

private lemma ex73_valency :
    valency ex73BaseGraph 0 = 9 ∧ valency ex73BaseGraph 1 = 5 := by
  have h0 : outgoingDarts ex73BaseGraph 0 = {0, 1, 2, 3, 4, 5, 6, 8, 10} := by
    ext s; rw [mem_outgoingDarts]; fin_cases s <;> decide
  have h1 : outgoingDarts ex73BaseGraph 1 = {7, 9, 11, 12, 13} := by
    ext s; rw [mem_outgoingDarts]; fin_cases s <;> decide
  rw [valency_eq_card_outgoingDarts, valency_eq_card_outgoingDarts, h0, h1]
  exact ⟨by decide, by decide⟩

private lemma ex73_adjCount :
    adjCount ex73BaseGraph 0 0 = 6 ∧ adjCount ex73BaseGraph 0 1 = 3 ∧
      adjCount ex73BaseGraph 1 0 = 3 ∧ adjCount ex73BaseGraph 1 1 = 2 := by
  have hf00 : (Finset.univ.filter fun s : Fin 14 ↦
      ex73BaseGraph.src s = 0 ∧ ex73BaseGraph.tgt s = 0) = {0, 1, 2, 3, 4, 5} := by
    ext s; fin_cases s <;> decide
  have hf01 : (Finset.univ.filter fun s : Fin 14 ↦
      ex73BaseGraph.src s = 1 ∧ ex73BaseGraph.tgt s = 0) = {7, 9, 11} := by
    ext s; fin_cases s <;> decide
  have hf10 : (Finset.univ.filter fun s : Fin 14 ↦
      ex73BaseGraph.src s = 0 ∧ ex73BaseGraph.tgt s = 1) = {6, 8, 10} := by
    ext s; fin_cases s <;> decide
  have hf11 : (Finset.univ.filter fun s : Fin 14 ↦
      ex73BaseGraph.src s = 1 ∧ ex73BaseGraph.tgt s = 1) = {12, 13} := by
    ext s; fin_cases s <;> decide
  simp only [adjCount_def, hf00, hf01, hf10, hf11]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The base graph `ex73BaseGraph` is connected. -/
theorem ex73_connected : ex73BaseGraph.Connected :=
  baseGraph_connected_of_bridge 0 1 (fun v ↦ by fin_cases v <;> simp) 6 rfl rfl

/-- Every finite layer `ex73Tower.levelGraph n` ($n \ge 0$) is connected. -/
theorem ex73_levelGraph_connected (n : ℕ) : (ex73Tower.levelGraph n).Connected :=
  levelGraph_connected_of_loop_bridge ex73Tower 0 1 (fun v ↦ by fin_cases v <;> simp)
    0 rfl rfl rfl 6 rfl rfl rfl n

/-- Base invariants of Example 7.3: `eulerChar = -5`, `spanningTreeCount = 3`,
`ramifiedFinset = {1}`, `unramifiedFinset = {0}`, `ramExp 1 = 1`, and `maxRamExp = 1`. -/
theorem ex73_base_invariants :
    eulerChar ex73BaseGraph = -5 ∧ spanningTreeCount ex73BaseGraph = 3 ∧
      ex73Tower.ramifiedFinset = {1} ∧ ex73Tower.unramifiedFinset = {0} ∧
      (∀ hv : ex73Tower.𝒢 1 ≠ ⊥, ex73Tower.ramExp 1 hv = 1) ∧ ex73Tower.maxRamExp = 1 := by
  have hχ : eulerChar ex73BaseGraph = -5 := by
    have hV : Fintype.card ex73BaseGraph.V = 2 := by decide
    have hE14 : Fintype.card ex73BaseGraph.E = 14 := by decide
    have hE : Nat.card ex73BaseGraph.GeomEdge = 7 := by
      have h2 := two_mul_card_geomEdge ex73BaseGraph; omega
    rw [eul_form, hV, hE]; norm_num
  have hκ : spanningTreeCount ex73BaseGraph = 3 := by
    have hL := adjugate_laplacianMatrix_eq_spanningTreeCount ex73BaseGraph ℤ 0 0
    have hL' : (laplacianMatrix ex73BaseGraph ℤ).adjugate 0 0 =
        (laplacianMatrix ex73BaseGraph ℤ) 1 1 := by
      rw [Matrix.adjugate_fin_two]; rfl
    rw [hL', laplacianMatrix_apply, degMatrix_apply_eq, adjMatrix_apply_eq_adjCount,
      ex73_valency.2, ex73_adjCount.2.2.2] at hL
    norm_num at hL
    exact_mod_cast hL.symm
  have hram : ex73Tower.ramifiedFinset = {1} := by
    ext v; rw [ex73Tower.mem_ramifiedFinset]; fin_cases v
    · simp [ex73Tower]
    · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp [ex73Tower, Iwasawa.padicIntClosedLevel_ne_bot]⟩
  have hunr : ex73Tower.unramifiedFinset = {0} := by
    ext v; rw [ex73Tower.mem_unramifiedFinset]; fin_cases v
    · simp [ex73Tower]
    · simp [ex73Tower, Iwasawa.padicIntClosedLevel_ne_bot]
  have hk1 : ∀ hv : ex73Tower.𝒢 1 ≠ ⊥, ex73Tower.ramExp 1 hv = 1 := fun hv ↦
    (ex73Tower.eq_ramExp_of_𝒢_eq 1 hv (by simp [ex73Tower])).symm
  have hmax : ex73Tower.maxRamExp = 1 := by
    rw [ZpVoltageTower.maxRamExp_def]
    refine le_antisymm (Finset.sup_le fun ⟨v, hv⟩ _ ↦ ?_) ?_
    · have hv1 : v = 1 := by rw [hram, Finset.mem_singleton] at hv; exact hv
      subst hv1; rw [hk1 _]
    · have h1_mem : (1 : ex73BaseGraph.V) ∈ ex73Tower.ramifiedFinset := by
        rw [hram]; exact Finset.mem_singleton_self 1
      calc 1 = ex73Tower.ramExp 1 ((ex73Tower.mem_ramifiedFinset 1).mp h1_mem) := (hk1 _).symm
        _ ≤ _ := Finset.le_sup (f := fun v : ex73Tower.ramifiedFinset ↦
          ex73Tower.ramExp v.1 ((ex73Tower.mem_ramifiedFinset v.1).mp v.2))
          (Finset.mem_attach _ ⟨1, h1_mem⟩)
  exact ⟨hχ, hκ, hram, hunr, hk1, hmax⟩

private lemma padicOrd_three_pow_mul_int_ex73 (a : ℕ) {b : ℤ} (hb : b ≠ 0)
    (hndvd : ¬ (3 : ℤ) ∣ b) :
    padicOrd 3 ((3 : ℂ_[3]) ^ a * (b : ℂ_[3])) = ↑(a : ℝ) := by
  rw [padicOrd_mul, padicOrd_pow, show (3 : ℂ_[3]) = ((3 : ℕ) : ℂ_[3]) by norm_num,
    padicOrd_p, padicOrd_intCast_of_ne_zero 3 hb]
  have hv0 : padicValInt 3 b = 0 := by
    rw [padicValInt, multiplicity_eq_zero_of_not_dvd (fun h ↦ hndvd (Int.natCast_dvd.mpr h))]
  rw [hv0, Nat.cast_zero, WithTop.coe_zero, add_zero, nsmul_one]
  rfl

/-- Euler characteristic and $3$-adic valuation in Example 7.3: for $n \ge 1$,
$\chi(X_n) = 3(-2 \cdot 3^n + 1)$ and $\mathrm{ord}_3(\chi(X_n)) = 1$. -/
theorem ex73_eulerChar_levelGraph {n : ℕ} (hn : 1 ≤ n) :
    eulerChar (ex73Tower.levelGraph n) = 3 * (-2 * (3 ^ n : ℤ) + 1) ∧
      eulerChar (ex73Tower.levelGraph n) < 0 ∧
      padicOrd 3 (eulerChar (ex73Tower.levelGraph n) : ℂ_[3]) = ↑(1 : ℝ) := by
  have hχ_eq := eulerChar_levelGraph_eq ex73Tower ex73_connected
    (ex73_base_invariants.2.2.2.2.2.symm ▸ hn)
  have hram := ex73_base_invariants.2.2.1
  have hcard : ex73Tower.ramifiedFinset.card = 1 := by rw [hram, Finset.card_singleton]
  have h1_mem : (1 : ex73BaseGraph.V) ∈ ex73Tower.ramifiedFinset := by
    rw [hram]; exact Finset.mem_singleton_self 1
  have hsum : (∑ v ∈ ex73Tower.ramifiedFinset.attach,
      (3 : ℤ) ^ ex73Tower.ramExp v.1 ((ex73Tower.mem_ramifiedFinset v.1).mp v.2)) = 3 := by
    rw [Finset.sum_eq_single (⟨1, h1_mem⟩ : ex73Tower.ramifiedFinset)]
    · rw [ex73_base_invariants.2.2.2.2.1, pow_one]
    · intro v _ hv
      exfalso; apply hv; apply Subtype.ext
      have hv_mem : v.1 ∈ ({1} : Finset ex73BaseGraph.V) := hram ▸ v.2
      exact Finset.mem_singleton.mp hv_mem
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, h1_mem⟩) hnot
  rw [ex73_base_invariants.1, hcard] at hχ_eq
  have hχ_eq' : eulerChar (ex73Tower.levelGraph n) = (3 : ℤ) ^ n * (-5 - (1 : ℕ)) + 3 := by
    convert hχ_eq using 2
    exact hsum.symm
  have hχ : eulerChar (ex73Tower.levelGraph n) = 3 * (-2 * (3 ^ n : ℤ) + 1) := by
    rw [hχ_eq']; ring
  have hpow1 : (3 : ℤ) ≤ 3 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hn
  have hneg : eulerChar (ex73Tower.levelGraph n) < 0 := by rw [hχ]; nlinarith
  have hndvd : ¬ (3 : ℤ) ∣ (-2 * (3 ^ n : ℤ) + 1) := fun hd ↦ by
    have h3dvd : (3 : ℤ) ∣ (-2 * (3 ^ n : ℤ)) :=
      dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : n ≠ 0)) (-2)
    have h1 := dvd_sub hd h3dvd
    norm_num at h1
  have hord : padicOrd 3 (eulerChar (ex73Tower.levelGraph n) : ℂ_[3]) = ↑(1 : ℝ) := by
    have heq : (eulerChar (ex73Tower.levelGraph n) : ℂ_[3]) =
        (3 : ℂ_[3]) ^ 1 * ((-2 * (3 ^ n : ℤ) + 1 : ℤ) : ℂ_[3]) := by
      rw [hχ, pow_one]; push_cast; ring
    have hne : (-2 * (3 ^ n : ℤ) + 1 : ℤ) ≠ 0 := by nlinarith
    rw [heq]
    simpa using padicOrd_three_pow_mul_int_ex73 1 hne hndvd
  exact ⟨hχ, hneg, hord⟩

/-- For Example 7.3, $Q_0(T) = 12 T - 6$, so $h'_{X_n}(1, \psi_0) = 12 \cdot 3^n - 6$ for
$n \ge 1$, $\lambda_0 = 0$, $\nu_0 = 1$, and $\mathrm{ord}_3(h'_{X_n}(1, \psi_0)) = 1$ for
$n \ge 1$. -/
theorem ex73_tcRatPoly :
    tcRatPoly ex73Tower = 12 * Polynomial.X - 6 ∧
      (tcRatPoly ex73Tower).natTrailingDegree = 0 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        (Polynomial.derivative (artinHChar ℂ_[3] (levelGroup 3 n)
          (ex73Tower.levelGraph n) (1 : DualChars ℂ_[3] (levelGroup 3 n)))).eval 1 =
            12 * (3 : ℂ_[3]) ^ n - 6 ∧
        padicOrd 3 ((Polynomial.derivative (artinHChar ℂ_[3] (levelGroup 3 n)
          (ex73Tower.levelGraph n) (1 : DualChars ℂ_[3] (levelGroup 3 n)))).eval 1) =
            ↑(1 : ℝ) := by
  have hQ0 : tcRatPoly ex73Tower = 12 * Polynomial.X - 6 := by
    rw [tcRatPoly_explicit ex73Tower ex73_connected, ex73_base_invariants.2.1,
      Fin.sum_univ_two]
    have hcf0 : tcCfun ex73Tower 0 = 1 :=
      tcCfun_of_eq_bot ex73Tower (by simp [ex73Tower])
    have hcf1 : tcCfun ex73Tower 1 = Polynomial.C (1 / 3 : ℚ) * Polynomial.X := by
      rw [tcCfun_of_ne_bot ex73Tower (by simp [ex73Tower, Iwasawa.padicIntClosedLevel_ne_bot]),
        ex73_base_invariants.2.2.2.2.1]
      norm_num
    have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton, ex73_valency.1, ex73_valency.2,
      hcf0, hcf1]
    simp only [Nat.cast_ofNat, mul_one]
    have h53 : (5 : Polynomial ℚ) * (Polynomial.C (1 / 3 : ℚ) * Polynomial.X) =
        Polynomial.C (5 / 3 : ℚ) * Polynomial.X := by
      rw [show (5 : Polynomial ℚ) = Polynomial.C 5 from rfl, ← mul_assoc, ← map_mul]; norm_num
    have h73 : (7 : Polynomial ℚ) * (Polynomial.C (1 / 3 : ℚ) * Polynomial.X) =
        Polynomial.C (7 / 3 : ℚ) * Polynomial.X := by
      rw [show (7 : Polynomial ℚ) = Polynomial.C 7 from rfl, ← mul_assoc, ← map_mul]; norm_num
    have hsum : Polynomial.C (7 / 3 : ℚ) * Polynomial.X +
        Polynomial.C (5 / 3 : ℚ) * Polynomial.X = 4 * Polynomial.X := by
      rw [← add_mul, ← map_add, show (7 / 3 : ℚ) + 5 / 3 = 4 by norm_num, map_ofNat]
    linear_combination 3 * h73 + 3 * h53 + 3 * hsum
  have htd : (tcRatPoly ex73Tower).natTrailingDegree = 0 := by
    rw [hQ0]
    exact Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp))
  refine ⟨hQ0, htd, fun {n} hn ↦ ?_⟩
  have hev := tcRatPoly_map_eq_eval ex73Tower (ex73_base_invariants.2.2.2.2.2.symm ▸ hn)
  rw [hQ0, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_ofNat] at hev
  refine ⟨hev, ?_⟩
  have hval : (12 : ℂ_[3]) * ((3 : ℕ) : ℂ_[3]) ^ n - 6 =
      (3 : ℂ_[3]) ^ 1 * ((4 * (3 ^ n : ℤ) - 2 : ℤ) : ℂ_[3]) := by
    rw [pow_one, Nat.cast_ofNat]; push_cast; ring
  have hpow1 : (3 : ℤ) ≤ 3 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hn
  have hne : (4 * (3 ^ n : ℤ) - 2 : ℤ) ≠ 0 := by nlinarith
  have hndvd : ¬ (3 : ℤ) ∣ (4 * (3 ^ n : ℤ) - 2 : ℤ) := fun hd ↦ by
    have h3dvd : (3 : ℤ) ∣ 4 * (3 ^ n : ℤ) :=
      dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : n ≠ 0)) 4
    have h2 := dvd_sub h3dvd hd
    norm_num at h2
  rw [hev, hval]
  simpa using padicOrd_three_pow_mul_int_ex73 1 hne hndvd

private lemma ex73_ram_eval_aux {n : ℕ} (hn : 1 ≤ n)
    {ψ : DualChars ℂ_[3] (levelGroup 3 n)}
    (hψ : ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1) :
    let _ := ex73Tower.instFintypeLevelGraphE n
    (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1 =
      21 * (3 : ℂ_[3]) ^ n := by
  classical
  have hjn : 1 ≤ n := hn
  let eU : Fin 2 ≃ UnramifiedFor (ex73Tower.levelSubgroup n) ψ :=
    { toFun := fun v ↦ ⟨v, by
        fin_cases v
        · intro x hx
          rw [ex73Tower.levelSubgroup_eq_bot_of_eq_bot n (by simp [ex73Tower])] at hx
          rw [Subgroup.mem_bot.mp hx]; exact ψ.ker.one_mem
        · have hv1 : ex73Tower.𝒢 1 ≠ ⊥ := by simp [ex73Tower, Iwasawa.padicIntClosedLevel_ne_bot]
          have hk1 : ex73Tower.ramExp 1 hv1 = 1 := ex73_base_invariants.2.2.2.2.1 hv1
          change ex73Tower.levelSubgroup n (1 : ex73BaseGraph.V) ≤ ψ.ker
          rw [levelSubgroup_le_ker_iff ex73Tower hjn hψ hv1, hk1]⟩
      invFun := fun u ↦ u.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype (UnramifiedFor (ex73Tower.levelSubgroup n) ψ) := Fintype.ofEquiv (Fin 2) eU
  have hev := eval_one_artinHChar_voltage ℂ_[3] ex73BaseGraph (ex73Tower.levelSubgroup n)
    (ex73Tower.levelVoltage n) (ex73Tower.isVoltageAssignment_levelVoltage n) ψ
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
  have hdet1 : (unramifiedVoltageDegMatrix ℂ_[3] ex73BaseGraph (ex73Tower.levelSubgroup n) ψ -
      (unramifiedVoltageAdjMatrix ℂ_[3] ex73BaseGraph (ex73Tower.levelSubgroup n) ψ
        (ex73Tower.levelVoltage n)).map (charAlgHom ψ)).det = 63 := by
    rw [← Matrix.det_submatrix_equiv_self eU, Matrix.det_fin_two]
    have hf00 : (Finset.univ.filter fun s : Fin 14 ↦
        ex73BaseGraph.src s = 0 ∧ ex73BaseGraph.tgt s = 0) = {0, 1, 2, 3, 4, 5} := by
      ext s; fin_cases s <;> decide
    have hf01 : (Finset.univ.filter fun s : Fin 14 ↦
        ex73BaseGraph.src s = 1 ∧ ex73BaseGraph.tgt s = 0) = {7, 9, 11} := by
      ext s; fin_cases s <;> decide
    have hf10 : (Finset.univ.filter fun s : Fin 14 ↦
        ex73BaseGraph.src s = 0 ∧ ex73BaseGraph.tgt s = 1) = {6, 8, 10} := by
      ext s; fin_cases s <;> decide
    have hf11 : (Finset.univ.filter fun s : Fin 14 ↦
        ex73BaseGraph.src s = 1 ∧ ex73BaseGraph.tgt s = 1) = {12, 13} := by
      ext s; fin_cases s <;> decide
    have hentry (u v : Fin 2) :
        (unramifiedVoltageDegMatrix ℂ_[3] ex73BaseGraph (ex73Tower.levelSubgroup n) ψ -
          (unramifiedVoltageAdjMatrix ℂ_[3] ex73BaseGraph (ex73Tower.levelSubgroup n) ψ
            (ex73Tower.levelVoltage n)).map (charAlgHom ψ)) (eU u) (eU v) =
        (if u = v then (valency ex73BaseGraph u : ℂ_[3]) else 0) -
          ∑ s ∈ Finset.univ.filter (fun s : Fin 14 ↦
              ex73BaseGraph.src s = v ∧ ex73BaseGraph.tgt s = u),
            ζ ^ (PadicInt.toZModPow n (ex73Tower.α s)).val := by
      rw [Matrix.sub_apply, Matrix.map_apply, unramifiedVoltageDegMatrix_apply,
        unramifiedVoltageAdjMatrix_apply, voltageAdjMatrix_apply, map_sum]
      congr 1
      · by_cases huv : u = v
        · subst huv; simp [degMatrix_apply_eq, eU]
        · have heU_ne : (eU u).1 ≠ (eU v).1 := fun h ↦ huv h
          rw [degMatrix_apply_ne ex73BaseGraph ℂ_[3] heU_ne, ite_eq_right (fun h ↦ absurd h huv)]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [charAlgHom_single, ZpVoltageTower.levelVoltage_def, levelChar_apply_eq_pow,
          toAdd_ofAdd, one_mul]
    simp only [Matrix.submatrix_apply, hentry, ex73_valency.1, ex73_valency.2, hf00, hf01, hf10,
      hf11]
    have hsum00 : (∑ x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 14)),
        ζ ^ (PadicInt.toZModPow n (ex73Tower.α x)).val) = -3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha0 : ex73Tower.α 0 = 1 := rfl
      have ha1 : ex73Tower.α 1 = -1 := rfl
      have ha2 : ex73Tower.α 2 = 1 := rfl
      have ha3 : ex73Tower.α 3 = -1 := rfl
      have ha4 : ex73Tower.α 4 = 1 := rfl
      have ha5 : ex73Tower.α 5 = -1 := rfl
      rw [ha0, ha1, ha2, ha3, ha4, ha5, hζ_1, hζ_inv]
      linear_combination 3 * hζ_add
    have hsum01 : (∑ x ∈ ({7, 9, 11} : Finset (Fin 14)),
        ζ ^ (PadicInt.toZModPow n (ex73Tower.α x)).val) = 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha7 : ex73Tower.α 7 = 0 := rfl
      have ha9 : ex73Tower.α 9 = 0 := rfl
      have ha11 : ex73Tower.α 11 = 0 := rfl
      rw [ha7, ha9, ha11, hζ_0]; norm_num
    have hsum10 : (∑ x ∈ ({6, 8, 10} : Finset (Fin 14)),
        ζ ^ (PadicInt.toZModPow n (ex73Tower.α x)).val) = 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha6 : ex73Tower.α 6 = 0 := rfl
      have ha8 : ex73Tower.α 8 = 0 := rfl
      have ha10 : ex73Tower.α 10 = 0 := rfl
      rw [ha6, ha8, ha10, hζ_0]; norm_num
    have hsum11 : (∑ x ∈ ({12, 13} : Finset (Fin 14)),
        ζ ^ (PadicInt.toZModPow n (ex73Tower.α x)).val) = -1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha12 : ex73Tower.α 12 = 1 := rfl
      have ha13 : ex73Tower.α 13 = -1 := rfl
      rw [ha12, ha13, hζ_1, hζ_inv, hζ_add]
    rw [hsum00, hsum01, hsum10, hsum11]
    norm_num
  have hdet2 : ((unramifiedVoltageNormMatrix ℂ_[3] ex73BaseGraph
        (ex73Tower.levelSubgroup n) ψ).map (charAlgHom ψ)).det = (3 : ℂ_[3]) ^ (n - 1) := by
    rw [det_unramifiedVoltageNormMatrix_map_charAlgHom,
      ← Fintype.prod_equiv eU
        (fun u : Fin 2 ↦ (Nat.card (ex73Tower.levelSubgroup n (eU u).1) : ℂ_[3]))
        (fun u : UnramifiedFor (ex73Tower.levelSubgroup n) ψ ↦
          (Nat.card (ex73Tower.levelSubgroup n u.1) : ℂ_[3])) (fun _ ↦ rfl),
      Fin.prod_univ_two]
    have hc0 : Nat.card (ex73Tower.levelSubgroup n (eU 0).1) = 1 := by
      change Nat.card (ex73Tower.levelSubgroup n 0) = 1
      exact ex73Tower.card_levelSubgroup_of_eq_bot n (by simp [ex73Tower])
    have hc1 : Nat.card (ex73Tower.levelSubgroup n (eU 1).1) = 3 ^ (n - 1) := by
      change Nat.card (ex73Tower.levelSubgroup n 1) = _
      have hv1 : ex73Tower.𝒢 1 ≠ ⊥ := by
        simp [ex73Tower, Iwasawa.padicIntClosedLevel_ne_bot]
      rw [ex73Tower.card_levelSubgroup_of_ne_bot hv1
        (by rw [ex73_base_invariants.2.2.2.2.1]; exact hn),
        ex73_base_invariants.2.2.2.2.1]
    rw [hc0, hc1, Nat.cast_one, one_mul, Nat.cast_pow]; norm_num
  change (artinHChar ℂ_[3] (levelGroup 3 n)
    (voltageGraph ex73BaseGraph (ex73Tower.levelSubgroup n)
      (ex73Tower.levelVoltage n) _) ψ).eval 1 = _
  rw [hev, hdet1, hdet2]
  have hpow : (3 : ℂ_[3]) ^ n = 3 * (3 : ℂ_[3]) ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  rw [hpow]; ring

/-- Layer `j = 1` in Example 7.3: $|\widehat{\Gamma}_n^{(1)}| = 2$,
$h_{X_n}(1, \psi) = 21 \cdot 3^n$ for $n \ge 1$, $\lambda_1 = 2$, $\nu_1 = 2$, and
$\mathrm{ord}_3(\prod_{\psi \in \widehat{\Gamma}_n^{(1)}} h_{X_n}(1, \psi)) = 2n + 2$. -/
theorem ex73_ram_layer1 {n : ℕ} (hn : 1 ≤ n) :
    let _ := instFintypeDualCharsLevelGroup ℂ_[3] 3 n
    let _ := ex73Tower.instFintypeLevelGraphE n
    (levelCharsOfOrder ℂ_[3] 3 n 1).card = 2 ∧
      (∀ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
        (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1 =
          21 * (3 : ℂ_[3]) ^ n) ∧
      padicOrd 3 (∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
        (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1) =
          ↑((2 : ℝ) * n + 2) := by
  classical
  have hcard : (levelCharsOfOrder ℂ_[3] 3 n 1).card = 2 := by
    rw [card_levelCharsOfOrder (K := ℂ_[3]) hn]; decide
  have heval : ∀ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
      (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1 =
        21 * (3 : ℂ_[3]) ^ n := fun _ hψ ↦ ex73_ram_eval_aux hn hψ
  have hord : padicOrd 3 (∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
      (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1) =
      ↑((2 : ℝ) * n + 2) := by
    have hmul : (21 * (3 : ℂ_[3]) ^ n) ^ 2 = (3 : ℂ_[3]) ^ (2 * n + 2) * (49 : ℂ_[3]) := by
      have h21 : (21 : ℂ_[3]) = 3 * 7 := by norm_num
      rw [h21]; ring
    rw [Finset.prod_congr rfl heval, Finset.prod_const, hcard, hmul, padicOrd_mul]
    have h49 : padicOrd 3 (49 : ℂ_[3]) = 0 := by
      rw [show (49 : ℂ_[3]) = ((49 : ℤ) : ℂ_[3]) by norm_num,
        padicOrd_intCast_of_ne_zero 3 (by norm_num)]
      have hv0 : padicValInt 3 49 = 0 := by
        rw [padicValInt, multiplicity_eq_zero_of_not_dvd (by decide)]
      rw [hv0]; simp
    have h3 : padicOrd 3 ((3 : ℂ_[3]) ^ (2 * n + 2)) = ↑((2 : ℝ) * n + 2) := by
      rw [padicOrd_pow, show (3 : ℂ_[3]) = ((3 : ℕ) : ℂ_[3]) by norm_num, padicOrd_p,
        ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
    rw [h3, h49, add_zero]
  exact ⟨hcard, heval, hord⟩

/-- Unramified power series in Example 7.3:
$g(T) = 3 - 3T^2 + 3T^3 - \cdots \in \mathbb{Z}_3\llbracket T \rrbracket$, with
$\mu_{\mathrm{unr}} = 1$ and $\lambda_{\mathrm{unr}} = 0$. -/
theorem ex73_unramifiedPowerSeries :
    ex73Tower.unramifiedPowerSeries =
        PowerSeries.C (3 : ℤ_[3]) *
          (3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
            PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3])) ∧
      (PowerSeries.coeff 0 ex73Tower.unramifiedPowerSeries = 3 ∧
        PowerSeries.coeff 1 ex73Tower.unramifiedPowerSeries = 0 ∧
        ∀ k : ℕ, 2 ≤ k →
          PowerSeries.coeff k ex73Tower.unramifiedPowerSeries =
            3 * (-1 : ℤ_[3]) ^ (k - 1)) ∧
      ex73Tower.unramifiedPowerSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3] ex73Tower.unramifiedPowerSeries = 1 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[3] ex73Tower.unramifiedPowerSeries = 0 := by
  have hg : ex73Tower.unramifiedPowerSeries =
      PowerSeries.C (3 : ℤ_[3]) *
        (3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
          PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3])) := by
    rw [ZpVoltageTower.unramifiedPowerSeries_def]
    have hu : Unique ex73Tower.UnrV :=
      ⟨⟨⟨0, by rw [ex73_base_invariants.2.2.2.1]; exact Finset.mem_singleton_self 0⟩⟩,
        fun ⟨v, hv⟩ ↦ Subtype.ext <| by
          rw [ex73_base_invariants.2.2.2.1, Finset.mem_singleton] at hv; exact hv⟩
    have hunr : ex73Tower.unramifiedFinset = {0} := ex73_base_invariants.2.2.2.1
    rw [Matrix.det_unique]
    have hdef : (default : ex73Tower.UnrV).1 = 0 :=
      Finset.mem_singleton.mp (hunr ▸ (default : ex73Tower.UnrV).2)
    rw [Matrix.sub_apply, ZpVoltageTower.unramifiedDegMatrix_def, Matrix.diagonal_apply_eq,
      ZpVoltageTower.unramifiedRhoAdjMatrix_apply, hdef, ex73_valency.1]
    have hf : (Finset.univ.filter fun s : Fin 14 ↦
        ex73BaseGraph.src s = 0 ∧ ex73BaseGraph.tgt s = 0) = {0, 1, 2, 3, 4, 5} := by
      ext s; fin_cases s <;> decide
    rw [hf, Finset.sum_insert (by decide : (0 : Fin 14) ∉ ({1, 2, 3, 4, 5} : Finset (Fin 14))),
      Finset.sum_insert (by decide : (1 : Fin 14) ∉ ({2, 3, 4, 5} : Finset (Fin 14))),
      Finset.sum_insert (by decide : (2 : Fin 14) ∉ ({3, 4, 5} : Finset (Fin 14))),
      Finset.sum_insert (by decide : (3 : Fin 14) ∉ ({4, 5} : Finset (Fin 14))),
      Finset.sum_insert (by decide : (4 : Fin 14) ∉ ({5} : Finset (Fin 14))),
      Finset.sum_singleton]
    have ha0 : ex73Tower.α 0 = 1 := rfl
    have ha1 : ex73Tower.α 1 = -1 := rfl
    have ha2 : ex73Tower.α 2 = 1 := rfl
    have ha3 : ex73Tower.α 3 = -1 := rfl
    have ha4 : ex73Tower.α 4 = 1 := rfl
    have ha5 : ex73Tower.α 5 = -1 := rfl
    rw [ha0, ha1, ha2, ha3, ha4, ha5]
    have hC3 : (3 : ℤ_[3]⟦X⟧) = PowerSeries.C (3 : ℤ_[3]) :=
      (map_ofNat (PowerSeries.C : ℤ_[3] →+* ℤ_[3]⟦X⟧) 3).symm
    have h9 : ((9 : ℕ) : ℤ_[3]⟦X⟧) = PowerSeries.C (3 : ℤ_[3]) * PowerSeries.C (3 : ℤ_[3]) := by
      rw [← map_mul, Nat.cast_ofNat, ← map_ofNat (PowerSeries.C : ℤ_[3] →+* ℤ_[3]⟦X⟧) 9]
      congr 1; norm_num
    rw [h9]
    have hrhs : PowerSeries.C (3 : ℤ_[3]) * (3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
        PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3])) =
        PowerSeries.C (3 : ℤ_[3]) * PowerSeries.C (3 : ℤ_[3]) -
          PowerSeries.C (3 : ℤ_[3]) * PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
          PowerSeries.C (3 : ℤ_[3]) * PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) := by
      conv_lhs => rw [hC3]
      ring
    rw [hrhs]
    have hmul3 : ∀ x : ℤ_[3]⟦X⟧, x + x + x = PowerSeries.C (3 : ℤ_[3]) * x := fun x ↦ by
      rw [← hC3]; ring
    linear_combination -hmul3 (PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3])) -
      hmul3 (PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]))
  have hunit : IsUnit (3 - PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) -
      PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3])) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_sub, map_ofNat,
      PowerSeries.binomialSeries_constantCoeff, PowerSeries.binomialSeries_constantCoeff]
    norm_num
  have hinv := two_vertex_unr_series_isUnit_and_invariants ex73Tower 1 _ hunit
    (by rw [hg, pow_one, Nat.cast_ofNat])
  have hcoeff : PowerSeries.coeff 0 ex73Tower.unramifiedPowerSeries = 3 ∧
      PowerSeries.coeff 1 ex73Tower.unramifiedPowerSeries = 0 ∧
      ∀ k : ℕ, 2 ≤ k →
        PowerSeries.coeff k ex73Tower.unramifiedPowerSeries = 3 * (-1 : ℤ_[3]) ^ (k - 1) := by
    have hprod := congrArg (fun f : ℤ_[3]⟦X⟧ ↦ f * (1 + PowerSeries.X)) hg
    have hb1 : PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) = 1 + PowerSeries.X := by
      simpa only [Nat.cast_one, pow_one] using PowerSeries.binomialSeries_nat (A := ℤ_[3]) 1
    have hbm1 : PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) * (1 + PowerSeries.X) = 1 := by
      rw [← hb1, ← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]
    have hmul : ex73Tower.unramifiedPowerSeries * (1 + PowerSeries.X) =
        PowerSeries.C (3 : ℤ_[3]) * (1 + PowerSeries.X - PowerSeries.X ^ 2) := by
      rw [hprod, mul_assoc, sub_mul, sub_mul, hb1, hbm1]; ring
    have hcoeff_X_mul (f : ℤ_[3]⟦X⟧) (n : ℕ) :
        PowerSeries.coeff (n + 1) (f * PowerSeries.X) = PowerSeries.coeff n f := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_eq_single n]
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
        PowerSeries.coeff n ex73Tower.unramifiedPowerSeries +
          (if n = 0 then 0 else PowerSeries.coeff (n - 1) ex73Tower.unramifiedPowerSeries) =
          3 * ((if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) -
            (if n = 2 then 1 else 0)) := by
      have h := congrArg (PowerSeries.coeff n) hmul
      have hr : PowerSeries.coeff n
          (PowerSeries.C (3 : ℤ_[3]) * (1 + PowerSeries.X - PowerSeries.X ^ 2)) =
          3 * ((if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) -
            (if n = 2 then 1 else 0)) := by
        rw [PowerSeries.coeff_C_mul, map_sub, map_add, PowerSeries.coeff_one,
          PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      rw [hr] at h
      rcases n with _ | m
      · rw [mul_add, mul_one, map_add, hcoeff_X_zero, add_zero] at h
        simpa only [↓reduceIte, add_zero] using h
      · rw [mul_add, mul_one, map_add, hcoeff_X_mul] at h
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] using h
    have hc0 : PowerSeries.coeff 0 ex73Tower.unramifiedPowerSeries = 3 := by
      have h0 := hc_eq 0
      norm_num at h0
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    have hc1 : PowerSeries.coeff 1 ex73Tower.unramifiedPowerSeries = 0 := by
      have h1 := hc_eq 1
      norm_num at h1
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hc0] at h1
      exact add_eq_right.mp h1
    have hc2 : PowerSeries.coeff 2 ex73Tower.unramifiedPowerSeries =
        3 * (-1 : ℤ_[3]) ^ (2 - 1) := by
      have h2 := hc_eq 2
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_one_sub_one, hc1, add_zero,
        OfNat.ofNat_ne_one, zero_sub] at h2
      norm_num at h2 ⊢; exact h2
    refine ⟨hc0, hc1, fun k hk ↦ ?_⟩
    induction k, hk using Nat.le_induction with
    | base => exact hc2
    | succ k hk ih =>
      have hstep := hc_eq (k + 1)
      have hne0 : k + 1 ≠ 0 := by omega
      have hne1 : k + 1 ≠ 1 := by omega
      have hne2 : k + 1 ≠ 2 := by omega
      simp only [hne0, hne1, hne2, ↓reduceIte, Nat.add_sub_cancel, ih, add_zero, sub_zero,
        mul_zero] at hstep
      have hsum0 := eq_neg_of_add_eq_zero_left hstep
      rw [hsum0, show (k + 1 - 1 : ℕ) = (k - 1) + 1 by omega, pow_succ']; ring
  exact ⟨hg, hcoeff, hinv.1, hinv.2.1, hinv.2.2⟩

/-- For $1 < j \le n$ and $\psi \in \widehat{\Gamma}_n^{(j)}$ in Example 7.3,
$h_{X_n}(1, \psi) = g(\psi(\bar{1}) - 1)$ and $\mathrm{ord}_3(h_{X_n}(1, \psi)) = 1$. -/
theorem ex73_unramified_eval {n j : ℕ} (hj : 1 < j) (hjn : j ≤ n)
    {ψ : DualChars ℂ_[3] (levelGroup 3 n)}
    (hψ : ψ ∈ levelCharsOfOrder ℂ_[3] 3 n j) :
    let _ := ex73Tower.instFintypeLevelGraphE n
    (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1 =
        evalAtRootSubOne 3 ex73Tower.unramifiedPowerSeries (ψ (Multiplicative.ofAdd 1) : ℂ_[3]) ∧
      padicOrd 3 ((artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1) =
        ↑(1 : ℝ) := by
  have hmax : ex73Tower.maxRamExp < j := by
    rw [ex73_base_invariants.2.2.2.2.2]; exact hj
  have hev := unr_i_eval_eq ex73Tower hmax hjn hψ
  have hord := padicOrd_unramified_eval_one_of_lambda_zero ex73Tower
    ex73_unramifiedPowerSeries.2.2.1 1
    (by exact_mod_cast ex73_unramifiedPowerSeries.2.2.2.1)
    ex73_unramifiedPowerSeries.2.2.2.2 hmax hjn hψ
  dsimp only at hord ⊢
  exact ⟨hev, by convert hord; simp⟩

/-- Algebraic Iwasawa invariants of $\mathrm{Pic}^0_\Lambda$ in Example 7.3:
$\mu(\mathrm{Pic}^0_\Lambda) = 1$ and $\lambda(\mathrm{Pic}^0_\Lambda) = 2$. -/
theorem ex73_pic0Lambda_invariants :
    TauCeti.Iwasawa.muInvariant ℤ_[3] (Pic0Lambda ex73Tower) = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (Pic0Lambda ex73Tower) = 2 := by
  have hmu := mu_Pic0Lambda_eq ex73Tower ex73_connected ex73_levelGraph_connected
  rw [ex73_unramifiedPowerSeries.2.2.2.1] at hmu
  have hlam := lambda_algebraic ex73Tower ex73_connected ex73_levelGraph_connected
  have hglam : ex73Tower.unramifiedPowerSeries.lambdaInvariant = 0 := by
    rw [← TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
      ex73_unramifiedPowerSeries.2.2.2.2]
  have hram := ex73_base_invariants.2.2.1
  have h1_mem : (1 : ex73BaseGraph.V) ∈ ex73Tower.ramifiedFinset := by
    rw [hram]; exact Finset.mem_singleton_self 1
  have hsum : (∑ v ∈ ex73Tower.ramifiedFinset.attach,
      (3 ^ ex73Tower.ramExp v.1 ((ex73Tower.mem_ramifiedFinset v.1).mp v.2) : ℤ)) = 3 := by
    rw [Finset.sum_eq_single (⟨1, h1_mem⟩ : ex73Tower.ramifiedFinset)]
    · rw [ex73_base_invariants.2.2.2.2.1, pow_one]
    · intro v _ hv
      exfalso; apply hv; apply Subtype.ext
      have hv_mem : v.1 ∈ ({1} : Finset ex73BaseGraph.V) := hram ▸ v.2
      exact Finset.mem_singleton.mp hv_mem
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, h1_mem⟩) hnot
  have hlam' : (TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (Pic0Lambda ex73Tower) : ℤ) =
      -1 + 0 + 3 := by
    rw [hlam, hglam, Nat.cast_zero, add_right_inj]; exact hsum
  exact ⟨hmu, by omega⟩

/-- Exact $3$-adic valuation of the spanning-tree count in Example 7.3: for every $n \ge 1$,
$\mathrm{ord}_3(\kappa(X_n)) = 3^n + 2n - 1$. -/
theorem ex73_spanningTree_ord {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (spanningTreeCount (ex73Tower.levelGraph n)) = 3 ^ n + 2 * n - 1 ∧
      padicOrd 3 (spanningTreeCount (ex73Tower.levelGraph n) : ℂ_[3]) =
        ↑((3 ^ n + 2 * n - 1 : ℕ) : ℝ) := by
  classical
  have hsp := padicOrd_starting_pt_split ex73Tower (ex73_levelGraph_connected n)
    (ex73_base_invariants.2.2.2.2.2.symm ▸ hn)
  dsimp only at hsp
  have hord_neg2 : padicOrd 3 (-2 : ℂ_[3]) = 0 := by
    rw [padicOrd_neg, show (2 : ℂ_[3]) = ((2 : ℤ) : ℂ_[3]) by norm_num,
      padicOrd_intCast_of_ne_zero 3 (by norm_num)]
    have hv0 : padicValInt 3 2 = 0 := by
      rw [padicValInt, multiplicity_eq_zero_of_not_dvd (by decide)]
    rw [hv0]; simp
  have hIcc : Finset.Icc 1 ex73Tower.maxRamExp = {1} := by
    rw [ex73_base_invariants.2.2.2.2.2]; decide
  have hunr_ord := padicOrd_unramified_prod_eval_one ex73Tower
    ex73_unramifiedPowerSeries.2.2.1
    ex73_unramifiedPowerSeries.2.2.2.1 ex73_unramifiedPowerSeries.2.2.2.2
    (ex73_base_invariants.2.2.2.2.2.symm ▸ hn)
  have hunr : padicOrd 3 (∏ j ∈ Finset.Icc (ex73Tower.maxRamExp + 1) n,
      ∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n j,
        (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1) =
      ↑(((3 ^ n : ℝ) - 3) : ℝ) := by
    convert hunr_ord using 1
    rw [ex73_base_invariants.2.2.2.2.2]
    congr 1; push_cast; ring
  have htc : padicOrd 3 ((Polynomial.derivative (artinHChar ℂ_[3] (levelGroup 3 n)
      (ex73Tower.levelGraph n) (1 : DualChars ℂ_[3] (levelGroup 3 n)))).eval 1) = ↑(1 : ℝ) := by
    convert (ex73_tcRatPoly.2.2 hn).2
  have hr1 : padicOrd 3 (∏ ψ ∈ levelCharsOfOrder ℂ_[3] 3 n 1,
      (artinHChar ℂ_[3] (levelGroup 3 n) (ex73Tower.levelGraph n) ψ).eval 1) =
      ↑((2 : ℝ) * n + 2) := by
    convert (ex73_ram_layer1 hn).2.2
  rw [hord_neg2, (ex73_eulerChar_levelGraph hn).2.2, zero_add, htc,
    hIcc, Finset.sum_singleton, hr1, hunr] at hsp
  have hκ_eq : padicOrd 3 (spanningTreeCount (ex73Tower.levelGraph n) : ℂ_[3]) =
      ↑((3 ^ n + 2 * n - 1 : ℕ) : ℝ) := by
    let _ := ex73Tower.instFintypeLevelGraphV n
    let _ := ex73Tower.instFintypeLevelGraphE n
    obtain ⟨T₀⟩ := (ex73Tower.levelGraph n).exists_spanningTree (ex73_levelGraph_connected n)
    have hκ_pos : 0 < spanningTreeCount (ex73Tower.levelGraph n) := by
      rw [spanningTreeCount_def]; exact @Nat.card_pos (ex73Tower.levelGraph n).SpanningTree ⟨T₀⟩ _
    have hκ_ord := padicOrd_natCast_of_ne_zero 3 hκ_pos.ne'
    rw [hκ_ord, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]
      at hsp
    rw [hκ_ord, WithTop.coe_eq_coe]
    have hle : 1 ≤ 3 ^ n + 2 * n := Nat.le_add_left_of_le (by omega)
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_ofNat, Nat.cast_one]
    linarith
  exact spanningTree_ord_conclude (ex73_levelGraph_connected n) (3 ^ n + 2 * n - 1) hκ_eq

end Example73

end
end Papers.arxiv_2508_07373
