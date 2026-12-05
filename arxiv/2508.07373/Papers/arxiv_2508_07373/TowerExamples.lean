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

public import Papers.arxiv_2508_07373.BranchedZpTower
public import Papers.arxiv_2508_07373.IwasawaMainConjecture

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Explicit Branched $\mathbb{Z}_p$-Tower Examples (§7)

Formalizes Section 7 of Gambheera and Vallières (`arXiv:2508.07373v1`) under
standard Lean axioms on `TauCeti.SerreGraph`, constructing the three concrete branched
$\mathbb{Z}_p$-towers revisited from Gambheera–Vallières (2024, §6) and computing for each:
base graph connectedness, level connectedness for all $n \ge 0$, ramification exponents $k_v$ and
$n_1$, Euler characteristics $\chi(X)$, $\chi(X_n)$, and $\mathrm{ord}_p(\chi(X_n))$, the rational
derivative polynomial $Q_0(T)$ (`tcRatPoly`) and $\lambda_0, \nu_0$, the ramified layer
evaluations $h_{X_n}(1, \psi)$ for $0 < j \le n_1$ and $\lambda_j, \nu_j$, the unramified power
series $g(T)$ (`unramifiedPowerSeries`), its evaluations $h_{X_n}(1, \psi)$ for $j > n_1$, and
$\mu_{\mathrm{unr}}, \lambda_{\mathrm{unr}}, \nu_{\mathrm{unr}}$, the algebraic Iwasawa invariants
$\mu(\mathrm{Pic}^0_\Lambda)$ and $\lambda(\mathrm{Pic}^0_\Lambda)$, and the exact $p$-adic
valuation formula for $\kappa(X_n)$.

## Main declarations

- **Reusable two-vertex helpers**: `path_to_coset_zero`, `levelGraph_connected_of_loop_bridge`,
  `baseGraph_connected_of_bridge`, `two_vertex_unr_series_isUnit_and_invariants`,
  `padicOrd_unramified_eval_one_of_lambda_zero`, `padicOrd_unramified_prod_eval_one`,
  `padicOrd_starting_pt_split`, `zeta_inv_eq_sub_one_pow`,
  `zeta_add_inv_of_isPrimitiveRoot_three`, `spanningTree_ord_conclude`.
- **Example 7.1 ($p = 2$)**: `ex71BaseGraph`, `ex71Tower`, `ex71_connected`,
  `ex71_levelGraph_connected`, `ex71_base_invariants`, `ex71_eulerChar_levelGraph`,
  `ex71_tcRatPoly`, `ex71_ram_layer1`, `ex71_ram_layer2`, `ex71_unramifiedPowerSeries`,
  `ex71_unramified_eval`, `ex71_pic0Lambda_invariants`, `ex71_spanningTree_ord`.

## Source correspondence

- §7, Example 1: `ex71BaseGraph`, `ex71Tower`, `ex71_eulerChar_levelGraph`,
  `ex71_tcRatPoly`, `ex71_ram_layer1`, `ex71_ram_layer2`, `ex71_unramifiedPowerSeries`,
  `ex71_unramified_eval`, `ex71_pic0Lambda_invariants`, `ex71_spanningTree_ord`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ZpVoltageTower
noncomputable section
open Finset Polynomial TauCeti TauCeti.SerreGraph

/-! ### §0. Reusable Helpers for Two-Vertex Branched $\mathbb{Z}_p$-Towers -/

section TowerHelpers

/-- Inductive path from `(v₀, 0̄)` to `(v₀, k̄)` along a loop at `v₀` with voltage `1` in
`T.levelGraph n`. -/
lemma path_to_coset_zero {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (s₀ : X.E) (v₀ : X.V)
    (hs₀_src : X.src s₀ = v₀) (hs₀_tgt : X.tgt s₀ = v₀) (hα0 : T.α s₀ = 1) (n : ℕ) :
    ∀ k : ℕ, Nonempty ((T.levelGraph n).Path ⟨v₀, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩
      ⟨v₀, QuotientGroup.mk (Multiplicative.ofAdd (k : ZMod (p ^ n)))⟩)
  | 0 => by simpa only [Nat.cast_zero] using ⟨Quiver.Path.nil⟩
  | k + 1 => by
    obtain ⟨q⟩ := path_to_coset_zero T s₀ v₀ hs₀_src hs₀_tgt hα0 n k
    let σk : levelGroup p n := Multiplicative.ofAdd (k : ZMod (p ^ n))
    let σk1 : levelGroup p n := Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod (p ^ n))
    let e : (T.levelGraph n).E := ⟨s₀, σk⟩
    have he_src : (T.levelGraph n).src e = ⟨v₀, QuotientGroup.mk σk⟩ := by
      change (⟨X.src s₀, QuotientGroup.mk σk⟩ : (T.levelGraph n).V) = _
      rw [hs₀_src]
    have he_tgt : (T.levelGraph n).tgt e = ⟨v₀, QuotientGroup.mk σk1⟩ := by
      change (⟨X.tgt s₀, QuotientGroup.mk (σk * T.levelVoltage n s₀)⟩ : (T.levelGraph n).V) =
        ⟨v₀, QuotientGroup.mk σk1⟩
      rw [hs₀_tgt, T.levelVoltage_def, hα0, map_one, ← ofAdd_add]
      have hcast : ((k : ZMod (p ^ n)) + 1) = ((k + 1 : ℕ) : ZMod (p ^ n)) := by push_cast; rfl
      rw [hcast]
    exact ⟨q.comp (((T.levelGraph n).dart e).toPath.cast he_src he_tgt)⟩

/-- Connectedness of every layer `T.levelGraph n` of a two-vertex tower having a voltage-`1`
loop at `v₀` and a voltage-`0` edge from `v₀` to `v₁`. -/
lemma levelGraph_connected_of_loop_bridge {p : ℕ} [hp : Fact p.Prime]
    {X : SerreGraph} (T : ZpVoltageTower p X)
    (v₀ v₁ : X.V) (hv_all : ∀ v : X.V, v = v₀ ∨ v = v₁)
    (s_loop : X.E) (hsl_src : X.src s_loop = v₀) (hsl_tgt : X.tgt s_loop = v₀)
    (hα_loop : T.α s_loop = 1)
    (s_bridge : X.E) (hsb_src : X.src s_bridge = v₀) (hsb_tgt : X.tgt s_bridge = v₁)
    (hα_bridge : T.α s_bridge = 0) (n : ℕ) :
    (T.levelGraph n).Connected := by
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rw [SerreGraph.connected_iff]
  let w₀ : (T.levelGraph n).V := ⟨v₀, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩
  refine ⟨⟨w₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ w₀ fun w ↦ ?_⟩
  rcases w with ⟨v, c⟩
  induction c using Quotient.inductionOn' with
  | h σ =>
    let k : ℕ := σ.toAdd.val
    have hk_eq : (k : ZMod (p ^ n)) = σ.toAdd := ZMod.natCast_zmod_val σ.toAdd
    have hσ_eq : Multiplicative.ofAdd (k : ZMod (p ^ n)) = σ := by
      apply Multiplicative.toAdd.injective; simpa using hk_eq
    have hpath0 : Nonempty ((T.levelGraph n).Path w₀ ⟨v₀, QuotientGroup.mk σ⟩) := by
      have hp0 := path_to_coset_zero T s_loop v₀ hsl_src hsl_tgt hα_loop n k
      rwa [hσ_eq] at hp0
    obtain ⟨p₀⟩ := hpath0
    rcases hv_all v with rfl | rfl
    · exact ⟨p₀⟩
    · let eb : (T.levelGraph n).E := ⟨s_bridge, σ⟩
      have heb_src : (T.levelGraph n).src eb = ⟨v₀, QuotientGroup.mk σ⟩ := by
        change (⟨X.src s_bridge, QuotientGroup.mk σ⟩ : (T.levelGraph n).V) = _
        rw [hsb_src]
      have heb_tgt : (T.levelGraph n).tgt eb = ⟨v, QuotientGroup.mk σ⟩ := by
        change (⟨X.tgt s_bridge, QuotientGroup.mk (σ * T.levelVoltage n s_bridge)⟩ :
          (T.levelGraph n).V) = _
        rw [hsb_tgt, T.levelVoltage_def, hα_bridge, map_zero, ofAdd_zero, mul_one]
      exact ⟨p₀.comp (((T.levelGraph n).dart eb).toPath.cast heb_src heb_tgt)⟩

/-- Connectedness of a two-vertex base Serre graph `X` with an edge between `v₀` and `v₁`. -/
lemma baseGraph_connected_of_bridge {X : SerreGraph} (v₀ v₁ : X.V)
    (hv_all : ∀ v : X.V, v = v₀ ∨ v = v₁)
    (s_bridge : X.E) (hsb_src : X.src s_bridge = v₀) (hsb_tgt : X.tgt s_bridge = v₁) :
    X.Connected := by
  rw [SerreGraph.connected_iff]
  refine ⟨⟨v₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ v₀ fun v ↦ ?_⟩
  rcases hv_all v with rfl | rfl
  · exact ⟨Quiver.Path.nil⟩
  · exact ⟨(X.dart s_bridge).toPath.cast hsb_src hsb_tgt⟩

/-- Extracting `unramifiedPowerSeries ≠ 0`, `μ_unr = m`, and `λ_unr = 0` from a factorization
`g(T) = p^m * g_unit(T)` with `g_unit` a unit in `ℤ_[p]⟦X⟧`. -/
lemma two_vertex_unr_series_isUnit_and_invariants {p : ℕ} [hp : Fact p.Prime]
    {X : SerreGraph} (T : ZpVoltageTower p X) [Fintype X.V] [Fintype X.E] [DecidableEq X.V]
    (m : ℕ) (g_unit : ℤ_[p]⟦X⟧) (hg_unit : IsUnit g_unit)
    (hg_eq : T.unramifiedPowerSeries = PowerSeries.C ((p : ℤ_[p]) ^ m) * g_unit) :
    T.unramifiedPowerSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries = m ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries = 0 := by
  have hp_ne : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hC_ne : PowerSeries.C ((p : ℤ_[p]) ^ m) ≠ (0 : ℤ_[p]⟦X⟧) := by
    intro h0; exact hp_ne (by simpa using congrArg PowerSeries.constantCoeff h0)
  have hg_ne : T.unramifiedPowerSeries ≠ 0 := by
    rw [hg_eq]; exact mul_ne_zero hC_ne hg_unit.ne_zero
  have hμ : TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries = m := by
    rw [hg_eq, TauCeti.Iwasawa.seriesMu_mul hC_ne hg_unit.ne_zero, map_pow,
      TauCeti.Iwasawa.seriesMu_C_pow PadicInt.irreducible_p m,
      TauCeti.Iwasawa.seriesMu_of_isUnit hg_unit, add_zero]
  have hlam : TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries = 0 := by
    rw [hg_eq, TauCeti.Iwasawa.seriesLambda_mul hC_ne hg_unit.ne_zero, map_pow,
      TauCeti.Iwasawa.seriesLambda_C_pow PadicInt.irreducible_p m,
      TauCeti.Iwasawa.seriesLambda_of_isUnit hg_unit, add_zero]
  exact ⟨hg_ne, hμ, hlam⟩

/-- When `g(T)` has `λ_unr = 0` and `μ_unr = hmu`, `ord_p(h_{X_n}(1, ψ)) = hmu` for all
characters `ψ` of order `p^j` with `n₁ < j ≤ n`. -/
lemma padicOrd_unramified_eval_one_of_lambda_zero {p : ℕ} [hp : Fact p.Prime]
    {X : SerreGraph} [Fintype X.V] [DecidableEq X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    (hg_ne : T.unramifiedPowerSeries ≠ 0)
    (hmu : ℤ) (hmu_eq : (TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries : ℤ) = hmu)
    (hlam : TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries = 0)
    {n j : ℕ} (hj1 : T.maxRamExp < j) (hjn : j ≤ n)
    {ψ : DualChars ℂ_[p] (levelGroup p n)} (hψ : ψ ∈ levelCharsOfOrder ℂ_[p] p n j) :
    let _ := T.instFintypeLevelGraphE n
    padicOrd p ((artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) = ↑(hmu : ℝ) := by
  have hj_pos : 1 ≤ j := Nat.one_le_of_lt hj1
  have htot_pos : 0 < (p ^ j).totient := Nat.totient_pos.mpr (pow_pos hp.out.pos j)
  have hunr : (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1 =
      evalAtRootSubOne p T.unramifiedPowerSeries (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) := by
    convert unr_i_eval_eq T hj1 hjn hψ
  have hprim : IsPrimitiveRoot (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) (p ^ j) :=
    (mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ
  have hev := (padicOrd_evalAtRootSubOne_of_totient_gt_lambda p hg_ne hj_pos hprim
    (by rw [hlam]; exact htot_pos)).2
  dsimp only
  have hord_eq : padicOrd p ((artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
      padicOrd p (evalAtRootSubOne p T.unramifiedPowerSeries
        (ψ (Multiplicative.ofAdd 1) : ℂ_[p])) := by
    convert congrArg (padicOrd p) hunr
  rw [hord_eq, hev, hlam, Nat.cast_zero, zero_div, add_zero]
  exact congrArg (fun z : ℤ ↦ ((z : ℝ) : WithTop ℝ)) hmu_eq

/-- When `g(T)` has `λ_unr = 0` and `μ_unr = m`, the product valuation over `n₁ < j ≤ n` equals
`m * (p^n - p^{n₁})`. -/
lemma padicOrd_unramified_prod_eval_one {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [DecidableEq X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    (hg_ne : T.unramifiedPowerSeries ≠ 0) {m : ℕ}
    (hmu_eq : TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries = m)
    (hlam : TauCeti.Iwasawa.seriesLambda ℤ_[p] T.unramifiedPowerSeries = 0)
    {n : ℕ} (hn : T.maxRamExp ≤ n) :
    padicOrd p (∏ j ∈ Finset.Icc (T.maxRamExp + 1) n,
      ∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
      ↑((m : ℤ) * ((p ^ n : ℤ) - (p ^ T.maxRamExp : ℤ)) : ℝ) := by
  classical
  let _ := instFintypeDualCharsLevelGroup ℂ_[p] p n
  rw [padicOrd_prod]
  have hterm : ∀ j ∈ Finset.Icc (T.maxRamExp + 1) n,
      padicOrd p (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
        ↑((m : ℤ) * ((p ^ j).totient : ℤ) : ℝ) := fun j hj ↦ by
    have hj1 : T.maxRamExp < j := Nat.lt_of_succ_le (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [padicOrd_prod]
    have h1 : ∀ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        padicOrd p ((artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
          ↑((m : ℤ) : ℝ) := fun ψ hψ ↦
      padicOrd_unramified_eval_one_of_lambda_zero T hg_ne (m : ℤ) (by exact_mod_cast hmu_eq)
        hlam hj1 hjn hψ
    have hcard_j : (levelCharsOfOrder ℂ_[p] p n j).card = (p ^ j).totient :=
      card_levelCharsOfOrder (K := ℂ_[p]) hjn
    rw [Finset.sum_congr rfl fun ψ hψ ↦ by convert h1 ψ hψ, Finset.sum_const, hcard_j,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum]
  congr 1
  have htot_sum : ∑ j ∈ Finset.Icc (T.maxRamExp + 1) n, (p ^ j).totient =
      p ^ n - p ^ T.maxRamExp := by
    have hsplit : Finset.range (n + 1) =
        Finset.range (T.maxRamExp + 1) ∪ Finset.Icc (T.maxRamExp + 1) n := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (T.maxRamExp + 1)) (Finset.Icc (T.maxRamExp + 1) n) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have hsum_all (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (p ^ j).totient = p ^ k := by
      rw [← Nat.sum_totient (p ^ k), Nat.divisors_prime_pow hp.out, Finset.sum_map]
      rfl
    have h_all := hsum_all n
    rw [hsplit, Finset.sum_union hdisj, hsum_all T.maxRamExp] at h_all
    omega
  have hle : p ^ T.maxRamExp ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  have htot_z : (∑ j ∈ Finset.Icc (T.maxRamExp + 1) n, ((p ^ j).totient : ℝ)) =
      ((p ^ n : ℤ) - (p ^ T.maxRamExp : ℤ) : ℝ) := by
    have hnat := congrArg (Nat.cast : ℕ → ℝ) htot_sum
    push_cast [hle] at hnat ⊢
    exact hnat
  rw [Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl, ← Finset.mul_sum, htot_z]
  push_cast; ring

/-- Splitting the starting-point `p`-adic valuation identity (`(6.4)`) at level `n ≥ maxRamExp`
into the trivial character derivative, the ramified layers `1 ≤ j ≤ n₁`, and the unramified
layers `n₁ < j ≤ n`. -/
lemma padicOrd_starting_pt_split {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    {n : ℕ} (hConn : (T.levelGraph n).Connected) (hn_ram : T.maxRamExp ≤ n) :
    let _ := T.instFintypeLevelGraphE n
    let _ := instFintypeDualCharsLevelGroup ℂ_[p] p n
    padicOrd p (-2 : ℂ_[p]) +
      padicOrd p (eulerChar (T.levelGraph n) : ℂ_[p]) +
      padicOrd p (spanningTreeCount (T.levelGraph n) : ℂ_[p]) =
      padicOrd p ((Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n)
        (T.levelGraph n) (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1) +
      (∑ j ∈ Finset.Icc 1 T.maxRamExp, padicOrd p
        (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
          (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1)) +
      padicOrd p (∏ j ∈ Finset.Icc (T.maxRamExp + 1) n,
        ∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
          (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) := by
  classical
  let _ := T.instFintypeLevelGraphV n
  let _ := T.instFintypeLevelGraphE n
  let _ := instFintypeLevelGroup p n
  let _ := instFintypeDualCharsLevelGroup ℂ_[p] p n
  have hsp := starting_pt ℂ_[p] (levelGroup p n) (T.levelGraph n) hConn
  dsimp only at hsp ⊢
  have hsplit_chars : Finset.univ.erase (1 : DualChars ℂ_[p] (levelGroup p n)) =
      (Finset.Icc 1 T.maxRamExp).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) ∪
      (Finset.Icc (T.maxRamExp + 1) n).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) := by
    have huniv := biUnion_levelCharsOfOrder (K := ℂ_[p]) (p := p) n
    have hrng : Finset.range (n + 1) =
        insert 0 (Finset.Icc 1 T.maxRamExp ∪ Finset.Icc (T.maxRamExp + 1) n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hrng, Finset.biUnion_insert, Finset.union_biUnion, levelCharsOfOrder_zero] at huniv
    ext ψ; rw [← huniv, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    refine ⟨fun ⟨hne, hmem⟩ ↦ hmem.elim (fun h1 ↦ absurd h1 hne) id, fun hmem ↦ ⟨?_, Or.inr hmem⟩⟩
    intro h1; subst h1
    rcases Finset.mem_union.mp hmem with hmem | hmem <;> rw [Finset.mem_biUnion] at hmem <;>
      obtain ⟨j, hj, hmemj⟩ := hmem <;> rw [mem_levelCharsOfOrder_iff, orderOf_one] at hmemj
    · have := (Finset.mem_Icc.mp hj).1; have : 1 < p ^ j := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
    · have := (Finset.mem_Icc.mp hj).1; have : 1 < p ^ j := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
  have hdisj_un : Disjoint
      ((Finset.Icc 1 T.maxRamExp).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j))
      ((Finset.Icc (T.maxRamExp + 1) n).biUnion (fun j ↦ levelCharsOfOrder ℂ_[p] p n j)) := by
    rw [Finset.disjoint_biUnion_left]; intro j₁ hj₁
    rw [Finset.disjoint_biUnion_right]; intro j₂ hj₂
    have hne : j₁ ≠ j₂ := by simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    exact pairwiseDisjoint_levelCharsOfOrder n
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj₁; omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj₂; omega))) hne
  have hdisj1 : (Finset.Icc 1 T.maxRamExp : Set ℕ).PairwiseDisjoint
      (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) :=
    (pairwiseDisjoint_levelCharsOfOrder n).subset fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  have hdisj2 : (Finset.Icc (T.maxRamExp + 1) n : Set ℕ).PairwiseDisjoint
      (fun j ↦ levelCharsOfOrder ℂ_[p] p n j) :=
    (pairwiseDisjoint_levelCharsOfOrder n).subset fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  rw [hsplit_chars, Finset.prod_union hdisj_un, Finset.prod_biUnion hdisj1,
    Finset.prod_biUnion hdisj2] at hsp
  have hord := congrArg (padicOrd p) hsp
  simpa only [padicOrd_mul, padicOrd_prod, add_assoc] using hord

/-- For any `p^n`-th root of unity `ζ`, raising to the `(PadicInt.toZModPow n (-1)).val`-th power
yields `ζ⁻¹`. -/
lemma zeta_inv_eq_sub_one_pow {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {ζ : ℂ_[p]}
    (hζ : ζ ^ p ^ n = 1) :
    ζ ^ (PadicInt.toZModPow n (-1 : ℤ_[p])).val = ζ⁻¹ := by
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (pow_ne_zero n hp.out.ne_zero)] at hζ
    exact zero_ne_one hζ
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have h1 : PadicInt.toZModPow n (-1 : ℤ_[p]) = (-1 : ZMod (p ^ n)) := by
    rw [map_neg, map_one]
  have hneg1 : (-1 : ZMod (p ^ n)).val = p ^ n - 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero]; decide
    · have _ : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.out.one_lt hn⟩
      have _ : NeZero (1 : ZMod (p ^ n)) := ⟨fun h10 ↦ by
        have hv := congrArg ZMod.val h10
        rw [ZMod.val_one (p ^ n), ZMod.val_zero] at hv
        exact one_ne_zero hv⟩
      have hval := ZMod.val_neg_of_ne_zero (1 : ZMod (p ^ n))
      rwa [ZMod.val_one (p ^ n)] at hval
  rw [h1, hneg1]
  apply mul_right_cancel₀ hζ_ne
  rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.out.pos n), hζ, inv_mul_cancel₀ hζ_ne]

/-- For a primitive `3`-rd root of unity `ζ ∈ ℂ_[3]`, `ζ + ζ⁻¹ = -1`. -/
lemma zeta_add_inv_of_isPrimitiveRoot_three {ζ : ℂ_[3]} (hζ : IsPrimitiveRoot ζ 3) :
    ζ + ζ⁻¹ = -1 := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hne1 : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination h3
  have hcyc : ζ ^ 2 + ζ + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  apply mul_right_cancel₀ hζ_ne
  rw [add_mul, inv_mul_cancel₀ hζ_ne]
  linear_combination hcyc

/-- Concluding both `padicValNat` and `padicOrd` of `spanningTreeCount (T.levelGraph n)` from
an equality `padicOrd p (spanningTreeCount _ : ℂ_[p]) = ↑(target : ℝ)`. -/
lemma spanningTree_ord_conclude {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] {T : ZpVoltageTower p X} {n : ℕ}
    (hConn : (T.levelGraph n).Connected) (target : ℕ)
    (heq : padicOrd p (spanningTreeCount (T.levelGraph n) : ℂ_[p]) = ↑(target : ℝ)) :
    padicValNat p (spanningTreeCount (T.levelGraph n)) = target ∧
      padicOrd p (spanningTreeCount (T.levelGraph n) : ℂ_[p]) = ↑(target : ℝ) := by
  let _ := T.instFiniteLevelGraphV n
  let _ := T.instFiniteLevelGraphE n
  obtain ⟨T₀⟩ := (T.levelGraph n).exists_spanningTree hConn
  have hκ_pos : 0 < spanningTreeCount (T.levelGraph n) := by
    rw [spanningTreeCount_def]; exact @Nat.card_pos (T.levelGraph n).SpanningTree ⟨T₀⟩ _
  have hκ_ord : padicOrd p (spanningTreeCount (T.levelGraph n) : ℂ_[p]) =
      ↑(padicValNat p (spanningTreeCount (T.levelGraph n)) : ℝ) :=
    padicOrd_natCast_of_ne_zero p hκ_pos.ne'
  rw [hκ_ord, WithTop.coe_eq_coe] at heq
  have hv_nat : padicValNat p (spanningTreeCount (T.levelGraph n)) = target := by
    exact_mod_cast heq
  exact ⟨hv_nat, by rw [hκ_ord, hv_nat]⟩

end TowerHelpers

/-! ### §1. Example 7.1 ($p = 2$, $n_1 = k_1 = 2$) -/

section Example71

/-- Base Serre graph `X` of Example 7.1: two vertices `0, 1`, two loops at `0` (`0 ↔ 1`,
`2 ↔ 3`), and one undirected edge between `0` and `1` (`4 ↔ 5`). -/
abbrev ex71BaseGraph : SerreGraph where
  V := Fin 2
  E := Fin 6
  src | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1
  rev | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  rev_rev := by decide
  rev_ne := by decide

/-- Branched $\mathbb{Z}_2$-tower data $(X, \mathcal{G}, \alpha)$ of Example 7.1:
$G_{v_0} = 4\mathbb{Z}_2$, $G_{v_1} = 1$, loop voltages $\pm 1$, bridge voltage $0$. -/
def ex71Tower : ZpVoltageTower 2 ex71BaseGraph where
  𝒢 v := if v = 0 then Iwasawa.padicIntClosedLevel 2 2 else ⊥
  α | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 0 | 5 => 0
  α_rev s := by fin_cases s <;> norm_num

private lemma ex71_valency :
    valency ex71BaseGraph 0 = 5 ∧ valency ex71BaseGraph 1 = 1 := by
  have h0 : outgoingDarts ex71BaseGraph 0 = {0, 1, 2, 3, 4} := by
    ext s; rw [mem_outgoingDarts]; fin_cases s <;> decide
  have h1 : outgoingDarts ex71BaseGraph 1 = {5} := by
    ext s; rw [mem_outgoingDarts]; fin_cases s <;> decide
  rw [valency_eq_card_outgoingDarts, valency_eq_card_outgoingDarts, h0, h1]
  exact ⟨by decide, by decide⟩

private lemma ex71_adjCount :
    adjCount ex71BaseGraph 0 0 = 4 ∧ adjCount ex71BaseGraph 0 1 = 1 ∧
      adjCount ex71BaseGraph 1 0 = 1 ∧ adjCount ex71BaseGraph 1 1 = 0 := by
  have hf00 : (Finset.univ.filter fun s : Fin 6 ↦
      ex71BaseGraph.src s = 0 ∧ ex71BaseGraph.tgt s = 0) = {0, 1, 2, 3} := by
    ext s; fin_cases s <;> decide
  have hf01 : (Finset.univ.filter fun s : Fin 6 ↦
      ex71BaseGraph.src s = 1 ∧ ex71BaseGraph.tgt s = 0) = {5} := by
    ext s; fin_cases s <;> decide
  have hf10 : (Finset.univ.filter fun s : Fin 6 ↦
      ex71BaseGraph.src s = 0 ∧ ex71BaseGraph.tgt s = 1) = {4} := by
    ext s; fin_cases s <;> decide
  have hf11 : (Finset.univ.filter fun s : Fin 6 ↦
      ex71BaseGraph.src s = 1 ∧ ex71BaseGraph.tgt s = 1) = ∅ := by
    ext s; fin_cases s <;> decide
  simp only [adjCount_def, hf00, hf01, hf10, hf11]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The base graph `ex71BaseGraph` is connected. -/
theorem ex71_connected : ex71BaseGraph.Connected :=
  baseGraph_connected_of_bridge 0 1 (fun v ↦ by fin_cases v <;> simp) 4 rfl rfl

/-- Every finite layer `ex71Tower.levelGraph n` ($n \ge 0$) is connected. -/
theorem ex71_levelGraph_connected (n : ℕ) : (ex71Tower.levelGraph n).Connected :=
  levelGraph_connected_of_loop_bridge ex71Tower 0 1 (fun v ↦ by fin_cases v <;> simp)
    0 rfl rfl rfl 4 rfl rfl rfl n

/-- Base invariants of Example 7.1: `eulerChar = -1`, `spanningTreeCount = 1`,
`ramifiedFinset = {0}`, `unramifiedFinset = {1}`, `ramExp 0 = 2`, and `maxRamExp = 2`. -/
theorem ex71_base_invariants :
    eulerChar ex71BaseGraph = -1 ∧ spanningTreeCount ex71BaseGraph = 1 ∧
      ex71Tower.ramifiedFinset = {0} ∧ ex71Tower.unramifiedFinset = {1} ∧
      (∀ hv : ex71Tower.𝒢 0 ≠ ⊥, ex71Tower.ramExp 0 hv = 2) ∧ ex71Tower.maxRamExp = 2 := by
  have hχ : eulerChar ex71BaseGraph = -1 := by
    have hV : Fintype.card ex71BaseGraph.V = 2 := by decide
    have hE6 : Fintype.card ex71BaseGraph.E = 6 := by decide
    have hE : Nat.card ex71BaseGraph.GeomEdge = 3 := by
      have h2 := two_mul_card_geomEdge ex71BaseGraph; omega
    rw [eul_form, hV, hE]; norm_num
  have hκ : spanningTreeCount ex71BaseGraph = 1 := by
    have hL := adjugate_laplacianMatrix_eq_spanningTreeCount ex71BaseGraph ℤ 0 0
    have hL' : (laplacianMatrix ex71BaseGraph ℤ).adjugate 0 0 =
        (laplacianMatrix ex71BaseGraph ℤ) 1 1 := by
      rw [Matrix.adjugate_fin_two]; rfl
    rw [hL', laplacianMatrix_apply, degMatrix_apply_eq, adjMatrix_apply_eq_adjCount,
      ex71_valency.2, ex71_adjCount.2.2.2, Nat.cast_one, Nat.cast_zero, sub_zero] at hL
    exact_mod_cast hL.symm
  have hram : ex71Tower.ramifiedFinset = {0} := by
    ext v; rw [ex71Tower.mem_ramifiedFinset]; fin_cases v
    · exact ⟨fun _ ↦ by simp, fun _ ↦ by simp [ex71Tower, Iwasawa.padicIntClosedLevel_ne_bot]⟩
    · simp [ex71Tower]
  have hunr : ex71Tower.unramifiedFinset = {1} := by
    ext v; rw [ex71Tower.mem_unramifiedFinset]; fin_cases v
    · simp [ex71Tower, Iwasawa.padicIntClosedLevel_ne_bot]
    · simp [ex71Tower]
  have hk0 : ∀ hv : ex71Tower.𝒢 0 ≠ ⊥, ex71Tower.ramExp 0 hv = 2 := fun hv ↦
    (ex71Tower.eq_ramExp_of_𝒢_eq 0 hv (by simp [ex71Tower])).symm
  have hmax : ex71Tower.maxRamExp = 2 := by
    rw [ZpVoltageTower.maxRamExp_def]
    refine le_antisymm (Finset.sup_le fun ⟨v, hv⟩ _ ↦ ?_) ?_
    · have hv0 : v = 0 := by rw [hram, Finset.mem_singleton] at hv; exact hv
      subst hv0; rw [hk0 _]
    · have h0_mem : (0 : ex71BaseGraph.V) ∈ ex71Tower.ramifiedFinset := by
        rw [hram]; exact Finset.mem_singleton_self 0
      calc 2 = ex71Tower.ramExp 0 ((ex71Tower.mem_ramifiedFinset 0).mp h0_mem) := (hk0 _).symm
        _ ≤ _ := Finset.le_sup (f := fun v : ex71Tower.ramifiedFinset ↦
          ex71Tower.ramExp v.1 ((ex71Tower.mem_ramifiedFinset v.1).mp v.2))
          (Finset.mem_attach _ ⟨0, h0_mem⟩)
  exact ⟨hχ, hκ, hram, hunr, hk0, hmax⟩

/-- Euler characteristic and $2$-adic valuation in Example 7.1: for $n \ge 2$,
$\chi(X_n) = 2^2(-2^{n-1} + 1)$ and $\mathrm{ord}_2(\chi(X_n)) = 2$. -/
theorem ex71_eulerChar_levelGraph {n : ℕ} (hn : 2 ≤ n) :
    eulerChar (ex71Tower.levelGraph n) = 2 ^ 2 * (-(2 ^ (n - 1) : ℤ) + 1) ∧
      eulerChar (ex71Tower.levelGraph n) < 0 ∧
      padicOrd 2 (eulerChar (ex71Tower.levelGraph n) : ℂ_[2]) = ↑(2 : ℝ) := by
  have hχ_eq := eulerChar_levelGraph_eq ex71Tower ex71_connected
    (ex71_base_invariants.2.2.2.2.2.symm ▸ hn)
  have hram := ex71_base_invariants.2.2.1
  have hcard : ex71Tower.ramifiedFinset.card = 1 := by rw [hram, Finset.card_singleton]
  have h0_mem : (0 : ex71BaseGraph.V) ∈ ex71Tower.ramifiedFinset := by
    rw [hram]; exact Finset.mem_singleton_self 0
  have hsum : (∑ v ∈ ex71Tower.ramifiedFinset.attach,
      (2 : ℤ) ^ ex71Tower.ramExp v.1 ((ex71Tower.mem_ramifiedFinset v.1).mp v.2)) = 2 ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, h0_mem⟩ : ex71Tower.ramifiedFinset)]
    · rw [ex71_base_invariants.2.2.2.2.1]
    · intro v _ hv
      exfalso; apply hv; apply Subtype.ext
      have hv_mem : v.1 ∈ ({0} : Finset ex71BaseGraph.V) := hram ▸ v.2
      exact Finset.mem_singleton.mp hv_mem
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨0, h0_mem⟩) hnot
  rw [ex71_base_invariants.1, hcard] at hχ_eq
  have hχ_eq' : eulerChar (ex71Tower.levelGraph n) = (2 : ℤ) ^ n * (-1 - (1 : ℕ)) + 2 ^ 2 := by
    convert hχ_eq using 2
    exact hsum.symm
  have hpow : (2 ^ n : ℤ) = 2 * 2 ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hχ : eulerChar (ex71Tower.levelGraph n) = 2 ^ 2 * (-(2 ^ (n - 1) : ℤ) + 1) := by
    rw [hχ_eq', hpow]; ring
  have hpow2 : (2 : ℤ) ≤ 2 ^ (n - 1) := by
    have hle : 1 ≤ n - 1 := by omega
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hle
  have hneg : eulerChar (ex71Tower.levelGraph n) < 0 := by rw [hχ]; nlinarith
  have hodd : ¬ (2 : ℤ) ∣ (-(2 ^ (n - 1) : ℤ) + 1) := fun hd ↦ by
    have h2dvd : (2 : ℤ) ∣ (2 ^ (n - 1) : ℤ) :=
      dvd_pow_self 2 (by omega : n - 1 ≠ 0)
    have h1 := dvd_add hd h2dvd
    norm_num at h1
  have hord : padicOrd 2 (eulerChar (ex71Tower.levelGraph n) : ℂ_[2]) = ↑(2 : ℝ) := by
    have heq : (eulerChar (ex71Tower.levelGraph n) : ℂ_[2]) =
        (2 : ℂ_[2]) ^ 2 * ((-(2 ^ (n - 1) : ℤ) + 1 : ℤ) : ℂ_[2]) := by
      rw [hχ]; push_cast; ring
    have hne : ((-(2 ^ (n - 1) : ℤ) + 1 : ℤ)) ≠ 0 := by omega
    rw [heq, padicOrd_mul, padicOrd_pow, show (2 : ℂ_[2]) = ((2 : ℕ) : ℂ_[2]) by norm_num,
      padicOrd_p, padicOrd_intCast_of_ne_zero 2 hne]
    have hv0 : padicValInt 2 (-(2 ^ (n - 1) : ℤ) + 1) = 0 := by
      rw [padicValInt, multiplicity_eq_zero_of_not_dvd (fun h ↦ hodd (Int.natCast_dvd.mpr h))]
    rw [hv0, Nat.cast_zero, WithTop.coe_zero, add_zero, nsmul_one]
    push_cast; norm_num
  exact ⟨hχ, hneg, hord⟩

/-- For Example 7.1, $Q_0(T) = T - 2$, so $h'_{X_n}(1, \psi_0) = 2^n - 2$ ($n \ge 2$),
$\lambda_0 = 0$, $\nu_0 = 1$, and $\mathrm{ord}_2(h'_{X_n}(1, \psi_0)) = 1$ for $n \ge 2$. -/
theorem ex71_tcRatPoly :
    tcRatPoly ex71Tower = Polynomial.X - 2 ∧
      (tcRatPoly ex71Tower).natTrailingDegree = 0 ∧
      ∀ {n : ℕ}, 2 ≤ n →
        (Polynomial.derivative (artinHChar ℂ_[2] (levelGroup 2 n)
          (ex71Tower.levelGraph n) (1 : DualChars ℂ_[2] (levelGroup 2 n)))).eval 1 =
            (2 : ℂ_[2]) ^ n - 2 ∧
        padicOrd 2 ((Polynomial.derivative (artinHChar ℂ_[2] (levelGroup 2 n)
          (ex71Tower.levelGraph n) (1 : DualChars ℂ_[2] (levelGroup 2 n)))).eval 1) =
            ↑(1 : ℝ) := by
  have hQ0 : tcRatPoly ex71Tower = Polynomial.X - 2 := by
    rw [tcRatPoly_explicit ex71Tower ex71_connected, ex71_base_invariants.2.1, Nat.cast_one,
      one_mul, Fin.sum_univ_two]
    have hcf0 : tcCfun ex71Tower 0 = Polynomial.C (1 / 4 : ℚ) * Polynomial.X := by
      rw [tcCfun_of_ne_bot ex71Tower (by simp [ex71Tower, Iwasawa.padicIntClosedLevel_ne_bot]),
        ex71_base_invariants.2.2.2.2.1]
      norm_num
    have hcf1 : tcCfun ex71Tower 1 = 1 :=
      tcCfun_of_eq_bot ex71Tower (by simp [ex71Tower])
    have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton, ex71_valency.1, ex71_valency.2,
      hcf0, hcf1]
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one]
    rw [show (5 : Polynomial ℚ) * (Polynomial.C (1 / 4 : ℚ) * Polynomial.X) =
        Polynomial.C (5 / 4 : ℚ) * Polynomial.X by
      rw [show (5 : Polynomial ℚ) = Polynomial.C 5 from rfl, ← mul_assoc, ← map_mul]; norm_num]
    have hx : Polynomial.C (5 / 4 : ℚ) * Polynomial.X - 2 +
        (1 - 2) * (Polynomial.C (1 / 4 : ℚ) * Polynomial.X) =
        Polynomial.X - 2 := by
      have hxc : (Polynomial.C (5 / 4 : ℚ) - Polynomial.C (1 / 4 : ℚ)) * Polynomial.X =
          Polynomial.X := by
        rw [← map_sub]; norm_num
      linear_combination hxc
    exact hx
  have htd : (tcRatPoly ex71Tower).natTrailingDegree = 0 := by
    rw [hQ0]
    exact Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp))
  refine ⟨hQ0, htd, fun {n} hn ↦ ?_⟩
  have hev := tcRatPoly_map_eq_eval ex71Tower (ex71_base_invariants.2.2.2.2.2.symm ▸ hn)
  rw [hQ0, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_ofNat] at hev
  refine ⟨hev, ?_⟩
  have hval : (2 : ℂ_[2]) ^ n - 2 = (2 : ℂ_[2]) * (((2 ^ (n - 1) - 1 : ℤ) : ℂ_[2])) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
    push_cast; ring
  have hne : ((2 ^ (n - 1) - 1 : ℤ)) ≠ 0 := by
    have hpow2 : (2 : ℤ) ≤ 2 ^ (n - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 1 ≤ n - 1)
    omega
  have hodd : ¬ (2 : ℤ) ∣ (2 ^ (n - 1) - 1 : ℤ) := fun hd ↦ by
    have h2 : (2 : ℤ) ∣ (2 ^ (n - 1) : ℤ) := dvd_pow_self 2 (by omega : n - 1 ≠ 0)
    have h1 := dvd_sub h2 hd
    norm_num at h1
  rw [hev]
  norm_num only
  rw [hval, padicOrd_mul, show (2 : ℂ_[2]) = ((2 : ℕ) : ℂ_[2]) by norm_num, padicOrd_p,
    padicOrd_intCast_of_ne_zero 2 hne]
  have hv0 : padicValInt 2 (2 ^ (n - 1) - 1 : ℤ) = 0 := by
    rw [padicValInt, multiplicity_eq_zero_of_not_dvd (fun h ↦ hodd (Int.natCast_dvd.mpr h))]
  rw [hv0, Nat.cast_zero, WithTop.coe_zero, add_zero]
  rfl

private lemma ex71_ram_eval_aux {n j : ℕ} (hj2 : j ≤ 2) (hn : 2 ≤ n)
    {ψ : DualChars ℂ_[2] (levelGroup 2 n)}
    (hψ : ψ ∈ levelCharsOfOrder ℂ_[2] 2 n j) :
    let _ := ex71Tower.instFintypeLevelGraphE n
    (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1 =
      (2 : ℂ_[2]) ^ (n - 2) *
        ((5 - 2 * ((ψ (Multiplicative.ofAdd 1) : ℂ_[2]) +
            (ψ (Multiplicative.ofAdd 1) : ℂ_[2])⁻¹)) * 1 -
          1 * 1) := by
  classical
  have hjn : j ≤ n := hj2.trans hn
  let eU : Fin 2 ≃ UnramifiedFor (ex71Tower.levelSubgroup n) ψ :=
    { toFun := fun v ↦ ⟨v, by
        fin_cases v
        · have hv0 : ex71Tower.𝒢 0 ≠ ⊥ := by simp [ex71Tower, Iwasawa.padicIntClosedLevel_ne_bot]
          have hk0 : ex71Tower.ramExp 0 hv0 = 2 := ex71_base_invariants.2.2.2.2.1 hv0
          change ex71Tower.levelSubgroup n (0 : ex71BaseGraph.V) ≤ ψ.ker
          rw [levelSubgroup_le_ker_iff ex71Tower hjn hψ hv0, hk0]
          exact hj2
        · intro x hx
          rw [ex71Tower.levelSubgroup_eq_bot_of_eq_bot n (by simp [ex71Tower])] at hx
          rw [Subgroup.mem_bot.mp hx]; exact ψ.ker.one_mem⟩
      invFun := fun u ↦ u.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype (UnramifiedFor (ex71Tower.levelSubgroup n) ψ) := Fintype.ofEquiv (Fin 2) eU
  have hev := eval_one_artinHChar_voltage ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n)
    (ex71Tower.levelVoltage n) (ex71Tower.isVoltageAssignment_levelVoltage n) ψ
  set ζ : ℂ_[2] := (ψ (Multiplicative.ofAdd 1) : ℂ_[2])
  have hζ_pow : ζ ^ 2 ^ n = 1 :=
    pow_level_of_isPrimitiveRoot hjn ((mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ)
  have hζ_inv : ζ ^ (PadicInt.toZModPow n (-1 : ℤ_[2])).val = ζ⁻¹ :=
    zeta_inv_eq_sub_one_pow hζ_pow
  have hζ_1 : ζ ^ (PadicInt.toZModPow n (1 : ℤ_[2])).val = ζ := by
    have : Fact (1 < 2 ^ n) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
    rw [map_one, ZMod.val_one, pow_one]
  have hζ_0 : ζ ^ (PadicInt.toZModPow n (0 : ℤ_[2])).val = 1 := by simp
  have hdet1 : (unramifiedVoltageDegMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ -
      (unramifiedVoltageAdjMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ
        (ex71Tower.levelVoltage n)).map (charAlgHom ψ)).det =
      (5 - 2 * (ζ + ζ⁻¹)) * 1 - 1 * 1 := by
    rw [← Matrix.det_submatrix_equiv_self eU, Matrix.det_fin_two]
    have hf00 : (Finset.univ.filter fun s : Fin 6 ↦
        ex71BaseGraph.src s = 0 ∧ ex71BaseGraph.tgt s = 0) = {0, 1, 2, 3} := by
      ext s; fin_cases s <;> decide
    have hf01 : (Finset.univ.filter fun s : Fin 6 ↦
        ex71BaseGraph.src s = 1 ∧ ex71BaseGraph.tgt s = 0) = {5} := by
      ext s; fin_cases s <;> decide
    have hf10 : (Finset.univ.filter fun s : Fin 6 ↦
        ex71BaseGraph.src s = 0 ∧ ex71BaseGraph.tgt s = 1) = {4} := by
      ext s; fin_cases s <;> decide
    have hf11 : (Finset.univ.filter fun s : Fin 6 ↦
        ex71BaseGraph.src s = 1 ∧ ex71BaseGraph.tgt s = 1) = ∅ := by
      ext s; fin_cases s <;> decide
    have hentry (u v : Fin 2) :
        (unramifiedVoltageDegMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ -
          (unramifiedVoltageAdjMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ
            (ex71Tower.levelVoltage n)).map (charAlgHom ψ)) (eU u) (eU v) =
        (if u = v then (valency ex71BaseGraph u : ℂ_[2]) else 0) -
          ∑ s ∈ Finset.univ.filter (fun s : Fin 6 ↦
              ex71BaseGraph.src s = v ∧ ex71BaseGraph.tgt s = u),
            ζ ^ (PadicInt.toZModPow n (ex71Tower.α s)).val := by
      rw [Matrix.sub_apply, Matrix.map_apply, unramifiedVoltageDegMatrix_apply,
        unramifiedVoltageAdjMatrix_apply, voltageAdjMatrix_apply, map_sum]
      congr 1
      · by_cases huv : u = v
        · subst huv; simp [degMatrix_apply_eq, eU]
        · have heU_ne : (eU u).1 ≠ (eU v).1 := fun h ↦ huv h
          rw [degMatrix_apply_ne ex71BaseGraph ℂ_[2] heU_ne, ite_eq_right (fun h ↦ absurd h huv)]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [charAlgHom_single, ZpVoltageTower.levelVoltage_def, levelChar_apply_eq_pow,
          toAdd_ofAdd, one_mul]
    simp only [Matrix.submatrix_apply, hentry, ex71_valency.1, ex71_valency.2, hf00, hf01, hf10,
      hf11, Finset.sum_empty, sub_zero]
    have hsum00 : (∑ x ∈ ({0, 1, 2, 3} : Finset (Fin 6)),
        ζ ^ (PadicInt.toZModPow n (ex71Tower.α x)).val) = 2 * (ζ + ζ⁻¹) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have ha0 : ex71Tower.α 0 = 1 := rfl
      have ha1 : ex71Tower.α 1 = -1 := rfl
      have ha2 : ex71Tower.α 2 = 1 := rfl
      have ha3 : ex71Tower.α 3 = -1 := rfl
      rw [ha0, ha1, ha2, ha3, hζ_1, hζ_inv]; ring
    have ha4 : ex71Tower.α 4 = 0 := rfl
    have ha5 : ex71Tower.α 5 = 0 := rfl
    rw [Finset.sum_singleton, Finset.sum_singleton, hsum00, ha4, ha5, hζ_0]
    norm_num
  have hdet2 : ((unramifiedVoltageNormMatrix ℂ_[2] ex71BaseGraph
        (ex71Tower.levelSubgroup n) ψ).map (charAlgHom ψ)).det = (2 : ℂ_[2]) ^ (n - 2) := by
    rw [det_unramifiedVoltageNormMatrix_map_charAlgHom,
      ← Fintype.prod_equiv eU
        (fun u : Fin 2 ↦ (Nat.card (ex71Tower.levelSubgroup n (eU u).1) : ℂ_[2]))
        (fun u : UnramifiedFor (ex71Tower.levelSubgroup n) ψ ↦
          (Nat.card (ex71Tower.levelSubgroup n u.1) : ℂ_[2])) (fun _ ↦ rfl),
      Fin.prod_univ_two]
    have hc0 : Nat.card (ex71Tower.levelSubgroup n (eU 0).1) = 2 ^ (n - 2) := by
      change Nat.card (ex71Tower.levelSubgroup n 0) = _
      have hv0 : ex71Tower.𝒢 0 ≠ ⊥ := by
        simp [ex71Tower, Iwasawa.padicIntClosedLevel_ne_bot]
      rw [ex71Tower.card_levelSubgroup_of_ne_bot hv0
        (by rw [ex71_base_invariants.2.2.2.2.1]; exact hn),
        ex71_base_invariants.2.2.2.2.1]
    have hc1 : Nat.card (ex71Tower.levelSubgroup n (eU 1).1) = 1 := by
      change Nat.card (ex71Tower.levelSubgroup n 1) = 1
      exact ex71Tower.card_levelSubgroup_of_eq_bot n (by simp [ex71Tower])
    rw [hc0, hc1, Nat.cast_pow, Nat.cast_one, mul_one]; norm_num
  change (artinHChar ℂ_[2] (levelGroup 2 n)
    (voltageGraph ex71BaseGraph (ex71Tower.levelSubgroup n)
      (ex71Tower.levelVoltage n) _) ψ).eval 1 = _
  rw [hev, hdet1, hdet2, mul_comm]

/-- Layer `j = 1` in Example 7.1: $|\widehat{\Gamma}_n^{(1)}| = 1$,
$h_{X_n}(1, \psi) = 2 \cdot 2^n$ for $n \ge 2$, $\lambda_1 = 1$, $\nu_1 = 1$, and
$\mathrm{ord}_2(\prod_{\psi \in \widehat{\Gamma}_n^{(1)}} h_{X_n}(1, \psi)) = n + 1$. -/
theorem ex71_ram_layer1 {n : ℕ} (hn : 2 ≤ n) :
    let _ := instFintypeDualCharsLevelGroup ℂ_[2] 2 n
    let _ := ex71Tower.instFintypeLevelGraphE n
    (levelCharsOfOrder ℂ_[2] 2 n 1).card = 1 ∧
      (∀ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 1,
        (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1 =
          2 * (2 : ℂ_[2]) ^ n) ∧
      padicOrd 2 (∏ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 1,
        (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1) =
          ↑((n : ℝ) + 1) := by
  classical
  have hcard : (levelCharsOfOrder ℂ_[2] 2 n 1).card = 1 := by
    rw [card_levelCharsOfOrder (K := ℂ_[2]) (by omega : 1 ≤ n)]; decide
  have heval : ∀ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 1,
      (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1 =
        2 * (2 : ℂ_[2]) ^ n := fun ψ hψ ↦ by
    have hprim := (mem_levelCharsOfOrder_iff_isPrimitiveRoot n 1 ψ).mp hψ
    have hneg1 : (ψ (Multiplicative.ofAdd 1) : ℂ_[2]) = -1 := by
      rw [pow_one] at hprim
      have hfac : ((ψ (Multiplicative.ofAdd 1) : ℂ_[2]) - 1) *
          ((ψ (Multiplicative.ofAdd 1) : ℂ_[2]) + 1) = 0 := by
        linear_combination hprim.pow_eq_one
      have hne1 : (ψ (Multiplicative.ofAdd 1) : ℂ_[2]) ≠ 1 := hprim.ne_one one_lt_two
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1))
    rw [ex71_ram_eval_aux (by omega) hn hψ, hneg1]
    have h2 : (2 : ℂ_[2]) ^ n = (2 : ℂ_[2]) ^ (n - 2) * 4 := by
      have h1 : n = (n - 2) + 2 := by omega
      conv_lhs => rw [h1, pow_add]; norm_num
    rw [h2]; norm_num; ring
  have hord : padicOrd 2 (∏ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 1,
      (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1) =
      ↑((n : ℝ) + 1) := by
    rw [Finset.prod_congr rfl heval, Finset.prod_const, hcard, pow_one, padicOrd_mul,
      padicOrd_pow, show (2 : ℂ_[2]) = ((2 : ℕ) : ℂ_[2]) by norm_num, padicOrd_p,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_one, add_comm]
  exact ⟨hcard, heval, hord⟩

/-- Layer `j = 2` in Example 7.1: $|\widehat{\Gamma}_n^{(2)}| = 2$,
$h_{X_n}(1, \psi) = 2^n$ for $n \ge 2$, $\lambda_2 = 2$, $\nu_2 = 0$, and
$\mathrm{ord}_2(\prod_{\psi \in \widehat{\Gamma}_n^{(2)}} h_{X_n}(1, \psi)) = 2n$. -/
theorem ex71_ram_layer2 {n : ℕ} (hn : 2 ≤ n) :
    let _ := instFintypeDualCharsLevelGroup ℂ_[2] 2 n
    let _ := ex71Tower.instFintypeLevelGraphE n
    (levelCharsOfOrder ℂ_[2] 2 n 2).card = 2 ∧
      (∀ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 2,
        (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1 =
          (2 : ℂ_[2]) ^ n) ∧
      padicOrd 2 (∏ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 2,
        (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1) =
          ↑((2 : ℝ) * n) := by
  classical
  have hcard : (levelCharsOfOrder ℂ_[2] 2 n 2).card = 2 := by
    rw [card_levelCharsOfOrder (K := ℂ_[2]) hn]; decide
  have heval : ∀ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 2,
      (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1 =
        (2 : ℂ_[2]) ^ n := fun ψ hψ ↦ by
    have hprim := (mem_levelCharsOfOrder_iff_isPrimitiveRoot n 2 ψ).mp hψ
    set ζ : ℂ_[2] := (ψ (Multiplicative.ofAdd 1) : ℂ_[2])
    have hsq : ζ ^ 2 = -1 := by
      have h4 : ζ ^ 4 = 1 := hprim.pow_eq_one
      have hne : ζ ^ 2 ≠ 1 := fun h1 ↦ by
        have h2 := hprim.pow_eq_one_iff_dvd 2 |>.mp h1
        norm_num at h2
      have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact absurd (sub_eq_zero.mp h1) hne
      · exact eq_neg_of_add_eq_zero_left h1
    have hinv : ζ + ζ⁻¹ = 0 := by
      have hne : ζ ≠ 0 := Units.ne_zero _
      apply mul_right_cancel₀ hne
      rw [add_mul, inv_mul_cancel₀ hne, zero_mul, ← sq, hsq, neg_add_cancel]
    have haux := ex71_ram_eval_aux le_rfl hn hψ
    change (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1 =
      (2 : ℂ_[2]) ^ (n - 2) * ((5 - 2 * (ζ + ζ⁻¹)) * 1 - 1 * 1) at haux
    rw [haux, hinv]
    have h2 : (2 : ℂ_[2]) ^ n = (2 : ℂ_[2]) ^ (n - 2) * 4 := by
      have h1 : n = (n - 2) + 2 := by omega
      conv_lhs => rw [h1, pow_add]; norm_num
    rw [h2]; ring
  have hord : padicOrd 2 (∏ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 2,
      (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1) =
      ↑((2 : ℝ) * n) := by
    rw [Finset.prod_congr rfl heval, Finset.prod_const, hcard, ← pow_mul, padicOrd_pow,
      show (2 : ℂ_[2]) = ((2 : ℕ) : ℂ_[2]) by norm_num, padicOrd_p,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  exact ⟨hcard, heval, hord⟩

/-- Unramified power series in Example 7.1:
$g(T) = 1$, $\mu_{\mathrm{unr}} = 0$, and $\lambda_{\mathrm{unr}} = 0$. -/
theorem ex71_unramifiedPowerSeries :
    ex71Tower.unramifiedPowerSeries = 1 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2] ex71Tower.unramifiedPowerSeries = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[2] ex71Tower.unramifiedPowerSeries = 0 := by
  have hg : ex71Tower.unramifiedPowerSeries = 1 := by
    rw [ZpVoltageTower.unramifiedPowerSeries_def]
    have hu : Unique ex71Tower.UnrV :=
      ⟨⟨⟨1, by rw [ex71_base_invariants.2.2.2.1]; exact Finset.mem_singleton_self 1⟩⟩,
        fun ⟨v, hv⟩ ↦ Subtype.ext <| by
          rw [ex71_base_invariants.2.2.2.1, Finset.mem_singleton] at hv; exact hv⟩
    have hunr : ex71Tower.unramifiedFinset = {1} := ex71_base_invariants.2.2.2.1
    rw [Matrix.det_unique]
    have hd : (ex71Tower.unramifiedDegMatrix - ex71Tower.unramifiedRhoAdjMatrix)
        default default = 1 := by
      have hdef : (default : ex71Tower.UnrV).1 = 1 :=
        Finset.mem_singleton.mp (hunr ▸ (default : ex71Tower.UnrV).2)
      rw [Matrix.sub_apply, ZpVoltageTower.unramifiedDegMatrix_def, Matrix.diagonal_apply_eq,
        ZpVoltageTower.unramifiedRhoAdjMatrix_apply, hdef, ex71_valency.2]
      have hf : (Finset.univ.filter fun s : Fin 6 ↦
          ex71BaseGraph.src s = 1 ∧ ex71BaseGraph.tgt s = 1) = ∅ := by
        ext s; fin_cases s <;> decide
      rw [hf, Finset.sum_empty, sub_zero, Nat.cast_one]
    exact hd
  refine ⟨hg, ?_, ?_⟩ <;> rw [hg] <;> simp

/-- For $2 < j \le n$ and $\psi \in \widehat{\Gamma}_n^{(j)}$ in Example 7.1,
$h_{X_n}(u, \psi) = 1$. -/
theorem ex71_unramified_eval {n j : ℕ} (hj : 2 < j) (hjn : j ≤ n)
    {ψ : DualChars ℂ_[2] (levelGroup 2 n)}
    (hψ : ψ ∈ levelCharsOfOrder ℂ_[2] 2 n j) :
    let _ := ex71Tower.instFintypeLevelGraphE n
    artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ = 1 := by
  classical
  have h1 : ∀ u : UnramifiedFor (ex71Tower.levelSubgroup n) ψ, u.1 = 1 := fun ⟨v, hv⟩ ↦ by
    fin_cases v
    · exfalso
      have hv0 : ex71Tower.𝒢 0 ≠ ⊥ := by simp [ex71Tower, Iwasawa.padicIntClosedLevel_ne_bot]
      have hk0 : ex71Tower.ramExp 0 hv0 = 2 := ex71_base_invariants.2.2.2.2.1 hv0
      have hle' := (levelSubgroup_le_ker_iff ex71Tower hjn hψ hv0).mp hv
      rw [hk0] at hle'; omega
    · rfl
  let u1 : UnramifiedFor (ex71Tower.levelSubgroup n) ψ :=
    ⟨1, fun x hx ↦ by
      rw [ex71Tower.levelSubgroup_eq_bot_of_eq_bot n (by simp [ex71Tower])] at hx
      rw [Subgroup.mem_bot.mp hx]; exact ψ.ker.one_mem⟩
  have hu : Unique (UnramifiedFor (ex71Tower.levelSubgroup n) ψ) :=
    ⟨⟨u1⟩, fun u ↦ Subtype.ext (h1 u)⟩
  let _ : Fintype (UnramifiedFor (ex71Tower.levelSubgroup n) ψ) := inferInstance
  change artinHChar ℂ_[2] (levelGroup 2 n)
    (voltageGraph ex71BaseGraph (ex71Tower.levelSubgroup n) (ex71Tower.levelVoltage n) _) ψ = 1
  rw [link_zak_unramified ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) (ex71Tower.levelVoltage n)
    (ex71Tower.isVoltageAssignment_levelVoltage n) ψ, Matrix.det_unique]
  have hf : (Finset.univ.filter fun s : Fin 6 ↦
      ex71BaseGraph.src s = 1 ∧ ex71BaseGraph.tgt s = 1) = ∅ := by
    ext s; fin_cases s <;> decide
  have hdef : (default : UnramifiedFor (ex71Tower.levelSubgroup n) ψ).1 = 1 := h1 default
  have hnorm : ((unramifiedVoltageNormMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ).map
      (charAlgHom ψ)) default default = 1 := by
    rw [unramifiedVoltageNormMatrix_map_charAlgHom, Matrix.diagonal_apply_eq,
      hdef, ex71Tower.card_levelSubgroup_of_eq_bot n (by simp [ex71Tower]), Nat.cast_one]
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq]
  have hA : ((unramifiedVoltageAdjMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ
      (ex71Tower.levelVoltage n)).map (charAlgHom ψ) *
      (unramifiedVoltageNormMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ).map
        (charAlgHom ψ)).map (fun c ↦ Polynomial.C c * Polynomial.X) default default = 0 := by
    rw [Matrix.map_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.map_apply,
      unramifiedVoltageAdjMatrix_apply, voltageAdjMatrix_apply, hdef, hf, Finset.sum_empty,
      map_zero, zero_mul, map_zero, zero_mul]
  have hD : (((unramifiedVoltageDegMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ).map
      (algebraMap ℂ_[2] (MonoidAlgebra ℂ_[2] (levelGroup 2 n)))).map (charAlgHom ψ) *
      (unramifiedVoltageNormMatrix ℂ_[2] ex71BaseGraph (ex71Tower.levelSubgroup n) ψ).map
        (charAlgHom ψ) - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)
      default default = 0 := by
    rw [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.map_apply,
      Matrix.map_apply, unramifiedVoltageDegMatrix_apply, degMatrix_apply_eq, hdef, ex71_valency.2,
      Nat.cast_one, map_one, map_one, hnorm, mul_one, Matrix.one_apply_eq, sub_self, map_zero,
      zero_mul]
  rw [hA, hD, sub_zero, add_zero]

/-- Algebraic Iwasawa invariants of $\mathrm{Pic}^0_\Lambda$ in Example 7.1:
$\mu(\mathrm{Pic}^0_\Lambda) = 0$ and $\lambda(\mathrm{Pic}^0_\Lambda) = 3$. -/
theorem ex71_pic0Lambda_invariants :
    TauCeti.Iwasawa.muInvariant ℤ_[2] (Pic0Lambda ex71Tower) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[2] (Pic0Lambda ex71Tower) = 3 := by
  have hmu := mu_Pic0Lambda_eq ex71Tower ex71_connected ex71_levelGraph_connected
  rw [ex71_unramifiedPowerSeries.2.1] at hmu
  have hlam := lambda_algebraic ex71Tower ex71_connected ex71_levelGraph_connected
  have hglam : ex71Tower.unramifiedPowerSeries.lambdaInvariant = 0 := by
    rw [← TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
      ex71_unramifiedPowerSeries.2.2]
  have hram := ex71_base_invariants.2.2.1
  have h0_mem : (0 : ex71BaseGraph.V) ∈ ex71Tower.ramifiedFinset := by
    rw [hram]; exact Finset.mem_singleton_self 0
  have hsum : (∑ v ∈ ex71Tower.ramifiedFinset.attach,
      (2 ^ ex71Tower.ramExp v.1 ((ex71Tower.mem_ramifiedFinset v.1).mp v.2) : ℤ)) = 2 ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, h0_mem⟩ : ex71Tower.ramifiedFinset)]
    · rw [ex71_base_invariants.2.2.2.2.1]
    · intro v _ hv
      exfalso; apply hv; apply Subtype.ext
      have hv_mem : v.1 ∈ ({0} : Finset ex71BaseGraph.V) := hram ▸ v.2
      exact Finset.mem_singleton.mp hv_mem
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨0, h0_mem⟩) hnot
  have hlam' : (TauCeti.Iwasawa.lambdaInvariant ℤ_[2] (Pic0Lambda ex71Tower) : ℤ) =
      -1 + 0 + 2 ^ 2 := by
    rw [hlam, hglam, Nat.cast_zero, add_right_inj]; exact hsum
  exact ⟨hmu, by omega⟩

/-- Exact $2$-adic valuation of the spanning-tree count in Example 7.1: for every $n \ge 2$,
$\mathrm{ord}_2(\kappa(X_n)) = 3n - 1$. -/
theorem ex71_spanningTree_ord {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 2 (spanningTreeCount (ex71Tower.levelGraph n)) = 3 * n - 1 ∧
      padicOrd 2 (spanningTreeCount (ex71Tower.levelGraph n) : ℂ_[2]) =
        ↑((3 * n - 1 : ℕ) : ℝ) := by
  classical
  have hsp := padicOrd_starting_pt_split ex71Tower (ex71_levelGraph_connected n)
    (ex71_base_invariants.2.2.2.2.2.symm ▸ hn)
  dsimp only at hsp
  have hord_neg2 : padicOrd 2 (-2 : ℂ_[2]) = ↑(1 : ℝ) := by
    rw [padicOrd_neg, show (2 : ℂ_[2]) = ((2 : ℕ) : ℂ_[2]) by norm_num, padicOrd_p]; rfl
  have hIcc : Finset.Icc 1 ex71Tower.maxRamExp = {1, 2} := by
    rw [ex71_base_invariants.2.2.2.2.2]; decide
  have hunr_ord := padicOrd_unramified_prod_eval_one ex71Tower
    (by rw [ex71_unramifiedPowerSeries.1]; exact one_ne_zero)
    ex71_unramifiedPowerSeries.2.1 ex71_unramifiedPowerSeries.2.2
    (ex71_base_invariants.2.2.2.2.2.symm ▸ hn)
  have hunr0 : padicOrd 2 (∏ j ∈ Finset.Icc (ex71Tower.maxRamExp + 1) n,
      ∏ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n j,
        (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1) = 0 := by
    convert hunr_ord using 1; norm_num
  have htc : padicOrd 2 ((Polynomial.derivative (artinHChar ℂ_[2] (levelGroup 2 n)
      (ex71Tower.levelGraph n) (1 : DualChars ℂ_[2] (levelGroup 2 n)))).eval 1) = ↑(1 : ℝ) := by
    convert (ex71_tcRatPoly.2.2 hn).2
  have hr1 : padicOrd 2 (∏ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 1,
      (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1) = ↑((n : ℝ) + 1) := by
    convert (ex71_ram_layer1 hn).2.2
  have hr2 : padicOrd 2 (∏ ψ ∈ levelCharsOfOrder ℂ_[2] 2 n 2,
      (artinHChar ℂ_[2] (levelGroup 2 n) (ex71Tower.levelGraph n) ψ).eval 1) = ↑((2 : ℝ) * n) := by
    convert (ex71_ram_layer2 hn).2.2
  rw [hord_neg2, (ex71_eulerChar_levelGraph hn).2.2, htc,
    hIcc, Finset.sum_insert (by decide), Finset.sum_singleton, hr1, hr2, hunr0, add_zero] at hsp
  have hκ_eq : padicOrd 2 (spanningTreeCount (ex71Tower.levelGraph n) : ℂ_[2]) =
      ↑((3 * n - 1 : ℕ) : ℝ) := by
    let _ := ex71Tower.instFintypeLevelGraphV n
    let _ := ex71Tower.instFintypeLevelGraphE n
    obtain ⟨T₀⟩ := (ex71Tower.levelGraph n).exists_spanningTree (ex71_levelGraph_connected n)
    have hκ_pos : 0 < spanningTreeCount (ex71Tower.levelGraph n) := by
      rw [spanningTreeCount_def]; exact @Nat.card_pos (ex71Tower.levelGraph n).SpanningTree ⟨T₀⟩ _
    have hκ_ord := padicOrd_natCast_of_ne_zero 2 hκ_pos.ne'
    rw [hκ_ord, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_eq_coe] at hsp
    rw [hκ_ord, WithTop.coe_eq_coe]
    have hle : 1 ≤ 3 * n := by omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  exact spanningTree_ord_conclude (ex71_levelGraph_connected n) (3 * n - 1) hκ_eq

end Example71

end
end Papers.arxiv_2508_07373
