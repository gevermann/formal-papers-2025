module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Distribution of
   $\theta-$powers and their sums", arXiv:2503.15789, https://arxiv.org/abs/2503.15789. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity

/-!
# Metric Power-Sum Estimates on Compact Exponent Intervals

This module formalizes the intermediate metric estimates of Section 5 in Siddharth Iyer,
*Distribution of $\theta$-powers and their sums* (`arXiv:2503.15789v1`, 2025).

## Main declarations

* `orderedNatTuples`, `card_orderedNatTuples_le`: the set $P(m)$ of nondecreasing positive
  integer $k$-tuples with maximum $m$ and its cardinality bound $\# P(m) \le m^{k - 1}$.
* `powerTupleSum`, `powerTupleSum_strictMono`, `continuous_powerTupleSum`: the sum
  $f_\theta(\omega) = \sum_{j=1}^k a_j^\theta$, strict monotonicity, and continuity in $\theta$.
* `intLevelSet`, `approxExponentSet`: the integer level set $D(\omega)$ on $[\gamma, \Upsilon]$
  and the approximation set $U(\omega) = \{\theta \in [\gamma, \Upsilon] :
  \|f_\theta(\omega)\| \le m^{-k} \rho(m)\}$.
* `exists_shift_inv_log_bound`, `powerTupleSum_shift_inv_log_le`,
  `le_powerTupleSum_shift_inv_log`: shift estimates for $\pm 1/\log m$ and large $m$.
* `intLevelSet_finite`, `intLevelSet_card_le`, `ncard_intLevelSet_le`: finiteness and
  cardinality bound $g(\omega) \le k \cdot m^\Upsilon$.
* `sortedIntLevel`, `sortedIntLevel_strictMono`, `sortedIntLevel_mem`, `logb_le_sortedIntLevel`:
  increasing enumeration $d(h, \omega)$ of $D(\omega)$ and lower bound.
* `offsetPos`, `offsetNeg`, `offsetPos_le`, `offsetNeg_le`,
  `three_sub_exp_mul_log_mul_offsetPos_le`, `three_sub_exp_mul_log_mul_offsetNeg_le`,
  `exists_sortedIntLevel_offset_spec`, `exists_sortedIntLevel_offset_le`:
  offsets $u_\pm(h, \omega)$ and sharp $(3 - e)\log m$ bounds.
* `volume_approxExponentSet_le`, `volume_approxExponentSet_le_uncond`: Lebesgue measure bounds
  $\mu(U(\omega)) \le B \cdot m^{-k} \rho(m)$ via an extended level set on $[\gamma/2, \Upsilon+1]$.

## Source correspondence

`main.tex` (`arXiv:2503.15789v1`, Section 5, lines 771–916):

* Lines 771–778: `orderedNatTuples`, `powerTupleSum`.
* Lemma `\ref{fbound2}` (lines 779–798): `exists_shift_inv_log_bound`,
  `powerTupleSum_shift_inv_log_le`, `le_powerTupleSum_shift_inv_log`.
* Lines 799–803 & Lemma `\ref{Integerpointestimate}` (lines 804–817): `intLevelSet`,
  `intLevelSet_finite`, `intLevelSet_card_le`, `ncard_intLevelSet_le`.
* Lines 818–821 & Lemma `\ref{dlowebound}` (lines 822–837): `sortedIntLevel`,
  `sortedIntLevel_strictMono`, `sortedIntLevel_mem`, `logb_le_sortedIntLevel`.
* Lines 838–850 & Lemma `\ref{upmenhancedbound}` (lines 851–880): `existsUnique_offset_pos`,
  `existsUnique_offset_neg`, `offsetPos`, `offsetNeg`, `offsetPos_le`, `offsetNeg_le`,
  `three_sub_exp_mul_log_mul_offsetPos_le`, `three_sub_exp_mul_log_mul_offsetNeg_le`,
  `exists_sortedIntLevel_offset_spec`, `exists_sortedIntLevel_offset_le`.
* Lines 881–884 & Lemma `\ref{Measureinequality1}` (lines 885–916): `approxExponentSet`,
  `volume_approxExponentSet_le`, `volume_approxExponentSet_le_uncond`.

## Formalization Notes

* In Lemma `\ref{Measureinequality1}` (line 897), the inclusion
  $U(\omega) \subseteq \bigcup_{h=1}^{g(\omega)} [d(h, \omega) - u_-(h, \omega),
  d(h, \omega) + u_+(h, \omega)]$ can fail when $\theta \in U(\omega)$ approximates an integer
  $b$ with $b < f_\gamma(\omega)$ or $b > f_\Upsilon(\omega)$, because the preimage of $b$ lies
  outside $[\gamma, \Upsilon]$ and is absent from $D(\omega)$. Using the extended interval
  $[\gamma/2, \Upsilon + 1]$ captures every such integer $b$ for large $m$ and recovers the
  measure bound $\mu(U(\omega)) \le B_{k, \Upsilon} m^{-k} \rho(m)$.
-/

public section

namespace Papers.arxiv_2503_15789

open MeasureTheory

/-! ### Ordered tuples and power sums -/

/-- The finite set $P(m)$ of nondecreasing tuples $(a_1, \dots, a_k) \in \mathbb{N}^k$ satisfying
$1 \le a_1 \le \dots \le a_k = m$. -/
@[expose] def orderedNatTuples (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter fun ω ↦
    Monotone ω ∧ ∀ h : 1 ≤ k, ω ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = m

/-- Definitional equality for `orderedNatTuples`. -/
theorem orderedNatTuples_def (k m : ℕ) :
    orderedNatTuples k m =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter fun ω ↦
        Monotone ω ∧ ∀ h : 1 ≤ k, ω ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = m := rfl

@[simp, grind =]
theorem mem_orderedNatTuples_iff {k m : ℕ} {ω : Fin k → ℕ} :
    ω ∈ orderedNatTuples k m ↔
      (∀ i : Fin k, 1 ≤ ω i ∧ ω i ≤ m) ∧ Monotone ω ∧
        ∀ h : 1 ≤ k, ω ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = m := by
  simp only [orderedNatTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Positivity of every entry in a tuple $\omega \in P(m)$. -/
theorem orderedNatTuples_pos {k m : ℕ} {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m)
    (i : Fin k) : 1 ≤ ω i := ((mem_orderedNatTuples_iff.mp hω).1 i).1

/-- Upper bound $a_i \le m$ for every entry of $\omega \in P(m)$. -/
theorem orderedNatTuples_le {k m : ℕ} {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m)
    (i : Fin k) : ω i ≤ m := ((mem_orderedNatTuples_iff.mp hω).1 i).2

/-- Monotonicity of every tuple $\omega \in P(m)$. -/
theorem orderedNatTuples_monotone {k m : ℕ} {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) :
    Monotone ω := (mem_orderedNatTuples_iff.mp hω).2.1

/-- The last coordinate of $\omega \in P(m)$ equals $m$ when $k \ge 1$. -/
theorem orderedNatTuples_last {k m : ℕ} (hk : 1 ≤ k) {ω : Fin k → ℕ}
    (hω : ω ∈ orderedNatTuples k m) :
    ω ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = m := (mem_orderedNatTuples_iff.mp hω).2.2 hk

/-- Cardinality bound $\# P(m) \le m^{k - 1}$ for $k \ge 1$. -/
theorem card_orderedNatTuples_le {k m : ℕ} (hk : 1 ≤ k) :
    (orderedNatTuples k m).card ≤ m ^ (k - 1) := by
  classical
  let i₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let s := Fintype.piFinset fun i : Fin k ↦
    if i.1 = k - 1 then ({m} : Finset ℕ) else Finset.Icc 1 m
  have hsub : orderedNatTuples k m ⊆ s := fun ω hω ↦ Fintype.mem_piFinset.mpr fun i ↦ by
    split_ifs with hi
    · rw [Finset.mem_singleton, show i = i₀ from Fin.ext hi]; exact orderedNatTuples_last hk hω
    · exact Finset.mem_Icc.mpr ((mem_orderedNatTuples_iff.mp hω).1 i)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, show (∏ i : Fin k,
      (if i.1 = k - 1 then ({m} : Finset ℕ) else Finset.Icc 1 m).card) =
      ∏ i : Fin k, if i.1 = k - 1 then 1 else m from
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp [Nat.card_Icc]]
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ if i.1 = k - 1 then 1 else m)
    (Finset.mem_univ i₀), ite_eq_left (rfl : i₀.1 = k - 1), one_mul]
  have herase : ∏ i ∈ Finset.univ.erase i₀, (if i.1 = k - 1 then 1 else m) =
      ∏ _i ∈ Finset.univ.erase i₀, m := Finset.prod_congr rfl fun i hi ↦
    ite_eq_right fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
  rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]

/-- The power sum $f_\theta(\omega) = \sum_{j=1}^k a_j^\theta$ attached to a tuple
$\omega \in \mathbb{N}^k$. -/
@[expose] noncomputable def powerTupleSum {k : ℕ} (θ : ℝ) (ω : Fin k → ℕ) : ℝ :=
  ∑ j : Fin k, (ω j : ℝ) ^ θ

/-- Definitional equality for `powerTupleSum`. -/
theorem powerTupleSum_def {k : ℕ} (θ : ℝ) (ω : Fin k → ℕ) :
    powerTupleSum θ ω = ∑ j : Fin k, (ω j : ℝ) ^ θ := rfl

/-- Continuity of $\theta \mapsto f_\theta(\omega)$ for tuples with positive entries. -/
theorem continuous_powerTupleSum {k : ℕ} (ω : Fin k → ℕ) (hω : ∀ j : Fin k, 1 ≤ ω j) :
    Continuous fun θ : ℝ ↦ powerTupleSum θ ω := by
  rw [show (fun θ : ℝ ↦ powerTupleSum θ ω) = fun θ : ℝ ↦ ∑ j : Fin k, (ω j : ℝ) ^ θ from
    funext fun θ ↦ powerTupleSum_def θ ω]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    Real.continuous_const_rpow (Nat.cast_ne_zero.mpr (by have := hω j; omega))

/-- Positivity of $f_\theta(\omega)$ for $\omega \in P(m)$ when $k \ge 1$. -/
theorem powerTupleSum_pos {k : ℕ} (hk : 1 ≤ k) {m : ℕ} {ω : Fin k → ℕ}
    (hω : ω ∈ orderedNatTuples k m) (θ : ℝ) : 0 < powerTupleSum θ ω := by
  rw [powerTupleSum_def]
  let i₀ : Fin k := ⟨0, hk⟩
  refine Finset.sum_pos' (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos ?_ θ⟩
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (orderedNatTuples_pos hω i₀)

/-- Lower bound $m^\theta \le f_\theta(\omega)$ for $k \ge 1$ and $\omega \in P(m)$. -/
theorem le_powerTupleSum {k : ℕ} (hk : 1 ≤ k) {m : ℕ} {ω : Fin k → ℕ}
    (hω : ω ∈ orderedNatTuples k m) (θ : ℝ) : (m : ℝ) ^ θ ≤ powerTupleSum θ ω := by
  rw [powerTupleSum_def]
  let i₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  rw [show (m : ℝ) ^ θ = (ω i₀ : ℝ) ^ θ by rw [orderedNatTuples_last hk hω]]
  exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_univ i₀)

/-- Upper bound $f_\theta(\omega) \le k \cdot m^\theta$ for $\omega \in P(m)$ and $\theta \ge 0$. -/
theorem powerTupleSum_le {k : ℕ} {m : ℕ} {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m)
    {θ : ℝ} (hθ : 0 ≤ θ) : powerTupleSum θ ω ≤ (k : ℝ) * (m : ℝ) ^ θ := by
  rw [powerTupleSum_def]
  calc ∑ j : Fin k, (ω j : ℝ) ^ θ ≤ ∑ _j : Fin k, (m : ℝ) ^ θ := Finset.sum_le_sum fun j _ ↦
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (orderedNatTuples_le hω j)) hθ
    _ = (k : ℝ) * (m : ℝ) ^ θ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Strict monotonicity of $\theta \mapsto f_\theta(\omega)$ when $k \ge 1$ and $m \ge 2$. -/
theorem powerTupleSum_strictMono {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {ω : Fin k → ℕ}
    (hω : ω ∈ orderedNatTuples k m) : StrictMono fun θ : ℝ ↦ powerTupleSum θ ω := by
  intro θ₁ θ₂ hlt; dsimp only; rw [powerTupleSum_def, powerTupleSum_def]
  let i₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  refine Finset.sum_lt_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast orderedNatTuples_pos hω j) hlt.le) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hm1 : (1 : ℝ) < (ω i₀ : ℝ) := by
    rw [orderedNatTuples_last hk hω]; exact_mod_cast (by omega : 1 < m)
  exact Real.rpow_lt_rpow_of_exponent_lt hm1 hlt

/-- Increment comparison $m^{\theta_2} - m^{\theta_1} \le f_{\theta_2}(\omega) -
f_{\theta_1}(\omega)$ for $\theta_1 \le \theta_2$, $k \ge 1$, and $\omega \in P(m)$. -/
theorem powerTupleSum_sub_ge_rpow_sub {k : ℕ} (hk : 1 ≤ k) {m : ℕ} {ω : Fin k → ℕ}
    (hω : ω ∈ orderedNatTuples k m) {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) :
    (m : ℝ) ^ θ₂ - (m : ℝ) ^ θ₁ ≤ powerTupleSum θ₂ ω - powerTupleSum θ₁ ω := by
  rw [powerTupleSum_def, powerTupleSum_def, ← Finset.sum_sub_distrib]
  let i₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  rw [show (m : ℝ) ^ θ₂ - (m : ℝ) ^ θ₁ = (ω i₀ : ℝ) ^ θ₂ - (ω i₀ : ℝ) ^ θ₁ by
    rw [orderedNatTuples_last hk hω]]
  exact Finset.single_le_sum (f := fun j : Fin k ↦ (ω j : ℝ) ^ θ₂ - (ω j : ℝ) ^ θ₁)
    (fun j _ ↦ sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast orderedNatTuples_pos hω j) hle)) (Finset.mem_univ i₀)

/-! ### Integer level sets and shift bounds -/

/-- The integer level set $D(\omega) = \{\theta \in [\gamma, \Upsilon] :
f_\theta(\omega) \in \mathbb{Z}\}$. -/
@[expose] def intLevelSet {k : ℕ} (γ Υ : ℝ) (ω : Fin k → ℕ) : Set ℝ :=
  {θ : ℝ | θ ∈ Set.Icc γ Υ ∧ Real.distInt (powerTupleSum θ ω) = 0}

/-- Definitional equality for `intLevelSet`. -/
theorem intLevelSet_def {k : ℕ} (γ Υ : ℝ) (ω : Fin k → ℕ) :
    intLevelSet γ Υ ω = {θ : ℝ | θ ∈ Set.Icc γ Υ ∧ Real.distInt (powerTupleSum θ ω) = 0} := rfl

@[simp, grind =]
theorem mem_intLevelSet_iff {k : ℕ} {γ Υ : ℝ} {ω : Fin k → ℕ} {θ : ℝ} :
    θ ∈ intLevelSet γ Υ ω ↔ θ ∈ Set.Icc γ Υ ∧ Real.distInt (powerTupleSum θ ω) = 0 := Iff.rfl

/-- The metric approximation set $U(\omega) = \{\theta \in [\gamma, \Upsilon] :
\|f_\theta(\omega)\| \le m^{-k} \rho(m)\}$. -/
@[expose] def approxExponentSet (k m : ℕ) (ρ : ℕ → ℝ) (γ Υ : ℝ) (ω : Fin k → ℕ) : Set ℝ :=
  {θ : ℝ | θ ∈ Set.Icc γ Υ ∧ Real.distInt (powerTupleSum θ ω) ≤ (m : ℝ) ^ (-(k : ℤ)) * ρ m}

/-- Definitional equality for `approxExponentSet`. -/
theorem approxExponentSet_def (k m : ℕ) (ρ : ℕ → ℝ) (γ Υ : ℝ) (ω : Fin k → ℕ) :
    approxExponentSet k m ρ γ Υ ω =
      {θ : ℝ | θ ∈ Set.Icc γ Υ ∧
        Real.distInt (powerTupleSum θ ω) ≤ (m : ℝ) ^ (-(k : ℤ)) * ρ m} := rfl

@[simp, grind =]
theorem mem_approxExponentSet_iff {k m : ℕ} {ρ : ℕ → ℝ} {γ Υ : ℝ} {ω : Fin k → ℕ} {θ : ℝ} :
    θ ∈ approxExponentSet k m ρ γ Υ ω ↔
      θ ∈ Set.Icc γ Υ ∧ Real.distInt (powerTupleSum θ ω) ≤ (m : ℝ) ^ (-(k : ℤ)) * ρ m := Iff.rfl

/-- For any $\gamma > 0$ and $k \ge 1$, there exists an integer $C \ge 2$ such that for all
$m \ge C$, $\beta \ge \gamma$, and $\omega \in P(m)$, shifting $\beta$ by $\pm 1/\log m$ shifts
$f_\beta(\omega)$ by at least $1$. -/
theorem exists_shift_inv_log_bound {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, C ≤ m → ∀ β : ℝ, γ ≤ β →
      ∀ ω ∈ orderedNatTuples k m,
        powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1 ∧
        powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω := by
  have he : 0 < 1 - Real.exp (-1) := by linarith [Real.exp_neg_one_lt_half]
  have hre : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  have hthr : ∀ x : ℝ, 0 < x → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → x ≤ (m : ℝ) ^ γ := fun x hx ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (x ^ (1 / γ))
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm_le : (N : ℝ) ≤ m := by exact_mod_cast hm
    have hpow := Real.rpow_le_rpow (by positivity) (hN.trans_le hm_le).le hγ.le
    rwa [← Real.rpow_mul hx.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at hpow
  obtain ⟨N₁, hN₁⟩ := hthr (1 / (1 - Real.exp (-1))) (one_div_pos.mpr he)
  obtain ⟨N₂, hN₂⟩ := hthr (1 / (Real.exp 1 - 1)) (one_div_pos.mpr hre)
  refine ⟨max 2 (max N₁ N₂), le_max_left _ _, fun m hm β hβ ω hω ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos hm1
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1 := hN₁ m ((le_trans (le_max_left _ _) (le_max_right 2 _)).trans hm)
  have h2 := hN₂ m ((le_trans (le_max_right _ _) (le_max_right 2 _)).trans hm)
  have hmγ_le : (m : ℝ) ^ γ ≤ (m : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hm1.le hβ
  constructor
  · have hstep := powerTupleSum_sub_ge_rpow_sub hk hω
      (by linarith [one_div_pos.mpr hlog_pos] : β - 1 / Real.log m ≤ β)
    have hdiff : 1 ≤ (m : ℝ) ^ β - (m : ℝ) ^ (β - 1 / Real.log m) := by
      rw [show β - 1 / Real.log m = β + -(1 / Real.log m) by ring, Real.rpow_add hm_pos,
        show (m : ℝ) ^ (-(1 / Real.log m)) = Real.exp (-1) by
          rw [Real.rpow_def_of_pos hm_pos, mul_neg, mul_one_div_cancel hlog_pos.ne'],
        show (m : ℝ) ^ β - (m : ℝ) ^ β * Real.exp (-1) = (m : ℝ) ^ β * (1 - Real.exp (-1)) by ring]
      exact (by simpa [one_mul] using (div_le_iff₀ he).mp h1 :
        1 ≤ (m : ℝ) ^ γ * (1 - Real.exp (-1))).trans (mul_le_mul_of_nonneg_right hmγ_le he.le)
    linarith
  · have hstep := powerTupleSum_sub_ge_rpow_sub hk hω
      (by linarith [one_div_pos.mpr hlog_pos] : β ≤ β + 1 / Real.log m)
    have hdiff : 1 ≤ (m : ℝ) ^ (β + 1 / Real.log m) - (m : ℝ) ^ β := by
      rw [Real.rpow_add hm_pos, show (m : ℝ) ^ (1 / Real.log m) = Real.exp 1 by
          rw [Real.rpow_def_of_pos hm_pos, mul_one_div_cancel hlog_pos.ne'],
        show (m : ℝ) ^ β * Real.exp 1 - (m : ℝ) ^ β = (m : ℝ) ^ β * (Real.exp 1 - 1) by ring]
      exact (by simpa [one_mul] using (div_le_iff₀ hre).mp h2 :
        1 ≤ (m : ℝ) ^ γ * (Real.exp 1 - 1)).trans (mul_le_mul_of_nonneg_right hmγ_le hre.le)
    linarith

/-- Lower shift estimate on $[\gamma, \Upsilon]$:
$f_{\beta - 1/\log m}(\omega) \le f_\beta(\omega) - 1$ for $m$ sufficiently large. -/
theorem powerTupleSum_shift_inv_log_le {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, C ≤ m → ∀ β ∈ Set.Icc γ Υ,
      ∀ ω ∈ orderedNatTuples k m,
        powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1 := by
  obtain ⟨C, hC2, hC⟩ := exists_shift_inv_log_bound hk hγ
  exact ⟨C, hC2, fun m hm β hβ ω hω ↦ (hC m hm β hβ.1 ω hω).1⟩

/-- Upper shift estimate on $[\gamma, \Upsilon]$:
$f_{\beta + 1/\log m}(\omega) \ge f_\beta(\omega) + 1$ for $m$ sufficiently large. -/
theorem le_powerTupleSum_shift_inv_log {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, C ≤ m → ∀ β ∈ Set.Icc γ Υ,
      ∀ ω ∈ orderedNatTuples k m,
        powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω := by
  obtain ⟨C, hC2, hC⟩ := exists_shift_inv_log_bound hk hγ
  exact ⟨C, hC2, fun m hm β hβ ω hω ↦ (hC m hm β hβ.1 ω hω).2⟩

/-! ### Finiteness, cardinality, and increasing enumeration of `intLevelSet` -/

private lemma mem_intLevelSet_exists_int_Icc {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {γ Υ : ℝ}
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {θ : ℝ} (hθ : θ ∈ intLevelSet γ Υ ω) :
    ∃ b ∈ Finset.Icc (1 : ℤ) (Nat.floor (powerTupleSum Υ ω) : ℤ),
      powerTupleSum θ ω = (b : ℝ) := by
  obtain ⟨hθIcc, hdist⟩ := mem_intLevelSet_iff.mp hθ
  obtain ⟨b, hb⟩ := Real.distInt_eq_zero_iff.mp hdist
  have hθ_pos : 0 < powerTupleSum θ ω := powerTupleSum_pos hk hω θ
  have hb1 : (1 : ℤ) ≤ b := by
    have : (0 : ℤ) < b := by exact_mod_cast (hb ▸ hθ_pos : (0 : ℝ) < (b : ℝ))
    omega
  have hle_Υ : powerTupleSum θ ω ≤ powerTupleSum Υ ω :=
    (powerTupleSum_strictMono hk hm hω).monotone hθIcc.2
  have hb_le : b ≤ (Nat.floor (powerTupleSum Υ ω) : ℤ) :=
    Int.natCast_floor_eq_floor (hθ_pos.le.trans hle_Υ) ▸ Int.le_floor.mpr (hb ▸ hle_Υ)
  exact ⟨b, Finset.mem_Icc.mpr ⟨hb1, hb_le⟩, hb⟩

/-- The integer level set $D(\omega)$ is finite for $k \ge 1$ and $m \ge 2$. -/
theorem intLevelSet_finite {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {γ Υ : ℝ}
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) :
    (intLevelSet γ Υ ω).Finite := by
  have hsub : intLevelSet γ Υ ω ⊆
      ⋃ b ∈ Finset.Icc (1 : ℤ) (Nat.floor (powerTupleSum Υ ω) : ℤ),
        (fun θ : ℝ ↦ powerTupleSum θ ω) ⁻¹' {(b : ℝ)} := fun θ hθ ↦ by
    obtain ⟨b, hb, hbeq⟩ := mem_intLevelSet_exists_int_Icc hk hm hω hθ
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hbeq⟩
  refine Set.Finite.subset ((Finset.finite_toSet _).biUnion fun b _ ↦ ?_) hsub
  exact (Set.finite_singleton (b : ℝ)).preimage (powerTupleSum_strictMono hk hm hω).injective.injOn

private lemma intLevelSet_toFinset_card_le_aux {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m)
    {γ Υ : ℝ} (hΥ : 0 ≤ Υ) {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m)
    (hfin : (intLevelSet γ Υ ω).Finite) :
    (hfin.toFinset.card : ℝ) ≤ (k : ℝ) * (m : ℝ) ^ Υ := by
  let S := hfin.toFinset
  let f : ℝ → ℝ := fun θ ↦ powerTupleSum θ ω
  let N : ℕ := Nat.floor (f Υ)
  let B : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  have himg_sub : S.image f ⊆ B.image (fun b : ℤ ↦ (b : ℝ)) := fun y hy ↦ by
    obtain ⟨θ, hθS, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, hbeq⟩ := mem_intLevelSet_exists_int_Icc hk hm hω (hfin.mem_toFinset.mp hθS)
    exact Finset.mem_image.mpr ⟨b, hb, hbeq.symm⟩
  have hcard_le_N : S.card ≤ N := by
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injOn fun _ _ _ _ h ↦
        (powerTupleSum_strictMono hk hm hω).injective h).symm
      _ ≤ (B.image (fun b : ℤ ↦ (b : ℝ))).card := Finset.card_le_card himg_sub
      _ ≤ B.card := Finset.card_image_le
      _ = N := by rw [Int.card_Icc]; omega
  exact (Nat.cast_le.mpr hcard_le_N).trans
    ((Nat.floor_le (powerTupleSum_pos hk hω Υ).le).trans (powerTupleSum_le hω hΥ))

/-- Finset cardinality bound $\# D(\omega) \le k \cdot m^\Upsilon$ for $k \ge 1$, $m \ge 2$,
$\Upsilon \ge 0$, and $\omega \in P(m)$. -/
theorem intLevelSet_card_le {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {γ Υ : ℝ} (hΥ : 0 ≤ Υ)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) :
    (((intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω).toFinset.card : ℝ)) ≤
      (k : ℝ) * (m : ℝ) ^ Υ :=
  intLevelSet_toFinset_card_le_aux hk hm hΥ hω _

/-- Set cardinality bound `Set.ncard (intLevelSet γ Υ ω) ≤ k * m ^ Υ` for $k \ge 1$, $m \ge 2$,
$\Upsilon \ge 0$, and $\omega \in P(m)$. -/
theorem ncard_intLevelSet_le {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {γ Υ : ℝ} (hΥ : 0 ≤ Υ)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) :
    ((intLevelSet γ Υ ω).ncard : ℝ) ≤ (k : ℝ) * (m : ℝ) ^ Υ := by
  have hfin := intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω
  rw [Set.ncard_eq_toFinset_card (intLevelSet γ Υ ω) hfin]
  exact intLevelSet_toFinset_card_le_aux hk hm hΥ hω hfin

/-- The $h$-th element $d(h, \omega)$ ($1$-indexed, $1 \le h \le g(\omega)$) of the sorted
integer level set $D(\omega)$. -/
@[expose] noncomputable def sortedIntLevel {k : ℕ} (γ Υ : ℝ) (ω : Fin k → ℕ) (h : ℕ) : ℝ := by
  classical
  exact if hs : (intLevelSet γ Υ ω).Finite then
    if hh : 1 ≤ h ∧ h ≤ hs.toFinset.card then
      hs.toFinset.orderEmbOfFin rfl ⟨h - 1, by omega⟩
    else 0
  else 0

/-- Definitional equality for `sortedIntLevel`. -/
theorem sortedIntLevel_def {k : ℕ} (γ Υ : ℝ) (ω : Fin k → ℕ) (h : ℕ) :
    sortedIntLevel γ Υ ω h = by
      classical
      exact if hs : (intLevelSet γ Υ ω).Finite then
        if hh : 1 ≤ h ∧ h ≤ hs.toFinset.card then
          hs.toFinset.orderEmbOfFin rfl ⟨h - 1, by omega⟩
        else 0
      else 0 :=
  rfl

/-- Every index $1 \le h \le \# D(\omega)$ produces a member $d(h, \omega) \in D(\omega)$. -/
theorem sortedIntLevel_mem {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {γ Υ : ℝ}
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ (intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω).toFinset.card) :
    sortedIntLevel γ Υ ω h ∈ intLevelSet γ Υ ω := by
  classical
  have hfin := intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω
  rw [sortedIntLevel_def, dite_eq_left hfin, dite_eq_left ⟨hh1, hh2⟩]
  exact hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hfin.toFinset rfl _)

/-- Strict monotonicity $d(h_1, \omega) < d(h_2, \omega)$ for $1 \le h_1 < h_2 \le \# D(\omega)$. -/
theorem sortedIntLevel_strictMono {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {γ Υ : ℝ}
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {h₁ h₂ : ℕ}
    (h1_ge : 1 ≤ h₁) (h12 : h₁ < h₂)
    (h2_le : h₂ ≤ (intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω).toFinset.card) :
    sortedIntLevel γ Υ ω h₁ < sortedIntLevel γ Υ ω h₂ := by
  classical
  have hfin := intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω
  have hs1 : sortedIntLevel γ Υ ω h₁ = hfin.toFinset.orderEmbOfFin rfl ⟨h₁ - 1, by omega⟩ := by
    rw [sortedIntLevel_def, dite_eq_left hfin, dite_eq_left ⟨h1_ge, h12.le.trans h2_le⟩]
  have hs2 : sortedIntLevel γ Υ ω h₂ = hfin.toFinset.orderEmbOfFin rfl ⟨h₂ - 1, by omega⟩ := by
    rw [sortedIntLevel_def, dite_eq_left hfin, dite_eq_left ⟨h1_ge.trans h12.le, h2_le⟩]
  rw [hs1, hs2]
  exact (hfin.toFinset.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

/-- Surjectivity of the sorted enumeration onto $D(\omega)$. -/
theorem exists_eq_sortedIntLevel_of_mem {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {γ Υ : ℝ}
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {θ : ℝ} (hθ : θ ∈ intLevelSet γ Υ ω) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ (intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω).toFinset.card ∧
      sortedIntLevel γ Υ ω h = θ := by
  classical
  have hfin := intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω
  obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin hfin.toFinset rfl) ▸
    Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hθ)
  refine ⟨i.1 + 1, Nat.succ_le_succ (Nat.zero_le _), i.2, ?_⟩
  rw [sortedIntLevel_def, dite_eq_left hfin, dite_eq_left ⟨Nat.succ_le_succ (Nat.zero_le _), i.2⟩]
  simpa using hi

/-- Lower bound $d(h, \omega) \ge \log_m((m^\gamma + h - 1)/k)$ for $k \ge 1$, $m \ge 2$,
$\gamma \ge 0$, $\omega \in P(m)$, and $1 \le h \le \# D(\omega)$. -/
theorem logb_le_sortedIntLevel {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {γ Υ : ℝ}
    (hγ : 0 ≤ γ) {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {h : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ (intLevelSet_finite hk hm (γ := γ) (Υ := Υ) hω).toFinset.card) :
    Real.logb m (((m : ℝ) ^ γ + h - 1) / k) ≤ sortedIntLevel γ Υ ω h := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnum_pos : 0 < ((m : ℝ) ^ γ + h - 1) / k := by
    have : 0 < (m : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    exact div_pos (by linarith) hk_pos
  rw [Real.logb_le_iff_le_rpow hm1 hnum_pos, div_le_iff₀ hk_pos, mul_comm _ (k : ℝ)]
  have hmem_h := sortedIntLevel_mem hk hm hω hh1 hh2
  have hmem_1 := sortedIntLevel_mem hk hm hω le_rfl (hh1.trans hh2)
  have hmγ_le : (m : ℝ) ^ γ ≤ powerTupleSum (sortedIntLevel γ Υ ω 1) ω :=
    (Real.rpow_le_rpow_of_exponent_le hm1.le (mem_intLevelSet_iff.mp hmem_1).1.1).trans
      (le_powerTupleSum hk hω (sortedIntLevel γ Υ ω 1))
  have hstep : ∀ t : ℕ, 1 ≤ t → t < h → powerTupleSum (sortedIntLevel γ Υ ω t) ω + 1 ≤
      powerTupleSum (sortedIntLevel γ Υ ω (t + 1)) ω := fun t ht1 ht2 ↦ by
    obtain ⟨zt, hzt⟩ := Real.distInt_eq_zero_iff.mp
      (mem_intLevelSet_iff.mp (sortedIntLevel_mem hk hm hω ht1 (ht2.le.trans hh2))).2
    obtain ⟨zt1, hzt1⟩ := Real.distInt_eq_zero_iff.mp
      (mem_intLevelSet_iff.mp (sortedIntLevel_mem hk hm hω
        (by omega : 1 ≤ t + 1) (by omega))).2
    have hlt := powerTupleSum_strictMono hk hm hω
      (sortedIntLevel_strictMono hk hm hω ht1 (Nat.lt_succ_self t) (by omega))
    have hzt_lt : zt < zt1 := by exact_mod_cast (by rwa [← hzt, ← hzt1] : (zt : ℝ) < zt1)
    rw [hzt, hzt1]
    exact_mod_cast (by omega : zt + 1 ≤ zt1)
  have hgap : ∀ n : ℕ, 1 + n ≤ h → powerTupleSum (sortedIntLevel γ Υ ω 1) ω + (n : ℝ) ≤
      powerTupleSum (sortedIntLevel γ Υ ω (1 + n)) ω := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have := ih (by omega); have := hstep (1 + n) (by omega) (by omega)
      rw [show 1 + (n + 1) = (1 + n) + 1 by ring]; push_cast; linarith
  have hgapR := hgap (h - 1) (by omega)
  rw [show 1 + (h - 1) = h by omega, Nat.cast_sub hh1, Nat.cast_one] at hgapR
  have hle_km := powerTupleSum_le hω (hγ.trans (mem_intLevelSet_iff.mp hmem_h).1.1)
  linarith

/-! ### Offset intervals around integer levels and enhanced bounds -/

private lemma exp_sub_one_ge_three_sub_exp_one {x : ℝ} (hx0 : 0 ≤ x) :
    (3 - Real.exp 1) * x ≤ Real.exp x - 1 := by
  nlinarith [Real.add_one_le_exp x, Real.exp_one_lt_three, Real.exp_one_gt_two]

private lemma one_sub_exp_neg_ge_three_sub_exp_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 - Real.exp 1) * x ≤ 1 - Real.exp (-x) := by
  have he1_sum : (∑' n : ℕ, (1 : ℝ) ^ n / n.factorial) = Real.exp 1 := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tsum_eq
  have hsum_neg : (∑' n : ℕ, (-x) ^ n / n.factorial) = Real.exp (-x) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (-x)).tsum_eq
  have hsumm_neg := NormedSpace.expSeries_div_summable (-x)
  have hsplit := hsumm_neg.sum_add_tsum_nat_add 2
  rw [hsum_neg, show (∑ i ∈ Finset.range 2, (-x) ^ i / i.factorial) = 1 - x by
    simp [Finset.sum_range_succ, Nat.factorial]; ring] at hsplit
  have hsum_inv : Summable fun n : ℕ ↦ 1 / ((n + 2).factorial : ℝ) := by
    simpa [one_pow] using
      (summable_nat_add_iff 2).mpr (NormedSpace.expSeries_div_summable (1 : ℝ))
  have htail_le : (∑' n : ℕ, (-x) ^ (n + 2) / ((n + 2).factorial : ℝ)) ≤
      x * ∑' n : ℕ, 1 / ((n + 2).factorial : ℝ) := by
    rw [← tsum_mul_left]
    refine ((summable_nat_add_iff 2).mpr hsumm_neg).tsum_le_tsum (fun n ↦ ?_) (hsum_inv.mul_left x)
    have hle_abs : (-x) ^ (n + 2) ≤ x := by
      calc (-x) ^ (n + 2) ≤ |(-x) ^ (n + 2)| := le_abs_self _
        _ = x * x ^ (n + 1) := by
          rw [abs_pow, abs_neg, abs_of_nonneg hx0, show n + 2 = 1 + (n + 1) by ring,
            pow_add, pow_one]
        _ ≤ x := by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) hx0
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hle_abs (by positivity)
  have h1 := (NormedSpace.expSeries_div_summable (1 : ℝ)).sum_add_tsum_nat_add 2
  rw [he1_sum, show (∑ i ∈ Finset.range 2, (1 : ℝ) ^ i / i.factorial) = 2 by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num] at h1
  have htail_eq : (∑' n : ℕ, 1 / ((n + 2).factorial : ℝ)) = Real.exp 1 - 2 := by
    have h1' : 2 + ∑' i : ℕ, 1 / ((i + 2).factorial : ℝ) = Real.exp 1 := by
      simpa [one_pow] using h1
    linarith
  rw [htail_eq] at htail_le
  linarith

/-- Existence and uniqueness of the positive offset $u_+ \in (0, 1/\log m]$ solving
$f_{\beta + u_+}(\omega) = f_{\beta}(\omega) + m^{-k}\delta$ when $0 < \delta$ and
$m^{-k}\delta \le 1$. -/
theorem existsUnique_offset_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    ∃! u : ℝ, u ∈ Set.Ioc 0 (1 / Real.log m) ∧
      powerTupleSum (β + u) ω = powerTupleSum β ω + (m : ℝ) ^ (-(k : ℤ)) * δ := by
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hmk_pos : 0 < (m : ℝ) ^ (-(k : ℤ)) * δ := mul_pos (zpow_pos (by positivity) _) hδ0
  have h0_lt : powerTupleSum (β + 0) ω < powerTupleSum β ω + (m : ℝ) ^ (-(k : ℤ)) * δ := by
    rw [add_zero]; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ powerTupleSum (β + u) ω)
      (Set.Icc 0 (1 / Real.log m)) :=
    ((continuous_powerTupleSum ω (orderedNatTuples_pos hω)).comp
      (continuous_const.add continuous_id)).continuousOn
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc (one_div_pos.mpr hlog_pos).le hcont
    ⟨h0_lt.le, by linarith⟩
  have hu_pos : 0 < u := lt_of_le_of_ne huIcc.1 fun h0 ↦ by
    have h0_eq : powerTupleSum (β + 0) ω = powerTupleSum β ω + (m : ℝ) ^ (-(k : ℤ)) * δ := by
      simpa [← h0] using hu_eq
    linarith
  refine ⟨u, ⟨⟨hu_pos, huIcc.2⟩, hu_eq⟩, fun u' ⟨_, hu'_eq⟩ ↦ ?_⟩
  linarith [(powerTupleSum_strictMono hk hm hω).injective (hu'_eq.trans hu_eq.symm)]

/-- Existence and uniqueness of the negative offset $u_- \in (0, 1/\log m]$ solving
$f_{\beta - u_-}(\omega) = f_{\beta}(\omega) - m^{-k}\delta$ when $0 < \delta$ and
$m^{-k}\delta \le 1$. -/
theorem existsUnique_offset_neg {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    ∃! u : ℝ, u ∈ Set.Ioc 0 (1 / Real.log m) ∧
      powerTupleSum (β - u) ω = powerTupleSum β ω - (m : ℝ) ^ (-(k : ℤ)) * δ := by
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hmk_pos : 0 < (m : ℝ) ^ (-(k : ℤ)) * δ := mul_pos (zpow_pos (by positivity) _) hδ0
  have hlt_0 : powerTupleSum β ω - (m : ℝ) ^ (-(k : ℤ)) * δ < powerTupleSum (β - 0) ω := by
    rw [sub_zero]; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ powerTupleSum (β - u) ω)
      (Set.Icc 0 (1 / Real.log m)) :=
    ((continuous_powerTupleSum ω (orderedNatTuples_pos hω)).comp
      (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc' (one_div_pos.mpr hlog_pos).le hcont
    ⟨by linarith, hlt_0.le⟩
  have hu_pos : 0 < u := lt_of_le_of_ne huIcc.1 fun h0 ↦ by
    have h0_eq : powerTupleSum (β - 0) ω = powerTupleSum β ω - (m : ℝ) ^ (-(k : ℤ)) * δ := by
      simpa [← h0] using hu_eq
    linarith
  refine ⟨u, ⟨⟨hu_pos, huIcc.2⟩, hu_eq⟩, fun u' ⟨_, hu'_eq⟩ ↦ ?_⟩
  linarith [(powerTupleSum_strictMono hk hm hω).injective (hu'_eq.trans hu_eq.symm)]

/-- The canonical positive offset $u_+$ at exponent $\beta$ for tolerance $m^{-k}\delta$. -/
@[expose] noncomputable def offsetPos {k : ℕ} (m : ℕ) (ω : Fin k → ℕ) (β δ : ℝ) : ℝ := by
  classical
  exact if h : ∃! u : ℝ, u ∈ Set.Ioc 0 (1 / Real.log m) ∧
      powerTupleSum (β + u) ω = powerTupleSum β ω + (m : ℝ) ^ (-(k : ℤ)) * δ
  then h.choose else 0

/-- The canonical negative offset $u_-$ at exponent $\beta$ for tolerance $m^{-k}\delta$. -/
@[expose] noncomputable def offsetNeg {k : ℕ} (m : ℕ) (ω : Fin k → ℕ) (β δ : ℝ) : ℝ := by
  classical
  exact if h : ∃! u : ℝ, u ∈ Set.Ioc 0 (1 / Real.log m) ∧
      powerTupleSum (β - u) ω = powerTupleSum β ω - (m : ℝ) ^ (-(k : ℤ)) * δ
  then h.choose else 0

/-- Definitional equality for `offsetPos`. -/
theorem offsetPos_def {k : ℕ} (m : ℕ) (ω : Fin k → ℕ) (β δ : ℝ) :
    offsetPos m ω β δ = by
      classical
      exact if h : ∃! u : ℝ, u ∈ Set.Ioc 0 (1 / Real.log m) ∧
          powerTupleSum (β + u) ω = powerTupleSum β ω + (m : ℝ) ^ (-(k : ℤ)) * δ
      then h.choose else 0 :=
  rfl

/-- Definitional equality for `offsetNeg`. -/
theorem offsetNeg_def {k : ℕ} (m : ℕ) (ω : Fin k → ℕ) (β δ : ℝ) :
    offsetNeg m ω β δ = by
      classical
      exact if h : ∃! u : ℝ, u ∈ Set.Ioc 0 (1 / Real.log m) ∧
          powerTupleSum (β - u) ω = powerTupleSum β ω - (m : ℝ) ^ (-(k : ℤ)) * δ
      then h.choose else 0 :=
  rfl

/-- Defining specification for `offsetPos`: $u_+ \in (0, 1/\log m]$ and
$f_{\beta + u_+}(\omega) = f_{\beta}(\omega) + m^{-k}\delta$. -/
theorem offsetPos_spec {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    offsetPos m ω β δ ∈ Set.Ioc 0 (1 / Real.log m) ∧
      powerTupleSum (β + offsetPos m ω β δ) ω = powerTupleSum β ω + (m : ℝ) ^ (-(k : ℤ)) * δ := by
  classical
  have hex := existsUnique_offset_pos hk hm hω hshift hδ0 hδ1
  rw [offsetPos_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- Defining specification for `offsetNeg`: $u_- \in (0, 1/\log m]$ and
$f_{\beta - u_-}(\omega) = f_{\beta}(\omega) - m^{-k}\delta$. -/
theorem offsetNeg_spec {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    offsetNeg m ω β δ ∈ Set.Ioc 0 (1 / Real.log m) ∧
      powerTupleSum (β - offsetNeg m ω β δ) ω = powerTupleSum β ω - (m : ℝ) ^ (-(k : ℤ)) * δ := by
  classical
  have hex := existsUnique_offset_neg hk hm hω hshift hδ0 hδ1
  rw [offsetNeg_def, dite_eq_left hex]
  exact hex.choose_spec.1

private lemma offset_le_of_rpow_diff {k m : ℕ} {β u δ : ℝ} (hm : 2 ≤ m)
    (hprod : (m : ℝ) ^ β * ((3 - Real.exp 1) * (Real.log m * u)) ≤
      (m : ℝ) ^ (-(k : ℤ)) * δ) :
    u ≤ (m : ℝ) ^ (-(k : ℝ) - β) * δ / ((3 - Real.exp 1) * Real.log m) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have h3e_pos : 0 < 3 - Real.exp 1 := by linarith [Real.exp_one_lt_three]
  have hmβ_pos : 0 < (m : ℝ) ^ β := Real.rpow_pos_of_pos hm_pos β
  rw [le_div_iff₀ (mul_pos h3e_pos hlog_pos)]
  have hdiv : (3 - Real.exp 1) * Real.log m * u ≤ (m : ℝ) ^ (-(k : ℤ)) * δ / (m : ℝ) ^ β := by
    rw [le_div_iff₀ hmβ_pos]; linarith
  have hrpow_eq : (m : ℝ) ^ (-(k : ℤ)) / (m : ℝ) ^ β = (m : ℝ) ^ (-(k : ℝ) - β) := by
    rw [← Real.rpow_intCast (m : ℝ) (-(k : ℤ)), Int.cast_neg, Int.cast_natCast,
      ← Real.rpow_sub hm_pos]
  calc u * ((3 - Real.exp 1) * Real.log m) = (3 - Real.exp 1) * Real.log m * u := by ring
    _ ≤ (m : ℝ) ^ (-(k : ℤ)) * δ / (m : ℝ) ^ β := hdiv
    _ = ((m : ℝ) ^ (-(k : ℤ)) / (m : ℝ) ^ β) * δ := (div_mul_eq_mul_div _ _ _).symm
    _ = (m : ℝ) ^ (-(k : ℝ) - β) * δ := by rw [hrpow_eq]

/-- Enhanced positive offset bound: for $0 < \delta$ and $m^{-k}\delta \le 1$,
$0 < u_+ \le \frac{m^{-k - \beta} \delta}{(3 - e)\log m}$. -/
theorem offsetPos_le {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    0 < offsetPos m ω β δ ∧
      offsetPos m ω β δ ≤ (m : ℝ) ^ (-(k : ℝ) - β) * δ / ((3 - Real.exp 1) * Real.log m) := by
  obtain ⟨⟨hu_pos, _hu_le⟩, hu_eq⟩ := offsetPos_spec hk hm hω hshift hδ0 hδ1
  refine ⟨hu_pos, ?_⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm_diff : (m : ℝ) ^ (β + offsetPos m ω β δ) - (m : ℝ) ^ β ≤ (m : ℝ) ^ (-(k : ℤ)) * δ := by
    linarith [powerTupleSum_sub_ge_rpow_sub hk hω (by linarith : β ≤ β + offsetPos m ω β δ), hu_eq]
  rw [Real.rpow_add hm_pos, show (m : ℝ) ^ offsetPos m ω β δ =
    Real.exp (Real.log m * offsetPos m ω β δ) by rw [Real.rpow_def_of_pos hm_pos],
    show (m : ℝ) ^ β * Real.exp (Real.log m * offsetPos m ω β δ) - (m : ℝ) ^ β =
      (m : ℝ) ^ β * (Real.exp (Real.log m * offsetPos m ω β δ) - 1) by ring] at hm_diff
  exact offset_le_of_rpow_diff hm ((mul_le_mul_of_nonneg_left
    (exp_sub_one_ge_three_sub_exp_one (mul_nonneg hlog_pos.le hu_pos.le))
    (Real.rpow_nonneg hm_pos.le β)).trans hm_diff)

/-- Enhanced negative offset bound: for $0 < \delta$ and $m^{-k}\delta \le 1$,
$0 < u_- \le \frac{m^{-k - \beta} \delta}{(3 - e)\log m}$. -/
theorem offsetNeg_le {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    0 < offsetNeg m ω β δ ∧
      offsetNeg m ω β δ ≤ (m : ℝ) ^ (-(k : ℝ) - β) * δ / ((3 - Real.exp 1) * Real.log m) := by
  obtain ⟨⟨hu_pos, hu_le⟩, hu_eq⟩ := offsetNeg_spec hk hm hω hshift hδ0 hδ1
  refine ⟨hu_pos, ?_⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm_diff : (m : ℝ) ^ β - (m : ℝ) ^ (β - offsetNeg m ω β δ) ≤
      (m : ℝ) ^ (-(k : ℤ)) * δ := by
    linarith [powerTupleSum_sub_ge_rpow_sub hk hω
      (by linarith : β - offsetNeg m ω β δ ≤ β), hu_eq]
  have hx1 : Real.log m * offsetNeg m ω β δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hu_le hlog_pos.le).trans_eq (mul_one_div_cancel hlog_pos.ne')
  rw [show β - offsetNeg m ω β δ = β + (-offsetNeg m ω β δ) by ring, Real.rpow_add hm_pos,
    show (m : ℝ) ^ (-offsetNeg m ω β δ) = Real.exp (-(Real.log m * offsetNeg m ω β δ)) by
      rw [Real.rpow_def_of_pos hm_pos, mul_neg],
    show (m : ℝ) ^ β - (m : ℝ) ^ β * Real.exp (-(Real.log m * offsetNeg m ω β δ)) =
      (m : ℝ) ^ β * (1 - Real.exp (-(Real.log m * offsetNeg m ω β δ))) by ring] at hm_diff
  exact offset_le_of_rpow_diff hm ((mul_le_mul_of_nonneg_left
    (one_sub_exp_neg_ge_three_sub_exp_one (mul_nonneg hlog_pos.le hu_pos.le) hx1)
    (Real.rpow_nonneg hm_pos.le β)).trans hm_diff)

/-- Product form of the positive offset bound:
$(3 - e) \log m \cdot u_+ \le m^{-k - \beta} \delta$. -/
theorem three_sub_exp_mul_log_mul_offsetPos_le {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    (3 - Real.exp 1) * Real.log m * offsetPos m ω β δ ≤ (m : ℝ) ^ (-(k : ℝ) - β) * δ := by
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have h3e_pos : 0 < 3 - Real.exp 1 := by linarith [Real.exp_one_lt_three]
  exact mul_comm (offsetPos m ω β δ) _ ▸
    (le_div_iff₀ (mul_pos h3e_pos hlog_pos)).mp (offsetPos_le hk hm hω hshift hδ0 hδ1).2

/-- Product form of the negative offset bound:
$(3 - e) \log m \cdot u_- \le m^{-k - \beta} \delta$. -/
theorem three_sub_exp_mul_log_mul_offsetNeg_le {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {β : ℝ}
    (hshift : powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : (m : ℝ) ^ (-(k : ℤ)) * δ ≤ 1) :
    (3 - Real.exp 1) * Real.log m * offsetNeg m ω β δ ≤ (m : ℝ) ^ (-(k : ℝ) - β) * δ := by
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have h3e_pos : 0 < 3 - Real.exp 1 := by linarith [Real.exp_one_lt_three]
  exact mul_comm (offsetNeg m ω β δ) _ ▸
    (le_div_iff₀ (mul_pos h3e_pos hlog_pos)).mp (offsetNeg_le hk hm hω hshift hδ0 hδ1).2

/-- Existence and defining properties of the offsets $u_\pm(h, \omega)$ at $d(h, \omega) \in
D(\omega)$ for all sufficiently large $m \ge C_\gamma$, when $0 < \rho(m)$ and
$m^{-k} \rho(m) \le 1$. -/
theorem exists_sortedIntLevel_offset_spec {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, C ≤ m →
      ∀ ω ∈ orderedNatTuples k m, ∀ h : ℕ, 1 ≤ h → h ≤ (intLevelSet γ Υ ω).ncard →
        ∀ ρ : ℕ → ℝ, 0 < ρ m → (m : ℝ) ^ (-(k : ℤ)) * ρ m ≤ 1 →
          let d := sortedIntLevel γ Υ ω h
          (offsetPos m ω d (ρ m) ∈ Set.Ioc 0 (1 / Real.log m) ∧
            powerTupleSum (d + offsetPos m ω d (ρ m)) ω =
              powerTupleSum d ω + (m : ℝ) ^ (-(k : ℤ)) * ρ m) ∧
          (offsetNeg m ω d (ρ m) ∈ Set.Ioc 0 (1 / Real.log m) ∧
            powerTupleSum (d - offsetNeg m ω d (ρ m)) ω =
              powerTupleSum d ω - (m : ℝ) ^ (-(k : ℤ)) * ρ m) := by
  obtain ⟨C, hC2, hshift⟩ := exists_shift_inv_log_bound hk hγ
  refine ⟨C, hC2, fun m hmC ω hω h hh1 hh_ncard ρ hρ_pos hρ1 ↦ ?_⟩
  have hm2 : 2 ≤ m := hC2.trans hmC
  have hfin := intLevelSet_finite hk hm2 (γ := γ) (Υ := Υ) hω
  have hh2 : h ≤ hfin.toFinset.card :=
    (Set.ncard_eq_toFinset_card (intLevelSet γ Υ ω) hfin) ▸ hh_ncard
  have hd_mem := sortedIntLevel_mem hk hm2 hω hh1 hh2
  have hsh := hshift m hmC (sortedIntLevel γ Υ ω h) (mem_intLevelSet_iff.mp hd_mem).1.1 ω hω
  exact ⟨offsetPos_spec hk hm2 hω hsh.2 hρ_pos hρ1, offsetNeg_spec hk hm2 hω hsh.1 hρ_pos hρ1⟩

/-- Enhanced offset bounds at $d(h, \omega) \in D(\omega)$: there exists $C_\gamma \ge 2$ such
that for all $m \ge C_\gamma$, $\omega \in P(m)$, $1 \le h \le \# D(\omega)$, and $\rho$ with
$0 < \rho(m)$ and $m^{-k} \rho(m) \le 1$ (in particular $0 < \rho(m) \le 1$),
$0 < u_\pm(h, \omega) \le \frac{m^{-k - d(h, \omega)} \cdot \rho(m)}{(3 - e)\log m}$. -/
theorem exists_sortedIntLevel_offset_le {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, C ≤ m →
      ∀ ω ∈ orderedNatTuples k m, ∀ h : ℕ, 1 ≤ h → h ≤ (intLevelSet γ Υ ω).ncard →
        ∀ ρ : ℕ → ℝ, 0 < ρ m → (m : ℝ) ^ (-(k : ℤ)) * ρ m ≤ 1 →
          let d := sortedIntLevel γ Υ ω h
          (0 < offsetPos m ω d (ρ m) ∧
            offsetPos m ω d (ρ m) ≤
              (m : ℝ) ^ (-(k : ℝ) - d) * ρ m / ((3 - Real.exp 1) * Real.log m)) ∧
          (0 < offsetNeg m ω d (ρ m) ∧
            offsetNeg m ω d (ρ m) ≤
              (m : ℝ) ^ (-(k : ℝ) - d) * ρ m / ((3 - Real.exp 1) * Real.log m)) := by
  obtain ⟨C, hC2, hshift⟩ := exists_shift_inv_log_bound hk hγ
  refine ⟨C, hC2, fun m hmC ω hω h hh1 hh_ncard ρ hρ_pos hρ1 ↦ ?_⟩
  have hm2 : 2 ≤ m := hC2.trans hmC
  have hfin := intLevelSet_finite hk hm2 (γ := γ) (Υ := Υ) hω
  have hh2 : h ≤ hfin.toFinset.card :=
    (Set.ncard_eq_toFinset_card (intLevelSet γ Υ ω) hfin) ▸ hh_ncard
  have hd_mem := sortedIntLevel_mem hk hm2 hω hh1 hh2
  have hsh := hshift m hmC (sortedIntLevel γ Υ ω h) (mem_intLevelSet_iff.mp hd_mem).1.1 ω hω
  exact ⟨offsetPos_le hk hm2 hω hsh.2 hρ_pos hρ1, offsetNeg_le hk hm2 hω hsh.1 hρ_pos hρ1⟩

/-! ### Lebesgue measure estimate for `approxExponentSet` -/

private lemma sum_inv_Icc_le_one_add_log (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN : (1 : ℝ) ≤ N),
      show (∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ)) = (harmonic N : ℝ) by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        exact Finset.sum_congr rfl fun h _ ↦ by simp [one_div]]
    exact harmonic_le_one_add_log N

private lemma one_add_log_ceil_le (k : ℕ) (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {Υ : ℝ} (hΥ : 0 ≤ Υ) :
    1 + Real.log (max (Nat.ceil ((k : ℝ) * (m : ℝ) ^ (Υ + 1)) : ℝ) 1) ≤
      (1 / Real.log 2 + Real.log (k + 1) / Real.log 2 + Υ + 1) * Real.log m := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hkm_ge1 : (1 : ℝ) ≤ (k : ℝ) * (m : ℝ) ^ (Υ + 1) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (Real.one_le_rpow hm1.le (by linarith))
  let N := Nat.ceil ((k : ℝ) * (m : ℝ) ^ (Υ + 1))
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hkm_ge1)
  have hN_le : (N : ℝ) ≤ ((k : ℝ) + 1) * (m : ℝ) ^ (Υ + 1) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) * (m : ℝ) ^ (Υ + 1))).le
    nlinarith [Real.one_le_rpow hm1.le (by linarith : 0 ≤ Υ + 1)]
  change 1 + Real.log (max (N : ℝ) 1) ≤ _
  rw [max_eq_left (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
  have hlog_N : Real.log N ≤ Real.log ((k : ℝ) + 1) + (Υ + 1) * Real.log m := by
    calc Real.log N ≤ Real.log (((k : ℝ) + 1) * (m : ℝ) ^ (Υ + 1)) :=
          Real.log_le_log (by exact_mod_cast hN1) hN_le
      _ = Real.log ((k : ℝ) + 1) + (Υ + 1) * Real.log m := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hm_pos _).ne',
            Real.log_rpow hm_pos]
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.log m := by
    rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlog2_le
  have hlogk_nonneg : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
  have hlogk_le : Real.log ((k : ℝ) + 1) ≤ (Real.log ((k : ℝ) + 1) / Real.log 2) * Real.log m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hlog2_le hlogk_nonneg
  calc 1 + Real.log N ≤ 1 + (Real.log ((k : ℝ) + 1) + (Υ + 1) * Real.log m) := by linarith
    _ ≤ (1 / Real.log 2) * Real.log m +
          (Real.log ((k : ℝ) + 1) / Real.log 2) * Real.log m + (Υ + 1) * Real.log m := by
        linarith
    _ = (1 / Real.log 2 + Real.log (k + 1) / Real.log 2 + Υ + 1) * Real.log m := by ring

private lemma approxExponentSet_subset_iUnion {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {γ Υ : ℝ} (hγ : 0 < γ)
    (hshift_ext : ∀ β : ℝ, γ / 2 ≤ β → ∀ ω ∈ orderedNatTuples k m,
      powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1 ∧
      powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω)
    (hm_half : 1 / Real.log m ≤ γ / 2) (hm_one : 1 / Real.log m ≤ 1)
    {ρ : ℕ → ℝ} (hρ_pos : 0 < ρ m) (hρ1 : (m : ℝ) ^ (-(k : ℤ)) * ρ m ≤ 1)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) :
    approxExponentSet k m ρ γ Υ ω ⊆
      ⋃ h ∈ Finset.Icc 1 (intLevelSet_finite hk hm (γ := γ / 2) (Υ := Υ + 1) hω).toFinset.card,
        Set.Icc
          (sortedIntLevel (γ / 2) (Υ + 1) ω h -
            offsetNeg m ω (sortedIntLevel (γ / 2) (Υ + 1) ω h) (ρ m))
          (sortedIntLevel (γ / 2) (Υ + 1) ω h +
            offsetPos m ω (sortedIntLevel (γ / 2) (Υ + 1) ω h) (ρ m)) := by
  intro θ hθ
  obtain ⟨hθIcc, hdist⟩ := mem_approxExponentSet_iff.mp hθ
  obtain ⟨b, hb⟩ := Real.exists_int_distInt_eq (powerTupleSum θ ω)
  have hsh := hshift_ext θ (by linarith [hθIcc.1, hγ] : γ / 2 ≤ θ) ω hω
  have h_abs_b : |powerTupleSum θ ω - (b : ℝ)| ≤ (m : ℝ) ^ (-(k : ℤ)) * ρ m := hb ▸ hdist
  have h1 := abs_le.mp (h_abs_b.trans hρ1)
  have hlog_pos : 0 < Real.log m :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m) : (1 : ℝ) < m)
  have hcont : ContinuousOn (fun t : ℝ ↦ powerTupleSum t ω)
      (Set.Icc (θ - 1 / Real.log m) (θ + 1 / Real.log m)) :=
    (continuous_powerTupleSum ω (orderedNatTuples_pos hω)).continuousOn
  have hivt : (b : ℝ) ∈ (fun t : ℝ ↦ powerTupleSum t ω) ''
      Set.Icc (θ - 1 / Real.log m) (θ + 1 / Real.log m) :=
    intermediate_value_Icc
      (by linarith [one_div_pos.mpr hlog_pos] : θ - 1 / Real.log m ≤ θ + 1 / Real.log m) hcont
      ⟨by linarith [h1.1, hsh.1], by linarith [h1.2, hsh.2]⟩
  obtain ⟨d, hdIcc, hd_eq⟩ := hivt
  have hd_val : powerTupleSum d ω = (b : ℝ) := hd_eq
  have hd_mem_ext : d ∈ Set.Icc (γ / 2) (Υ + 1) :=
    ⟨by linarith [hθIcc.1, hdIcc.1, hm_half], by linarith [hθIcc.2, hdIcc.2, hm_one]⟩
  have hd_level : d ∈ intLevelSet (γ / 2) (Υ + 1) ω :=
    mem_intLevelSet_iff.mpr ⟨hd_mem_ext, by rw [hd_val]; exact Real.distInt_intCast b⟩
  obtain ⟨h, hh1, hh2, hd_sorted⟩ :=
    exists_eq_sortedIntLevel_of_mem hk hm (γ := γ / 2) (Υ := Υ + 1) hω hd_level
  refine Set.mem_iUnion₂.mpr ⟨h, Finset.mem_Icc.mpr ⟨hh1, hh2⟩, ?_⟩
  rw [hd_sorted]
  have hsh_d := hshift_ext d hd_mem_ext.1 ω hω
  have h_abs_le := abs_le.mp (show |powerTupleSum θ ω - powerTupleSum d ω| ≤
      (m : ℝ) ^ (-(k : ℤ)) * ρ m by rw [hd_val]; exact h_abs_b)
  have hmono := powerTupleSum_strictMono hk hm hω
  exact ⟨hmono.le_iff_le.mp (by rw [(offsetNeg_spec hk hm hω hsh_d.1 hρ_pos hρ1).2]; linarith),
    hmono.le_iff_le.mp (by rw [(offsetPos_spec hk hm hω hsh_d.2 hρ_pos hρ1).2]; linarith)⟩

private lemma volume_offset_Icc_le {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {γ Υ : ℝ} (hγ : 0 < γ)
    (hshift_ext : ∀ β : ℝ, γ / 2 ≤ β → ∀ ω ∈ orderedNatTuples k m,
      powerTupleSum (β - 1 / Real.log m) ω ≤ powerTupleSum β ω - 1 ∧
      powerTupleSum β ω + 1 ≤ powerTupleSum (β + 1 / Real.log m) ω)
    {ρ : ℕ → ℝ} (hρ_pos : 0 < ρ m) (hρ1 : (m : ℝ) ^ (-(k : ℤ)) * ρ m ≤ 1)
    {ω : Fin k → ℕ} (hω : ω ∈ orderedNatTuples k m) {h : ℕ} (hh1 : 1 ≤ h)
    (hh2 : h ≤ (intLevelSet_finite hk hm (γ := γ / 2) (Υ := Υ + 1) hω).toFinset.card) :
    volume (Set.Icc
      (sortedIntLevel (γ / 2) (Υ + 1) ω h -
        offsetNeg m ω (sortedIntLevel (γ / 2) (Υ + 1) ω h) (ρ m))
      (sortedIntLevel (γ / 2) (Υ + 1) ω h +
        offsetPos m ω (sortedIntLevel (γ / 2) (Υ + 1) ω h) (ρ m))) ≤
      ENNReal.ofReal ((2 * (k : ℝ) / ((3 - Real.exp 1) * Real.log m)) *
        ((m : ℝ) ^ (-(k : ℤ)) * ρ m) * ((1 : ℝ) / (h : ℝ))) := by
  let d := sortedIntLevel (γ / 2) (Υ + 1) ω h
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log m := Real.log_pos hm1
  have h3e_pos : 0 < 3 - Real.exp 1 := by linarith [Real.exp_one_lt_three]
  have hd_mem := sortedIntLevel_mem hk hm (γ := γ / 2) (Υ := Υ + 1) hω hh1 hh2
  have hsh_d := hshift_ext d (mem_intLevelSet_iff.mp hd_mem).1.1 ω hω
  have hpos_den : 0 < ((m : ℝ) ^ (γ / 2) + h - 1) / k := by
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    exact div_pos (by linarith [Real.rpow_pos_of_pos hm_pos (γ / 2)]) hk_pos
  have hrpow_ge : ((m : ℝ) ^ (γ / 2) + h - 1) / k ≤ (m : ℝ) ^ d :=
    (Real.logb_le_iff_le_rpow hm1 hpos_den).mp
      (logb_le_sortedIntLevel hk hm (γ := γ / 2) (Υ := Υ + 1) (half_pos hγ).le hω hh1 hh2)
  have hmd_le : (m : ℝ) ^ (-d) ≤ (k : ℝ) / (h : ℝ) := by
    have hdenom_ge : (h : ℝ) ≤ (m : ℝ) ^ (γ / 2) + h - 1 := by
      linarith [Real.one_le_rpow hm1.le (half_pos hγ).le]
    calc (m : ℝ) ^ (-d) = ((m : ℝ) ^ d)⁻¹ := Real.rpow_neg hm_pos.le d
      _ ≤ (((m : ℝ) ^ (γ / 2) + h - 1) / k)⁻¹ := inv_anti₀ hpos_den hrpow_ge
      _ = (k : ℝ) / ((m : ℝ) ^ (γ / 2) + h - 1) := inv_div _ _
      _ ≤ (k : ℝ) / (h : ℝ) :=
        div_le_div_of_nonneg_left hk_pos.le (by exact_mod_cast hh1) hdenom_ge
  have hrpow_split : (m : ℝ) ^ (-(k : ℝ) - d) * ρ m =
      ((m : ℝ) ^ (-(k : ℤ)) * ρ m) * (m : ℝ) ^ (-d) := by
    rw [show -(k : ℝ) - d = (-(k : ℤ) : ℝ) + (-d) by push_cast; ring, Real.rpow_add hm_pos,
      show (m : ℝ) ^ (-(k : ℤ) : ℝ) = (m : ℝ) ^ (-(k : ℤ)) by
        exact_mod_cast Real.rpow_intCast (m : ℝ) (-(k : ℤ))]; ring
  have hmk_nonneg : 0 ≤ (m : ℝ) ^ (-(k : ℤ)) * ρ m := mul_nonneg (zpow_nonneg hm_pos.le _) hρ_pos.le
  have hden_pos : 0 < (3 - Real.exp 1) * Real.log m := mul_pos h3e_pos hlog_pos
  have hsum_u : offsetPos m ω d (ρ m) + offsetNeg m ω d (ρ m) ≤
      2 * ((m : ℝ) ^ (-(k : ℤ)) * ρ m * (m : ℝ) ^ (-d)) / ((3 - Real.exp 1) * Real.log m) := by
    have hadd := add_le_add (offsetPos_le hk hm hω hsh_d.2 hρ_pos hρ1).2
      (offsetNeg_le hk hm hω hsh_d.1 hρ_pos hρ1).2
    have htwo : (m : ℝ) ^ (-(k : ℝ) - d) * ρ m / ((3 - Real.exp 1) * Real.log m) +
        (m : ℝ) ^ (-(k : ℝ) - d) * ρ m / ((3 - Real.exp 1) * Real.log m) =
        2 * ((m : ℝ) ^ (-(k : ℝ) - d) * ρ m) / ((3 - Real.exp 1) * Real.log m) := by ring
    simpa [hrpow_split, mul_assoc] using hadd.trans_eq htwo
  have hlen_le : offsetPos m ω d (ρ m) + offsetNeg m ω d (ρ m) ≤
      (2 * (k : ℝ) / ((3 - Real.exp 1) * Real.log m)) *
        ((m : ℝ) ^ (-(k : ℤ)) * ρ m) * ((1 : ℝ) / (h : ℝ)) :=
    hsum_u.trans ((by gcongr : 2 * ((m : ℝ) ^ (-(k : ℤ)) * ρ m * (m : ℝ) ^ (-d)) /
      ((3 - Real.exp 1) * Real.log m) ≤
      2 * ((m : ℝ) ^ (-(k : ℤ)) * ρ m * ((k : ℝ) / (h : ℝ))) /
        ((3 - Real.exp 1) * Real.log m)).trans_eq (by ring))
  rw [Real.volume_Icc, show (d + offsetPos m ω d (ρ m)) - (d - offsetNeg m ω d (ρ m)) =
      offsetPos m ω d (ρ m) + offsetNeg m ω d (ρ m) by ring]
  exact ENNReal.ofReal_le_ofReal hlen_le

/-- Measure inequality for $U(\omega)$: for $k \ge 1$ and $0 < \gamma < \Upsilon$, there exist
constants $C \ge 2$ and $B > 0$ (with $B$ depending only on $k$ and $\Upsilon$) such that for
all $m \ge C$, every nonnegative function $\rho : \mathbb{N} \to \mathbb{R}$ with
$m^{-k}\rho(m) \le 1$, and every $\omega \in P(m)$,
$$\mu(U(\omega)) \le B \cdot m^{-k} \rho(m).$$ -/
theorem volume_approxExponentSet_le {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ) (hγΥ : γ < Υ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ m : ℕ, C ≤ m → ∀ ρ : ℕ → ℝ, (∀ n : ℕ, 0 ≤ ρ n) →
        (m : ℝ) ^ (-(k : ℤ)) * ρ m ≤ 1 →
        ∀ ω ∈ orderedNatTuples k m,
          volume (approxExponentSet k m ρ γ Υ ω) ≤
            ENNReal.ofReal (B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m)) := by
  obtain ⟨C₀, hC₀2, hshift_ext⟩ := exists_shift_inv_log_bound hk (half_pos hγ)
  obtain ⟨N_half, hN_half⟩ := exists_nat_gt (Real.exp (2 / γ))
  obtain ⟨N_one, hN_one⟩ := exists_nat_gt (Real.exp 1)
  let C : ℕ := max C₀ (max N_half N_one)
  let K_log : ℝ := 1 / Real.log 2 + Real.log (k + 1) / Real.log 2 + Υ + 1
  let B : ℝ := 2 * (k : ℝ) / (3 - Real.exp 1) * K_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΥ_pos : 0 < Υ := hγ.trans hγΥ
  have h3e_pos : 0 < 3 - Real.exp 1 := by linarith [Real.exp_one_lt_three]
  have hK_pos : 0 < K_log := by
    have hlogk_nonneg : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by norm_cast; omega)
    dsimp [K_log]; linarith [one_div_pos.mpr hlog2_pos, div_nonneg hlogk_nonneg hlog2_pos.le]
  refine ⟨C, le_trans hC₀2 (le_max_left _ _), B, by dsimp [B]; positivity,
    fun m hm ρ hρ hρ1 ω hω ↦ ?_⟩
  have hmC₀ : C₀ ≤ m := (le_max_left _ _).trans hm
  have hm2 : 2 ≤ m := hC₀2.trans hmC₀
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log m := Real.log_pos hm1
  have hm_half : 1 / Real.log m ≤ γ / 2 := by
    have hN : (N_half : ℝ) ≤ m := by
      exact_mod_cast (le_trans (le_max_left _ _) (le_max_right C₀ _)).trans hm
    have h2γ_lt : 2 / γ < Real.log m := (Real.lt_log_iff_exp_lt hm_pos).mpr (hN_half.trans_le hN)
    simpa [one_div_div] using one_div_le_one_div_of_le (div_pos two_pos hγ) h2γ_lt.le
  have hm_one : 1 / Real.log m ≤ 1 := by
    have hN : (N_one : ℝ) ≤ m := by
      exact_mod_cast (le_trans (le_max_right _ _) (le_max_right C₀ _)).trans hm
    have h1_lt : 1 < Real.log m := (Real.lt_log_iff_exp_lt hm_pos).mpr (hN_one.trans_le hN)
    exact (one_div_le_one_div_of_le zero_lt_one h1_lt.le).trans_eq one_div_one
  rcases eq_or_lt_of_le (hρ m) with hρ0 | hρ_pos
  · have hsub : approxExponentSet k m ρ γ Υ ω ⊆ intLevelSet γ Υ ω := fun θ hθ ↦ by
      obtain ⟨hθIcc, hdist⟩ := mem_approxExponentSet_iff.mp hθ
      rw [← hρ0, mul_zero] at hdist
      exact mem_intLevelSet_iff.mpr ⟨hθIcc, le_antisymm hdist (Real.distInt_nonneg _)⟩
    rw [measure_mono_null hsub
      ((intLevelSet_finite hk hm2 (γ := γ) (Υ := Υ) hω).countable.measure_zero volume),
      ← hρ0, mul_zero, mul_zero, ENNReal.ofReal_zero]
  · have hcov := approxExponentSet_subset_iUnion (γ := γ) (Υ := Υ) hk hm2 hγ
      (hshift_ext m hmC₀) hm_half hm_one hρ_pos hρ1 hω
    let g := (intLevelSet_finite hk hm2 (γ := γ / 2) (Υ := Υ + 1) hω).toFinset.card
    have hvol_le : volume (approxExponentSet k m ρ γ Υ ω) ≤
        ∑ h ∈ Finset.Icc 1 g, volume (Set.Icc
          (sortedIntLevel (γ / 2) (Υ + 1) ω h -
            offsetNeg m ω (sortedIntLevel (γ / 2) (Υ + 1) ω h) (ρ m))
          (sortedIntLevel (γ / 2) (Υ + 1) ω h +
            offsetPos m ω (sortedIntLevel (γ / 2) (Υ + 1) ω h) (ρ m))) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    have hofReal_sum :
        ∑ h ∈ Finset.Icc 1 g, ENNReal.ofReal
          ((2 * (k : ℝ) / ((3 - Real.exp 1) * Real.log m)) *
            ((m : ℝ) ^ (-(k : ℤ)) * ρ m) * ((1 : ℝ) / (h : ℝ))) =
        ENNReal.ofReal ((2 * (k : ℝ) / ((3 - Real.exp 1) * Real.log m)) *
          ((m : ℝ) ^ (-(k : ℤ)) * ρ m) * ∑ h ∈ Finset.Icc 1 g, (1 : ℝ) / (h : ℝ)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
      intro h _
      exact mul_nonneg (mul_nonneg (div_nonneg (by positivity)
        (mul_nonneg h3e_pos.le hlog_pos.le))
        (mul_nonneg (zpow_nonneg hm_pos.le _) (hρ m))) (by positivity)
    let N := Nat.ceil ((k : ℝ) * (m : ℝ) ^ (Υ + 1))
    have hg_le_N : g ≤ N := Nat.le_ceil _ |>.trans (Nat.ceil_mono (Nat.cast_le.mp (le_trans
      (intLevelSet_card_le hk hm2 (γ := γ / 2) (Υ := Υ + 1) (by linarith) hω) (Nat.le_ceil _))))
    have hinv_sum_le : (∑ h ∈ Finset.Icc 1 g, (1 : ℝ) / (h : ℝ)) ≤ K_log * Real.log m :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hg_le_N)
        fun _ _ _ ↦ by positivity).trans
        ((sum_inv_Icc_le_one_add_log N).trans (one_add_log_ceil_le k hk hm2 hΥ_pos.le))
    have hpref_nonneg : 0 ≤ (2 * (k : ℝ) / ((3 - Real.exp 1) * Real.log m)) *
        ((m : ℝ) ^ (-(k : ℤ)) * ρ m) :=
      mul_nonneg (div_nonneg (by positivity) (mul_nonneg h3e_pos.le hlog_pos.le))
        (mul_nonneg (zpow_nonneg hm_pos.le _) (hρ m))
    have hreal_bound :
        (2 * (k : ℝ) / ((3 - Real.exp 1) * Real.log m)) * ((m : ℝ) ^ (-(k : ℤ)) * ρ m) *
          (∑ h ∈ Finset.Icc 1 g, (1 : ℝ) / (h : ℝ)) ≤ B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m) :=
      (mul_le_mul_of_nonneg_left hinv_sum_le hpref_nonneg).trans_eq
        (by dsimp [B]; field_simp [hlog_pos.ne', h3e_pos.ne'])
    exact (hvol_le.trans (Finset.sum_le_sum fun h hh ↦
      volume_offset_Icc_le hk hm2 hγ (hshift_ext m hmC₀) hρ_pos hρ1 hω
        (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2)).trans
      (hofReal_sum ▸ ENNReal.ofReal_le_ofReal hreal_bound)

/-- Unconditional measure inequality for $U(\omega)$ dropping $m^{-k}\rho(m) \le 1$: when
$m^{-k}\rho(m) > 1$, $\mu(U(\omega)) \le \Upsilon - \gamma \le \Upsilon m^{-k} \rho(m)$. -/
theorem volume_approxExponentSet_le_uncond {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ)
    (hγΥ : γ < Υ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ m : ℕ, C ≤ m → ∀ ρ : ℕ → ℝ, (∀ n : ℕ, 0 ≤ ρ n) →
        ∀ ω ∈ orderedNatTuples k m,
          volume (approxExponentSet k m ρ γ Υ ω) ≤
            ENNReal.ofReal (B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m)) := by
  obtain ⟨C, hC2, B₀, hB₀, hbound⟩ := volume_approxExponentSet_le hk hγ hγΥ
  let B := max B₀ Υ
  have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  refine ⟨C, hC2, B, hB, fun m hm ρ hρ ω hω ↦ ?_⟩
  by_cases hle : (m : ℝ) ^ (-(k : ℤ)) * ρ m ≤ 1
  · exact (hbound m hm ρ hρ hle ω hω).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) (hρ m))))
  · push Not at hle
    have hvol_le : volume (approxExponentSet k m ρ γ Υ ω) ≤ ENNReal.ofReal (Υ - γ) := by
      simpa [Real.volume_Icc] using measure_mono (μ := volume)
        (fun _ hθ ↦ (mem_approxExponentSet_iff.mp hθ).1)
    have hB_le : Υ - γ ≤ B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m) := by
      calc Υ - γ ≤ B := le_trans (by linarith) (le_max_right B₀ Υ)
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m) := mul_le_mul_of_nonneg_left hle.le hB.le
    exact hvol_le.trans (ENNReal.ofReal_le_ofReal hB_le)

end Papers.arxiv_2503_15789
