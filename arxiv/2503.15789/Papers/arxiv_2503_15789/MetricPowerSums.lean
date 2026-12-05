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

public import Papers.arxiv_2503_15789.MetricPowerEstimates
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Positivity

/-!
# Metric Power-Sum Approximations and Lower Bounds

This module completes the metric theory of $\theta$-power sums in Siddharth Iyer,
*Distribution of $\theta$-powers and their sums* (`arXiv:2503.15789v1`, 2025), establishing the
Borel–Cantelli convergence theorem on $(0, \infty)$, the almost-everywhere polynomial lower bound
on $\| \sum_{j=1}^k a_j^\theta \|$, and the statement of the Duffin–Schaeffer-type open
conjecture.

## Main declarations

* `tupleSupNorm`, `tupleSupNorm_cast_eq_piNorm`: sup norm $\|a\|_\infty = \max_j a_j$ on
  $\mathbb{N}^k$ and its identification with the product $\ell^\infty$ norm on $\mathbb{R}^k$.
* `levelApproxSet`, `volume_levelApproxSet_le`: the level sets $V(m) = \bigcup_{\omega \in P(m)}
  U(\omega)$ and the bound $\mu(V(m)) \le B m^{-1} \rho(m)$.
* `infApproxSet`, `infApproxSet_eq_limsup`, `mem_infApproxSet_iff_exists_strictMono`,
  `volume_infApproxSet_eq_zero`: the limit superior set $W = \bigcap_n \bigcup_{m \ge n} V(m)$
  and $\mu(W) = 0$ via the first Borel–Cantelli lemma.
* `powerSumApproxSolutions`, `ae_finite_powerSumApproxSolutions`,
  `volume_infinite_powerSumApproxSolutions_eq_zero`, `ae_finite_powerSumApproxSolutions_int`:
  finiteness of solutions to
  $|\sum_{j=1}^k a_j^\theta - b| \le \|a\|_\infty^{-k} \rho(\|a\|_\infty)$
  for almost every $\theta > 0$ when $\sum_{m=1}^\infty \rho(m)/m < \infty$.
* `ae_forall_eps_exists_lower_bound_powerSum`: metric lower bound
  $\|\sum_{j=1}^k a_j^\theta\| \ge C_{\theta, \varepsilon} n^{-k - \varepsilon}$ for almost all
  $\theta > 0$ and all $\varepsilon > 0$.
* `PowerSumDuffinSchaefferConjecture`: the open divergence-case conjecture.

## Source correspondence

`main.tex` (`arXiv:2503.15789v1`):

* Section 5 (lines 917–941): `levelApproxSet`, `volume_levelApproxSet_le`, `infApproxSet`,
  `infApproxSet_eq_limsup`, `mem_infApproxSet_iff_exists_strictMono`,
  `volume_infApproxSet_eq_zero`.
* Section 1, Theorem `\ref{almost}` (lines 342–349): `powerSumApproxSolutions`,
  `ae_finite_powerSumApproxSolutions`, `volume_infinite_powerSumApproxSolutions_eq_zero`,
  `ae_finite_powerSumApproxSolutions_int`.
* Section 1 (lines 338–341): `ae_forall_eps_exists_lower_bound_powerSum`.
* Section 1, Conjecture (lines 363–370): `PowerSumDuffinSchaefferConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15789

open MeasureTheory

/-! ### Tuple supremum norm and sorting -/

/-- The supremum norm $\|a\|_\infty = \max_{1 \le j \le k} a_j$ of a tuple $a : \mathrm{Fin}\, k
\to \mathbb{N}$. -/
@[expose] def tupleSupNorm {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  Finset.univ.sup a

/-- Definitional equality for `tupleSupNorm`. -/
theorem tupleSupNorm_def {k : ℕ} (a : Fin k → ℕ) :
    tupleSupNorm a = Finset.univ.sup a := rfl

/-- Coordinatewise upper bound $a_j \le \|a\|_\infty$. -/
theorem le_tupleSupNorm {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    a j ≤ tupleSupNorm a :=
  Finset.le_sup (Finset.mem_univ j)

/-- Characterization of $\|a\|_\infty \le m$ as a coordinatewise upper bound. -/
theorem tupleSupNorm_le_iff {k : ℕ} {a : Fin k → ℕ} {m : ℕ} :
    tupleSupNorm a ≤ m ↔ ∀ j : Fin k, a j ≤ m := by
  simp [tupleSupNorm_def]

/-- Positivity $\|a\|_\infty \ge 1$ for $k \ge 1$ and positive entries $a_j \ge 1$. -/
theorem one_le_tupleSupNorm {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j : Fin k, 1 ≤ a j) : 1 ≤ tupleSupNorm a :=
  (ha ⟨0, hk⟩).trans (le_tupleSupNorm a ⟨0, hk⟩)

/-- Identification of `(tupleSupNorm a : ℝ)` with the product $\ell^\infty$ norm on
$\mathrm{Fin}\, k \to \mathbb{R}$. -/
theorem tupleSupNorm_cast_eq_piNorm {k : ℕ} (a : Fin k → ℕ) :
    (tupleSupNorm a : ℝ) = ‖fun j : Fin k ↦ (a j : ℝ)‖ := by
  rw [Pi.norm_def, tupleSupNorm_def]
  have hnn : (Finset.univ.sup fun j : Fin k ↦ ‖(a j : ℝ)‖₊) =
      ((Finset.univ.sup a : ℕ) : NNReal) := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_natCast, NNReal.coe_natCast]
      exact Nat.cast_le.mpr (Finset.le_sup (f := a) (Finset.mem_univ j))
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne a
        rw [hj, ← NNReal.coe_le_coe, NNReal.coe_natCast]
        have hle := NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun i : Fin k ↦ ‖(a i : ℝ)‖₊) (Finset.mem_univ j))
        simpa using hle
  rw [hnn, NNReal.coe_natCast]

private lemma orderedNatTuples_comp_sort {k : ℕ} {a : Fin k → ℕ}
    (ha : ∀ j : Fin k, 1 ≤ a j) :
    a ∘ Tuple.sort a ∈ orderedNatTuples k (tupleSupNorm a) := by
  refine mem_orderedNatTuples_iff.mpr ⟨fun i ↦ ⟨ha _, le_tupleSupNorm a _⟩,
    Tuple.monotone_sort a, fun hk ↦ ?_⟩
  let i₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  refine le_antisymm (le_tupleSupNorm a _) (tupleSupNorm_le_iff.mpr fun j ↦ ?_)
  have hj : (Tuple.sort a).symm j ≤ i₀ :=
    Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort a).symm j).isLt)
  simpa using Tuple.monotone_sort a hj

private lemma powerTupleSum_comp_sort {k : ℕ} (θ : ℝ) (a : Fin k → ℕ) :
    powerTupleSum θ (a ∘ Tuple.sort a) = ∑ j : Fin k, (a j : ℝ) ^ θ := by
  rw [powerTupleSum_def]
  exact Fintype.sum_equiv (Tuple.sort a) _ (fun j ↦ (a j : ℝ) ^ θ) fun _ ↦ rfl

/-! ### Level approximation sets and Borel–Cantelli measure zero -/

/-- The level-$m$ approximation set $V(m) = \bigcup_{\omega \in P(m)} U(\omega) \subseteq
[\gamma, \Upsilon]$. -/
@[expose] def levelApproxSet (k m : ℕ) (ρ : ℕ → ℝ) (γ Υ : ℝ) : Set ℝ :=
  ⋃ ω ∈ orderedNatTuples k m, approxExponentSet k m ρ γ Υ ω

/-- Definitional equality for `levelApproxSet`. -/
theorem levelApproxSet_def (k m : ℕ) (ρ : ℕ → ℝ) (γ Υ : ℝ) :
    levelApproxSet k m ρ γ Υ =
      ⋃ ω ∈ orderedNatTuples k m, approxExponentSet k m ρ γ Υ ω := rfl

/-- Membership characterization for `levelApproxSet`. -/
@[simp, grind =]
theorem mem_levelApproxSet_iff {k m : ℕ} {ρ : ℕ → ℝ} {γ Υ θ : ℝ} :
    θ ∈ levelApproxSet k m ρ γ Υ ↔
      ∃ ω ∈ orderedNatTuples k m, θ ∈ approxExponentSet k m ρ γ Υ ω := by
  simp only [levelApproxSet_def, Set.mem_iUnion, exists_prop]

/-- Lebesgue measure bound $\mu(V(m)) \le B \cdot m^{-1} \cdot \rho(m)$ for $m$ sufficiently
large. -/
theorem volume_levelApproxSet_le {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ)
    (hγΥ : γ < Υ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ m : ℕ, C ≤ m → ∀ ρ : ℕ → ℝ, (∀ n : ℕ, 0 ≤ ρ n) →
        volume (levelApproxSet k m ρ γ Υ) ≤ ENNReal.ofReal (B * (m : ℝ)⁻¹ * ρ m) := by
  obtain ⟨C, hC2, B, hB, hbound⟩ := volume_approxExponentSet_le_uncond hk hγ hγΥ
  refine ⟨C, hC2, B, hB, fun m hm ρ hρ ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by
    have : 2 ≤ m := hC2.trans hm
    positivity
  have hc_nonneg : 0 ≤ B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m) :=
    mul_nonneg hB.le (mul_nonneg (zpow_nonneg hm_pos.le _) (hρ m))
  have hsum_le : volume (levelApproxSet k m ρ γ Υ) ≤
      ∑ _ω ∈ orderedNatTuples k m, ENNReal.ofReal (B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m)) := by
    rw [levelApproxSet_def]
    exact (measure_biUnion_finset_le (orderedNatTuples k m)
      (approxExponentSet k m ρ γ Υ)).trans (Finset.sum_le_sum fun ω hω ↦ hbound m hm ρ hρ ω hω)
  have hcard_le : ((orderedNatTuples k m).card : ℝ) ≤ (m : ℝ) ^ (k - 1) := by
    exact_mod_cast card_orderedNatTuples_le (m := m) hk
  have hrpow_inv : (m : ℝ) ^ (k - 1) * (m : ℝ) ^ (-(k : ℤ)) = (m : ℝ)⁻¹ := by
    rw [← zpow_natCast (m : ℝ) (k - 1), ← zpow_add₀ hm_pos.ne', Nat.cast_sub hk, Nat.cast_one,
      show (k : ℤ) - 1 + -(k : ℤ) = -1 by ring, zpow_neg_one]
  have hreal_le : ((orderedNatTuples k m).card : ℝ) * (B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m)) ≤
      B * (m : ℝ)⁻¹ * ρ m := by
    calc ((orderedNatTuples k m).card : ℝ) * (B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m))
        ≤ (m : ℝ) ^ (k - 1) * (B * ((m : ℝ) ^ (-(k : ℤ)) * ρ m)) :=
          mul_le_mul_of_nonneg_right hcard_le hc_nonneg
      _ = B * ((m : ℝ) ^ (k - 1) * (m : ℝ) ^ (-(k : ℤ))) * ρ m := by ring
      _ = B * (m : ℝ)⁻¹ * ρ m := by rw [hrpow_inv]
  refine hsum_le.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hc_nonneg, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- The limit superior approximation set $W = \bigcap_{n=0}^\infty \bigcup_{m=n}^\infty V(m)$. -/
@[expose] def infApproxSet (k : ℕ) (ρ : ℕ → ℝ) (γ Υ : ℝ) : Set ℝ :=
  ⋂ n : ℕ, ⋃ (m : ℕ) (_ : n ≤ m), levelApproxSet k m ρ γ Υ

/-- Definitional equality for `infApproxSet`. -/
theorem infApproxSet_def (k : ℕ) (ρ : ℕ → ℝ) (γ Υ : ℝ) :
    infApproxSet k ρ γ Υ =
      ⋂ n : ℕ, ⋃ (m : ℕ) (_ : n ≤ m), levelApproxSet k m ρ γ Υ := rfl

/-- Membership characterization for `infApproxSet`. -/
theorem mem_infApproxSet_iff {k : ℕ} {ρ : ℕ → ℝ} {γ Υ θ : ℝ} :
    θ ∈ infApproxSet k ρ γ Υ ↔ ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ θ ∈ levelApproxSet k m ρ γ Υ := by
  simp only [infApproxSet_def, Set.mem_iInter, Set.mem_iUnion, exists_prop]

/-- Identification of `infApproxSet` with the filter limit superior of `levelApproxSet`. -/
theorem infApproxSet_eq_limsup (k : ℕ) (ρ : ℕ → ℝ) (γ Υ : ℝ) :
    infApproxSet k ρ γ Υ = Filter.limsup (fun m ↦ levelApproxSet k m ρ γ Υ) Filter.atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, infApproxSet_def]

/-- Sequential characterization of `infApproxSet` via a strictly increasing sequence
$m_0 < m_1 < \dots$ and witnesses $\omega_j \in P(m_j)$. -/
theorem mem_infApproxSet_iff_exists_strictMono {k : ℕ} {ρ : ℕ → ℝ} {γ Υ θ : ℝ} :
    θ ∈ infApproxSet k ρ γ Υ ↔
      θ ∈ Set.Icc γ Υ ∧ ∃ m : ℕ → ℕ, StrictMono m ∧
        ∀ j : ℕ, ∃ ω ∈ orderedNatTuples k (m j),
          Real.distInt (powerTupleSum θ ω) ≤ (m j : ℝ) ^ (-(k : ℤ)) * ρ (m j) := by
  constructor
  · intro hθ
    have hmem := mem_infApproxSet_iff.mp hθ
    obtain ⟨m₀, _, hm₀⟩ := hmem 0
    obtain ⟨ω₀, _, hω₀⟩ := mem_levelApproxSet_iff.mp hm₀
    refine ⟨(mem_approxExponentSet_iff.mp hω₀).1, ?_⟩
    choose next hnext using hmem
    let m : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
    have hstep : ∀ j : ℕ, m j < m (j + 1) := fun j ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (m j)) (hnext (m j + 1)).1
    refine ⟨m, strictMono_nat_of_lt_succ hstep, fun j ↦ ?_⟩
    have hmem_j : θ ∈ levelApproxSet k (m j) ρ γ Υ := by
      cases j with
      | zero => exact (hnext 0).2
      | succ j => exact (hnext (m j + 1)).2
    obtain ⟨ω, hω_ord, hω_app⟩ := mem_levelApproxSet_iff.mp hmem_j
    exact ⟨ω, hω_ord, (mem_approxExponentSet_iff.mp hω_app).2⟩
  · rintro ⟨hθIcc, m, hm_mono, hm_prop⟩
    refine mem_infApproxSet_iff.mpr fun n ↦ ?_
    obtain ⟨ω, hω_ord, hω_dist⟩ := hm_prop n
    exact ⟨m n, hm_mono.id_le n,
      mem_levelApproxSet_iff.mpr ⟨ω, hω_ord, mem_approxExponentSet_iff.mpr ⟨hθIcc, hω_dist⟩⟩⟩

/-- By the Borel–Cantelli lemma, $\mu(W) = 0$ whenever $\sum_{m=1}^\infty \rho(m)/m < \infty$. -/
theorem volume_infApproxSet_eq_zero {k : ℕ} (hk : 1 ≤ k) {γ Υ : ℝ} (hγ : 0 < γ) (hγΥ : γ < Υ)
    {ρ : ℕ → ℝ} (hρ_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ ρ m)
    (hρ_sum : Summable (fun m : ℕ ↦ ρ (m + 1) / ((m + 1 : ℕ) : ℝ))) :
    volume (infApproxSet k ρ γ Υ) = 0 := by
  let ρ' : ℕ → ℝ := fun m ↦ if m = 0 then 0 else ρ m
  have hρ'_nonneg : ∀ n : ℕ, 0 ≤ ρ' n := fun n ↦ by
    by_cases hn : n = 0
    · simp [ρ', hn]
    · simp [ρ', hn, hρ_nonneg n (Nat.one_le_iff_ne_zero.mpr hn)]
  have hsub : infApproxSet k ρ γ Υ ⊆ infApproxSet k ρ' γ Υ := fun θ hθ ↦ by
    refine mem_infApproxSet_iff.mpr fun n ↦ ?_
    obtain ⟨m, hm_ge, hm_mem⟩ := mem_infApproxSet_iff.mp hθ (max n 1)
    have hm1 : 1 ≤ m := (le_max_right n 1).trans hm_ge
    have hm0 : m ≠ 0 := by omega
    obtain ⟨ω, hω_ord, hω_app⟩ := mem_levelApproxSet_iff.mp hm_mem
    refine ⟨m, (le_max_left n 1).trans hm_ge, mem_levelApproxSet_iff.mpr ⟨ω, hω_ord, ?_⟩⟩
    simpa [ρ', hm0] using hω_app
  refine measure_mono_null hsub ?_
  rw [infApproxSet_eq_limsup]
  refine measure_limsup_atTop_eq_zero ?_
  obtain ⟨C, hC2, B, hB, hbound⟩ := volume_levelApproxSet_le hk hγ hγΥ
  let f : ℕ → ℝ := fun m ↦ if m < C then Υ - γ else B * (m : ℝ)⁻¹ * ρ' m
  have hvol_le : ∀ m : ℕ, volume (levelApproxSet k m ρ' γ Υ) ≤ ENNReal.ofReal (f m) := fun m ↦ by
    by_cases hm : m < C
    · have hIcc : levelApproxSet k m ρ' γ Υ ⊆ Set.Icc γ Υ := fun θ hθ ↦ by
        obtain ⟨ω, _, hω_app⟩ := mem_levelApproxSet_iff.mp hθ
        exact (mem_approxExponentSet_iff.mp hω_app).1
      simpa [f, hm, Real.volume_Icc] using measure_mono (μ := volume) hIcc
    · have hCm : C ≤ m := Nat.le_of_not_lt hm
      simpa [f, hm] using hbound m hCm ρ' hρ'_nonneg
  have hf_sum : Summable f := by
    refine (summable_nat_add_iff C).mp ?_
    have hshift : (fun m : ℕ ↦ f (m + C)) =
        fun m : ℕ ↦ B * (ρ (m + (C - 1) + 1) / (((m + (C - 1) + 1 : ℕ) : ℝ))) := by
      ext m
      have hm_eq : m + C = m + (C - 1) + 1 := by omega
      dsimp [f, ρ']
      split_ifs <;> try omega
      rw [hm_eq]
      ring
    rw [hshift]
    exact ((summable_nat_add_iff (C - 1)).mpr hρ_sum).mul_left B
  exact lt_top_iff_ne_top.mp
    (lt_of_le_of_lt (_root_.tsum_le_tsum hvol_le) hf_sum.tsum_ofReal_lt_top)

/-! ### Solution sets, Borel–Cantelli finiteness, and metric lower bound -/

/-- The set of positive integer solutions $((a_1, \dots, a_k), b) \in \mathbb{N}^{k+1}$ to
$\left|\sum_{j=1}^k a_j^\theta - b\right| \le \|a\|_\infty^{-k} \rho(\|a\|_\infty)$. -/
@[expose] def powerSumApproxSolutions (k : ℕ) (ρ : ℕ → ℝ) (θ : ℝ) :
    Set ((Fin k → ℕ) × ℕ) :=
  {p | (∀ j : Fin k, 1 ≤ p.1 j) ∧ 1 ≤ p.2 ∧
    |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
      ρ (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k}

/-- Definitional equality for `powerSumApproxSolutions`. -/
theorem powerSumApproxSolutions_def (k : ℕ) (ρ : ℕ → ℝ) (θ : ℝ) :
    powerSumApproxSolutions k ρ θ =
      {p | (∀ j : Fin k, 1 ≤ p.1 j) ∧ 1 ≤ p.2 ∧
        |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
          ρ (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k} := rfl

/-- Membership characterization for `powerSumApproxSolutions`. -/
@[simp, grind =]
theorem mem_powerSumApproxSolutions_iff {k : ℕ} {ρ : ℕ → ℝ} {θ : ℝ}
    {p : (Fin k → ℕ) × ℕ} :
    p ∈ powerSumApproxSolutions k ρ θ ↔
      (∀ j : Fin k, 1 ≤ p.1 j) ∧ 1 ≤ p.2 ∧
        |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
          ρ (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k := Iff.rfl

private lemma infinite_int_solutions_mem_infApproxSet {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → ℝ}
    {γ Υ θ : ℝ} (hθ : θ ∈ Set.Icc γ Υ)
    (hinf : {p : (Fin k → ℕ) × ℤ | (∀ j : Fin k, 1 ≤ p.1 j) ∧
      |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
        ρ (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k}.Infinite) :
    θ ∈ infApproxSet k ρ γ Υ := by
  let S : Set ((Fin k → ℕ) × ℤ) :=
    {p | (∀ j : Fin k, 1 ≤ p.1 j) ∧
      |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
        ρ (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k}
  refine mem_infApproxSet_iff.mpr fun N ↦ ?_
  have hex : ∃ p ∈ S, N ≤ tupleSupNorm p.1 := by
    by_contra hno
    push Not at hno
    let A : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 0 N
    let B (a : Fin k → ℕ) : Finset ℤ :=
      let s := ∑ j : Fin k, (a j : ℝ) ^ θ
      let R := ρ (tupleSupNorm a) / (tupleSupNorm a : ℝ) ^ k
      Finset.Icc ⌈s - R⌉ ⌊s + R⌋
    have hsub : S ⊆ ⋃ a ∈ A, (fun b : ℤ ↦ (a, b)) '' (B a : Set ℤ) := fun p hp ↦ by
      have hpN : tupleSupNorm p.1 ≤ N := (hno p hp).le
      refine Set.mem_iUnion₂.mpr ⟨p.1, Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, (le_tupleSupNorm p.1 j).trans hpN⟩, p.2, ?_, rfl⟩
      have habs := abs_le.mp hp.2
      exact Finset.mem_Icc.mpr
        ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    have hfin : S.Finite :=
      ((Finset.finite_toSet A).biUnion fun a _ ↦
        (Finset.finite_toSet (B a)).image _).subset hsub
    exact hinf hfin
  obtain ⟨⟨a, b⟩, ⟨ha, hbound⟩, hm_ge⟩ := hex
  let m := tupleSupNorm a
  have hm1 : 1 ≤ m := one_le_tupleSupNorm hk ha
  have hm_pos : (0 : ℝ) < m := by positivity
  refine ⟨m, hm_ge, mem_levelApproxSet_iff.mpr
    ⟨a ∘ Tuple.sort a, orderedNatTuples_comp_sort ha,
      mem_approxExponentSet_iff.mpr ⟨hθ, ?_⟩⟩⟩
  rw [powerTupleSum_comp_sort]
  refine (Real.distInt_le_abs_sub_int _ b).trans (hbound.trans_eq ?_)
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div]

/-- Stronger integer-target form of the Borel–Cantelli finiteness theorem: allowing
$b \in \mathbb{Z}$, for almost every $\theta > 0$ there are only finitely many solutions when
$\sum_{m=1}^\infty \rho(m)/m < \infty$. -/
theorem ae_finite_powerSumApproxSolutions_int {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → ℝ}
    (hρ_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ ρ m)
    (hρ_sum : Summable (fun m : ℕ ↦ ρ (m + 1) / ((m + 1 : ℕ) : ℝ))) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      {p : (Fin k → ℕ) × ℤ | (∀ j : Fin k, 1 ≤ p.1 j) ∧
        |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
          ρ (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k}.Finite := by
  let E : Set ℝ := {θ : ℝ | 0 < θ ∧
    {p : (Fin k → ℕ) × ℤ | (∀ j : Fin k, 1 ≤ p.1 j) ∧
      |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
        ρ (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k}.Infinite}
  let γ (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
  let Υ (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ by positivity
  have hγΥ : ∀ n : ℕ, γ n < Υ n := fun n ↦ by
    have h1 : γ n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1)) (by positivity)
    have h2 : (2 : ℝ) ≤ Υ n := by dsimp [Υ]; exact_mod_cast (by omega : 2 ≤ n + 2)
    linarith
  have hE_sub : E ⊆ ⋃ n : ℕ, infApproxSet k ρ (γ n) (Υ n) := fun θ ⟨hθ_pos, hθ_inf⟩ ↦ by
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hθ_pos
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt θ
    let n := max n₁ n₂
    have hθ_low : γ n ≤ θ := by
      refine le_trans ?_ hn₁.le
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_left n₁ n₂))
    have hθ_high : θ ≤ Υ n := by
      have : (n₂ : ℝ) ≤ Υ n := by
        dsimp [Υ]
        exact_mod_cast (show n₂ ≤ max n₁ n₂ + 2 by omega)
      linarith
    exact Set.mem_iUnion.mpr
      ⟨n, infinite_int_solutions_mem_infApproxSet hk ⟨hθ_low, hθ_high⟩ hθ_inf⟩
  have hE_null : volume E = 0 :=
    measure_mono_null hE_sub (measure_iUnion_null fun n ↦
      volume_infApproxSet_eq_zero hk (hγ_pos n) (hγΥ n) hρ_nonneg hρ_sum)
  rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
  convert hE_null using 2
  ext θ
  simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.Infinite]
  tauto

/-- For $k \ge 1$ and $\rho \ge 0$ with $\sum_{m=1}^\infty \rho(m)/m < \infty$, the set of
solutions in $\mathbb{N}^{k+1}$ to
$|\sum_{j=1}^k a_j^\theta - b| \le \|a\|_\infty^{-k} \rho(\|a\|_\infty)$ is finite for almost
every $\theta > 0$. -/
theorem ae_finite_powerSumApproxSolutions {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → ℝ}
    (hρ_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ ρ m)
    (hρ_sum : Summable (fun m : ℕ ↦ ρ (m + 1) / ((m + 1 : ℕ) : ℝ))) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))), (powerSumApproxSolutions k ρ θ).Finite := by
  filter_upwards [ae_finite_powerSumApproxSolutions_int hk hρ_nonneg hρ_sum] with θ hfin
  let f : (Fin k → ℕ) × ℕ → (Fin k → ℕ) × ℤ := fun p ↦ (p.1, (p.2 : ℤ))
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    rcases p with ⟨a₁, b₁⟩
    rcases q with ⟨a₂, b₂⟩
    simp only [f, Prod.mk.injEq, Nat.cast_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  refine hfin.preimage hf_inj.injOn |>.subset fun p hp ↦ ?_
  obtain ⟨h1, _, h3⟩ := mem_powerSumApproxSolutions_iff.mp hp
  exact ⟨h1, h3⟩

/-- Equivalent Lebesgue measure-zero formulation of finiteness of `powerSumApproxSolutions`. -/
theorem volume_infinite_powerSumApproxSolutions_eq_zero {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → ℝ}
    (hρ_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ ρ m)
    (hρ_sum : Summable (fun m : ℕ ↦ ρ (m + 1) / ((m + 1 : ℕ) : ℝ))) :
    volume {θ : ℝ | 0 < θ ∧ (powerSumApproxSolutions k ρ θ).Infinite} = 0 := by
  have hae := ae_finite_powerSumApproxSolutions hk hρ_nonneg hρ_sum
  rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet] at hae
  convert hae using 2
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, Set.Infinite]
  tauto

/-- Metric lower bound: for almost every $\theta > 0$ and every $\varepsilon > 0$, there exists
$C_{\theta, \varepsilon} > 0$ such that $\|\sum_{j=1}^k a_j^\theta\| \ge
C_{\theta, \varepsilon} n^{-k - \varepsilon}$ whenever $1 \le a_j \le n$ and the sum is not
an integer. -/
theorem ae_forall_eps_exists_lower_bound_powerSum {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ ε : ℝ, 0 < ε → ∃ C > 0,
        ∀ (n : ℕ) (a : Fin k → ℕ), 1 ≤ n → (∀ j : Fin k, 1 ≤ a j ∧ a j ≤ n) →
          Real.distInt (∑ j : Fin k, (a j : ℝ) ^ θ) ≠ 0 →
            C * (n : ℝ) ^ (-(k : ℝ) - ε) ≤ Real.distInt (∑ j : Fin k, (a j : ℝ) ^ θ) := by
  let ρ (r m : ℕ) : ℝ := (m : ℝ) ^ (-(1 : ℝ) / ((r + 1 : ℕ) : ℝ))
  have hρ_nonneg : ∀ r m : ℕ, 1 ≤ m → 0 ≤ ρ r m := fun r m _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hρ_sum : ∀ r : ℕ, Summable (fun m : ℕ ↦ ρ r (m + 1) / ((m + 1 : ℕ) : ℝ)) := fun r ↦ by
    let p : ℝ := 1 + 1 / ((r + 1 : ℕ) : ℝ)
    have hp : 1 < p := lt_add_of_pos_right 1 (by positivity)
    have hsumm : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ p)⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
    have heq : (fun m : ℕ ↦ ρ r (m + 1) / ((m + 1 : ℕ) : ℝ)) =
        fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
      ext m
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_neg hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one,
        ← Real.rpow_add hm_pos]
      congr 1
      dsimp [p]
      ring
    rwa [heq]
  have hae_all : ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ r : ℕ,
      {p : (Fin k → ℕ) × ℤ | (∀ j : Fin k, 1 ≤ p.1 j) ∧
        |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
          ρ r (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k}.Finite :=
    ae_all_iff.mpr fun r ↦ ae_finite_powerSumApproxSolutions_int hk (hρ_nonneg r) (hρ_sum r)
  filter_upwards [hae_all] with θ hθ ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  have hfin := hθ r
  let F : Finset (Fin k → ℕ) :=
    (hfin.toFinset.image Prod.fst).filter fun a ↦ Real.distInt (∑ j : Fin k, (a j : ℝ) ^ θ) ≠ 0
  let vals : Finset ℝ := insert 1 (F.image fun a ↦ Real.distInt (∑ j : Fin k, (a j : ℝ) ^ θ))
  let C : ℝ := vals.min' (Finset.insert_nonempty _ _)
  have hC_pos : 0 < C := by
    refine (Finset.lt_min'_iff vals _).mpr fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hyF
    · exact zero_lt_one
    · obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp hyF
      have hne : Real.distInt (∑ j : Fin k, (a j : ℝ) ^ θ) ≠ 0 := (Finset.mem_filter.mp haF).2
      exact lt_of_le_of_ne (Real.distInt_nonneg _) hne.symm
  have hC_le_one : C ≤ 1 := Finset.min'_le vals 1 (Finset.mem_insert_self _ _)
  refine ⟨C, hC_pos, fun n a hn ha hnonzero ↦ ?_⟩
  let s : ℝ := ∑ j : Fin k, (a j : ℝ) ^ θ
  let b : ℤ := round s
  have hdist_eq : Real.distInt s = |s - (b : ℝ)| := Real.distInt_def s
  by_cases hmem : (a, b) ∈
      ({p : (Fin k → ℕ) × ℤ | (∀ j : Fin k, 1 ≤ p.1 j) ∧
        |(∑ j : Fin k, (p.1 j : ℝ) ^ θ) - (p.2 : ℝ)| ≤
          ρ r (tupleSupNorm p.1) / (tupleSupNorm p.1 : ℝ) ^ k} :
        Set ((Fin k → ℕ) × ℤ))
  · have haF : a ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), hfin.mem_toFinset.mpr hmem, rfl⟩, hnonzero⟩
    have hC_le_dist : C ≤ Real.distInt s := Finset.min'_le vals _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, haF, rfl⟩))
    have hpow_le_one : (n : ℝ) ^ (-(k : ℝ) - ε) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc C * (n : ℝ) ^ (-(k : ℝ) - ε) ≤ C * 1 :=
          mul_le_mul_of_nonneg_left hpow_le_one hC_pos.le
      _ = C := mul_one C
      _ ≤ Real.distInt s := hC_le_dist
  · have ha1 : ∀ j : Fin k, 1 ≤ a j := fun j ↦ (ha j).1
    have hlt : ρ r (tupleSupNorm a) / (tupleSupNorm a : ℝ) ^ k < |s - (b : ℝ)| := by
      by_contra hle
      push Not at hle
      exact hmem ⟨ha1, hle⟩
    let m : ℕ := tupleSupNorm a
    have hm_pos : (0 : ℝ) < m := by
      have hm1 : 1 ≤ m := one_le_tupleSupNorm hk ha1
      positivity
    have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm_le_nR : (m : ℝ) ≤ n := by exact_mod_cast tupleSupNorm_le_iff.mpr fun j ↦ (ha j).2
    have hexp_le : -(k : ℝ) - ε ≤ -(k : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hexp_nonpos : -(k : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) ≤ 0 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hdiv_nonneg : 0 ≤ 1 / ((r + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hrpow_eq : (m : ℝ) ^ (-(k : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) = ρ r m / (m : ℝ) ^ k := by
      dsimp [ρ]
      rw [div_eq_mul_inv _ ((m : ℝ) ^ k), ← Real.rpow_natCast (m : ℝ) k,
        ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
      congr 1
      ring
    have hpow_le : (n : ℝ) ^ (-(k : ℝ) - ε) ≤ ρ r m / (m : ℝ) ^ k := by
      calc (n : ℝ) ^ (-(k : ℝ) - ε)
          ≤ (n : ℝ) ^ (-(k : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1_le_n hexp_le
        _ ≤ (m : ℝ) ^ (-(k : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hm_pos hm_le_nR hexp_nonpos
        _ = ρ r m / (m : ℝ) ^ k := hrpow_eq
    have hn_pow_nonneg : 0 ≤ (n : ℝ) ^ (-(k : ℝ) - ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc C * (n : ℝ) ^ (-(k : ℝ) - ε) ≤ 1 * (n : ℝ) ^ (-(k : ℝ) - ε) :=
          mul_le_mul_of_nonneg_right hC_le_one hn_pow_nonneg
      _ = (n : ℝ) ^ (-(k : ℝ) - ε) := one_mul _
      _ ≤ ρ r m / (m : ℝ) ^ k := hpow_le
      _ ≤ |s - (b : ℝ)| := hlt.le
      _ = Real.distInt s := hdist_eq.symm

/-! ### Open conjecture: Duffin–Schaeffer analogue for power sums -/

/-- The Duffin–Schaeffer-type open conjecture for $\theta$-power sums: for every $k \ge 1$ and
every nonnegative $\rho : \mathbb{N} \to \mathbb{R}$ with $\sum_{m=1}^\infty \rho(m)/m = \infty$,
the inequality $|\sum_{j=1}^k a_j^\theta - b| \le \|a\|_\infty^{-k} \rho(\|a\|_\infty)$ has
infinitely many solutions $((a_1, \dots, a_k), b) \in \mathbb{N}^{k+1}$ for almost all
$\theta > 0$. -/
@[expose] def PowerSumDuffinSchaefferConjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (ρ : ℕ → ℝ), (∀ m : ℕ, 1 ≤ m → 0 ≤ ρ m) →
    ¬ Summable (fun m : ℕ ↦ ρ (m + 1) / ((m + 1 : ℕ) : ℝ)) →
      ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))), (powerSumApproxSolutions k ρ θ).Infinite

/-- Definitional equality for `PowerSumDuffinSchaefferConjecture`. -/
theorem PowerSumDuffinSchaefferConjecture_def :
    PowerSumDuffinSchaefferConjecture =
      (∀ (k : ℕ), 1 ≤ k → ∀ (ρ : ℕ → ℝ), (∀ m : ℕ, 1 ≤ m → 0 ≤ ρ m) →
        ¬ Summable (fun m : ℕ ↦ ρ (m + 1) / ((m + 1 : ℕ) : ℝ)) →
          ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            (powerSumApproxSolutions k ρ θ).Infinite) := rfl

end Papers.arxiv_2503_15789
