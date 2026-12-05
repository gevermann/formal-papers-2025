module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Chicano, Zakaria Abdelmoiz Dahi,
   Gabriel Luque, "The Quantum Approximate Optimization Algorithm Can Require Exponential Time
   to Optimize Linear Functions", arXiv:2505.06404, https://arxiv.org/abs/2505.06404, DOI:
   https://doi.org/10.1145/3712255.3734319. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2505_06404.Qaoa

import CslibFrontier.Foundations.Data.Fin.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.ENNReal.Operations
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Order.Compact

/-!
# Exponential Runtime of Fixed-Depth QAOA (Theorem 1)

Formalizes Theorem 1 (`thm:exponential-qaoa-fixed-p`, `main.tex:298-325`) of Chicano, Dahi, and
Luque (`arXiv:2505.06404`), together with a formalization note and counterexample clarifying the
oracle-optimal quantifier order for incommensurable real coefficient vectors.

For a coefficient vector `a : Fin m → ℝ` and `k : ℕ`, `repeatCoeffs a k : Fin (k * m) → ℝ`
concatenates `k` copies of `a` (`a^k` in `main.tex:303`), and we prove Eq. (`main.tex:315`):
`qaoaOptProb (repeatCoeffs a k) γ β = (qaoaOptProb a γ β) ^ k`.

For fixed parameters `(γ, β)` with `0 < Pr_opt(a, γ, β) < 1`, the expected number of samples
satisfies Eq. (`eqn:runtime`, `main.tex:322`) literally for all real vectors `a`. For the
*oracle-optimal* runtime `inf_{γ, β} Pr_opt(a^k, γ, β)⁻¹`, however, a pointwise hypothesis
`∀ γ β, Pr_opt(a, γ, β) < 1` on arbitrary positive real vectors is insufficient: for `p = 1` and
`a = ![1, √2]`, we prove `∀ γ β, Pr_opt(a, γ, β) < 1`, yet `sup_{γ, β} Pr_opt(a^k, γ, β) = 1`
for every `k` (`qaoaOptProb_repeatCoeffs_irrationalCoeffs_sup_one`). We prove both sharp
repairs: under a uniform upper bound `sup < 1`, or whenever `a` is commensurable
(`IsCommensurable a`, covering all rational and integer vectors, including `![1, 2]` and
`![1, 2, 3]`), compactness of the parameter torus yields a uniform bound `q < 1` and hence a
strictly exponential lower bound `B ^ (k * m)` (`B > 1`) on the oracle-optimal expected sample
count.

## Main definitions

* `Papers.arxiv_2505_06404.repeatCoeffs`: `k`-fold repetition `a^k` of a coefficient vector `a`.
* `Papers.arxiv_2505_06404.expectedSamplesENNReal`: expected sample count `Pr_opt(a, γ, β)⁻¹`
  in `ℝ≥0∞` (taking value `⊤` when `Pr_opt = 0`).
* `Papers.arxiv_2505_06404.IsCommensurable`: commensurability predicate `∃ c > 0, ∀ j, a j ∈ ℤ·c`.
* `Papers.arxiv_2505_06404.irrationalCoeffs`: the counterexample vector `![1, √2]`.

## Main results

* `Papers.arxiv_2505_06404.qaoaOptProb_repeatCoeffs`: `Pr_opt(a^k, γ, β) = Pr_opt(a, γ, β)^k`
  (`main.tex:315`).
* `Papers.arxiv_2505_06404.expectedSamples_repeatCoeffs_pointwise`: Eq. (`eqn:runtime`,
  `main.tex:322`) for fixed `(γ, β)`.
* `Papers.arxiv_2505_06404.exists_max_qaoaOptProb_of_commensurable`: compactness attainment of
  the global maximum probability for commensurable vectors.
* `Papers.arxiv_2505_06404.exponential_runtime_of_uniform_bound`,
  `Papers.arxiv_2505_06404.exponential_runtime_of_commensurable`: sharp repaired oracle-optimal
  Theorem 1 (`thm:exponential-qaoa-fixed-p`).
* `Papers.arxiv_2505_06404.qaoaOptProb_irrationalCoeffs_lt_one`,
  `Papers.arxiv_2505_06404.qaoaOptProb_repeatCoeffs_irrationalCoeffs_sup_one`,
  `Papers.arxiv_2505_06404.not_exponential_runtime_repeatCoeffs_irrationalCoeffs`: counterexample
  for incommensurable real coefficients at `p = 1`.
-/

public section

namespace Papers.arxiv_2505_06404

open Finset

/-! ### Repeated coefficient vectors `a^k` (`main.tex:303-317`) -/

/-- Concatenate `k` copies of `a : Fin m → ℝ`, yielding `a^k : Fin (k * m) → ℝ` where coordinate
`ℓ * m + q` carries coefficient `a q` (`main.tex:303`). -/
def repeatCoeffs {m : ℕ} (a : Fin m → ℝ) (k : ℕ) : Fin (k * m) → ℝ :=
  fun i =>
    a ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hm0 => by
      have hi := i.isLt
      simp [hm0] at hi)⟩

/-- At `finProdFinEquiv (ℓ, q)`, `repeatCoeffs a k` equals `a q` (`main.tex:317`). -/
@[simp] theorem repeatCoeffs_finProdFinEquiv {m : ℕ} (a : Fin m → ℝ) (k : ℕ) (ℓ : Fin k)
    (q : Fin m) :
    repeatCoeffs a k (finProdFinEquiv (ℓ, q)) = a q := by
  unfold repeatCoeffs
  congr 1
  ext
  exact finProdFinEquiv_val_mod (ℓ, q)

/-- Repeating a positive coefficient vector preserves positivity. -/
theorem repeatCoeffs_pos {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) (k : ℕ) (i : Fin (k * m)) :
    0 < repeatCoeffs a k i :=
  ha _

/-- `Pr_opt(a^k, γ, β) = (Pr_opt(a, γ, β))^k` for all `a, k, γ, β` (`main.tex:315`). -/
theorem qaoaOptProb_repeatCoeffs {m p : ℕ} (a : Fin m → ℝ) (k : ℕ) (γ β : Fin p → ℝ) :
    qaoaOptProb (repeatCoeffs a k) γ β = (qaoaOptProb a γ β) ^ k := by
  rw [qaoaOptProb_eq_prod, qaoaOptProb_eq_prod]
  rw [← Fintype.prod_equiv finProdFinEquiv
    (fun x : Fin k × Fin m => singleQubitOptProb (repeatCoeffs a k (finProdFinEquiv x)) γ β)
    (fun i : Fin (k * m) => singleQubitOptProb (repeatCoeffs a k i) γ β)
    (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  simp only [repeatCoeffs_finProdFinEquiv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Expected sample count and Theorem 1 (`thm:exponential-qaoa-fixed-p`) -/

/-- Expected number of QAOA measurements until observing `|0…0⟩`, expressed in `ℝ≥0∞` as
`(ENNReal.ofReal (qaoaOptProb a γ β))⁻¹` so zero-probability states yield `⊤` (`main.tex:322`). -/
noncomputable def expectedSamplesENNReal {n p : ℕ} (a : Fin n → ℝ) (γ β : Fin p → ℝ) : ENNReal :=
  (ENNReal.ofReal (qaoaOptProb a γ β))⁻¹

/-- Pointwise Eq. (`eqn:runtime`, `main.tex:322`): for any fixed `(γ, β)` with
`0 < Pr_opt(a, γ, β) < 1` and `m > 0`, the expected sample count `(Pr_opt(a^k, γ, β))⁻¹` equals
`(Pr_opt(a, γ, β) ^ (-(1 / m))) ^ (k * m)` with base strictly greater than `1`. -/
theorem expectedSamples_repeatCoeffs_pointwise {m p : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    {γ β : Fin p → ℝ} (hpos : 0 < qaoaOptProb a γ β) (hlt : qaoaOptProb a γ β < 1) :
    1 < (qaoaOptProb a γ β) ^ (-(1 / (m : ℝ))) ∧
      ∀ k : ℕ,
        (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹ =
          ((qaoaOptProb a γ β) ^ (-(1 / (m : ℝ)))) ^ (k * m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbase_gt : 1 < (qaoaOptProb a γ β) ^ (-(1 / (m : ℝ))) := by
    rw [Real.rpow_neg (le_of_lt hpos), one_lt_inv_iff₀]
    refine ⟨Real.rpow_pos_of_pos hpos _, ?_⟩
    exact Real.rpow_lt_one (le_of_lt hpos) hlt (one_div_pos.mpr hm_pos)
  refine ⟨hbase_gt, fun k => ?_⟩
  rw [qaoaOptProb_repeatCoeffs,
    ← Real.rpow_natCast (qaoaOptProb a γ β ^ (-(1 / (m : ℝ)))) (k * m),
    ← Real.rpow_mul (le_of_lt hpos), Nat.cast_mul]
  have hexp : -(1 / (m : ℝ)) * ((k : ℝ) * (m : ℝ)) = -(k : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp [hm_ne]
  rw [hexp, Real.rpow_neg (le_of_lt hpos), Real.rpow_natCast]

/-- Exact-base exponential lower bound under a uniform probability upper bound `q ∈ (0, 1)`:
with base `B = q ^ (-(1 / m)) > 1`, every parameter choice `(γ, β)` achieves probability at most
`(B⁻¹) ^ (k * m)` and expected sample count at least `B ^ (k * m)`. -/
theorem exponential_runtime_of_uniform_bound_exact {m p : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hbound : ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β ≤ q) :
    let B := q ^ (-(1 / (m : ℝ)))
    1 < B ∧
      ∀ (k : ℕ) (γ β : Fin p → ℝ),
        qaoaOptProb (repeatCoeffs a k) γ β ≤ (B⁻¹) ^ (k * m) ∧
        ENNReal.ofReal (B ^ (k * m)) ≤ expectedSamplesENNReal (repeatCoeffs a k) γ β ∧
        (0 < qaoaOptProb (repeatCoeffs a k) γ β →
          B ^ (k * m) ≤ (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹) := by
  intro B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hB_gt : 1 < B := by
    change 1 < q ^ (-(1 / (m : ℝ)))
    rw [Real.rpow_neg (le_of_lt hq0), one_lt_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos hq0 _, Real.rpow_lt_one (le_of_lt hq0) hq1 (one_div_pos.mpr hm_pos)⟩
  have hB_pos : 0 < B := by linarith
  have hBinv_pow : ∀ k : ℕ, (B⁻¹) ^ (k * m) = q ^ k := by
    intro k
    change ((q ^ (-(1 / (m : ℝ))))⁻¹) ^ (k * m) = q ^ k
    rw [← Real.rpow_neg (le_of_lt hq0), neg_neg, ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt hq0), Nat.cast_mul]
    have hexp : 1 / (m : ℝ) * ((k : ℝ) * (m : ℝ)) = (k : ℝ) := by field_simp [hm_ne]
    rw [hexp, Real.rpow_natCast]
  refine ⟨hB_gt, fun k γ β => ?_⟩
  have hprob_le : qaoaOptProb (repeatCoeffs a k) γ β ≤ (B⁻¹) ^ (k * m) := by
    rw [qaoaOptProb_repeatCoeffs, hBinv_pow]
    exact pow_le_pow_left₀ (qaoaOptProb_nonneg a γ β) (hbound γ β) k
  have hB_pow_pos : 0 < B ^ (k * m) := pow_pos hB_pos _
  have hreal_bound : 0 < qaoaOptProb (repeatCoeffs a k) γ β →
      B ^ (k * m) ≤ (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹ := by
    intro hpos
    have hinv_le : (B ^ (k * m))⁻¹ ≤ (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹ := by
      have : qaoaOptProb (repeatCoeffs a k) γ β ≤ (B ^ (k * m))⁻¹ := by
        simpa [inv_pow] using hprob_le
      exact le_trans (by
        have h1 : (B ^ (k * m))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_lt hB_gt))
        have h2 : 1 ≤ (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹ :=
          one_le_inv₀ hpos |>.mpr (qaoaOptProb_le_one _ _ _)
        exact le_trans h1 h2) le_rfl
    have hinv_inv : ((B ^ (k * m))⁻¹)⁻¹ ≤ (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹ :=
      (inv_le_inv₀ (inv_pos.mpr hB_pow_pos) hpos).mpr (by simpa [inv_pow] using hprob_le)
    simpa using hinv_inv
  have henn : ENNReal.ofReal (B ^ (k * m)) ≤ expectedSamplesENNReal (repeatCoeffs a k) γ β := by
    rw [expectedSamplesENNReal]
    by_cases hpos : 0 < qaoaOptProb (repeatCoeffs a k) γ β
    · rw [← ENNReal.ofReal_inv_of_pos hpos]
      exact ENNReal.ofReal_le_ofReal (hreal_bound hpos)
    · have hzero : qaoaOptProb (repeatCoeffs a k) γ β = 0 :=
        le_antisymm (not_lt.mp hpos) (qaoaOptProb_nonneg _ _ _)
      simp [hzero]
  exact ⟨hprob_le, henn, hreal_bound⟩

/-- Theorem 1 (`thm:exponential-qaoa-fixed-p`, uniform-bound repair): if `m > 0` and
`Pr_opt(a, γ, β) ≤ q < 1` uniformly over all `γ, β : Fin p → ℝ`, then there exists `B > 1` such
that for every `k : ℕ` and every `γ, β : Fin p → ℝ`, the optimal-measurement probability for `a^k`
decays as `≤ (B⁻¹) ^ (k * m)` and the expected sample count grows at least as `B ^ (k * m)`. -/
theorem exponential_runtime_of_uniform_bound {m p : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    {q : ℝ} (hq1 : q < 1) (hbound : ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β ≤ q) :
    ∃ B : ℝ, 1 < B ∧
      ∀ (k : ℕ) (γ β : Fin p → ℝ),
        qaoaOptProb (repeatCoeffs a k) γ β ≤ (B⁻¹) ^ (k * m) ∧
        ENNReal.ofReal (B ^ (k * m)) ≤ expectedSamplesENNReal (repeatCoeffs a k) γ β ∧
        (0 < qaoaOptProb (repeatCoeffs a k) γ β →
          B ^ (k * m) ≤ (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹) := by
  let q' := max q (1 / 2)
  have hq'0 : 0 < q' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right q _)
  have hq'1 : q' < 1 := max_lt hq1 (by norm_num)
  have hbound' : ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β ≤ q' :=
    fun γ β => le_trans (hbound γ β) (le_max_left q _)
  exact ⟨q' ^ (-(1 / (m : ℝ))), exponential_runtime_of_uniform_bound_exact hm hq'0 hq'1 hbound'⟩

/-! ### Commensurable coefficients and compactness on the parameter torus -/

/-- A coefficient vector `a : Fin m → ℝ` is commensurable if all entries are integer multiples of
a common positive step `c > 0`. This holds for every integer or rational coefficient vector. -/
def IsCommensurable {m : ℕ} (a : Fin m → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ j : Fin m, ∃ r : ℤ, a j = (r : ℝ) * c

/-- Every integer-valued coefficient vector is commensurable (with `c = 1`). -/
theorem isCommensurable_of_int {m : ℕ} (r : Fin m → ℤ) :
    IsCommensurable fun j => (r j : ℝ) :=
  ⟨1, one_pos, fun j => ⟨r j, (mul_one _).symm⟩⟩

/-- Every natural-number-valued coefficient vector is commensurable (with `c = 1`). -/
theorem isCommensurable_of_nat {m : ℕ} (r : Fin m → ℕ) :
    IsCommensurable fun j => (r j : ℝ) :=
  ⟨1, one_pos, fun j => ⟨(r j : ℤ), by simp⟩⟩

/-- Every rational-valued coefficient vector is commensurable. -/
theorem isCommensurable_of_rat {m : ℕ} (q : Fin m → ℚ) :
    IsCommensurable fun j => (q j : ℝ) := by
  let D : ℕ := ∏ j : Fin m, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (q j).pos
  refine ⟨((D : ℝ)⁻¹), inv_pos.mpr (Nat.cast_pos.mpr hD_pos), fun j => ?_⟩
  have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨(q j).num * (u : ℤ), ?_⟩
  have hden_ne : ((q j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (q j).pos)
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hq_eq : (q j : ℝ) = ((q j).num : ℝ) / ((q j).den : ℝ) := by
    rw [Rat.cast_def]
  dsimp only
  rw [hq_eq, Int.cast_mul, Int.cast_natCast, div_eq_iff hden_ne]
  have hu' : (D : ℝ) = ((q j).den : ℝ) * (u : ℝ) := by exact_mod_cast hu
  field_simp [hD_ne]
  rw [hu']
  ring

/-- For any commensurable coefficient vector `a`, `qaoaOptProb a` attains its global maximum over
all `(γ, β) : (Fin p → ℝ) × (Fin p → ℝ)` by continuity and periodicity on a compact box. -/
theorem exists_max_qaoaOptProb_of_commensurable {m : ℕ} (p : ℕ) {a : Fin m → ℝ}
    (ha : IsCommensurable a) :
    ∃ γ₀ β₀ : Fin p → ℝ, ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β ≤ qaoaOptProb a γ₀ β₀ := by
  obtain ⟨c, hc, hrep⟩ := ha
  have hTγ : 0 < Real.pi / c := div_pos Real.pi_pos hc
  have hTβ : 0 < Real.pi := Real.pi_pos
  let Kγ : Set (Fin p → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 (Real.pi / c)
  let Kβ : Set (Fin p → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 Real.pi
  have hK_compact : IsCompact (Kγ ×ˢ Kβ) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK_nonempty : (Kγ ×ˢ Kβ).Nonempty :=
    ⟨(0, 0), ⟨fun _ _ => ⟨le_rfl, le_of_lt hTγ⟩, fun _ _ => ⟨le_rfl, le_of_lt hTβ⟩⟩⟩
  obtain ⟨⟨γ₀, β₀⟩, _, hmax⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty (continuous_qaoaOptProb a p).continuousOn
  refine ⟨γ₀, β₀, fun γ β => ?_⟩
  let kγ : Fin p → ℤ := fun j => -⌊γ j / (Real.pi / c)⌋
  let kβ : Fin p → ℤ := fun j => -⌊β j / Real.pi⌋
  let γ' : Fin p → ℝ := fun j => γ j + (kγ j : ℝ) * (Real.pi / c)
  let β' : Fin p → ℝ := fun j => β j + (kβ j : ℝ) * Real.pi
  have hmem : (γ', β') ∈ Kγ ×ˢ Kβ := by
    refine ⟨fun j _ => ?_, fun j _ => ?_⟩
    · have hfl := Int.floor_le (γ j / (Real.pi / c))
      have hlt := Int.lt_floor_add_one (γ j / (Real.pi / c))
      have h1 : (⌊γ j / (Real.pi / c)⌋ : ℝ) * (Real.pi / c) ≤ γ j :=
        (le_div_iff₀ hTγ).mp hfl
      have h2 : γ j < ((⌊γ j / (Real.pi / c)⌋ : ℝ) + 1) * (Real.pi / c) :=
        (div_lt_iff₀ hTγ).mp hlt
      refine ⟨?_, ?_⟩
      · simp only [γ', kγ, Int.cast_neg, neg_mul]
        linarith
      · simp only [γ', kγ, Int.cast_neg, neg_mul]
        linarith
    · have hfl := Int.floor_le (β j / Real.pi)
      have hlt := Int.lt_floor_add_one (β j / Real.pi)
      have h1 : (⌊β j / Real.pi⌋ : ℝ) * Real.pi ≤ β j := (le_div_iff₀ hTβ).mp hfl
      have h2 : β j < ((⌊β j / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ hTβ).mp hlt
      refine ⟨?_, ?_⟩
      · simp only [β', kβ, Int.cast_neg, neg_mul]
        linarith
      · simp only [β', kβ, Int.cast_neg, neg_mul]
        linarith
  have heq : qaoaOptProb a γ β = qaoaOptProb a γ' β' := by
    rw [qaoaOptProb_eq_prod, qaoaOptProb_eq_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨r, hr⟩ := hrep j
    rw [singleQubitOptProb_shift_beta, singleQubitOptProb_shift_gamma (ne_of_gt hc) hr]
  rw [heq]
  exact hmax hmem

/-- For any commensurable vector `a`, pointwise `Pr_opt(a, γ, β) < 1` implies a uniform bound
`q < 1`. -/
theorem exists_uniform_bound_of_commensurable {m p : ℕ} {a : Fin m → ℝ}
    (ha : IsCommensurable a) (hlt : ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β ≤ q := by
  obtain ⟨γ₀, β₀, hmax⟩ := exists_max_qaoaOptProb_of_commensurable p ha
  exact ⟨qaoaOptProb a γ₀ β₀, qaoaOptProb_nonneg a γ₀ β₀, hlt γ₀ β₀, hmax⟩

/-- Theorem 1 (`thm:exponential-qaoa-fixed-p`, commensurable / rational / integer repair):
if `m > 0`, `a : Fin m → ℝ` is commensurable (e.g., positive integers or rationals), and
`Pr_opt(a, γ, β) < 1` for all `γ, β : Fin p → ℝ`, then the repeated family `a^k` has strictly
exponential oracle-optimal QAOA runtime in `n = k * m`. -/
theorem exponential_runtime_of_commensurable {m p : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : IsCommensurable a) (hlt : ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β < 1) :
    ∃ B : ℝ, 1 < B ∧
      ∀ (k : ℕ) (γ β : Fin p → ℝ),
        qaoaOptProb (repeatCoeffs a k) γ β ≤ (B⁻¹) ^ (k * m) ∧
        ENNReal.ofReal (B ^ (k * m)) ≤ expectedSamplesENNReal (repeatCoeffs a k) γ β ∧
        (0 < qaoaOptProb (repeatCoeffs a k) γ β →
          B ^ (k * m) ≤ (qaoaOptProb (repeatCoeffs a k) γ β)⁻¹) := by
  obtain ⟨q, _, hq1, hbound⟩ := exists_uniform_bound_of_commensurable ha hlt
  exact exponential_runtime_of_uniform_bound hm hq1 hbound

/-! ### Counterexample for incommensurable real coefficients (`## Formalization Notes`) -/

/-- The positive real coefficient vector `a = (1, √2)` showing that pointwise
`Pr_opt(a, γ, β) < 1` does not imply exponential oracle-optimal runtime for `a^k` without a
uniform bound or commensurability hypothesis. -/
noncomputable def irrationalCoeffs : Fin 2 → ℝ := ![1, Real.sqrt 2]

/-- All entries of `irrationalCoeffs = ![1, √2]` are strictly positive. -/
theorem irrationalCoeffs_pos (j : Fin 2) : 0 < irrationalCoeffs j := by
  fin_cases j
  · simp [irrationalCoeffs]
  · simp [irrationalCoeffs]

/-- For `p = 1` and `a = ![1, √2]`, `Pr_opt(a, γ, β) < 1` for every `γ, β : Fin 1 → ℝ`. -/
theorem qaoaOptProb_irrationalCoeffs_lt_one (γ β : Fin 1 → ℝ) :
    qaoaOptProb irrationalCoeffs γ β < 1 := by
  by_contra hnot
  have heq : qaoaOptProb irrationalCoeffs γ β = 1 :=
    le_antisymm (qaoaOptProb_le_one _ _ _) (not_lt.mp hnot)
  have h0 := singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one heq 0
  have h1 := singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one heq 1
  rw [singleQubitOptProb_one_eq] at h0 h1
  simp only [irrationalCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hprod0 : Real.sin (2 * β 0) * Real.sin (2 * γ 0) = 1 := by linarith
  have hprod1 : Real.sin (2 * β 0) * Real.sin (2 * γ 0 * Real.sqrt 2) = 1 := by linarith
  have hb_abs : |Real.sin (2 * β 0)| ≤ 1 := Real.abs_sin_le_one _
  have hg0_abs : |Real.sin (2 * γ 0)| ≤ 1 := Real.abs_sin_le_one _
  have hg1_abs : |Real.sin (2 * γ 0 * Real.sqrt 2)| ≤ 1 := Real.abs_sin_le_one _
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcase : Real.sin (2 * β 0) = 1 ∨ Real.sin (2 * β 0) = -1 := by
    have hsq : Real.sin (2 * β 0) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * β 0), sq_nonneg (Real.cos (2 * β 0))]
    have hg0_sq : Real.sin (2 * γ 0) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * γ 0), sq_nonneg (Real.cos (2 * γ 0))]
    have h1eq : Real.sin (2 * β 0) ^ 2 * Real.sin (2 * γ 0) ^ 2 = 1 := by
      rw [← mul_pow, hprod0]; norm_num
    have hb_sq : Real.sin (2 * β 0) ^ 2 = 1 := by
      nlinarith [sq_nonneg (Real.sin (2 * β 0)), sq_nonneg (Real.sin (2 * γ 0))]
    exact sq_eq_one_iff.mp hb_sq
  rcases hcase with hb1 | hbm1
  · rw [hb1, one_mul] at hprod0 hprod1
    obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.mp hprod0
    obtain ⟨r, hr⟩ := Real.sin_eq_one_iff.mp hprod1
    have hden_ne : (4 * k + 1 : ℤ) ≠ 0 := by omega
    let r₀ : ℚ := ((4 * r + 1 : ℤ) : ℚ) / ((4 * k + 1 : ℤ) : ℚ)
    have hrat : (r₀ : ℝ) = Real.sqrt 2 := by
      simp only [r₀, Rat.cast_div, Rat.cast_intCast]
      push_cast
      have hden_r : (4 * (k : ℝ) + 1) ≠ 0 := by exact_mod_cast hden_ne
      rw [div_eq_iff hden_r]
      have h1' : 2 * γ 0 = (4 * (k : ℝ) + 1) * (Real.pi / 2) := by linarith
      have h2' : 2 * γ 0 * Real.sqrt 2 = (4 * (r : ℝ) + 1) * (Real.pi / 2) := by linarith
      have h3 : (4 * (k : ℝ) + 1) * Real.sqrt 2 * (Real.pi / 2) =
          (4 * (r : ℝ) + 1) * (Real.pi / 2) := by
        calc (4 * (k : ℝ) + 1) * Real.sqrt 2 * (Real.pi / 2)
            = (4 * (k : ℝ) + 1) * (Real.pi / 2) * Real.sqrt 2 := by ring
          _ = 2 * γ 0 * Real.sqrt 2 := by rw [← h1']
          _ = (4 * (r : ℝ) + 1) * (Real.pi / 2) := h2'
      have hpi2 : Real.pi / 2 ≠ 0 := div_ne_zero hpi_ne (by norm_num)
      have h4 := mul_right_cancel₀ hpi2 h3
      linarith
    exact irrational_sqrt_two ⟨r₀, hrat⟩
  · rw [hbm1, neg_one_mul, neg_eq_iff_eq_neg] at hprod0 hprod1
    obtain ⟨k, hk⟩ := Real.sin_eq_neg_one_iff.mp hprod0
    obtain ⟨r, hr⟩ := Real.sin_eq_neg_one_iff.mp hprod1
    have hden_ne : (4 * k - 1 : ℤ) ≠ 0 := by omega
    let r₀ : ℚ := ((4 * r - 1 : ℤ) : ℚ) / ((4 * k - 1 : ℤ) : ℚ)
    have hrat : (r₀ : ℝ) = Real.sqrt 2 := by
      simp only [r₀, Rat.cast_div, Rat.cast_intCast]
      push_cast
      have hden_r : (4 * (k : ℝ) - 1) ≠ 0 := by exact_mod_cast hden_ne
      rw [div_eq_iff hden_r]
      have h1' : 2 * γ 0 = (4 * (k : ℝ) - 1) * (Real.pi / 2) := by linarith
      have h2' : 2 * γ 0 * Real.sqrt 2 = (4 * (r : ℝ) - 1) * (Real.pi / 2) := by linarith
      have h3 : (4 * (k : ℝ) - 1) * Real.sqrt 2 * (Real.pi / 2) =
          (4 * (r : ℝ) - 1) * (Real.pi / 2) := by
        calc (4 * (k : ℝ) - 1) * Real.sqrt 2 * (Real.pi / 2)
            = (4 * (k : ℝ) - 1) * (Real.pi / 2) * Real.sqrt 2 := by ring
          _ = 2 * γ 0 * Real.sqrt 2 := by rw [← h1']
          _ = (4 * (r : ℝ) - 1) * (Real.pi / 2) := h2'
      have hpi2 : Real.pi / 2 ≠ 0 := div_ne_zero hpi_ne (by norm_num)
      have h4 := mul_right_cancel₀ hpi2 h3
      linarith
    exact irrational_sqrt_two ⟨r₀, hrat⟩

/-- Density of `ℤ + √2 · ℤ` in `ℝ`. -/
private theorem dense_int_add_int_mul_sqrt_two :
    Dense {x : ℝ | ∃ t s : ℤ, (t : ℝ) * Real.sqrt 2 + (s : ℝ) = x} := by
  let H : AddSubgroup ℝ :=
    { carrier := {x : ℝ | ∃ t s : ℤ, (t : ℝ) * Real.sqrt 2 + (s : ℝ) = x}
      add_mem' := by
        rintro x y ⟨t₁, s₁, rfl⟩ ⟨t₂, s₂, rfl⟩
        exact ⟨t₁ + t₂, s₁ + s₂, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro x ⟨t, s, rfl⟩
        exact ⟨-t, -s, by push_cast; ring⟩ }
  rcases H.dense_or_isCyclic with hdense | hcyc
  · exact hdense
  · exfalso
    obtain ⟨⟨g, hg⟩, hgen⟩ := hcyc.exists_generator
    have h1_mem : (1 : ℝ) ∈ H := ⟨0, 1, by simp⟩
    have hs2_mem : Real.sqrt 2 ∈ H := ⟨1, 0, by simp⟩
    obtain ⟨a, ha⟩ := hgen ⟨1, h1_mem⟩
    obtain ⟨b, hb⟩ := hgen ⟨Real.sqrt 2, hs2_mem⟩
    have ha' : (a : ℝ) * g = 1 := by
      have := congr_arg Subtype.val ha
      simpa [zsmul_eq_mul] using this
    have hb' : (b : ℝ) * g = Real.sqrt 2 := by
      have := congr_arg Subtype.val hb
      simpa [zsmul_eq_mul] using this
    have ha_ne : (a : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha'
      norm_num at ha'
    let r₀ : ℚ := (b : ℚ) / (a : ℚ)
    have hrat : (r₀ : ℝ) = Real.sqrt 2 := by
      simp only [r₀, Rat.cast_div, Rat.cast_intCast]
      rw [div_eq_iff ha_ne]
      calc (b : ℝ) = (b : ℝ) * ((a : ℝ) * g) := by rw [ha', mul_one]
        _ = Real.sqrt 2 * (a : ℝ) := by rw [← hb']; ring
    exact irrational_sqrt_two ⟨r₀, hrat⟩

/-- For `p = 1` and `a = ![1, √2]`, `Pr_opt(a, γ, β)` comes arbitrarily close to `1`. -/
theorem qaoaOptProb_irrationalCoeffs_sup_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ β : Fin 1 → ℝ, 1 - δ < qaoaOptProb irrationalCoeffs γ β := by
  have hcont : ContinuousAt Real.sin (Real.pi / 2) := Real.continuous_sin.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont (2 * δ) (by linarith)
  have hη' : 0 < η / (2 * Real.pi) := div_pos hη_pos (by positivity)
  have hdense := Metric.dense_iff.mp dense_int_add_int_mul_sqrt_two
    ((1 - Real.sqrt 2) / 4) (η / (2 * Real.pi)) hη'
  obtain ⟨x, hx_dist, ⟨t, s, rfl⟩⟩ := hdense
  refine ⟨fun _ => Real.pi / 4 + (t : ℝ) * Real.pi, fun _ => Real.pi / 4, ?_⟩
  rw [qaoaOptProb_eq_prod, Fin.prod_univ_two, singleQubitOptProb_one_eq, singleQubitOptProb_one_eq]
  simp only [irrationalCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  have hsin_beta : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin_g0 : Real.sin (2 * (Real.pi / 4 + (t : ℝ) * Real.pi)) = 1 := by
    rw [show 2 * (Real.pi / 4 + (t : ℝ) * Real.pi) = Real.pi / 2 + (t : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hsin_g1 : 1 - 2 * δ < Real.sin (2 * (Real.pi / 4 + (t : ℝ) * Real.pi) * Real.sqrt 2) := by
    let θ := 2 * (Real.pi / 4 + (t : ℝ) * Real.pi) * Real.sqrt 2 + (s : ℝ) * (2 * Real.pi)
    have hsin_eq : Real.sin (2 * (Real.pi / 4 + (t : ℝ) * Real.pi) * Real.sqrt 2) = Real.sin θ := by
      simp only [θ, Real.sin_add_int_mul_two_pi]
    rw [hsin_eq]
    have hdist : dist θ (Real.pi / 2) < η := by
      rw [Metric.mem_ball, Real.dist_eq] at hx_dist
      rw [Real.dist_eq]
      have hdiff : θ - Real.pi / 2 =
          2 * Real.pi * ((t : ℝ) * Real.sqrt 2 + (s : ℝ) - (1 - Real.sqrt 2) / 4) := by
        simp only [θ]
        ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hlt := mul_lt_mul_of_pos_left hx_dist (by positivity : (0 : ℝ) < 2 * Real.pi)
      have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
      rwa [mul_div_cancel₀ _ hpi_ne] at hlt
    have hsin_dist := hη hdist
    rw [Real.sin_pi_div_two, Real.dist_eq, abs_lt] at hsin_dist
    linarith
  rw [hsin_beta, hsin_g0]
  linarith

/-- For every `k : ℕ` and every `ε > 0`, the repeated irrational vector `(1, √2)^k` admits `p = 1`
parameters `(γ, β)` with `Pr_opt((1, √2)^k, γ, β) > 1 - ε`. Thus the oracle-optimal expected
number of samples remains `1` (not exponential in `n = 2 k`). -/
theorem qaoaOptProb_repeatCoeffs_irrationalCoeffs_sup_one (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ β : Fin 1 → ℝ, 1 - ε < qaoaOptProb (repeatCoeffs irrationalCoeffs k) γ β := by
  have hcont : ContinuousAt (fun x : ℝ => x ^ k) 1 := (continuous_pow k).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
  obtain ⟨γ, β, hgt⟩ := qaoaOptProb_irrationalCoeffs_sup_one hδ_pos
  refine ⟨γ, β, ?_⟩
  rw [qaoaOptProb_repeatCoeffs]
  have hdist : dist (qaoaOptProb irrationalCoeffs γ β) 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    have hle := qaoaOptProb_le_one irrationalCoeffs γ β
    constructor <;> linarith
  have hpow := hδ hdist
  rw [one_pow, Real.dist_eq, abs_lt] at hpow
  linarith

/-- Negative witness for Theorem 1 (`## Formalization Notes`): the repeated family
`repeatCoeffs ![1, √2] k` satisfies every hypothesis of Theorem 1 as literally stated
(`0 < a_j` and `∀ γ β, Pr_opt(a, γ, β) < 1`), yet admits no base `B > 1` bounding
`Pr_opt(a^k, γ, β) ≤ (B⁻¹) ^ (2 k)` uniformly over `(γ, β)`. -/
theorem not_exponential_runtime_repeatCoeffs_irrationalCoeffs :
    ¬ ∃ B : ℝ, 1 < B ∧
      ∀ (k : ℕ) (γ β : Fin 1 → ℝ),
        qaoaOptProb (repeatCoeffs irrationalCoeffs k) γ β ≤ (B⁻¹) ^ (k * 2) := by
  rintro ⟨B, hB, hbound⟩
  have hBinv_lt : (B⁻¹) ^ (1 * 2) < 1 := by
    have hBinv : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
    have hBinv0 : 0 ≤ B⁻¹ := inv_nonneg.mpr (by linarith)
    exact pow_lt_one₀ hBinv0 hBinv (by norm_num)
  have hε : 0 < 1 - (B⁻¹) ^ (1 * 2) := by linarith
  obtain ⟨γ, β, hgt⟩ := qaoaOptProb_repeatCoeffs_irrationalCoeffs_sup_one 1 hε
  have hle := hbound 1 γ β
  linarith

end Papers.arxiv_2505_06404
