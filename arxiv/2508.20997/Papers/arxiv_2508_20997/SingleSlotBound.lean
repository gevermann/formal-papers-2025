module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20997.HistoryPolicies

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Memoryless Single-Slot Sensing Rate (`arXiv:2508.20997`, Section III-A, $\mathsf{Q} = 1$)

Formalization of the memoryless single-slot conditional state entropy, single-slot sensing rate,
concavity/Jensen
upper bound, beam-index permutation invariance, subset-cardinality
probing formula, and exact $\mathsf{Q} = 1$ equivalence with `blockSensingRate`,
`dpHistoryPolicyValue`, `dpBellmanValue`, and `sensingCapacity` from Siyao Li, Shuangyang Li, and
Giuseppe Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.condEntropySingleSlot`,
  `Papers.arxiv_2508_20997.singleSlotSensingRate`,
  `Papers.arxiv_2508_20997.condEntropy_singleSlot_eq`,
  `Papers.arxiv_2508_20997.sensingRate_singleSlot_eq`,
  `Papers.arxiv_2508_20997.sensingRate_singleSlot_nonneg`,
  `Papers.arxiv_2508_20997.sensingRate_singleSlot_le_jensen`.
- `Papers.arxiv_2508_20997.sensingRate_singleSlot_perm_invariant`,
  `Papers.arxiv_2508_20997.probedSetLikelihood`,
  `Papers.arxiv_2508_20997.sensingRate_singleSlot_of_probedSet`,
  `Papers.arxiv_2508_20997.sensingRate_singleSlot_probedSet_eq_of_card_eq`.
- `Papers.arxiv_2508_20997.condEntropyRVReal_singleSlot_eq_condEntropySingleSlot`,
  `Papers.arxiv_2508_20997.blockSensingRate_singleSlot_eq_singleSlotSensingRate`,
  `Papers.arxiv_2508_20997.blockSensingRate_singleSlot_le_jensen`,
  `Papers.arxiv_2508_20997.sensingCapacity_singleSlot_eq_dpBellmanValue`.

## Source correspondence

- Equation (13) (`\label{eq:-H-condition-Q=1}`, lines 670–681): `condEntropySingleSlot`,
  `condEntropy_singleSlot_eq`, `condEntropyRVReal_singleSlot_eq_condEntropySingleSlot`.
- Equation (14) (`\label{eq:Rs-Q=1}`, lines 687–688): `singleSlotSensingRate`,
  `sensingRate_singleSlot_eq`, `blockSensingRate_singleSlot_eq_singleSlotSensingRate`,
  `sensingCapacity_singleSlot_eq_dpBellmanValue`.
- Equation (15) (`\label{eq:jensen-ineq}`, line 689): `sensingRate_singleSlot_le_jensen`,
  `blockSensingRate_singleSlot_le_jensen`.
- Beam-index invariance & subset-cardinality dependence (lines 691–696):
  `sensingRate_singleSlot_perm_invariant`, `probedSetLikelihood`,
  `sensingRate_singleSlot_of_probedSet`, `sensingRate_singleSlot_probedSet_eq_of_card_eq`.

## Formalization Notes

None (for $\mathsf{Q} = 1$, $S \perp X_1$ holds automatically and marginal vs. per-belief power
constraints coincide: `sensingCapacity_singleSlot_eq_dpBellmanValue`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_20997

/-! ### 1. Closed-Form Single-Slot Entropy & Jensen Bound -/

section MemorylessSingleSlot

variable {M : ℕ} {X : Type*} [Fintype X]

/-- Single-slot conditional state entropy $H(\underline{S} \mid \underline{X}_1, Z_1)$ for
$\mathsf{Q} = 1$ with uniform prior $M^{-1}$, input distribution $p_X : X \to \mathbb{R}$, and
detection probability
$w(x, m) = P_{Z_1 \mid \underline{X}_1, \underline{S}}(1 \mid x, \underline{1}_m)$
(first expression of Equation (13), lines 670–676). -/
def condEntropySingleSlot (pX : X → ℝ) (w : X → Fin M → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ x : X, pX x * ∑ m : Fin M,
    (w x m * Real.log ((∑ m' : Fin M, w x m') / w x m) +
      (1 - w x m) * Real.log ((∑ m' : Fin M, (1 - w x m')) / (1 - w x m)))

/-- Definitional unfolding of `condEntropySingleSlot`. -/
lemma condEntropySingleSlot_def (pX : X → ℝ) (w : X → Fin M → ℝ) :
    condEntropySingleSlot pX w =
      (M : ℝ)⁻¹ * ∑ x : X, pX x * ∑ m : Fin M,
        (w x m * Real.log ((∑ m' : Fin M, w x m') / w x m) +
          (1 - w x m) * Real.log ((∑ m' : Fin M, (1 - w x m')) / (1 - w x m))) := rfl

/-- Single-slot sensing rate $H(\underline{S}) - H(\underline{S} \mid \underline{X}_1, Z_1) =
\log M - \mathrm{condEntropySingleSlot}\,p_X\,w$ for $\mathsf{Q} = 1$
(Equation (14), line 687). -/
def singleSlotSensingRate (pX : X → ℝ) (w : X → Fin M → ℝ) : ℝ :=
  Real.log M - condEntropySingleSlot pX w

/-- Definitional unfolding of `singleSlotSensingRate`. -/
lemma singleSlotSensingRate_def (pX : X → ℝ) (w : X → Fin M → ℝ) :
    singleSlotSensingRate pX w = Real.log M - condEntropySingleSlot pX w := rfl

private lemma sum_mul_log_sum_div_eq [NeZero M] (a : Fin M → ℝ) (ha : ∀ m, 0 ≤ a m) :
    (∑ m : Fin M, a m * Real.log ((∑ m' : Fin M, a m') / a m)) =
      (∑ m : Fin M, Real.negMulLog (a m)) + (∑ m : Fin M, a m) * Real.log M -
        (M : ℝ) * Real.negMulLog ((∑ m : Fin M, a m) / M) := by
  set S : ℝ := ∑ m' : Fin M, a m'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  by_cases hS : S = 0
  · have hall0 : ∀ m : Fin M, a m = 0 :=
      fun m ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ ha m').1 hS m (Finset.mem_univ m)
    simp [S, hS, hall0]
  · have h_term : ∀ m : Fin M,
        a m * Real.log (S / a m) = Real.negMulLog (a m) + a m * Real.log S := fun m ↦ by
      by_cases ham : a m = 0 <;> [simp [ham]; (rw [Real.log_div hS ham, Real.negMulLog]; ring)]
    simp_rw [h_term]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    change (∑ m : Fin M, Real.negMulLog (a m)) + S * Real.log S =
      (∑ m : Fin M, Real.negMulLog (a m)) + S * Real.log M - (M : ℝ) * Real.negMulLog (S / M)
    have hlogS : Real.log S = Real.log M + Real.log (S / M) := by
      rw [← Real.log_mul hM_ne (div_ne_zero hS hM_ne), mul_div_cancel₀ _ hM_ne]
    rw [hlogS, Real.negMulLog]; field_simp [hM_ne]; ring

/-- **Equation (13) (`\label{eq:-H-condition-Q=1}`, lines 670–681): Binary-entropy decomposition of
the single-slot conditional state entropy $H(\underline{S} \mid \underline{X}_1, Z_1)$**. -/
theorem condEntropy_singleSlot_eq [NeZero M] (pX : X → ℝ) (w : X → Fin M → ℝ)
    (hw0 : ∀ x m, 0 ≤ w x m) (hw1 : ∀ x m, w x m ≤ 1) :
    condEntropySingleSlot pX w =
      (M : ℝ)⁻¹ * ∑ x : X, pX x *
        ((M : ℝ) * Real.log M + (∑ m : Fin M, Real.binEntropy (w x m)) -
          (M : ℝ) * Real.binEntropy ((∑ m : Fin M, w x m) / M)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [condEntropySingleSlot_def]
  refine congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ congrArg (pX x * ·) ?_)
  rw [Finset.sum_add_distrib, sum_mul_log_sum_div_eq (w x) (hw0 x),
    sum_mul_log_sum_div_eq (fun m ↦ 1 - w x m) (fun m ↦ sub_nonneg.mpr (hw1 x m))]
  have h_sum_one_sub : (∑ m : Fin M, (1 - w x m)) = (M : ℝ) - ∑ m : Fin M, w x m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have h_div_one_sub : (∑ m : Fin M, (1 - w x m)) / (M : ℝ) = 1 - (∑ m : Fin M, w x m) / M := by
    rw [h_sum_one_sub, sub_div, div_self hM_ne]
  have h_bin_sum : (∑ m : Fin M, Real.negMulLog (w x m)) +
      (∑ m : Fin M, Real.negMulLog (1 - w x m)) = ∑ m : Fin M, Real.binEntropy (w x m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦
      (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (w x m)).symm
  have h_bin_avg := Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub ((∑ m : Fin M, w x m) / M)
  rw [h_div_one_sub, h_sum_one_sub, ← h_bin_sum, h_bin_avg]; ring

/-- **Equation (14) (`\label{eq:Rs-Q=1}`, lines 687–688): Single-slot sensing rate in terms of
`Real.binEntropy`**. -/
theorem sensingRate_singleSlot_eq [NeZero M] (pX : X → ℝ) (hpX_sum : ∑ x : X, pX x = 1)
    (w : X → Fin M → ℝ) (hw0 : ∀ x m, 0 ≤ w x m) (hw1 : ∀ x m, w x m ≤ 1) :
    singleSlotSensingRate pX w =
      ∑ x : X, pX x *
        (Real.binEntropy ((∑ m : Fin M, w x m) / M) -
          (∑ m : Fin M, Real.binEntropy (w x m)) / M) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h1 : Real.log M - condEntropySingleSlot pX w =
      (∑ x : X, pX x * Real.log M) - condEntropySingleSlot pX w := by
    rw [← Finset.sum_mul, hpX_sum, one_mul]
  rw [singleSlotSensingRate_def, h1, condEntropy_singleSlot_eq pX w hw0 hw1,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  field_simp [hM_ne]; ring

/-- `singleSlotSensingRate pX w` is nonnegative by concavity of `Real.binEntropy`. -/
theorem sensingRate_singleSlot_nonneg [NeZero M] (pX : X → ℝ)
    (hpX0 : ∀ x, 0 ≤ pX x) (hpX_sum : ∑ x : X, pX x = 1)
    (w : X → Fin M → ℝ) (hw0 : ∀ x m, 0 ≤ w x m) (hw1 : ∀ x m, w x m ≤ 1) :
    0 ≤ singleSlotSensingRate pX w := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  rw [sensingRate_singleSlot_eq pX hpX_sum w hw0 hw1]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpX0 x) (sub_nonneg.mpr ?_)
  have hjensen := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin M ↦ (M : ℝ)⁻¹) (p := w x)
    (fun _ _ ↦ inv_nonneg.mpr hM_pos.le)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hM_pos.ne'])
    (fun m _ ↦ ⟨hw0 x m, hw1 x m⟩)
  simp only [smul_eq_mul] at hjensen
  rwa [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div] at hjensen

/-- **Equation (15) (`\label{eq:jensen-ineq}`, line 689): Jensen upper bound on the single-slot
sensing rate** via concavity of `Real.binEntropy` on $[0, 1]$. -/
theorem sensingRate_singleSlot_le_jensen [NeZero M] (pX : X → ℝ)
    (hpX0 : ∀ x, 0 ≤ pX x) (hpX_sum : ∑ x : X, pX x = 1)
    (w : X → Fin M → ℝ) (hw0 : ∀ x m, 0 ≤ w x m) (hw1 : ∀ x m, w x m ≤ 1) :
    singleSlotSensingRate pX w ≤
      Real.binEntropy (∑ x : X, pX x * ((∑ m : Fin M, w x m) / M)) -
        ∑ x : X, pX x * ((∑ m : Fin M, Real.binEntropy (w x m)) / M) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  rw [sensingRate_singleSlot_eq pX hpX_sum w hw0 hw1]
  have h_split : (∑ x : X, pX x *
      (Real.binEntropy ((∑ m : Fin M, w x m) / M) -
        (∑ m : Fin M, Real.binEntropy (w x m)) / M)) =
      (∑ x : X, pX x * Real.binEntropy ((∑ m : Fin M, w x m) / M)) -
        (∑ x : X, pX x * ((∑ m : Fin M, Real.binEntropy (w x m)) / M)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h_split]
  refine sub_le_sub_right ?_ _
  have h_mem : ∀ x ∈ (Finset.univ : Finset X),
      (∑ m : Fin M, w x m) / (M : ℝ) ∈ Icc (0 : ℝ) 1 := fun x _ ↦ by
    refine ⟨div_nonneg (Finset.sum_nonneg fun m _ ↦ hw0 x m) hM_pos.le,
      (div_le_one hM_pos).mpr ?_⟩
    calc ∑ m : Fin M, w x m ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hw1 x m
      _ = (M : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
  simpa only [smul_eq_mul] using
    Real.strictConcave_binEntropy.concaveOn.le_map_sum
      (t := Finset.univ) (w := pX) (p := fun x ↦ (∑ m : Fin M, w x m) / M)
      (fun x _ ↦ hpX0 x) hpX_sum h_mem

/-- **Beam-index permutation invariance of the single-slot sensing rate** (line 692). -/
theorem sensingRate_singleSlot_perm_invariant (pX : X → ℝ) (w : X → Fin M → ℝ)
    (σ : X → Equiv.Perm (Fin M)) :
    singleSlotSensingRate pX (fun x m ↦ w x (σ x m)) = singleSlotSensingRate pX w := by
  rw [singleSlotSensingRate_def, singleSlotSensingRate_def, condEntropySingleSlot_def,
    condEntropySingleSlot_def]
  refine congrArg (Real.log M - ·) (congrArg ((M : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun x _ ↦ congrArg (pX x * ·) ?_))
  have h1 : (∑ m' : Fin M, w x (σ x m')) = ∑ m' : Fin M, w x m' := Equiv.sum_comp (σ x) (w x)
  have h0 : (∑ m' : Fin M, (1 - w x (σ x m'))) = ∑ m' : Fin M, (1 - w x m') :=
    Equiv.sum_comp (σ x) (fun m' ↦ 1 - w x m')
  simp_rw [h1, h0]
  exact Equiv.sum_comp (σ x) fun m ↦
    w x m * Real.log ((∑ m' : Fin M, w x m') / w x m) +
      (1 - w x m) * Real.log ((∑ m' : Fin M, (1 - w x m')) / (1 - w x m))

/-- Detection probability profile when probing a subset $S \subseteq \mathrm{Fin}\,M$ with detection
probability $p_1$ on $m \in S$ and false-alarm probability $p_0$ on $m \notin S$ (lines 691–696). -/
def probedSetLikelihood (S : Finset (Fin M)) (p₁ p₀ : ℝ) (m : Fin M) : ℝ :=
  if m ∈ S then p₁ else p₀

/-- Pointwise evaluation of `probedSetLikelihood`. -/
@[simp, grind =]
lemma probedSetLikelihood_apply (S : Finset (Fin M)) (p₁ p₀ : ℝ) (m : Fin M) :
    probedSetLikelihood S p₁ p₀ m = if m ∈ S then p₁ else p₀ := rfl

private lemma sum_comp_probedSetLikelihood (S : Finset (Fin M)) (p₁ p₀ : ℝ) (f : ℝ → ℝ) :
    (∑ m : Fin M, f (probedSetLikelihood S p₁ p₀ m)) =
      (S.card : ℝ) * f p₁ + ((M : ℝ) - (S.card : ℝ)) * f p₀ := by
  have h_ite : (∑ m : Fin M, f (probedSetLikelihood S p₁ p₀ m)) =
      ∑ m : Fin M, if m ∈ S then f p₁ else f p₀ :=
    Finset.sum_congr rfl fun m _ ↦ by
      by_cases hm : m ∈ S <;> simp [probedSetLikelihood_apply, hm]
  rw [h_ite, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hle : S.card ≤ M := by simpa [Fintype.card_fin] using S.card_le_univ
  have hcompl : (Finset.univ.filter (fun m : Fin M ↦ m ∉ S)).card = M - S.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := (· ∈ S))
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rw [hcompl, Nat.cast_sub hle]

/-- **Subset-cardinality formula for the single-slot sensing rate** (lines 687–693):
when signal $x$ probes $S(x) \subseteq \mathrm{Fin}\,M$ with detection probability $p_1(x)$ and
false-alarm probability $p_0(x)$, Equation (14) depends only on $|S(x)|$. -/
theorem sensingRate_singleSlot_of_probedSet [NeZero M] (pX : X → ℝ) (hpX_sum : ∑ x : X, pX x = 1)
    (S : X → Finset (Fin M)) (p₁ p₀ : X → ℝ)
    (hp₁ : ∀ x, p₁ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, p₀ x ∈ Icc (0 : ℝ) 1) :
    singleSlotSensingRate pX (fun x m ↦ probedSetLikelihood (S x) (p₁ x) (p₀ x) m) =
      ∑ x : X, pX x *
        (Real.binEntropy (((S x).card * p₁ x + ((M : ℝ) - (S x).card) * p₀ x) / M) -
          ((S x).card * Real.binEntropy (p₁ x) +
            ((M : ℝ) - (S x).card) * Real.binEntropy (p₀ x)) / M) := by
  have hw0 : ∀ x m, 0 ≤ probedSetLikelihood (S x) (p₁ x) (p₀ x) m := fun x m ↦ by
    by_cases hm : m ∈ S x <;> simp [probedSetLikelihood_apply, hm, (hp₁ x).1, (hp₀ x).1]
  have hw1 : ∀ x m, probedSetLikelihood (S x) (p₁ x) (p₀ x) m ≤ 1 := fun x m ↦ by
    by_cases hm : m ∈ S x <;> simp [probedSetLikelihood_apply, hm, (hp₁ x).2, (hp₀ x).2]
  rw [sensingRate_singleSlot_eq pX hpX_sum _ hw0 hw1]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (pX x * ·) ?_
  rw [sum_comp_probedSetLikelihood (S x) (p₁ x) (p₀ x) (fun u ↦ u),
    sum_comp_probedSetLikelihood (S x) (p₁ x) (p₀ x) Real.binEntropy]

/-- Any two beam-selection families $S_1(x), S_2(x) \subseteq \mathrm{Fin}\,M$ with
$|S_1(x)| = |S_2(x)|$ and identical allocated power achieve the same single-slot sensing rate. -/
theorem sensingRate_singleSlot_probedSet_eq_of_card_eq [NeZero M] (pX : X → ℝ)
    (hpX_sum : ∑ x : X, pX x = 1)
    (S₁ S₂ : X → Finset (Fin M)) (hcard : ∀ x, (S₁ x).card = (S₂ x).card)
    (p₁ p₀ : X → ℝ) (hp₁ : ∀ x, p₁ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, p₀ x ∈ Icc (0 : ℝ) 1) :
    singleSlotSensingRate pX (fun x m ↦ probedSetLikelihood (S₁ x) (p₁ x) (p₀ x) m) =
      singleSlotSensingRate pX (fun x m ↦ probedSetLikelihood (S₂ x) (p₁ x) (p₀ x) m) := by
  rw [sensingRate_singleSlot_of_probedSet pX hpX_sum S₁ p₁ p₀ hp₁ hp₀,
    sensingRate_singleSlot_of_probedSet pX hpX_sum S₂ p₁ p₀ hp₁ hp₀]
  simp_rw [hcard]

end MemorylessSingleSlot

/-! ### 2. Exact $\mathsf{Q} = 1$ Bridges to `SystemModel` and `DynamicProgramming` -/

section SingleSlotCanonicalBridges

/-- **Exact Equation (13) bridge to `blockJointPMF`**:
for $\mathsf{Q} = 1$, `condEntropyRVReal S (X^1, Z^1)` under `blockJointPMF M K π` equals
`condEntropySingleSlot`. -/
theorem condEntropyRVReal_singleSlot_eq_condEntropySingleSlot {M : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy 1 X) :
    condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
        (blockJointPMF M K π).toMeasure =
      condEntropySingleSlot (fun x ↦ (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal)
        (fun x m ↦ (K x m true).toReal) := by
  rw [condEntropyRVReal_blockJointPMF_eq_blockCondEntropyExpansion, blockCondEntropyExpansion_def,
    condEntropySingleSlot_def, Finset.mul_sum]
  rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, Finset.mul_sum]
  have hD : ∀ z : Bool,
      (directedPolicyProb π (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ z)).toReal =
        (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal := fun z ↦ by
    rw [directedPolicyProb_def, Fin.prod_univ_one]
    have hzero : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
    rw [hzero]
    have hx0 : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ x) = Fin.elim0 := by
      funext k; exact Fin.elim0 k
    have hz0 : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ z) = Fin.elim0 := by
      funext k; exact Fin.elim0 k
    rw [hx0, hz0]
  have hpath : ∀ (z : Bool) (m : Fin M),
      pathLikelihood (fun z' x' m' ↦ (K x' m' z').toReal) (fun _ ↦ x) (fun _ ↦ z) m =
        (K x m z).toReal := fun z m ↦ by
    rw [pathLikelihood_def, Fin.prod_univ_one]
  have hfalse : ∀ m : Fin M, (K x m false).toReal = 1 - (K x m true).toReal := fun m ↦ by
    have h1 : (K x m true).toReal + (K x m false).toReal = 1 := by
      simpa [Fintype.sum_bool] using (K x m).sum_toReal_eq_one
    linarith
  change (∑ m : Fin M, (M : ℝ)⁻¹ *
        (directedPolicyProb π (fun _ ↦ x) (fun _ ↦ true)).toReal *
        pathLikelihood (fun z' x' m' ↦ (K x' m' z').toReal) (fun _ ↦ x) (fun _ ↦ true) m *
        Real.log ((∑ m' : Fin M,
          pathLikelihood (fun z' x' m'' ↦ (K x' m'' z').toReal) (fun _ ↦ x) (fun _ ↦ true) m') /
          pathLikelihood (fun z' x' m'' ↦ (K x' m'' z').toReal) (fun _ ↦ x) (fun _ ↦ true) m)) +
      (∑ m : Fin M, (M : ℝ)⁻¹ *
        (directedPolicyProb π (fun _ ↦ x) (fun _ ↦ false)).toReal *
        pathLikelihood (fun z' x' m' ↦ (K x' m' z').toReal) (fun _ ↦ x) (fun _ ↦ false) m *
        Real.log ((∑ m' : Fin M,
          pathLikelihood (fun z' x' m'' ↦ (K x' m'' z').toReal) (fun _ ↦ x) (fun _ ↦ false) m') /
          pathLikelihood (fun z' x' m'' ↦ (K x' m'' z').toReal) (fun _ ↦ x) (fun _ ↦ false) m)) = _
  simp_rw [hD, hpath, hfalse, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Exact Equation (14) bridge to `blockSensingRate`**:
for $\mathsf{Q} = 1$, `blockSensingRate M K π` equals `singleSlotSensingRate`. -/
theorem blockSensingRate_singleSlot_eq_singleSlotSensingRate {M : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy 1 X) :
    blockSensingRate M K π =
      singleSlotSensingRate (fun x ↦ (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal)
        (fun x m ↦ (K x m true).toReal) := by
  rw [blockSensingRate_singleSlot_eq_log_sub_condEntropy,
    condEntropyRVReal_singleSlot_eq_condEntropySingleSlot, singleSlotSensingRate_def]

/-- **Exact Equation (15) Jensen bound on `blockJointPMF`**:
for $\mathsf{Q} = 1$, `blockSensingRate M K π` is bounded above by the binary entropy of the
marginal feedback probability $P_{Z_1}(1)$ minus the expected conditional binary entropy. -/
theorem blockSensingRate_singleSlot_le_jensen {M : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy 1 X) :
    blockSensingRate M K π ≤
      Real.binEntropy (((blockJointPMF M K π).map (fun p ↦ p.2.2 0) true).toReal) -
        ∑ x : X, (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal *
          ((∑ m : Fin M, Real.binEntropy ((K x m true).toReal)) / M) := by
  classical
  have hpX_sum : (∑ x : X, (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal) = 1 :=
    (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0).sum_toReal_eq_one
  have hw1 : ∀ (x : X) (m : Fin M), (K x m true).toReal ≤ 1 := fun x m ↦ by
    have hsum : (K x m true).toReal + (K x m false).toReal = 1 := by
      simpa [Fintype.sum_bool] using (K x m).sum_toReal_eq_one
    linarith [ENNReal.toReal_nonneg (a := K x m false)]
  have hPZ : ((blockJointPMF M K π).map (fun p ↦ p.2.2 0) true).toReal =
      ∑ x : X, (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal *
        ((∑ m : Fin M, (K x m true).toReal) / M) := by
    rw [PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun p hp ↦ absurd (Finset.mem_univ p) hp),
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, ← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hm : ∀ s : Fin M,
        (∑ z : Fin 1 → Bool,
          (if true = z 0 then blockJointPMF M K π (s, fun _ ↦ x, z) else 0).toReal) =
        (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal *
          (K x s true).toReal := fun s ↦ by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
      change (if true = true then blockJointPMF M K π (s, fun _ ↦ x, fun _ ↦ true) else 0).toReal +
        (if true = false then blockJointPMF M K π (s, fun _ ↦ x, fun _ ↦ false) else 0).toReal = _
      simp only [↓reduceIte, Bool.true_eq_false, ENNReal.toReal_zero, add_zero,
        blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_one]
      have hz0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
      rw [hz0]
      have hx0 : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ x) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      have hz_el : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ true) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      rw [hx0, hz_el, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    trans ∑ s : Fin M, (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal *
        (K x s true).toReal
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hm s]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      congr 1
      split_ifs <;> rfl
    · rw [← Finset.mul_sum]
      ring
  rw [blockSensingRate_singleSlot_eq_singleSlotSensingRate, hPZ]
  exact sensingRate_singleSlot_le_jensen _ (fun _ ↦ ENNReal.toReal_nonneg) hpX_sum _
    (fun _ _ ↦ ENNReal.toReal_nonneg) hw1

/-- **Exact $\mathsf{Q} = 1$ sensing capacity and Bellman value equivalence**:
when $\mathsf{Q} = 1$ and the stage cost set `admissibleStagePolicies b B` is nonempty,
Definition 2's `sensingCapacity` equals Algorithm 1's `dpBellmanValue` at
`uniformInitialBelief M`. -/
theorem sensingCapacity_singleSlot_eq_dpBellmanValue {M : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ)
    (hA : (admissibleStagePolicies b B).Nonempty) :
    sensingCapacity M 1 K b B =
      dpBellmanValue (fun z x m ↦ (K x m z).toReal)
        (admissibleStagePolicies b B) 1 (uniformInitialBelief M) := by
  let W : Bool → X → Fin M → ℝ := fun z x m ↦ (K x m z).toReal
  have hW_nn : ∀ z x m, 0 ≤ W z x m := fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hW_sum : ∀ x m, W true x m + W false x m = 1 := fun x m ↦ by
    simpa [W, Fintype.sum_bool] using (K x m).sum_toReal_eq_one
  have hadm_eq : admissibleMarginalPolicies M 1 K b B =
      admissibleHistoryPolicies 1 (admissibleStagePolicies b B) := by
    refine Set.Subset.antisymm ?_
      (admissibleHistoryPolicies_subset_admissibleMarginalPolicies K b B)
    intro π hπ t x_prev z_prev
    have ht : t = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
    subst ht
    have hx : x_prev = Fin.elim0 := by funext k; exact Fin.elim0 k
    have hz : z_prev = Fin.elim0 := by funext k; exact Fin.elim0 k
    subst hx hz
    rw [mem_admissibleStagePolicies_iff]
    have h0 := hπ ⟨0, Nat.one_pos⟩
    have hsum_eq : (∑ p : Fin M × (Fin 1 → X) × (Fin 1 → Bool),
        (blockJointPMF M K π p).toReal * b (p.2.1 ⟨0, Nat.one_pos⟩)) =
        ∑ x : X, (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal * b x := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have h_x : (∑ y : Fin 1 → X, ∑ x : Fin M, ∑ z : Fin 1 → Bool,
            (blockJointPMF M K π (x, y, z)).toReal * b (y ⟨0, Nat.one_pos⟩)) =
          ∑ x : X, (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal * b x := by
        rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h_m : ∀ s : Fin M,
            (∑ z : Fin 1 → Bool,
              (blockJointPMF M K π (s, fun _ ↦ x, z)).toReal * b x) =
              (M : ℝ)⁻¹ * ((π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal * b x) := fun s ↦ by
          rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
          have hprob : ∀ zb : Bool,
              (blockJointPMF M K π (s, fun _ ↦ x, fun _ ↦ zb)).toReal =
                (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal *
                  (K x s zb).toReal :=
            fun zb ↦ by
              rw [blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_one,
                Fin.prod_univ_one]
              have hzero : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
              rw [hzero]
              have hx0 : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ x) = Fin.elim0 := by
                funext k; exact Fin.elim0 k
              have hz0 : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ zb) = Fin.elim0 := by
                funext k; exact Fin.elim0 k
              rw [hx0, hz0, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
                ENNReal.toReal_natCast]
          change (blockJointPMF M K π (s, fun _ ↦ x, fun _ ↦ true)).toReal * b x +
              (blockJointPMF M K π (s, fun _ ↦ x, fun _ ↦ false)).toReal * b x = _
          rw [hprob true, hprob false]
          have hKs : (K x s true).toReal + (K x s false).toReal = 1 := hW_sum x s
          calc (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal *
                  (K x s true).toReal * b x +
                (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal *
                  (K x s false).toReal * b x
              = (M : ℝ)⁻¹ * ((π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal * b x) *
                  ((K x s true).toReal + (K x s false).toReal) := by ring
            _ = (M : ℝ)⁻¹ * ((π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal * b x) := by
                rw [hKs, mul_one]
        change (∑ s : Fin M, ∑ z : Fin 1 → Bool,
            (blockJointPMF M K π (s, fun _ ↦ x, z)).toReal * b x) = _
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
        simp_rw [h_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
      exact h_x
    rwa [← hsum_eq]
  have hrate_eq : ∀ π : CausalInputPolicy 1 X,
      blockSensingRate M K π = dpHistoryPolicyValue W π (uniformInitialBelief M) := fun π ↦ by
    rw [blockSensingRate_singleSlot_eq_log_sub_condEntropy,
      dpHistoryPolicyValue_eq_log_sub_condEntropy]
  rw [sensingCapacity_def, hadm_eq,
    ← sSup_dpHistoryPolicyValue_eq_dpBellmanValue 1 W hW_nn hW_sum hA
      (isProbDist_uniformInitialBelief M)]
  congr 1
  ext R
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨π, hπ, rfl⟩; exact ⟨π, hπ, (hrate_eq π).symm⟩
  · rintro ⟨π, hπ, hR⟩; exact ⟨π, hπ, hR.symm.trans (hrate_eq π).symm⟩

end SingleSlotCanonicalBridges

end Papers.arxiv_2508_20997

end
