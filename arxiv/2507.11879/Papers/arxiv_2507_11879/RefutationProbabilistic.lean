module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11879.CounterexamplePacking
public import Papers.arxiv_2507_11879.RefutationIntegral
public import Papers.arxiv_2507_11879.RegionProperties
public import Papers.arxiv_2507_11879.SphericalSegmentIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Probabilistic Counterexamples and Formal Disproofs

This module proves that the asymptotic Gumbel limit theorems and auxiliary probabilistic claims in
Jie Ding, Xiang Wei, and Shuai Ma, *Asymptotic Critical Radii in Random Geometric Graphs over
Higher-dimensional Regions* (`arXiv:2507.11879v1`) fail on convex, simply connected, compact,
unit-volume regions satisfying Assumption I (`prismRegion d` for $d \ge 3$, and `unitCubeRegion d`
for $d \ge 4$):

- Second-moment packing bound (`secondMoment_avoid_union_le`) for the uniform $n$-point process
  $\chi_n$ ($s = 1, 2$), yielding $\Pr\{\rho(\chi_n; \delta/\kappa \ge k + 1) \le r_n\} \to 0$ and
  $\Pr\{E_n(K)\} \to 1$ (`eventEn`).
- Poisson point process $\mathcal{P}_n$ (`poissonPointProcessLaw`) and
  $\Pr\{\rho(\mathcal{P}_n; \delta \ge k + 1) \le r_n\} \to 0$ on `prismRegion d` ($d \ge 3$) and
  `unitCubeRegion d` ($d \ge 4$).
- Public disproof theorems (`refute_proposition_conclusion_1`,
  `refute_proposition_poisson_version`, `refute_proposition_appendix_1`, `refute_theorem2`,
  `refute_theorem3`, `refute_theorem3_unitCube`) using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### Section 1: Measure and Elementary Real Helpers -/

/-- `uniformRegionMeasure d Ω` is $\sigma$-finite for every region $\Omega \subset \mathbb{R}^d$. -/
scoped instance instSigmaFiniteUniformRegionMeasure (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) :
    SigmaFinite (uniformRegionMeasure d Ω) := by
  rw [uniformRegionMeasure_def]; infer_instance

/-- For a compact unit-volume region $\Omega$, `uniformRegionMeasure d Ω` is a probability
measure. -/
theorem isProbabilityMeasure_uniformRegionMeasure {d : ℕ} {Ω : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω) :
    IsProbabilityMeasure (uniformRegionMeasure d Ω) := by
  refine ⟨?_⟩
  rw [uniformRegionMeasure_def, Measure.restrict_apply_univ,
    ← ENNReal.ofReal_toReal hΩ.isCompact.measure_lt_top.ne, ← Measure.real_def,
    hΩ.volume_eq_one, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_uniformPointProcessLaw {d : ℕ} {Ω : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω) (n : ℕ) :
    IsProbabilityMeasure (uniformPointProcessLaw d Ω n) := by
  let := isProbabilityMeasure_uniformRegionMeasure hΩ
  rw [uniformPointProcessLaw_def]; infer_instance

private lemma uniformRegionMeasure_real_of_subset {d : ℕ} {Ω A : Set (EuclideanSpaceDim d)}
    (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) :
    (uniformRegionMeasure d Ω).real A = (volume : Measure (EuclideanSpaceDim d)).real A := by
  rw [uniformRegionMeasure_def, Measure.real_def, Measure.real_def, Measure.restrict_apply hA,
    Set.inter_eq_left.mpr hAΩ]

private lemma uniformRegionMeasure_real_diff {d : ℕ} {Ω A : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω) (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) :
    (uniformRegionMeasure d Ω).real (Ω \ A) = 1 - (uniformRegionMeasure d Ω).real A := by
  let := isProbabilityMeasure_uniformRegionMeasure hΩ
  rw [measureReal_sdiff hAΩ hA (measure_ne_top _ _),
    uniformRegionMeasure_real_of_subset hΩ.isCompact.isClosed.measurableSet Set.Subset.rfl,
    hΩ.volume_eq_one]

private lemma exp_neg_sub_two_sq_le_one_sub {a : ℝ} (ha1 : a ≤ 1 / 2) :
    Real.exp (-a - 2 * a ^ 2) ≤ 1 - a := by
  have h1a : 0 < 1 - a := by linarith
  have h1 : 1 / (1 - a) ≤ Real.exp (a + 2 * a ^ 2) :=
    calc 1 / (1 - a) = a / (1 - a) + 1 := by field_simp [h1a.ne']; ring
      _ ≤ Real.exp (a / (1 - a)) := Real.add_one_le_exp _
      _ ≤ Real.exp (a + 2 * a ^ 2) := Real.exp_le_exp.mpr ((div_le_iff₀ h1a).mpr (by nlinarith))
  have h2 := inv_anti₀ (div_pos one_pos h1a) h1
  rw [one_div, inv_inv, ← Real.exp_neg] at h2
  exact le_trans (le_of_eq (by congr 1; ring)) h2

private lemma one_add_sqrt_mul_pow_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε_ub : ε ≤ 1 / (8 * (d : ℝ) * √(d : ℝ))) : (1 + √(d : ℝ) * ε) ^ d ≤ 8 / 7 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hprod : (d : ℝ) * (√(d : ℝ) * ε) ≤ 1 / 8 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hε_ub hsd_pos.le) hd_pos.le).trans_eq ?_
    field_simp [hd_pos.ne', hsd_pos.ne']
  have hexp8 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8)
      (by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))] : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)))
    rw [← Real.exp_neg, neg_neg] at h2; linarith
  have h1 : (1 + √(d : ℝ) * ε) ^ d ≤ (Real.exp (√(d : ℝ) * ε)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (√(d : ℝ) * ε)]) d
  exact h1.trans ((Real.exp_nat_mul _ d).symm ▸ (Real.exp_le_exp.mpr hprod).trans hexp8)

private lemma eps_ub_quarter {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε_ub : ε ≤ 1 / (8 * (d : ℝ) * √(d : ℝ))) : ε ≤ 1 / (4 * √(d : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  exact hε_ub.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))

private lemma choose_ge_pow_div_four {s n : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hn : 2 ≤ n) :
    (n : ℝ) ^ s / 4 ≤ (n.choose s : ℝ) := by
  rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
  · simp only [pow_one, Nat.choose_one_right]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      obtain ⟨hint, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha' := hf a (Finset.mem_insert_self _ _)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha'.add hint, (integral_add ha' hint).trans (by rw [heq])⟩

/-! ### Section 2: Second-Moment Packing Lemma for the Uniform $n$-Point Process -/

/-- The event that exactly `s` of the `n` points fall in `B` and the remaining `n - s` points
fall in `Ω \ N`. -/
def exactBoxEvent {d : ℕ} (Ω B N : Set (EuclideanSpaceDim d)) (s n : ℕ) :
    Set (Fin n → EuclideanSpaceDim d) :=
  {Ψ | ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
    (∀ v ∈ S, Ψ v ∈ B) ∧ (∀ v, v ∉ S → Ψ v ∈ Ω \ N)}

@[simp]
theorem mem_exactBoxEvent_iff {d : ℕ} (Ω B N : Set (EuclideanSpaceDim d)) (s n : ℕ)
    (Ψ : Fin n → EuclideanSpaceDim d) :
    Ψ ∈ exactBoxEvent Ω B N s n ↔
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (∀ v ∈ S, Ψ v ∈ B) ∧ (∀ v, v ∉ S → Ψ v ∈ Ω \ N) :=
  Iff.rfl

private def boxRect {d n : ℕ} (Ω B N : Set (EuclideanSpaceDim d)) (S : Finset (Fin n)) :
    Set (Fin n → EuclideanSpaceDim d) :=
  Set.univ.pi fun v ↦ if v ∈ S then B else Ω \ N

private lemma exactBoxEvent_eq_biUnion {d : ℕ} (Ω B N : Set (EuclideanSpaceDim d)) (s n : ℕ) :
    exactBoxEvent Ω B N s n =
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, boxRect Ω B N S := by
  ext Ψ; simp only [mem_exactBoxEvent_iff, Set.mem_iUnion, boxRect, Set.mem_univ_pi]
  refine ⟨fun ⟨S, hS, hB, hN⟩ ↦ ⟨S, hS, fun v ↦ by
      split_ifs with hv <;> [exact hB v hv; exact hN v hv]⟩,
    fun ⟨S, hS, h⟩ ↦ ⟨S, hS, fun v hv ↦ by simpa [hv] using h v,
      fun v hv ↦ by simpa [hv] using h v⟩⟩

private lemma measurableSet_boxRect {d n : ℕ} {Ω B N : Set (EuclideanSpaceDim d)}
    (hΩ : MeasurableSet Ω) (hB : MeasurableSet B) (hN : MeasurableSet N)
    (S : Finset (Fin n)) : MeasurableSet (boxRect Ω B N S) :=
  MeasurableSet.univ_pi fun v ↦ by split_ifs <;> [exact hB; exact hΩ.diff hN]

/-- `exactBoxEvent Ω B N s n` is measurable whenever `Ω`, `B`, `N` are measurable. -/
theorem measurableSet_exactBoxEvent {d : ℕ} {Ω B N : Set (EuclideanSpaceDim d)}
    (hΩ : MeasurableSet Ω) (hB : MeasurableSet B) (hN : MeasurableSet N) (s n : ℕ) :
    MeasurableSet (exactBoxEvent Ω B N s n) :=
  exactBoxEvent_eq_biUnion Ω B N s n ▸
    Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_boxRect hΩ hB hN S

private lemma pairwiseDisjoint_boxRect {d n : ℕ} {Ω B N : Set (EuclideanSpaceDim d)}
    (hBN : B ⊆ N) (s : ℕ) :
    ((Finset.univ : Finset (Fin n)).powersetCard s : Set (Finset (Fin n))).PairwiseDisjoint
      (boxRect Ω B N) := by
  intro S₁ hS₁ S₂ hS₂ hne; rw [Function.onFun, Set.disjoint_left]; intro Ψ hΨ₁ hΨ₂
  have hc₁ := (Finset.mem_powersetCard.mp hS₁).2; have hc₂ := (Finset.mem_powersetCard.mp hS₂).2
  rcases Finset.not_subset.mp (fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by omega))) with
    ⟨v, hv₁, hv₂⟩
  exact (by simpa [boxRect, hv₂] using hΨ₂ v (Set.mem_univ v) : Ψ v ∈ Ω \ N).2
    (hBN (by simpa [boxRect, hv₁] using hΨ₁ v (Set.mem_univ v)))

/-- Exact probability of `exactBoxEvent Ω B N s n` under `uniformPointProcessLaw d Ω n`. -/
theorem measureReal_exactBoxEvent {d n s : ℕ} {Ω B N : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω) (hB : MeasurableSet B) (hN : MeasurableSet N)
    (hBN : B ⊆ N) (hNΩ : N ⊆ Ω) :
    (uniformPointProcessLaw d Ω n).real (exactBoxEvent Ω B N s n) =
      (n.choose s : ℝ) * ((volume : Measure (EuclideanSpaceDim d)).real B) ^ s *
        (1 - (volume : Measure (EuclideanSpaceDim d)).real N) ^ (n - s) := by
  let := isProbabilityMeasure_uniformPointProcessLaw hΩ n
  rw [exactBoxEvent_eq_biUnion, measureReal_biUnion_finset (pairwiseDisjoint_boxRect hBN s)
    (fun S _ ↦ measurableSet_boxRect hΩ.isCompact.isClosed.measurableSet hB hN S)]
  have hrect (S : Finset (Fin n)) (hSc : S.card = s) :
      (uniformPointProcessLaw d Ω n).real (boxRect Ω B N S) =
        ((volume : Measure (EuclideanSpaceDim d)).real B) ^ s *
          (1 - (volume : Measure (EuclideanSpaceDim d)).real N) ^ (n - s) := by
    rw [uniformPointProcessLaw_def, ProbabilityTheory.uniformSampleMeasure_def, Measure.real_def,
      boxRect, Measure.pi_pi, ENNReal.toReal_prod]
    change ∏ v : Fin n, (uniformRegionMeasure d Ω).real (if v ∈ S then B else Ω \ N) = _
    rw [← Finset.prod_mul_prod_compl S,
      Finset.prod_congr (s₁ := S) rfl (g := fun _ ↦ (volume : Measure (EuclideanSpaceDim d)).real B)
        fun v hv ↦ by simp only [hv, ↓reduceIte,
          uniformRegionMeasure_real_of_subset hB (hBN.trans hNΩ)],
      Finset.prod_congr (s₁ := Sᶜ) rfl
        (g := fun _ ↦ 1 - (volume : Measure (EuclideanSpaceDim d)).real N)
        fun v hv ↦ by simp only [Finset.mem_compl.mp hv, ↓reduceIte,
          uniformRegionMeasure_real_diff hΩ hN hNΩ, uniformRegionMeasure_real_of_subset hN hNΩ],
      Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin, hSc]
  rw [Finset.sum_congr rfl fun S hS ↦ hrect S (Finset.mem_powersetCard.mp hS).2,
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_fin, mul_assoc]

private def boxRect₂ {d n : ℕ} (Ω B₁ N₁ B₂ N₂ : Set (EuclideanSpaceDim d))
    (S₁ S₂ : Finset (Fin n)) : Set (Fin n → EuclideanSpaceDim d) :=
  Set.univ.pi fun v ↦ if v ∈ S₁ then B₁ else if v ∈ S₂ then B₂ else Ω \ (N₁ ∪ N₂)

/-- Pairwise intersection upper bound for `exactBoxEvent` on disjoint neighborhoods. -/
theorem measureReal_exactBoxEvent_inter_le {d n s : ℕ}
    {Ω B₁ N₁ B₂ N₂ : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω)
    (hB₁ : MeasurableSet B₁) (hN₁ : MeasurableSet N₁)
    (hB₂ : MeasurableSet B₂) (hN₂ : MeasurableSet N₂)
    (hB₁N₁ : B₁ ⊆ N₁) (hB₂N₂ : B₂ ⊆ N₂) (hN₁Ω : N₁ ⊆ Ω) (hN₂Ω : N₂ ⊆ Ω)
    (hdisj : Disjoint N₁ N₂) {b a : ℝ}
    (hb₁ : (volume : Measure (EuclideanSpaceDim d)).real B₁ = b)
    (hb₂ : (volume : Measure (EuclideanSpaceDim d)).real B₂ = b)
    (ha₁ : (volume : Measure (EuclideanSpaceDim d)).real N₁ = a)
    (ha₂ : (volume : Measure (EuclideanSpaceDim d)).real N₂ = a)
    (h2s : 2 * s ≤ n) (h2a : 2 * a ≤ 1) :
    (uniformPointProcessLaw d Ω n).real
        (exactBoxEvent Ω B₁ N₁ s n ∩ exactBoxEvent Ω B₂ N₂ s n) ≤
      ((n.choose s : ℝ) * b ^ s * (1 - a) ^ (n - s)) ^ 2 / (1 - a) ^ (2 * s) := by
  let := isProbabilityMeasure_uniformPointProcessLaw hΩ n
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard s)).filter (fun p ↦ Disjoint p.1 p.2)
  have hinter : exactBoxEvent Ω B₁ N₁ s n ∩ exactBoxEvent Ω B₂ N₂ s n =
      ⋃ p ∈ P, boxRect₂ Ω B₁ N₁ B₂ N₂ p.1 p.2 := by
    ext Ψ
    simp only [Set.mem_inter_iff, mem_exactBoxEvent_iff, Set.mem_iUnion, P, Finset.mem_filter,
      Finset.mem_product, boxRect₂, Set.mem_univ_pi]
    constructor
    · rintro ⟨⟨S₁, hS₁, hB₁', hN₁'⟩, ⟨S₂, hS₂, hB₂', hN₂'⟩⟩
      refine ⟨(S₁, S₂), ⟨⟨hS₁, hS₂⟩, Finset.disjoint_left.mpr fun v h1 h2 ↦
        Set.disjoint_left.mp hdisj (hB₁N₁ (hB₁' v h1)) (hB₂N₂ (hB₂' v h2))⟩, fun v ↦ by
        split_ifs with hv₁ hv₂ <;> [exact hB₁' v hv₁; exact hB₂' v hv₂;
          exact ⟨(hN₁' v hv₁).1, fun hU ↦ hU.elim (hN₁' v hv₁).2 (hN₂' v hv₂).2⟩]⟩
    · rintro ⟨⟨S₁, S₂⟩, ⟨⟨hS₁, hS₂⟩, hSdisj⟩, h⟩
      refine ⟨⟨S₁, hS₁, fun v hv₁ ↦ by simpa [hv₁] using h v, fun v hv₁ ↦ ?_⟩,
        ⟨S₂, hS₂, fun v hv₂ ↦ by simpa [Finset.disjoint_right.mp hSdisj hv₂, hv₂] using h v,
          fun v hv₂ ↦ ?_⟩⟩
      · by_cases hv₂ : v ∈ S₂
        · have hv : Ψ v ∈ B₂ := by simpa [hv₁, hv₂] using h v
          exact ⟨hN₂Ω (hB₂N₂ hv), fun h1 ↦ Set.disjoint_left.mp hdisj h1 (hB₂N₂ hv)⟩
        · have hd : Ψ v ∈ Ω \ (N₁ ∪ N₂) := by simpa [hv₁, hv₂] using h v
          exact ⟨hd.1, fun h1 ↦ hd.2 (Or.inl h1)⟩
      · by_cases hv₁ : v ∈ S₁
        · have hv : Ψ v ∈ B₁ := by simpa [hv₁] using h v
          exact ⟨hN₁Ω (hB₁N₁ hv), fun h2 ↦ Set.disjoint_left.mp hdisj (hB₁N₁ hv) h2⟩
        · have hd : Ψ v ∈ Ω \ (N₁ ∪ N₂) := by simpa [hv₁, hv₂] using h v
          exact ⟨hd.1, fun h2 ↦ hd.2 (Or.inr h2)⟩
  have hPdisj : (P : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint
      (fun p ↦ boxRect₂ Ω B₁ N₁ B₂ N₂ p.1 p.2) := by
    intro p hp q hq hne; rw [Function.onFun, Set.disjoint_left]; intro Ψ hΨp hΨq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powersetCard] at hp hq
    by_cases h1 : p.1 ≠ q.1
    · rcases Finset.not_subset.mp
        (fun hs ↦ h1 (Finset.eq_of_subset_of_card_le hs (by omega))) with ⟨v, hvp, hvq⟩
      have hvB₁ : Ψ v ∈ B₁ := by simpa [boxRect₂, hvp] using hΨp v (Set.mem_univ v)
      by_cases hvq₂ : v ∈ q.2
      · exact Set.disjoint_left.mp hdisj (hB₁N₁ hvB₁)
          (hB₂N₂ (by simpa [boxRect₂, hvq, hvq₂] using hΨq v (Set.mem_univ v)))
      · exact (by simpa [boxRect₂, hvq, hvq₂] using hΨq v (Set.mem_univ v) :
          Ψ v ∈ Ω \ (N₁ ∪ N₂)).2 (Or.inl (hB₁N₁ hvB₁))
    · push Not at h1
      have h2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      rcases Finset.not_subset.mp
        (fun hs ↦ h2 (Finset.eq_of_subset_of_card_le hs (by omega))) with ⟨v, hvp, hvq⟩
      have hvp₁ : v ∉ p.1 := Finset.disjoint_right.mp hp.2 hvp
      have hvB₂ : Ψ v ∈ B₂ := by simpa [boxRect₂, hvp₁, hvp] using hΨp v (Set.mem_univ v)
      exact (by simpa [boxRect₂, h1 ▸ hvp₁, hvq] using hΨq v (Set.mem_univ v) :
        Ψ v ∈ Ω \ (N₁ ∪ N₂)).2 (Or.inr (hB₂N₂ hvB₂))
  have hvolU : (volume : Measure (EuclideanSpaceDim d)).real (N₁ ∪ N₂) = 2 * a := by
    rw [measureReal_union hdisj hN₂ ((measure_mono hN₁Ω).trans_lt hΩ.isCompact.measure_lt_top).ne
      ((measure_mono hN₂Ω).trans_lt hΩ.isCompact.measure_lt_top).ne, ha₁, ha₂]; ring
  have hrect2 (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ P) :
      (uniformPointProcessLaw d Ω n).real (boxRect₂ Ω B₁ N₁ B₂ N₂ p.1 p.2) =
        b ^ (2 * s) * (1 - 2 * a) ^ (n - 2 * s) := by
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
    rw [uniformPointProcessLaw_def, ProbabilityTheory.uniformSampleMeasure_def, Measure.real_def,
      boxRect₂, Measure.pi_pi, ENNReal.toReal_prod]
    let g : Fin n → ℝ := fun v ↦ (uniformRegionMeasure d Ω).real
      (if v ∈ p.1 then B₁ else if v ∈ p.2 then B₂ else Ω \ (N₁ ∪ N₂))
    change ∏ v : Fin n, g v = _
    rw [← Finset.prod_mul_prod_compl (p.1 ∪ p.2) g, Finset.prod_union hp.2,
      Finset.prod_congr (s₁ := p.1) rfl (g := fun _ ↦ b) fun v hv ↦ by
        simp only [g, hv, ↓reduceIte, uniformRegionMeasure_real_of_subset hB₁ (hB₁N₁.trans hN₁Ω),
          hb₁],
      Finset.prod_congr (s₁ := p.2) rfl (g := fun _ ↦ b) fun v hv ↦ by
        simp only [g, Finset.disjoint_right.mp hp.2 hv, hv, ↓reduceIte,
          uniformRegionMeasure_real_of_subset hB₂ (hB₂N₂.trans hN₂Ω), hb₂],
      Finset.prod_congr (s₁ := (p.1 ∪ p.2)ᶜ) rfl (g := fun _ ↦ 1 - 2 * a) fun v hv ↦ by
        have hnv : v ∉ p.1 ∧ v ∉ p.2 := not_or.mp (Finset.mem_union.not.mp (Finset.mem_compl.mp hv))
        simp only [g, hnv.1, hnv.2, ↓reduceIte,
          uniformRegionMeasure_real_diff hΩ (hN₁.union hN₂) (Set.union_subset hN₁Ω hN₂Ω),
          uniformRegionMeasure_real_of_subset (hN₁.union hN₂) (Set.union_subset hN₁Ω hN₂Ω), hvolU],
      Finset.prod_const, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      Finset.card_union_of_disjoint hp.2, hp.1.1.2, hp.1.2.2, ← pow_add, ← two_mul]
  rw [hinter, measureReal_biUnion_finset hPdisj fun p _ ↦ MeasurableSet.univ_pi fun v ↦ by
      split_ifs <;> [exact hB₁; exact hB₂; exact hΩ.isCompact.isClosed.measurableSet.diff
        (hN₁.union hN₂)],
    Finset.sum_congr rfl hrect2, Finset.sum_const, nsmul_eq_mul]
  have hPcard : (P.card : ℝ) ≤ (n.choose s : ℝ) ^ 2 := by
    have hle := Finset.card_filter_le (((Finset.univ : Finset (Fin n)).powersetCard s) ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard s)) (fun p ↦ Disjoint p.1 p.2)
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_fin, ← sq] at hle
    exact_mod_cast hle
  have hb_nn : 0 ≤ b := hb₁ ▸ measureReal_nonneg; have h1a_pos : 0 < 1 - a := by linarith
  have hpow_le : (1 - 2 * a) ^ (n - 2 * s) ≤ ((1 - a) ^ (n - s)) ^ 2 / (1 - a) ^ (2 * s) := by
    rw [le_div_iff₀ (pow_pos h1a_pos _)]
    calc (1 - 2 * a) ^ (n - 2 * s) * (1 - a) ^ (2 * s)
      ≤ ((1 - a) ^ 2) ^ (n - 2 * s) * (1 - a) ^ (2 * s) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg a]) _) (pow_nonneg h1a_pos.le _)
      _ = ((1 - a) ^ (n - s)) ^ 2 := by
          rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm (n - s) 2]; congr 1; omega
  refine (mul_le_mul hPcard (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hb_nn _))
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul b, mul_comm s 2]; ring

/-- Abstract second-moment upper bound: if a finite family of measurable events `(E j)` on a
probability space each have probability `p` and pairwise intersections `≤ p ^ 2 / c`, then the
probability that none of the `E j` occurs is bounded by `1 / m + (1 / c - 1)`, where
`m = (card ι) * p`. -/
theorem secondMoment_avoid_union_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsProbabilityMeasure μ] {E : ι → Set α}
    (hE : ∀ j, MeasurableSet (E j)) {p c : ℝ} (hc : 0 < c)
    (hp : ∀ j, μ.real (E j) = p)
    (hinter : ∀ j j', j ≠ j' → μ.real (E j ∩ E j') ≤ p ^ 2 / c)
    (hm_pos : 0 < (Fintype.card ι : ℝ) * p) :
    μ.real {x | ∀ j : ι, x ∉ E j} ≤
      1 / ((Fintype.card ι : ℝ) * p) + (1 / c - 1) := by
  classical
  let Z : α → ℝ := fun x ↦ ∑ j : ι, (E j).indicator (fun _ ↦ (1 : ℝ)) x
  let m : ℝ := (Fintype.card ι : ℝ) * p
  let A : Set α := {x | ∀ j : ι, x ∉ E j}
  have hA_meas : MeasurableSet A :=
    (show A = (⋃ j : ι, E j)ᶜ by ext x; simp [A]) ▸ (MeasurableSet.iUnion hE).compl
  have hind_int (j : ι) : Integrable ((E j).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hE j)
  obtain ⟨hZ_int, hZ_sum⟩ := integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hind_int j
  have hZ_sq_eq (x : α) :
      (Z x) ^ 2 = ∑ j : ι, ∑ j' : ι, (E j ∩ E j').indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    by_cases h1 : x ∈ E j <;> by_cases h2 : x ∈ E j' <;> simp [h1, h2]
  have hinner_int (j : ι) := integrable_and_integral_finset_sum (μ := μ) Finset.univ
    (f := fun j' x ↦ (E j ∩ E j').indicator (fun _ ↦ (1 : ℝ)) x)
    fun j' _ ↦ (integrable_const (1 : ℝ)).indicator ((hE j).inter (hE j'))
  obtain ⟨hZ_sq_int', hZ_sq_sum⟩ :=
    integrable_and_integral_finset_sum Finset.univ fun j _ ↦ (hinner_int j).1
  have hZ_sq_int : Integrable (fun x ↦ (Z x) ^ 2) μ := by simp_rw [hZ_sq_eq]; exact hZ_sq_int'
  have hEZ : ∫ x, Z x ∂μ = m := by
    rw [hZ_sum]; simp_rw [integral_indicator_const _ (hE _), smul_eq_mul, mul_one, hp]; simp [m]
  have hEZ_sq : ∫ x, (Z x) ^ 2 ∂μ ≤ m + m ^ 2 / c := by
    simp_rw [hZ_sq_eq]; rw [hZ_sq_sum]
    have hinner (j : ι) :
        ∫ x, (∑ j' : ι, (E j ∩ E j').indicator (fun _ ↦ (1 : ℝ)) x) ∂μ ≤
          p + (Fintype.card ι : ℝ) * (p ^ 2 / c) := by
      rw [(hinner_int j).2]
      simp_rw [integral_indicator_const _ ((hE _).inter (hE _)), smul_eq_mul, mul_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Set.inter_self, hp j]
      gcongr
      have h1 : ∑ j' ∈ Finset.univ.erase j, μ.real (E j ∩ E j') ≤
          ∑ _j' ∈ Finset.univ.erase j, (p ^ 2 / c) :=
        Finset.sum_le_sum fun j' hj' ↦ hinter j j' (Finset.ne_of_mem_erase hj').symm
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_erase_le.trans (by simp))) (by positivity))
    exact (Finset.sum_le_sum fun j _ ↦ hinner j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [m]; ring)
  have hsub_int : Integrable (fun x ↦ (Z x) ^ 2 - 2 * m * Z x) μ :=
    hZ_sq_int.sub (hZ_int.const_mul (2 * m))
  have hdev_eq (x : α) : (Z x - m) ^ 2 = ((Z x) ^ 2 - 2 * m * Z x) + m ^ 2 := by ring
  have hdev_int : Integrable (fun x ↦ (Z x - m) ^ 2) μ := by
    simp_rw [hdev_eq]; exact hsub_int.add (integrable_const (m ^ 2))
  have hdev_val : ∫ x, (Z x - m) ^ 2 ∂μ = (∫ x, (Z x) ^ 2 ∂μ) - m ^ 2 := by
    simp_rw [hdev_eq]
    rw [integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hZ_sq_int (hZ_int.const_mul (2 * m)), integral_const_mul, hEZ,
      integral_const, probReal_univ, one_smul]; ring
  have hmarkov : m ^ 2 * μ.real A ≤ ∫ x, (Z x - m) ^ 2 ∂μ := by
    have hcongr : ∫ x in A, (Z x - m) ^ 2 ∂μ = ∫ _x in A, m ^ 2 ∂μ :=
      setIntegral_congr_fun hA_meas fun x hx ↦ by
        rw [show Z x = 0 from Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hx j) _]; ring
    have hset : ∫ x in A, (Z x - m) ^ 2 ∂μ = m ^ 2 * μ.real A := by
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    exact hset ▸ setIntegral_le_integral hdev_int (Eventually.of_forall fun x ↦ sq_nonneg _)
  have hbound : m ^ 2 * μ.real A ≤ m + (1 / c - 1) * m ^ 2 := hmarkov.trans
    (by rw [hdev_val]; linarith [show m + m ^ 2 / c - m ^ 2 = m + (1 / c - 1) * m ^ 2 by ring])
  change 0 < m at hm_pos
  change μ.real A ≤ 1 / m + (1 / c - 1)
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hm_pos)).mpr
    (by linarith : μ.real A * m ^ 2 ≤ m + (1 / c - 1) * m ^ 2)
  refine hdiv.trans_eq ?_
  field_simp [hm_pos.ne', hc.ne']

/-! ### Section 3: Unified Edge-Packing Asymptotic Engine -/

/-- Packing grid count $m_n = \lfloor (1 - 4 r_n) / (3 r_n) \rfloor$ along each of the $d - 2$
edge directions. -/
noncomputable def packGridCount (d k : ℕ) (ξ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((1 - 4 * criticalRadiusSeq d k ξ n) / (3 * criticalRadiusSeq d k ξ n))

theorem packGridCount_def (d k : ℕ) (ξ : ℝ) (n : ℕ) :
    packGridCount d k ξ n =
      Nat.floor ((1 - 4 * criticalRadiusSeq d k ξ n) / (3 * criticalRadiusSeq d k ξ n)) := by
  rfl

private lemma packGridCount_eventually_bounds {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ξ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      0 < criticalRadiusSeq d k ξ n ∧ criticalRadiusSeq d k ξ n ≤ 1 / 16 ∧
      4 * criticalRadiusSeq d k ξ n +
        3 * (packGridCount d k ξ n : ℝ) * criticalRadiusSeq d k ξ n ≤ 1 ∧
      1 / (6 * criticalRadiusSeq d k ξ n) ≤ (packGridCount d k ξ n : ℝ) := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_criticalRadiusLogNum_atTop d k ξ).eventually (eventually_gt_atTop 0),
    (tendsto_criticalRadiusSeq_zero (by omega : 2 ≤ d) k ξ).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with n hn hL hr_le
  have hr_pos := criticalRadiusSeq_pos (by omega : 2 ≤ d) (by omega) hL
  set r := criticalRadiusSeq d k ξ n
  have hfl_le : (packGridCount d k ξ n : ℝ) ≤ (1 - 4 * r) / (3 * r) :=
    Nat.floor_le (div_nonneg (by linarith) (by linarith))
  refine ⟨hr_pos, hr_le, by linarith [(le_div_iff₀ (by linarith : 0 < 3 * r)).mp hfl_le],
    le_trans (by rw [div_sub_one (by linarith : 3 * r ≠ 0),
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith) (Nat.sub_one_lt_floor _).le⟩

private lemma tendsto_rpow_div_log_rpow_atTop {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ γ) atTop atTop := by
  refine Tendsto.comp (g := fun x : ℝ ↦ x ^ δ / (Real.log x) ^ γ) ?_ tendsto_natCast_atTop_atTop
  by_cases hγ0 : γ = 0
  · subst hγ0; simpa using tendsto_rpow_atTop hδ
  · have hγp : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hpow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (δ / γ)) ^ γ) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hγp.ne'] using
        (Real.continuous_rpow_const hγ).continuousAt.tendsto.comp
          (isLittleO_log_rpow_atTop (show 0 < δ / γ by positivity)).tendsto_div_nhds_zero
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
        (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
            exact Real.rpow_pos_of_pos (div_pos (Real.log_pos hx)
              (Real.rpow_pos_of_pos (by linarith) _)) _))
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [Pi.inv_apply]
    rw [Real.div_rpow (Real.log_pos hx).le (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hγp.ne', inv_div]

private structure EdgePacking (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) where
  hΩ : IsUnitVolumeCompactRegion d Ω
  B : ∀ {m : ℕ}, ℝ → (Fin (d - 2) → Fin m) → Set (EuclideanSpaceDim d)
  N : ∀ {m : ℕ}, ℝ → (Fin (d - 2) → Fin m) → Set (EuclideanSpaceDim d)
  K : ℝ
  c_box : ℝ
  ε : ℝ
  hK : 0 < K
  hc_box : 0 < c_box
  hε : 0 < ε
  hbeta : (1 + √(d : ℝ) * ε) ^ d * (2 * ((d : ℝ) - 1)) / (K * (d : ℝ)) ≤
    6 / 7 * (((d : ℝ) - 2) / (d : ℝ))
  hB_meas : ∀ {m : ℕ} (r : ℝ) (j : Fin (d - 2) → Fin m), MeasurableSet (B r j)
  hN_meas : ∀ {m : ℕ} (r : ℝ) (j : Fin (d - 2) → Fin m), MeasurableSet (N r j)
  hN_sub : ∀ {m : ℕ} (r : ℝ) (j : Fin (d - 2) → Fin m), N r j ⊆ Ω
  hBN : ∀ {m : ℕ} {r : ℝ}, 0 < r → 4 * r + 3 * (m : ℝ) * r ≤ 1 →
    ∀ j : Fin (d - 2) → Fin m, B r j ⊆ N r j
  hdisj : ∀ {m : ℕ} {r : ℝ}, 0 < r → Pairwise (Function.onFun Disjoint (N (m := m) r))
  hB_vol : ∀ {m : ℕ} {r : ℝ}, 0 < r → ∀ j : Fin (d - 2) → Fin m,
    (volume : Measure (EuclideanSpaceDim d)).real (B r j) = c_box * (ε * r) ^ d
  hN_eq : ∀ {m : ℕ} {r : ℝ}, 0 < r → 4 * r + 3 * (m : ℝ) * r ≤ 1 →
    ∀ j j' : Fin (d - 2) → Fin m,
      (volume : Measure (EuclideanSpaceDim d)).real (N r j) =
        (volume : Measure (EuclideanSpaceDim d)).real (N r j')
  hN_le : ∀ {m : ℕ} {r : ℝ}, 0 < r → ∀ j : Fin (d - 2) → Fin m,
    (volume : Measure (EuclideanSpaceDim d)).real (N r j) ≤
      (1 + √(d : ℝ) * ε) ^ d * ballVolume d r / K
  hdist : ∀ {m : ℕ} {r : ℝ}, 0 < r → ∀ j : Fin (d - 2) → Fin m,
    ∀ x ∈ B r j, ∀ y ∈ Ω, dist x y ≤ r → y ∈ N r j

private lemma edgePacking_hbeta {d : ℕ} (hd : 3 ≤ d) {K ε : ℝ} (hε : 0 < ε)
    (hε_ub : ε ≤ 1 / (8 * (d : ℝ) * √(d : ℝ))) (hK : 0 < K)
    (hlin : 16 / 7 * ((d : ℝ) - 1) ≤ 6 / 7 * K * ((d : ℝ) - 2)) :
    (1 + √(d : ℝ) * ε) ^ d * (2 * ((d : ℝ) - 1)) / (K * (d : ℝ)) ≤
      6 / 7 * (((d : ℝ) - 2) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < K * (d : ℝ))]
  have h1 := mul_le_mul_of_nonneg_right (one_add_sqrt_mul_pow_le (by omega) hε hε_ub)
    (show 0 ≤ 2 * ((d : ℝ) - 1) by linarith)
  have h2 : 6 / 7 * (((d : ℝ) - 2) / (d : ℝ)) * (K * (d : ℝ)) = 6 / 7 * K * ((d : ℝ) - 2) := by
    field_simp [hd_pos.ne']
  linarith

private noncomputable def prismEdgePacking {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε_ub : ε ≤ 1 / (8 * (d : ℝ) * √(d : ℝ))) : EdgePacking d (prismRegion d) :=
  { hΩ := isUnitVolumeCompactRegion_prismRegion hd, B := prismPackBox d ε, N := prismPackNbhd d ε,
    K := 12, c_box := 1 / 16, ε := ε, hK := by norm_num, hc_box := by norm_num, hε := hε,
    hbeta := edgePacking_hbeta hd hε hε_ub (by norm_num) (by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith),
    hB_meas := measurableSet_prismPackBox d ε, hN_meas := measurableSet_prismPackNbhd d ε,
    hN_sub := prismPackNbhd_subset_prismRegion d ε,
    hBN := fun hr hm ↦ prismPackBox_subset_prismPackNbhd hd hε (eps_ub_quarter (by omega) hε_ub)
      hr hm,
    hdisj := fun hr ↦ pairwise_disjoint_prismPackNbhd hd (eps_ub_quarter (by omega) hε_ub) hr,
    hB_vol := fun hr j ↦ by rw [volume_real_prismPackBox hd hε hr j]; ring,
    hN_eq := fun hr hm ↦ volume_real_prismPackNbhd_eq hd (eps_ub_quarter (by omega) hε_ub) hr hm,
    hN_le := fun hr ↦ volume_real_prismPackNbhd_le hd hε hr,
    hdist := fun hr _ _ hx _ hy hxy ↦ dist_le_imp_mem_prismPackNbhd hε hr hx hy hxy }

private noncomputable def cubeEdgePacking {d : ℕ} (hd : 4 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε_ub : ε ≤ 1 / (8 * (d : ℝ) * √(d : ℝ))) : EdgePacking d (unitCubeRegion d) :=
  { hΩ := isUnitVolumeCompactRegion_unitCubeRegion (by omega), B := cubePackBox d ε,
    N := cubePackNbhd d ε, K := 4, c_box := 1, ε := ε, hK := by norm_num, hc_box := one_pos,
    hε := hε,
    hbeta := edgePacking_hbeta (by omega) hε hε_ub (by norm_num) (by
      have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith),
    hB_meas := measurableSet_cubePackBox d ε, hN_meas := measurableSet_cubePackNbhd d ε,
    hN_sub := cubePackNbhd_subset_unitCubeRegion d ε,
    hBN := fun hr hm ↦ cubePackBox_subset_cubePackNbhd (by omega) hε
      (eps_ub_quarter (by omega) hε_ub) hr hm,
    hdisj := fun hr ↦
      pairwise_disjoint_cubePackNbhd (by omega) (eps_ub_quarter (by omega) hε_ub) hr,
    hB_vol := fun hr j ↦ by rw [volume_real_cubePackBox hε hr j, one_mul],
    hN_eq := fun hr hm ↦
      volume_real_cubePackNbhd_eq (by omega) (eps_ub_quarter (by omega) hε_ub) hr hm,
    hN_le := fun hr ↦ volume_real_cubePackNbhd_le (by omega) hε hr,
    hdist := fun hr _ _ hx _ hy hxy ↦ dist_le_imp_mem_cubePackNbhd hε hr hx hy hxy }

private noncomputable def EdgePacking.nbhdVol {d : ℕ} {Ω : Set (EuclideanSpaceDim d)}
    (pk : EdgePacking d Ω) (k : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  if hm : 0 < packGridCount d k ξ n then
    (volume : Measure (EuclideanSpaceDim d)).real
      (pk.N (criticalRadiusSeq d k ξ n) (fun _ ↦ ⟨0, hm⟩))
  else 0

private lemma EdgePacking.tendsto_asymptotics {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ξ : ℝ)
    {Ω : Set (EuclideanSpaceDim d)} (pk : EdgePacking d Ω) :
    Tendsto (pk.nbhdVol k ξ) atTop (𝓝 0) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      Tendsto (fun n : ℕ ↦ ((packGridCount d k ξ n : ℝ) ^ (d - 2)) *
        (n.choose s : ℝ) * (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) ^ s *
          (1 - pk.nbhdVol k ξ n) ^ (n - s)) atTop atTop) ∧
    Tendsto (fun n : ℕ ↦ ((packGridCount d k ξ n : ℝ) ^ (d - 2)) *
      ((n : ℝ) * (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d)) *
        Real.exp (-((n : ℝ) * pk.nbhdVol k ξ n))) atTop atTop := by
  let a := pk.nbhdVol k ξ
  have hε := pk.hε
  have ha_nn (n : ℕ) : 0 ≤ a n := by
    dsimp [a, EdgePacking.nbhdVol]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  have ha_le : ∀ᶠ n : ℕ in atTop,
      a n ≤ (1 + √(d : ℝ) * pk.ε) ^ d * ballVolume d (criticalRadiusSeq d k ξ n) / pk.K := by
    filter_upwards [packGridCount_eventually_bounds hd k ξ] with n ⟨hr_pos, _, _, _⟩
    dsimp [a, EdgePacking.nbhdVol]; split_ifs with hm
    · exact pk.hN_le hr_pos _
    · exact div_nonneg (mul_nonneg (by positivity) (ballVolume_nonneg hr_pos.le)) pk.hK.le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcd_pos := criticalRadiusDenomCoeff_pos (by omega : 2 ≤ d)
  have hr0 := tendsto_criticalRadiusSeq_zero (by omega : 2 ≤ d) k ξ
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hb0 : Tendsto (fun n : ℕ ↦ ballVolume d (criticalRadiusSeq d k ξ n)) atTop (𝓝 0) := by
      simp_rw [ballVolume_eq_unitBallVolume_mul_pow]
      simpa [zero_pow (by omega : d ≠ 0)] using (hr0.pow d).const_mul (unitBallVolume d)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hb0.const_mul ((1 + √(d : ℝ) * pk.ε) ^ d)).div_const pk.K)
      (Eventually.of_forall ha_nn) ha_le
  set γ : ℝ := ((d : ℝ) - 2) / (d : ℝ); set θ : ℝ := 13 / 14 * γ; set δ : ℝ := 1 / 14 * γ
  have hγ_pos : 0 < γ := div_pos (by linarith) hd_pos
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set C_grid : ℝ := (1 / 6 * (criticalRadiusDenomCoeff d / 2) ^ (1 / (d : ℝ))) ^ (d - 2)
  have hC_grid_pos : 0 < C_grid := by dsimp [C_grid]; positivity
  have hratio := tendsto_criticalRadiusLogNum_div_log d k ξ
  have hL_hi := hratio.eventually (gt_mem_nhds (show (1 : ℝ) < 13 / 12 by norm_num))
  have hL_lo := hratio.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hna_bound : ∀ᶠ n : ℕ in atTop, (n : ℝ) * a n ≤ θ * Real.log (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 1, ha_le, hL_hi, hL_lo] with n hn ha_n hhi hlo
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    have hL_pos : 0 < criticalRadiusLogNum d k ξ n := by linarith [(lt_div_iff₀ hlog_pos).mp hlo]
    have hnV : (n : ℝ) * ballVolume d (criticalRadiusSeq d k ξ n) =
        2 * ((d : ℝ) - 1) / (d : ℝ) * criticalRadiusLogNum d k ξ n := by
      rw [ballVolume_eq_unitBallVolume_mul_pow,
        criticalRadiusSeq_pow_d (by omega) (by omega) hL_pos, criticalRadiusDenomCoeff_def]
      field_simp [hd_pos.ne', (show (d : ℝ) - 1 ≠ 0 by linarith), (unitBallVolume_pos d).ne',
        hn_pos.ne']
    calc (n : ℝ) * a n
      ≤ (1 + √(d : ℝ) * pk.ε) ^ d * (2 * ((d : ℝ) - 1)) / (pk.K * (d : ℝ)) *
          criticalRadiusLogNum d k ξ n := (mul_le_mul_of_nonneg_left ha_n hn_pos.le).trans_eq
          (by rw [mul_div_assoc', ← mul_assoc, mul_comm (n : ℝ), mul_assoc, hnV]; ring)
      _ ≤ (6 / 7 * γ) * (13 / 12 * Real.log (n : ℝ)) :=
          mul_le_mul pk.hbeta ((div_lt_iff₀ hlog_pos).mp hhi).le hL_pos.le (by positivity)
      _ = θ * Real.log (n : ℝ) := by dsimp [θ]; ring
  have hna_sq_zero : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * (a n) ^ 2) atTop (𝓝 0) := by
    have hlog_sq_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
      have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      refine ((by simpa using ho.pow 2 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2)
          atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Function.comp_apply, div_pow, ← Real.rpow_natCast (n ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by positivity)]; norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlog_sq_div.const_mul (2 * θ ^ 2))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop 1, hna_bound] with n hn hna
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hn_pos.le (ha_nn n)) hna 2) (by norm_num : (0 : ℝ) ≤ 2))
      hn_pos.le
    exact le_trans (le_of_eq (by field_simp [hn_pos.ne'])) (hdiv.trans_eq (by ring))
  have hnb_atTop :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d))
        atTop atTop := by
    refine (Tendsto.const_mul_atTop (div_pos (mul_pos pk.hc_box (pow_pos pk.hε d)) hcd_pos)
      (tendsto_criticalRadiusLogNum_atTop d k ξ)).congr' ?_
    filter_upwards [eventually_gt_atTop 1, hL_lo] with n hn hlo
    have hlog_pos := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    have hL_pos : 0 < criticalRadiusLogNum d k ξ n := by linarith [(lt_div_iff₀ hlog_pos).mp hlo]
    rw [mul_pow, criticalRadiusSeq_pow_d (by omega) (by omega) hL_pos]
    field_simp [(Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), hcd_pos.ne']
  have hcore : ∀ᶠ n : ℕ in atTop,
      C_grid * ((n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ γ) ≤
        ((packGridCount d k ξ n : ℝ) ^ (d - 2)) * Real.exp (-((n : ℝ) * a n)) := by
    filter_upwards [eventually_gt_atTop 1, hna_bound, hL_hi, hL_lo,
      packGridCount_eventually_bounds hd k ξ] with n hn hna hhi hlo ⟨hr_pos, _, _, hfl_ge⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    have hL_pos : 0 < criticalRadiusLogNum d k ξ n := by linarith [(lt_div_iff₀ hlog_pos).mp hlo]
    have hL_le2 : criticalRadiusLogNum d k ξ n ≤ 2 * Real.log (n : ℝ) := by
      linarith [(div_lt_iff₀ hlog_pos).mp hhi]
    have hexp_ge : (n : ℝ) ^ (-θ) ≤ Real.exp (-((n : ℝ) * a n)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)), neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg hna)
    have hinv_r : 1 / 6 * (criticalRadiusDenomCoeff d / 2) ^ (1 / (d : ℝ)) *
        ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (d : ℝ)) ≤ 1 / (6 * criticalRadiusSeq d k ξ n) := by
      rw [le_div_iff₀ (by positivity : 0 < 6 * criticalRadiusSeq d k ξ n),
        criticalRadiusSeq_def, ← criticalRadiusLogNum_def]
      set L := criticalRadiusLogNum d k ξ n; set c := criticalRadiusDenomCoeff d
      have hprod_eq : 1 / 6 * (c / 2) ^ (1 / (d : ℝ)) *
          ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (d : ℝ)) *
          (6 * (L / (c * (n : ℝ))) ^ (1 / (d : ℝ))) =
          (L / (2 * Real.log (n : ℝ))) ^ (1 / (d : ℝ)) := by
        rw [show 1 / 6 * (c / 2) ^ (1 / (d : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (d : ℝ)) *
            (6 * (L / (c * (n : ℝ))) ^ (1 / (d : ℝ))) = ((c / 2) ^ (1 / (d : ℝ)) *
              ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (d : ℝ))) *
              (L / (c * (n : ℝ))) ^ (1 / (d : ℝ)) by ring,
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hcd_pos.ne', hn_pos.ne', hlog_pos.ne']
      rw [hprod_eq]
      exact (Real.rpow_le_rpow (by positivity) ((div_le_one (by positivity)).mpr hL_le2)
        (by positivity)).trans_eq (Real.one_rpow _)
    have hm_pow_ge : C_grid * ((n : ℝ) ^ γ / (Real.log (n : ℝ)) ^ γ) ≤
        (packGridCount d k ξ n : ℝ) ^ (d - 2) := by
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (hinv_r.trans hfl_ge) (d - 2))
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / Real.log (n : ℝ)) ^ (1 / (d : ℝ))),
        ← Real.rpow_mul (by positivity), Real.div_rpow hn_pos.le hlog_pos.le,
        show 1 / (d : ℝ) * ((d - 2 : ℕ) : ℝ) = γ by
          rw [Nat.cast_sub (by omega : 2 ≤ d)]; dsimp [γ]; ring]
    have hpow_add : (n : ℝ) ^ γ * (n : ℝ) ^ (-θ) = (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp [θ, δ]; ring
    exact (le_of_eq (by rw [← hpow_add]; ring)).trans
      (mul_le_mul hm_pow_ge hexp_ge (by positivity) (by positivity))
  have hdiv_top := tendsto_rpow_div_log_rpow_atTop hδ_pos hγ_pos.le
  refine ⟨ha0, fun s hs1 hs2 ↦ ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop
      (by positivity : 0 < C_grid * Real.exp (-1) / 4) hdiv_top)
    filter_upwards [eventually_ge_atTop 2, hcore,
      hnb_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      hna_sq_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      ha0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hc hnb hnasq ha_h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hb_nn : 0 ≤ pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d :=
      nonneg_of_mul_nonneg_right (by linarith) hn_pos
    have hpow_ge : (1 : ℝ) / 4 ≤ (n.choose s : ℝ) *
        (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) ^ s := by
      have h1 : (1 : ℝ) / 4 ≤ (n : ℝ) ^ s / 4 *
          (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) ^ s := by
        rw [← mul_div_right_comm, ← mul_pow]; linarith [one_le_pow₀ hnb (n := s)]
      exact h1.trans (mul_le_mul_of_nonneg_right (choose_ge_pow_div_four hs1 hs2 hn)
        (pow_nonneg hb_nn s))
    have h1a_ge : Real.exp (-((n : ℝ) * a n)) * Real.exp (-1) ≤ (1 - a n) ^ (n - s) := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_two_sq_le_one_sub ha_h) (n - s)
      rw [← Real.exp_nat_mul] at hpow
      have hns_le : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
      refine le_trans ?_ hpow
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ha_nn n])
    calc (C_grid * Real.exp (-1) / 4) * ((n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ γ)
      ≤ (((packGridCount d k ξ n : ℝ) ^ (d - 2)) * Real.exp (-((n : ℝ) * a n))) *
          ((n.choose s : ℝ) * (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) ^ s) *
            Real.exp (-1) := (le_of_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul hc hpow_ge (by norm_num) (by positivity))
            (Real.exp_pos _).le)
      _ ≤ _ := (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h1a_ge
          (by have := mul_nonneg (show 0 ≤ (packGridCount d k ξ n : ℝ) ^ (d - 2) by positivity)
                (le_trans (by norm_num) hpow_ge); linarith))
  · refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hC_grid_pos hdiv_top)
    filter_upwards [hcore, hnb_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hc hnb
    exact (hc.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnb (by positivity)) (Real.exp_pos _).le)

private lemma packGridCount_pos_of_le {d k n : ℕ} {ξ : ℝ} (hr : 0 < criticalRadiusSeq d k ξ n)
    (h : 1 / (6 * criticalRadiusSeq d k ξ n) ≤ (packGridCount d k ξ n : ℝ)) :
    0 < packGridCount d k ξ n := by
  by_contra h0; push Not at h0
  have hfl0 : (packGridCount d k ξ n : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h0
  linarith [show 0 < 1 / (6 * criticalRadiusSeq d k ξ n) by positivity]

private lemma tendsto_avoid_exactBoxEvent_zero {d : ℕ} (hd : 3 ≤ d) (k s : ℕ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (ξ : ℝ) {Ω : Set (EuclideanSpaceDim d)}
    (pk : EdgePacking d Ω) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
      {Ψ | ∀ j : Fin (d - 2) → Fin (packGridCount d k ξ n),
        Ψ ∉ exactBoxEvent Ω (pk.B (criticalRadiusSeq d k ξ n) j)
          (pk.N (criticalRadiusSeq d k ξ n) j) s n}) atTop (𝓝 0) := by
  let a := pk.nbhdVol k ξ
  obtain ⟨ha0, hEZ_top, _⟩ := pk.tendsto_asymptotics hd k ξ
  have hEZ := hEZ_top s hs1 hs2
  have hupper : Tendsto (fun n : ℕ ↦
      1 / (((packGridCount d k ξ n : ℝ) ^ (d - 2)) * (n.choose s : ℝ) *
        (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) ^ s * (1 - a n) ^ (n - s)) +
      (1 / (1 - a n) ^ (2 * s) - 1)) atTop (𝓝 0) := by
    have h1a : Tendsto (fun n : ℕ ↦ (1 - a n) ^ (2 * s)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ha0).pow (2 * s)
    have h2 : Tendsto (fun n : ℕ ↦ 1 / (1 - a n) ^ (2 * s) - 1) atTop (𝓝 0) := by
      convert ((tendsto_const_nhds (x := (1 : ℝ))).div h1a one_ne_zero).sub
        (tendsto_const_nhds (x := (1 : ℝ))) using 1; norm_num
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hEZ).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (2 * s), packGridCount_eventually_bounds hd k ξ,
    hEZ.eventually (eventually_gt_atTop (0 : ℝ)),
    ha0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
    n hn ⟨hr_pos, _, hm_le, hfl_ge⟩ hEZp ha_s
  let := isProbabilityMeasure_uniformPointProcessLaw pk.hΩ n
  have hm_pos := packGridCount_pos_of_le hr_pos hfl_ge
  have ha_eq (j : Fin (d - 2) → Fin (packGridCount d k ξ n)) :
      (volume : Measure (EuclideanSpaceDim d)).real (pk.N (criticalRadiusSeq d k ξ n) j) = a n := by
    dsimp [a, EdgePacking.nbhdVol]; simp only [hm_pos, ↓reduceDIte]; exact pk.hN_eq hr_pos hm_le j _
  set b_n := pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d
  set p_n := (n.choose s : ℝ) * b_n ^ s * (1 - a n) ^ (n - s)
  have hcard : (Fintype.card (Fin (d - 2) → Fin (packGridCount d k ξ n)) : ℝ) =
      (packGridCount d k ξ n : ℝ) ^ (d - 2) := by simp [Fintype.card_pi]
  simpa only [hcard, p_n, b_n, mul_assoc] using secondMoment_avoid_union_le
    (μ := uniformPointProcessLaw d Ω n)
    (E := fun j : Fin (d - 2) → Fin (packGridCount d k ξ n) ↦
      exactBoxEvent Ω (pk.B (criticalRadiusSeq d k ξ n) j)
        (pk.N (criticalRadiusSeq d k ξ n) j) s n)
    (fun j ↦ measurableSet_exactBoxEvent pk.hΩ.isCompact.isClosed.measurableSet
      (pk.hB_meas _ j) (pk.hN_meas _ j) s n)
    (p := p_n) (c := (1 - a n) ^ (2 * s)) (pow_pos (by linarith) _)
    (fun j ↦ by
      rw [measureReal_exactBoxEvent pk.hΩ (pk.hB_meas _ j) (pk.hN_meas _ j)
        (pk.hBN hr_pos hm_le j) (pk.hN_sub _ j), pk.hB_vol hr_pos j, ha_eq j])
    (fun j j' hne ↦ measureReal_exactBoxEvent_inter_le pk.hΩ (pk.hB_meas _ j) (pk.hN_meas _ j)
      (pk.hB_meas _ j') (pk.hN_meas _ j') (pk.hBN hr_pos hm_le j) (pk.hBN hr_pos hm_le j')
      (pk.hN_sub _ j) (pk.hN_sub _ j') (pk.hdisj hr_pos hne) (pk.hB_vol hr_pos j)
      (pk.hB_vol hr_pos j') (ha_eq j) (ha_eq j') hn (by linarith))
    (by rw [hcard]; dsimp [p_n, b_n] at *; linarith)

/-! ### Section 4: Uniform $n$-Point Process Refutations -/

private lemma tendsto_prob_minDegree_zero_of_packing {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ξ : ℝ)
    {Ω : Set (EuclideanSpaceDim d)} (pk : EdgePacking d Ω) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
      {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_avoid_exactBoxEvent_zero hd k 1 le_rfl (by omega) ξ pk)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (k + 1), packGridCount_eventually_bounds hd k ξ] with
    n hn ⟨hr_pos, _, _, _⟩
  let := isProbabilityMeasure_uniformPointProcessLaw pk.hΩ n
  refine measureReal_mono (fun Ψ hΨ j hΨj ↦ ?_) (measure_ne_top _ _)
  rcases (mem_exactBoxEvent_iff _ _ _ _ _ _).mp hΨj with ⟨S, hS, hB, hN⟩
  rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2 with ⟨i, rfl⟩
  refine exists_isolated_implies_not_minDegreeCriticalRadius_le hn hr_pos.le Ψ
    ⟨i, fun w hwi ↦ ?_⟩ hΨ
  have hΨw := hN w (by simpa using hwi)
  by_contra hle; push Not at hle
  exact hΨw.2 (pk.hdist hr_pos j (Ψ i) (hB i (Finset.mem_singleton_self i)) (Ψ w) hΨw.1 hle)

private lemma tendsto_prob_vertexConn_zero_of_minDegree {d : ℕ} (k : ℕ) (ξ : ℝ)
    {Ω : Set (EuclideanSpaceDim d)} (hΩ : IsUnitVolumeCompactRegion d Ω)
    (hmin : Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
      {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
      {Ψ | vertexConnectivityCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmin
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (k + 1)] with n hn
  let := isProbabilityMeasure_uniformPointProcessLaw hΩ n
  exact measureReal_mono (fun Ψ hΨ ↦
    (minDegreeCriticalRadius_le_vertexConnectivityCriticalRadius Ψ (by simpa using hn)).trans hΨ)
    (measure_ne_top _ _)

/-- On `prismRegion d` ($d \ge 3$), $\Pr\{\rho(\chi_n; \delta \ge k + 1) \le r_n\} \to 0$. -/
theorem tendsto_prob_minDegreeCriticalRadius_le_prismRegion_zero {d : ℕ} (hd : 3 ≤ d)
    (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d (prismRegion d) n).real
      {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n}) atTop (𝓝 0) :=
  tendsto_prob_minDegree_zero_of_packing hd k ξ (prismEdgePacking hd
    (by have : (0 : ℝ) < d := (by exact_mod_cast (by omega : 0 < d)); positivity) le_rfl)

/-- On `prismRegion d` ($d \ge 3$), $\Pr\{\rho(\chi_n; \kappa \ge k + 1) \le r_n\} \to 0$. -/
theorem tendsto_prob_vertexConnectivityCriticalRadius_le_prismRegion_zero {d : ℕ} (hd : 3 ≤ d)
    (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d (prismRegion d) n).real
      {Ψ | vertexConnectivityCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
      atTop (𝓝 0) :=
  tendsto_prob_vertexConn_zero_of_minDegree k ξ (isUnitVolumeCompactRegion_prismRegion hd)
    (tendsto_prob_minDegreeCriticalRadius_le_prismRegion_zero hd k ξ)

/-- On `unitCubeRegion d` ($d \ge 4$), $\Pr\{\rho(\chi_n; \delta \ge k + 1) \le r_n\} \to 0$. -/
theorem tendsto_prob_minDegreeCriticalRadius_le_unitCubeRegion_zero {d : ℕ} (hd : 4 ≤ d)
    (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d (unitCubeRegion d) n).real
      {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n}) atTop (𝓝 0) :=
  tendsto_prob_minDegree_zero_of_packing (by omega) k ξ (cubeEdgePacking hd
    (by have : (0 : ℝ) < d := (by exact_mod_cast (by omega : 0 < d)); positivity) le_rfl)

/-- On `unitCubeRegion d` ($d \ge 4$), $\Pr\{\rho(\chi_n; \kappa \ge k + 1) \le r_n\} \to 0$. -/
theorem tendsto_prob_vertexConnectivityCriticalRadius_le_unitCubeRegion_zero {d : ℕ} (hd : 4 ≤ d)
    (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d (unitCubeRegion d) n).real
      {Ψ | vertexConnectivityCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
      atTop (𝓝 0) :=
  tendsto_prob_vertexConn_zero_of_minDegree k ξ
    (isUnitVolumeCompactRegion_unitCubeRegion (by omega))
    (tendsto_prob_minDegreeCriticalRadius_le_unitCubeRegion_zero hd k ξ)

/-- The small-cluster event $E_n(K)$: there exists a subset $U$ of at least two points of $\chi_n$
of diameter at most $K r$ having at most $k$ outside points within distance $r$ of $U$. -/
def eventEn (d n k : ℕ) (K r : ℝ) : Set (Fin n → EuclideanSpaceDim d) :=
  {Ψ | ∃ U : Finset (Fin n), 2 ≤ U.card ∧
    (∀ u ∈ U, ∀ v ∈ U, dist (Ψ u) (Ψ v) ≤ K * r) ∧
    (Finset.univ.filter fun w ↦ w ∉ U ∧ ∃ u ∈ U, dist (Ψ u) (Ψ w) ≤ r).card ≤ k}

@[simp]
theorem mem_eventEn_iff (d n k : ℕ) (K r : ℝ) (Ψ : Fin n → EuclideanSpaceDim d) :
    Ψ ∈ eventEn d n k K r ↔
      ∃ U : Finset (Fin n), 2 ≤ U.card ∧
        (∀ u ∈ U, ∀ v ∈ U, dist (Ψ u) (Ψ v) ≤ K * r) ∧
        (Finset.univ.filter fun w ↦ w ∉ U ∧ ∃ u ∈ U, dist (Ψ u) (Ψ w) ≤ r).card ≤ k :=
  Iff.rfl

/-- On `prismRegion d` ($d \ge 3$), for every $K > 0$, $\Pr\{E_n(K)\} \to 1$. -/
theorem tendsto_prob_eventEn_prismRegion_one {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ξ : ℝ)
    {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d (prismRegion d) n).real
      (eventEn d n k K (criticalRadiusSeq d k ξ n))) atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set ε : ℝ := min (1 / (8 * (d : ℝ) * √(d : ℝ))) (K / √(d : ℝ))
  have hε : 0 < ε := lt_min (by positivity) (div_pos hK hsd_pos)
  have hεK : √(d : ℝ) * ε ≤ K :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hsd_pos.le).trans_eq
      (mul_div_cancel₀ K hsd_pos.ne')
  have havoid := tendsto_avoid_exactBoxEvent_zero hd k 2 (by omega) le_rfl ξ
    (prismEdgePacking hd hε (min_le_left _ _))
  dsimp only [prismEdgePacking] at havoid
  have hlo : Tendsto (fun n : ℕ ↦ 1 - (uniformPointProcessLaw d (prismRegion d) n).real
      {Ψ | ∀ j : Fin (d - 2) → Fin (packGridCount d k ξ n),
        Ψ ∉ exactBoxEvent (prismRegion d) (prismPackBox d ε (criticalRadiusSeq d k ξ n) j)
          (prismPackNbhd d ε (criticalRadiusSeq d k ξ n) j) 2 n}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub havoid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [packGridCount_eventually_bounds hd k ξ] with n ⟨hr_pos, _, _, _⟩
    let := isProbabilityMeasure_uniformPointProcessLaw (isUnitVolumeCompactRegion_prismRegion hd) n
    let Uset : Set (Fin n → EuclideanSpaceDim d) :=
      ⋃ j : Fin (d - 2) → Fin (packGridCount d k ξ n),
        exactBoxEvent (prismRegion d) (prismPackBox d ε (criticalRadiusSeq d k ξ n) j)
          (prismPackNbhd d ε (criticalRadiusSeq d k ξ n) j) 2 n
    have hUmeas : MeasurableSet Uset := MeasurableSet.iUnion fun j ↦
      measurableSet_exactBoxEvent (isClosed_prismRegion d).measurableSet
        (measurableSet_prismPackBox d ε _ j) (measurableSet_prismPackNbhd d ε _ j) 2 n
    have hsub : Uset ⊆ eventEn d n k K (criticalRadiusSeq d k ξ n) := by
      intro Ψ hΨ; rcases Set.mem_iUnion.mp hΨ with ⟨j, hΨj⟩
      rcases (mem_exactBoxEvent_iff _ _ _ _ _ _).mp hΨj with ⟨S, hS, hB, hN⟩
      refine ⟨S, (Finset.mem_powersetCard.mp hS).2.ge, fun u hu v hv ↦
        (diam_prismPackBox_le hε hr_pos (hB u hu) (hB v hv)).trans
          (mul_le_mul_of_nonneg_right hεK hr_pos.le), ?_⟩
      have hempty : (Finset.univ.filter fun w ↦ w ∉ S ∧
          ∃ u ∈ S, dist (Ψ u) (Ψ w) ≤ criticalRadiusSeq d k ξ n) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hwS, u, huS, hduw⟩
        exact (hN w hwS).2 (dist_le_imp_mem_prismPackNbhd hε hr_pos (hB u huS) (hN w hwS).1 hduw)
      rw [hempty, Finset.card_empty]; exact Nat.zero_le k
    rw [show {Ψ | ∀ j : Fin (d - 2) → Fin (packGridCount d k ξ n),
        Ψ ∉ exactBoxEvent (prismRegion d) (prismPackBox d ε (criticalRadiusSeq d k ξ n) j)
          (prismPackNbhd d ε (criticalRadiusSeq d k ξ n) j) 2 n} = Usetᶜ by ext Ψ; simp [Uset],
      probReal_compl_eq_one_sub hUmeas, sub_sub_cancel]
    exact measureReal_mono hsub (measure_ne_top _ _)
  · refine Eventually.of_forall fun n ↦ ?_
    let := isProbabilityMeasure_uniformPointProcessLaw (isUnitVolumeCompactRegion_prismRegion hd) n
    exact measureReal_le_one

/-! ### Section 5: Poisson Point Process $\mathcal{P}_n$ and Critical-Radius Convergence -/

/-- The law of the homogeneous Poisson point process $\mathcal{P}_n$ of intensity $n$ over a
region $\Omega \subset \mathbb{R}^d$. -/
noncomputable def poissonPointProcessLaw (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (n : ℕ) :
    Measure (PointConfig (EuclideanSpaceDim d)) :=
  ProbabilityTheory.poissonConfigMeasure (n : ℝ≥0) (uniformRegionMeasure d Ω)

theorem poissonPointProcessLaw_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (n : ℕ) :
    poissonPointProcessLaw d Ω n =
      ProbabilityTheory.poissonConfigMeasure (n : ℝ≥0) (uniformRegionMeasure d Ω) := by
  rfl

/-- The event that every point in a configuration $\omega$ has at least $m$ distinct neighbors
within closed Euclidean distance $r$. -/
def poissonMinDegreeAtLeast (d m : ℕ) (r : ℝ) : Set (PointConfig (EuclideanSpaceDim d)) :=
  {ω | ∀ x ∈ ω.pts, m ≤ ((ω.pts \ {x}) ∩ Metric.closedBall x r).ncard}

@[simp]
theorem mem_poissonMinDegreeAtLeast_iff (d m : ℕ) (r : ℝ)
    (ω : PointConfig (EuclideanSpaceDim d)) :
    ω ∈ poissonMinDegreeAtLeast d m r ↔
      ∀ x ∈ ω.pts, m ≤ ((ω.pts \ {x}) ∩ Metric.closedBall x r).ncard :=
  Iff.rfl

/-- The minimum-degree critical transmission radius $\rho(\omega; \delta \ge m)$ for a point
configuration $\omega$. -/
noncomputable def poissonMinDegreeCriticalRadius {d : ℕ}
    (ω : PointConfig (EuclideanSpaceDim d)) (m : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ω ∈ poissonMinDegreeAtLeast d m r}

theorem poissonMinDegreeCriticalRadius_def {d : ℕ}
    (ω : PointConfig (EuclideanSpaceDim d)) (m : ℕ) :
    poissonMinDegreeCriticalRadius ω m =
      sInf {r : ℝ | 0 ≤ r ∧ ω ∈ poissonMinDegreeAtLeast d m r} := by
  rfl

/-- Exact threshold characterization of `poissonMinDegreeCriticalRadius` on finite point
configurations with strictly more than `m` points. -/
theorem poissonMinDegreeCriticalRadius_le_iff {d : ℕ}
    {ω : PointConfig (EuclideanSpaceDim d)} (hfin : ω.pts.Finite) {m : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hm : m < ω.pts.ncard) :
    poissonMinDegreeCriticalRadius ω m ≤ r ↔ ω ∈ poissonMinDegreeAtLeast d m r := by
  classical
  rcases hfin.exists_finset_coe with ⟨F, hF⟩
  have hF_card : F.card = ω.pts.ncard := by rw [← hF, Set.ncard_coe_finset]
  set A : Set ℝ := {s : ℝ | 0 ≤ s ∧ ω ∈ poissonMinDegreeAtLeast d m s}
  have hne : A.Nonempty := by
    rcases hfin.isBounded.subset_closedBall (0 : EuclideanSpaceDim d) with ⟨R₀, hR₀⟩
    refine ⟨2 * max R₀ 0, by positivity, fun x hx ↦ ?_⟩
    have hsub : ω.pts \ {x} ⊆ Metric.closedBall x (2 * max R₀ 0) := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      have hx0 := (Metric.mem_closedBall.mp (hR₀ hx)).trans (le_max_left R₀ 0)
      have hy0 := (Metric.mem_closedBall.mp (hR₀ hy.1)).trans (le_max_left R₀ 0)
      linarith [dist_triangle y 0 x, dist_comm (0 : EuclideanSpaceDim d) x]
    have hdiff : ω.pts \ {x} = ((F.erase x : Finset (EuclideanSpaceDim d)) : Set _) := by
      ext y; simp [← hF, and_comm]
    rw [Set.inter_eq_left.mpr hsub, hdiff, Set.ncard_coe_finset,
      Finset.card_erase_of_mem (Finset.mem_coe.mp (hF.symm ▸ hx)), hF_card]; omega
  rw [poissonMinDegreeCriticalRadius_def]
  refine ⟨fun hsInf ↦ ?_, fun hmem ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, hmem⟩⟩
  let D : Finset ℝ := ((F ×ˢ F).image fun p ↦ dist p.1 p.2).filter (r < ·)
  have hs₀ : ∃ s₀ > r, ∀ s, r ≤ s → s < s₀ →
      (ω ∈ poissonMinDegreeAtLeast d m s ↔ ω ∈ poissonMinDegreeAtLeast d m r) := by
    refine ⟨if hD : D.Nonempty then D.min' hD else r + 1,
      by split_ifs with hD <;> [exact (Finset.mem_filter.mp (D.min'_mem hD)).2; linarith],
      fun s hrs hss₀ ↦ forall₂_congr fun x hx ↦ ?_⟩
    have heq : (ω.pts \ {x}) ∩ Metric.closedBall x s = (ω.pts \ {x}) ∩ Metric.closedBall x r := by
      ext y; simp only [Set.mem_inter_iff, Metric.mem_closedBall]
      refine and_congr_right fun hy ↦ ⟨fun hle ↦ ?_, fun hle ↦ hle.trans hrs⟩
      by_contra hgt; push Not at hgt
      have hmemD : dist y x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(y, x), Finset.mem_product.mpr ⟨Finset.mem_coe.mp (hF.symm ▸ hy.1),
          Finset.mem_coe.mp (hF.symm ▸ hx)⟩, rfl⟩, hgt⟩
      have hDne : D.Nonempty := ⟨_, hmemD⟩
      simp only [hDne, ↓reduceDIte] at hss₀; linarith [D.min'_le _ hmemD]
    rw [heq]
  rcases hs₀ with ⟨s₀, hs₀, heq⟩
  rcases exists_lt_of_csInf_lt hne (hsInf.trans_lt hs₀) with ⟨s, hsA, hss₀⟩
  exact (heq (max s r) (le_max_right s r) (max_lt hss₀ hs₀)).mp fun x hx ↦
    (hsA.2 x hx).trans (Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (le_max_left s r)))
      ((hfin.sdiff (t := {x})).inter_of_left _))

private lemma isLocallyFiniteMeasure_uniformRegionMeasure (d : ℕ)
    (Ω : Set (EuclideanSpaceDim d)) : IsLocallyFiniteMeasure (uniformRegionMeasure d Ω) := by
  rw [uniformRegionMeasure_def]; infer_instance

private lemma nullSingletonClass_uniformRegionMeasure {d : ℕ} (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpaceDim d)) : NullSingletonClass (uniformRegionMeasure d Ω) := by
  have : Nontrivial (EuclideanSpaceDim d) := ⟨0, WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), fun h ↦ by
    have := congrArg (fun v : EuclideanSpaceDim d ↦ v ⟨0, hd⟩) h; norm_num at this⟩
  refine ⟨fun x ↦ ?_⟩
  rw [uniformRegionMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private lemma poisson_void_outside {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpaceDim d)}
    (hΩ : MeasurableSet Ω) (n : ℕ) : (poissonPointProcessLaw d Ω n) {ω | ¬ ω.pts ⊆ Ω} = 0 := by
  let := isLocallyFiniteMeasure_uniformRegionMeasure d Ω
  let := nullSingletonClass_uniformRegionMeasure hd Ω
  have h1 := ProbabilityTheory.poissonConfigMeasure_inter_eq_empty (n : ℝ≥0)
    (uniformRegionMeasure d Ω) hΩ.compl
  rw [show uniformRegionMeasure d Ω Ωᶜ = 0 by
      rw [uniformRegionMeasure_def, Measure.restrict_apply hΩ.compl, Set.compl_inter_self,
        measure_empty], mul_zero, ENNReal.expNeg_zero, ENNReal.coe_one] at h1
  rw [poissonPointProcessLaw_def,
    show {ω : PointConfig (EuclideanSpaceDim d) | ¬ ω.pts ⊆ Ω} =
      {ω : PointConfig (EuclideanSpaceDim d) | ω.pts ∩ Ωᶜ = ∅}ᶜ by
        ext ω; simp [Set.subset_def, Set.eq_empty_iff_forall_notMem],
    prob_compl_eq_zero_iff (ProbabilityTheory.measurableSet_pts_inter_eq_empty hΩ.compl)]
  exact h1

private lemma smul_uniformRegionMeasure_toNNReal {d : ℕ} {Ω A : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω) (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) (n : ℕ) :
    ((((n : ℝ≥0) • uniformRegionMeasure d Ω) A).toNNReal : ℝ) =
      (n : ℝ) * (volume : Measure (EuclideanSpaceDim d)).real A := by
  let := isProbabilityMeasure_uniformRegionMeasure hΩ
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toNNReal_mul, NNReal.coe_mul,
    ENNReal.toNNReal_coe, NNReal.coe_natCast]
  change (n : ℝ) * (uniformRegionMeasure d Ω).real A = _
  rw [uniformRegionMeasure_real_of_subset hA hAΩ]

private lemma poisson_toMeasure_eq_nat {d : ℕ} (hd : 1 ≤ d) {Ω A : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω) (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) (n m : ℕ) :
    (poissonPointProcessLaw d Ω n).real
        ((fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure A) ⁻¹' {(m : ℝ≥0∞)}) =
      Real.exp (-((n : ℝ) * (volume : Measure (EuclideanSpaceDim d)).real A)) *
        ((n : ℝ) * (volume : Measure (EuclideanSpaceDim d)).real A) ^ m / (m ! : ℝ) := by
  let := isLocallyFiniteMeasure_uniformRegionMeasure d Ω
  let := nullSingletonClass_uniformRegionMeasure hd Ω
  let := isProbabilityMeasure_uniformRegionMeasure hΩ
  let P := poissonPointProcessLaw d Ω n
  have hprm : IsPoissonRandomMeasure P PointConfig.toMeasure
      ((n : ℝ≥0) • uniformRegionMeasure d Ω) :=
    ProbabilityTheory.isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (n : ℝ≥0)
      (uniformRegionMeasure d Ω)
  have hfin : ((n : ℝ≥0) • uniformRegionMeasure d Ω) A < ∞ := by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hmA : Measurable (fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure A) :=
    (Measure.measurable_coe hA).comp PointConfig.measurable_toMeasure
  have h1' : P.map (fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure A) {(m : ℝ≥0∞)} =
      ((poissonMeasure (((n : ℝ≥0) • uniformRegionMeasure d Ω) A).toNNReal).map
        (Nat.cast : ℕ → ℝ≥0∞)) {(m : ℝ≥0∞)} := by rw [(hprm.hasLaw hA hfin).map_eq]
  rw [Measure.map_apply hmA (measurableSet_singleton _),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    show ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(m : ℝ≥0∞)}) = {m} by ext k; simp] at h1'
  change (P ((fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure A) ⁻¹' {(m : ℝ≥0∞)})).toReal =
    _
  rw [h1', ← Measure.real_def, ProbabilityTheory.poissonMeasure_real_singleton,
    smul_uniformRegionMeasure_toNNReal hΩ hA hAΩ n]

private lemma poisson_packing_avoid_le {d : ℕ} (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpaceDim d)} (hΩ : IsUnitVolumeCompactRegion d Ω)
    {B N : ι → Set (EuclideanSpaceDim d)}
    (hB : ∀ j, MeasurableSet (B j)) (hN : ∀ j, MeasurableSet (N j))
    (hBN : ∀ j, B j ⊆ N j) (hNΩ : ∀ j, N j ⊆ Ω)
    (hdisj : Pairwise (Function.onFun Disjoint N))
    {b a : ℝ} (hb : ∀ j, (volume : Measure (EuclideanSpaceDim d)).real (B j) = b)
    (ha : ∀ j, (volume : Measure (EuclideanSpaceDim d)).real (N j) = a) (n : ℕ) :
    (poissonPointProcessLaw d Ω n).real
        {ω | ∀ j : ι, ¬ (ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0)} ≤
      Real.exp (-((Fintype.card ι : ℝ) * ((n : ℝ) * b * Real.exp (-((n : ℝ) * a))))) := by
  let := isLocallyFiniteMeasure_uniformRegionMeasure d Ω
  let := nullSingletonClass_uniformRegionMeasure hd Ω
  let := isProbabilityMeasure_uniformRegionMeasure hΩ
  let P := poissonPointProcessLaw d Ω n
  have : IsProbabilityMeasure P := by dsimp [P]; rw [poissonPointProcessLaw_def]; infer_instance
  have hprm : IsPoissonRandomMeasure P PointConfig.toMeasure
      ((n : ℝ≥0) • uniformRegionMeasure d Ω) :=
    ProbabilityTheory.isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (n : ℝ≥0)
      (uniformRegionMeasure d Ω)
  have hind := hprm.iIndepFun_restrict hN hdisj
  let S : ι → Set (Measure (EuclideanSpaceDim d)) := fun j ↦
    {μ | ¬ (μ (B j) = 1 ∧ μ (N j \ B j) = 0)}
  have hS_meas (j : ι) : MeasurableSet (S j) :=
    ((measurableSet_eq_fun (Measure.measurable_coe (hB j)) measurable_const).inter
      (measurableSet_eq_fun (Measure.measurable_coe ((hN j).diff (hB j))) measurable_const)).compl
  have hpre (j : ι) :
      (fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure.restrict (N j)) ⁻¹' S j =
        {ω | ¬ (ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0)} := by
    ext ω; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Measure.restrict_apply (hB j),
      Measure.restrict_apply ((hN j).diff (hB j)), Set.inter_eq_left.mpr (hBN j),
      Set.inter_eq_left.mpr Set.sdiff_subset]
  have hprod : P {ω | ∀ j : ι, ¬ (ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0)} =
      ∏ j : ι, P {ω | ¬ (ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0)} := by
    rw [show {ω : PointConfig (EuclideanSpaceDim d) |
        ∀ j : ι, ¬ (ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0)} =
        ⋂ j ∈ (Finset.univ : Finset ι),
          (fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure.restrict (N j)) ⁻¹' S j by
        ext ω; simp [hpre],
      hind.measure_inter_preimage_eq_mul Finset.univ (fun j _ ↦ hS_meas j)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hpre j]
  have hsingle (j : ι) :
      P.real {ω | ¬ (ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0)} =
        1 - (n : ℝ) * b * Real.exp (-((n : ℝ) * a)) := by
    have hind2 : IndepFun (fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure (B j))
        (fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure (N j \ B j)) P := by
      simpa using (hprm.iIndepFun_eval (ι := Bool) (A := fun t ↦ if t then N j \ B j else B j)
        (fun t ↦ by cases t <;> [exact hB j; exact (hN j).diff (hB j)])
        (by intro t₁ t₂ hne; cases t₁ <;> cases t₂ <;> first
            | exact absurd rfl hne | exact disjoint_sdiff_self_right
            | exact disjoint_sdiff_self_left)).indepFun (show (false : Bool) ≠ true by decide)
    have hgood_meas : MeasurableSet {ω : PointConfig (EuclideanSpaceDim d) |
        ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0} :=
      (measurableSet_eq_fun ((Measure.measurable_coe (hB j)).comp
          PointConfig.measurable_toMeasure) measurable_const).inter
        (measurableSet_eq_fun ((Measure.measurable_coe ((hN j).diff (hB j))).comp
          PointConfig.measurable_toMeasure) measurable_const)
    rw [show {ω : PointConfig (EuclideanSpaceDim d) |
          ¬ (ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0)} =
        {ω | ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0}ᶜ from rfl,
      probReal_compl_eq_one_sub hgood_meas]
    congr 1
    rw [Measure.real_def,
      show {ω : PointConfig (EuclideanSpaceDim d) |
            ω.toMeasure (B j) = 1 ∧ ω.toMeasure (N j \ B j) = 0} =
          ((fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure (B j)) ⁻¹' {1}) ∩
            ((fun ω : PointConfig (EuclideanSpaceDim d) ↦ ω.toMeasure (N j \ B j)) ⁻¹' {0}) by
        ext ω; simp,
      hind2.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
        (measurableSet_singleton _),
      ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    have hPB := poisson_toMeasure_eq_nat hd hΩ (hB j) ((hBN j).trans (hNΩ j)) n 1
    have hPNB := poisson_toMeasure_eq_nat hd hΩ ((hN j).diff (hB j))
      (Set.sdiff_subset.trans (hNΩ j)) n 0
    have hvol_diff : (volume : Measure (EuclideanSpaceDim d)).real (N j \ B j) = a - b := by
      rw [measureReal_sdiff (hBN j) (hB j)
        ((measure_mono (hNΩ j)).trans_lt hΩ.isCompact.measure_lt_top).ne, ha j, hb j]
    simp only [Nat.cast_one, pow_one, Nat.factorial_one, div_one, hb j] at hPB
    simp only [Nat.cast_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      hvol_diff] at hPNB
    rw [show P = poissonPointProcessLaw d Ω n from rfl, hPB, hPNB,
      show Real.exp (-((n : ℝ) * b)) * ((n : ℝ) * b) * Real.exp (-((n : ℝ) * (a - b))) =
        (n : ℝ) * b * (Real.exp (-((n : ℝ) * b)) * Real.exp (-((n : ℝ) * (a - b)))) by ring,
      ← Real.exp_add]; congr 2; ring
  change P.real _ ≤ _
  rw [Measure.real_def, hprod, ENNReal.toReal_prod]
  simp_rw [← Measure.real_def, hsingle]; rw [Finset.prod_const, Finset.card_univ]
  by_cases hι : Nonempty ι
  · obtain ⟨j₀⟩ := hι
    have hle : 1 - (n : ℝ) * b * Real.exp (-((n : ℝ) * a)) ≤
        Real.exp (-((n : ℝ) * b * Real.exp (-((n : ℝ) * a)))) := by
      linarith [Real.add_one_le_exp (-((n : ℝ) * b * Real.exp (-((n : ℝ) * a))))]
    exact (pow_le_pow_left₀ (hsingle j₀ ▸ measureReal_nonneg) hle _).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  · simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hι)]

private lemma tendsto_poisson_ncard_le_zero {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpaceDim d)} (hΩ : IsUnitVolumeCompactRegion d Ω) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (poissonPointProcessLaw d Ω n).real
      {ω | (ω.pts ∩ Ω).ncard ≤ m}) atTop (𝓝 0) := by
  let := isLocallyFiniteMeasure_uniformRegionMeasure d Ω
  let := nullSingletonClass_uniformRegionMeasure hd Ω
  let := isProbabilityMeasure_uniformRegionMeasure hΩ
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (m + 1),
      Real.exp (-(n : ℝ)) * (n : ℝ) ^ i / (i ! : ℝ)) atTop (𝓝 0) := by
    suffices ∀ s : Finset ℕ, Tendsto (fun n : ℕ ↦ ∑ i ∈ s,
        Real.exp (-(n : ℝ)) * (n : ℝ) ^ i / (i ! : ℝ)) atTop (𝓝 0) from this _
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have h2 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp
          tendsto_natCast_atTop_atTop).div_const (a ! : ℝ)
        simp only [zero_div] at h2
        simpa [Finset.sum_insert ha] using
          (h2.congr fun n ↦ by simp only [Function.comp_apply]; ring).add ih
  refine hsum.congr fun n ↦ Eq.symm ?_
  have hprm := ProbabilityTheory.isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (n : ℝ≥0)
    (uniformRegionMeasure d Ω)
  have hΩm : MeasurableSet Ω := hΩ.isCompact.isClosed.measurableSet
  have hlaw := hprm.hasLaw_natFloor hΩm (by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))
  rw [show (((n : ℝ≥0) • uniformRegionMeasure d Ω) Ω).toNNReal = (n : ℝ≥0) from
    NNReal.coe_injective (by
      rw [smul_uniformRegionMeasure_toNNReal hΩ hΩm Set.Subset.rfl n, hΩ.volume_eq_one, mul_one,
        NNReal.coe_natCast])] at hlaw
  have hfloor_eq (ω : PointConfig (EuclideanSpaceDim d)) :
      ⌊(ω.toMeasure Ω).toNNReal⌋₊ = (ω.pts ∩ Ω).ncard := by
    have hfin := ω.finite_inter hΩ.isCompact.isBounded
    rw [ω.toMeasure_apply hΩm, hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
      ENNReal.toNNReal_natCast, Nat.floor_natCast, Set.ncard_eq_toFinset_card _ hfin]
  have hmap_eq : poissonPointProcessLaw d Ω n {ω | (ω.pts ∩ Ω).ncard ≤ m} =
      (poissonMeasure (n : ℝ≥0)) ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) := by
    rw [poissonPointProcessLaw_def,
      show {ω : PointConfig (EuclideanSpaceDim d) | (ω.pts ∩ Ω).ncard ≤ m} =
        (fun ω : PointConfig (EuclideanSpaceDim d) ↦ ⌊(ω.toMeasure Ω).toNNReal⌋₊) ⁻¹'
          ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) by ext ω; simp [hfloor_eq],
      ← Measure.map_apply ((funext hfloor_eq).symm ▸
        ProbabilityTheory.measurable_ncard_inter_pointConfig hΩm) (Finset.measurableSet _),
      hlaw.map_eq]
  rw [Measure.real_def, hmap_eq, ← Measure.real_def,
    show ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) = ⋃ i ∈ Finset.range (m + 1), {i} by
      ext i; simp,
    measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun i _ ↦ measurableSet_singleton i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ProbabilityTheory.poissonMeasure_real_singleton, NNReal.coe_natCast]

private lemma poisson_isolated_not_mem {d k : ℕ} {Ω B N : Set (EuclideanSpaceDim d)} {r : ℝ}
    (hB : MeasurableSet B) (hN : MeasurableSet N)
    (hdist : ∀ x ∈ B, ∀ y ∈ Ω, dist x y ≤ r → y ∈ N)
    {ω : PointConfig (EuclideanSpaceDim d)} (hsub : ω.pts ⊆ Ω)
    (hB1 : ω.toMeasure B = 1) (hNB0 : ω.toMeasure (N \ B) = 0) :
    ω ∉ poissonMinDegreeAtLeast d (k + 1) r := by
  rw [ω.toMeasure_apply hB, ← ENat.toENNReal_one, ENat.toENNReal_inj, Set.encard_eq_one] at hB1
  rw [ω.toMeasure_apply (hN.diff hB), ENat.toENNReal_eq_zero, Set.encard_eq_zero] at hNB0
  rcases hB1 with ⟨x, hxB⟩; have hx_mem : x ∈ ω.pts ∩ B := hxB ▸ Set.mem_singleton x
  intro hdeg; have hx_deg := hdeg x hx_mem.1
  have hempty : (ω.pts \ {x}) ∩ Metric.closedBall x r = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hy_pts, hyx⟩, hdyx⟩
    have : y ∈ ω.pts ∩ (N \ B) := ⟨hy_pts, hdist x hx_mem.2 y (hsub hy_pts) (by rwa [dist_comm]),
      fun hyB ↦ hyx (Set.mem_singleton_iff.mp (hxB ▸ ⟨hy_pts, hyB⟩))⟩
    rwa [hNB0] at this
  rw [hempty, Set.ncard_empty] at hx_deg; omega

private lemma tendsto_prob_poisson_minDegree_zero {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ξ : ℝ)
    {Ω : Set (EuclideanSpaceDim d)} (pk : EdgePacking d Ω) :
    Tendsto (fun n : ℕ ↦ (poissonPointProcessLaw d Ω n).real
      {ω | poissonMinDegreeCriticalRadius ω (k + 1) ≤ criticalRadiusSeq d k ξ n})
      atTop (𝓝 0) := by
  let a := pk.nbhdVol k ξ; obtain ⟨_, _, hpois_top⟩ := pk.tendsto_asymptotics hd k ξ
  have hexp_zero : Tendsto (fun n : ℕ ↦
      Real.exp (-(((packGridCount d k ξ n : ℝ) ^ (d - 2)) *
        ((n : ℝ) * (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) *
          Real.exp (-((n : ℝ) * a n)))))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpois_top)).congr fun n ↦ by
      simp only [Function.comp_apply]; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_poisson_ncard_le_zero (by omega) pk.hΩ (k + 1)).add hexp_zero)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [packGridCount_eventually_bounds hd k ξ] with n ⟨hr_pos, _, hm_le, hfl_ge⟩
  have hm_pos := packGridCount_pos_of_le hr_pos hfl_ge; let P := poissonPointProcessLaw d Ω n
  have : IsProbabilityMeasure P := by dsimp [P]; rw [poissonPointProcessLaw_def]; infer_instance
  let E_out := {ω : PointConfig (EuclideanSpaceDim d) | ¬ ω.pts ⊆ Ω}
  let E_low := {ω : PointConfig (EuclideanSpaceDim d) | (ω.pts ∩ Ω).ncard ≤ k + 1}
  let E_avoid := {ω : PointConfig (EuclideanSpaceDim d) |
    ∀ j : Fin (d - 2) → Fin (packGridCount d k ξ n),
      ¬ (ω.toMeasure (pk.B (criticalRadiusSeq d k ξ n) j) = 1 ∧
         ω.toMeasure (pk.N (criticalRadiusSeq d k ξ n) j \
           pk.B (criticalRadiusSeq d k ξ n) j) = 0)}
  have hsub : {ω | poissonMinDegreeCriticalRadius ω (k + 1) ≤ criticalRadiusSeq d k ξ n} ⊆
      E_out ∪ (E_low ∪ E_avoid) := by
    intro ω hω; by_cases hpts : ω.pts ⊆ Ω
    · right; by_cases hlow : (ω.pts ∩ Ω).ncard ≤ k + 1
      · exact Or.inl hlow
      · right; intro j ⟨hB1, hNB0⟩
        have hinter : ω.pts ∩ Ω = ω.pts := Set.inter_eq_left.mpr hpts
        have hfin : ω.pts.Finite := hinter ▸ ω.finite_inter pk.hΩ.isCompact.isBounded
        rw [hinter] at hlow
        exact poisson_isolated_not_mem (pk.hB_meas _ j) (pk.hN_meas _ j) (pk.hdist hr_pos j)
          hpts hB1 hNB0 ((poissonMinDegreeCriticalRadius_le_iff hfin hr_pos.le
            (not_le.mp hlow)).mp hω)
    · exact Or.inl hpts
  have hout0 : P.real E_out = 0 := by
    rw [Measure.real_def, poisson_void_outside (by omega) pk.hΩ.isCompact.isClosed.measurableSet n,
      ENNReal.toReal_zero]
  have havoid_le : P.real E_avoid ≤
      Real.exp (-(((packGridCount d k ξ n : ℝ) ^ (d - 2)) *
        ((n : ℝ) * (pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) *
          Real.exp (-((n : ℝ) * a n))))) := by
    have h0 := poisson_packing_avoid_le (by omega) pk.hΩ
      (fun j : Fin (d - 2) → Fin (packGridCount d k ξ n) ↦ pk.hB_meas _ j)
      (fun j ↦ pk.hN_meas _ j) (fun j ↦ pk.hBN hr_pos hm_le j) (fun j ↦ pk.hN_sub _ j)
      (pk.hdisj hr_pos) (b := pk.c_box * (pk.ε * criticalRadiusSeq d k ξ n) ^ d) (a := a n)
      (fun j ↦ pk.hB_vol hr_pos j) (fun j ↦ by
        dsimp [a, EdgePacking.nbhdVol]; simp only [hm_pos, ↓reduceDIte]
        exact pk.hN_eq hr_pos hm_le j _) n
    rwa [show (Fintype.card (Fin (d - 2) → Fin (packGridCount d k ξ n)) : ℝ) =
        (packGridCount d k ξ n : ℝ) ^ (d - 2) by simp [Fintype.card_pi]] at h0
  linarith [measureReal_mono (μ := P) hsub (measure_ne_top _ _),
    measureReal_union_le (μ := P) E_out (E_low ∪ E_avoid),
    measureReal_union_le (μ := P) E_low E_avoid]

/-- On `prismRegion d` ($d \ge 3$), $\Pr\{\rho(\mathcal{P}_n; \delta \ge k + 1) \le r_n\} \to 0$. -/
theorem tendsto_prob_poisson_minDegree_prismRegion_zero {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ (poissonPointProcessLaw d (prismRegion d) n).real
      {ω | poissonMinDegreeCriticalRadius ω (k + 1) ≤ criticalRadiusSeq d k ξ n})
      atTop (𝓝 0) :=
  tendsto_prob_poisson_minDegree_zero hd k ξ (prismEdgePacking hd
    (by have : (0 : ℝ) < d := (by exact_mod_cast (by omega : 0 < d)); positivity) le_rfl)

/-- On `unitCubeRegion d` ($d \ge 4$),
$\Pr\{\rho(\mathcal{P}_n; \delta \ge k + 1) \le r_n\} \to 0$. -/
theorem tendsto_prob_poisson_minDegree_unitCubeRegion_zero {d : ℕ} (hd : 4 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ (poissonPointProcessLaw d (unitCubeRegion d) n).real
      {ω | poissonMinDegreeCriticalRadius ω (k + 1) ≤ criticalRadiusSeq d k ξ n})
      atTop (𝓝 0) :=
  tendsto_prob_poisson_minDegree_zero (by omega) k ξ (cubeEdgePacking hd
    (by have : (0 : ℝ) < d := (by exact_mod_cast (by omega : 0 < d)); positivity) le_rfl)

/-! ### Section 6: Public Disproof Theorems -/

/-- Disproof of the uniform minimum-degree Gumbel limit claim: for every $d \ge 3$,
$k \in \mathbb{N}$, and $c \in \mathbb{R}$ (in particular every $c > 0$),
$\Pr\{\rho(\chi_n; \delta \ge k + 1) \le r_n\} \to e^{-e^{-c}}$ fails on the convex region
`prismRegion d` under all standing and local hypotheses. -/
theorem refute_proposition_conclusion_1 {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
      IsUnitVolumeCompactRegion d Ω → Convex ℝ Ω → IsSimplyConnected Ω →
      SatisfiesAssumptionI d Ω → IsScalingSolution d (boundaryArea d Ω) k c ξ →
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
          {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c))))) := fun h ↦
  (Real.exp_pos (-Real.exp (-c))).ne (tendsto_nhds_unique
    (tendsto_prob_minDegreeCriticalRadius_le_prismRegion_zero hd k _)
    (h (prismRegion d) (scalingParam d (boundaryArea d (prismRegion d)) k c)
      (isUnitVolumeCompactRegion_prismRegion hd) (convex_prismRegion d)
      (isSimplyConnected_prismRegion d) (satisfiesAssumptionI_prismRegion hd)
      (isScalingSolution_scalingParam (by omega) (boundaryArea_prismRegion_pos hd) k c)))

/-- Disproof of the Poissonized minimum-degree Gumbel limit claim: for every $d \ge 3$,
$k \in \mathbb{N}$, and $c \in \mathbb{R}$ (in particular every $c > 0$),
$\Pr\{\rho(\mathcal{P}_n; \delta \ge k + 1) \le r_n\} \to e^{-e^{-c}}$ fails on
`prismRegion d` under all standing and local hypotheses. -/
theorem refute_proposition_poisson_version {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
      IsUnitVolumeCompactRegion d Ω → Convex ℝ Ω → IsSimplyConnected Ω →
      SatisfiesAssumptionI d Ω → IsScalingSolution d (boundaryArea d Ω) k c ξ →
      Tendsto (fun n : ℕ ↦ (poissonPointProcessLaw d Ω n).real
          {ω | poissonMinDegreeCriticalRadius ω (k + 1) ≤ criticalRadiusSeq d k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c))))) := fun h ↦
  (Real.exp_pos (-Real.exp (-c))).ne (tendsto_nhds_unique
    (tendsto_prob_poisson_minDegree_prismRegion_zero hd k _)
    (h (prismRegion d) (scalingParam d (boundaryArea d (prismRegion d)) k c)
      (isUnitVolumeCompactRegion_prismRegion hd) (convex_prismRegion d)
      (isSimplyConnected_prismRegion d) (satisfiesAssumptionI_prismRegion hd)
      (isScalingSolution_scalingParam (by omega) (boundaryArea_prismRegion_pos hd) k c)))

/-- Disproof of the small-cluster vanishing claim: for every $d \ge 3$, $k \in \mathbb{N}$,
$c \in \mathbb{R}$, and $K > 0$, $\Pr\{E_n(K)\} \to 0$ fails on `prismRegion d` (where
$\Pr\{E_n(K)\} \to 1$) under all standing and local hypotheses. -/
theorem refute_proposition_appendix_1 {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) {K : ℝ} (hK : 0 < K) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
      IsUnitVolumeCompactRegion d Ω → Convex ℝ Ω → IsSimplyConnected Ω →
      SatisfiesAssumptionI d Ω → IsScalingSolution d (boundaryArea d Ω) k c ξ →
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
          (eventEn d n k K (criticalRadiusSeq d k ξ n)))
        atTop (𝓝 0)) := fun h ↦
  one_ne_zero (tendsto_nhds_unique (tendsto_prob_eventEn_prismRegion_one hd k _ hK)
    (h (prismRegion d) (scalingParam d (boundaryArea d (prismRegion d)) k c)
      (isUnitVolumeCompactRegion_prismRegion hd) (convex_prismRegion d)
      (isSimplyConnected_prismRegion d) (satisfiesAssumptionI_prismRegion hd)
      (isScalingSolution_scalingParam (by omega) (boundaryArea_prismRegion_pos hd) k c)))

/-- Disproof of the 3-dimensional Gumbel critical-radius limit claim: for every $k \in \mathbb{N}$
and $c \in \mathbb{R}$ (in particular every $c > 0$), the joint minimum-degree and
vertex-connectivity limit fails on `prismRegion 3` under all standing and local hypotheses. -/
theorem refute_theorem2 (k : ℕ) (c : ℝ) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim 3)) (ξ : ℝ),
      IsUnitVolumeCompactRegion 3 Ω → Convex ℝ Ω → IsSimplyConnected Ω →
      SatisfiesAssumptionI 3 Ω → IsScalingSolution3D (boundaryArea 3 Ω) k c ξ →
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw 3 Ω n).real
          {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq3D k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c)))) ∧
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw 3 Ω n).real
          {Ψ | vertexConnectivityCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq3D k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c))))) := by
  intro h
  let ξ := scalingParam 3 (boundaryArea 3 (prismRegion 3)) k c
  have hlim := (h (prismRegion 3) ξ (isUnitVolumeCompactRegion_prismRegion le_rfl)
    (convex_prismRegion 3) (isSimplyConnected_prismRegion 3)
    (satisfiesAssumptionI_prismRegion le_rfl) ((isScalingSolution_three_iff _ k c ξ).mp
      (isScalingSolution_scalingParam (by omega) (boundaryArea_prismRegion_pos le_rfl) k c))).1
  have hzero := tendsto_prob_minDegreeCriticalRadius_le_prismRegion_zero le_rfl k ξ
  simp_rw [criticalRadiusSeq_three_eq] at hzero
  exact (Real.exp_pos (-Real.exp (-c))).ne (tendsto_nhds_unique hzero hlim)

/-- Disproof of the higher-dimensional Gumbel critical-radius limit claim: for every $d \ge 3$,
$k \in \mathbb{N}$, and $c \in \mathbb{R}$ (in particular every $c > 0$), the joint minimum-degree
and vertex-connectivity limit fails on `prismRegion d` under all standing and local hypotheses. -/
theorem refute_theorem3 {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
      IsUnitVolumeCompactRegion d Ω → Convex ℝ Ω → IsSimplyConnected Ω →
      SatisfiesAssumptionI d Ω → IsScalingSolution d (boundaryArea d Ω) k c ξ →
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
          {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c)))) ∧
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d Ω n).real
          {Ψ | vertexConnectivityCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c))))) := fun h ↦
  refute_proposition_conclusion_1 hd k c fun Ω ξ hΩ hcvx hsc hAI hξ ↦
    (h Ω ξ hΩ hcvx hsc hAI hξ).1

/-- Disproof of the higher-dimensional Gumbel critical-radius limit claim specifically on the
canonical unit hypercube `unitCubeRegion d` ($[0, 1]^d$) for every $d \ge 4$, $k \in \mathbb{N}$,
and $c \in \mathbb{R}$. -/
theorem refute_theorem3_unitCube {d : ℕ} (hd : 4 ≤ d) (k : ℕ) (c : ℝ) :
    ¬ (∀ ξ : ℝ, IsScalingSolution d (boundaryArea d (unitCubeRegion d)) k c ξ →
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d (unitCubeRegion d) n).real
          {Ψ | minDegreeCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c)))) ∧
      Tendsto (fun n : ℕ ↦ (uniformPointProcessLaw d (unitCubeRegion d) n).real
          {Ψ | vertexConnectivityCriticalRadius Ψ (k + 1) ≤ criticalRadiusSeq d k ξ n})
        atTop (𝓝 (Real.exp (-Real.exp (-c))))) := fun h ↦
  (Real.exp_pos (-Real.exp (-c))).ne (tendsto_nhds_unique
    (tendsto_prob_minDegreeCriticalRadius_le_unitCubeRegion_zero hd k _)
    (h (scalingParam d (boundaryArea d (unitCubeRegion d)) k c)
      (isScalingSolution_scalingParam (by omega) (boundaryArea_unitCubeRegion_pos (by omega))
        k c)).1)

end Papers.arxiv_2507_11879
