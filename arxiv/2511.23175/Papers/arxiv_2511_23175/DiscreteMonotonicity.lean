module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2511_23175.DiscreteProperties

/-!
# Monotonicity, Optimal Weight Ordering, and Errata 3–4 Witnesses

This module formalizes the remaining Section 2.2 results of Chandra and Tawarmalani
(`arXiv:2511.23175v1`, `Manuscript.tex`, lines 1293–1572):

- Convex combination (`discRangeExp_convex_combination`), non-strict monotonicity
  (`discRangeExp_mono_partition`, `discUpperExp_mono`, `discRangeExp_mono_right`,
  `discRangeExp_mono_left'`), and compiling `Fin 2` flat-quantile counterexamples showing strict
  `<` in Lemma 1 and Corollary 1 fails (`not_strict_discRangeExp_mono_witness`,
  `not_strict_discUpperExp_mono_witness`).
- Saddle-point characterization (`isSaddlePointOn_bilinearRangeKernel_iff`) and repaired Lemma 2
  (`exists_optimal_weight_ge_of_optimal_weight'`,
  `exists_saddlePointOn_bilinearRangeKernel_weight_le`), paired with a compiling `Fin 3`
  counterexample to the universal ordering claim (`exists_saddlePoint_weight_lt_witness`).

## Main declarations

* `Papers.«arxiv-2511.23175».discRangeExp_convex_combination`, `discRangeExp_mono_partition`,
  `discUpperExp_mono`, `discRangeExp_mono_right`, `discRangeExp_mono_left'`: convex splitting
  and repaired Lemma 1 / Corollary 1.
* `Papers.«arxiv-2511.23175».isSaddlePointOn_bilinearRangeKernel_iff`,
  `exists_optimal_weight_ge_of_optimal_weight'`,
  `exists_saddlePointOn_bilinearRangeKernel_weight_le`: saddle points and repaired Lemma 2.
* `Papers.«arxiv-2511.23175».not_strict_discRangeExp_mono_witness`,
  `not_strict_discUpperExp_mono_witness`, `exists_saddlePoint_weight_lt_witness`: Errata 3 and 4
  counterexamples.

## Source correspondence

* Lemma `\label{lemma_convex_combin_E}` and Corollary `\label{lemma_E_monotonic}`
  (lines 1293–1411): `discRangeExp_convex_combination`, `discRangeExp_mono_partition`,
  `discUpperExp_mono`, `not_strict_discRangeExp_mono_witness`,
  `not_strict_discUpperExp_mono_witness`.
* Lemma `\label{lemma_w_wp}` (lines 1545–1572): `isSaddlePointOn_bilinearRangeKernel_iff`,
  `exists_optimal_weight_ge_of_optimal_weight'`,
  `exists_saddlePointOn_bilinearRangeKernel_weight_le`, `exists_saddlePoint_weight_lt_witness`.

## Formalization notes

* Lemma 1 (`\label{lemma_convex_combin_E}`) and Corollary 1 (`\label{lemma_E_monotonic}`) state
  strict inequalities `<`, which fail whenever $F^{-1}$ is constant on $(\alpha, \gamma)$ (witnessed
  on `Fin 2` with uniform $p$ and $T = ![0, 1]$). Sharp forms use `≤`.
* Lemma 2 (`\label{lemma_w_wp}`) asserts $w^*_i \ge w'^*_i$ for every optimal pair $(w^*, w'^*)$;
  ties at threshold realizations falsify this even when $p > 0$ and $T$ is non-constant
  (witnessed on `Fin 3` with $T = ![1, 1, 0]$). The repaired statement proves existential
  compatibility.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2511_23175

/-! ### Lemma 1, Corollary 1, and Erratum 3 counterexamples -/

section MonotonicityAndErratum3

variable {ι : Type*}

/-- Convex splitting identity for `discRangeExp`: for `α < α₁ < γ`, `discRangeExp p α γ T` is a
convex combination of `discRangeExp p α α₁ T` and `discRangeExp p α₁ γ T`. -/
theorem discRangeExp_convex_combination [Fintype ι] (p : ι → ℝ) {α α₁ γ : ℝ} (hα₁ : α < α₁)
    (hγ : α₁ < γ) (T : ι → ℝ) :
    discRangeExp p α γ T =
      ((α₁ - α) / (γ - α)) * discRangeExp p α α₁ T +
        ((γ - α₁) / (γ - α)) * discRangeExp p α₁ γ T := by
  have h1 : α₁ - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  have h2 : γ - α₁ ≠ 0 := (sub_pos.mpr hγ).ne'
  have h3 : γ - α ≠ 0 := (sub_pos.mpr (hα₁.trans hγ)).ne'
  simp only [discRangeExp_def]
  field_simp [h1, h2, h3]
  ring

/-- Non-strict monotonicity of `discRangeExp` across a partition `0 ≤ α < α₁ < γ ≤ 1`. -/
theorem discRangeExp_mono_partition [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α α₁ γ : ℝ}
    (hα0 : 0 ≤ α) (hα₁ : α < α₁) (hγ : α₁ < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    discRangeExp p α α₁ T ≤ discRangeExp p α γ T ∧
      discRangeExp p α γ T ≤ discRangeExp p α₁ γ T := by
  have hα₁_pos : 0 < α₁ := hα0.trans_lt hα₁
  have hα₁_lt1 : α₁ < 1 := hγ.trans_le hγ1
  have hmid : discRangeExp p α α₁ T ≤ discRangeExp p α₁ γ T :=
    (discRangeExp_le_finVaR hp hα0 hα₁ hα₁_lt1 T).trans
      (finVaR_le_discRangeExp hp hα₁_pos hγ hγ1 T)
  have hcomb := discRangeExp_convex_combination p hα₁ hγ T
  have hδ : 0 < γ - α := sub_pos.mpr (hα₁.trans hγ)
  have hw1 : 0 ≤ (α₁ - α) / (γ - α) := div_nonneg (sub_pos.mpr hα₁).le hδ.le
  have hw2 : 0 ≤ (γ - α₁) / (γ - α) := div_nonneg (sub_pos.mpr hγ).le hδ.le
  have hw_sum : (α₁ - α) / (γ - α) + (γ - α₁) / (γ - α) = 1 := by
    field_simp [hδ.ne']; ring
  refine ⟨?_, ?_⟩
  · calc discRangeExp p α α₁ T
        = ((α₁ - α) / (γ - α)) * discRangeExp p α α₁ T +
            ((γ - α₁) / (γ - α)) * discRangeExp p α α₁ T := by
              rw [← add_mul, hw_sum, one_mul]
      _ ≤ _ := by
          rw [hcomb]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmid hw2)
  · calc discRangeExp p α γ T
        = _ := hcomb
      _ ≤ ((α₁ - α) / (γ - α)) * discRangeExp p α₁ γ T +
            ((γ - α₁) / (γ - α)) * discRangeExp p α₁ γ T :=
          add_le_add (mul_le_mul_of_nonneg_left hmid hw1) le_rfl
      _ = discRangeExp p α₁ γ T := by rw [← add_mul, hw_sum, one_mul]

/-- Non-strict monotonicity of `discUpperExp`: `discUpperExp p α T ≤ discUpperExp p α₁ T` for
`0 ≤ α < α₁ < 1`. -/
theorem discUpperExp_mono [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α α₁ : ℝ}
    (hα0 : 0 ≤ α) (hα₁ : α < α₁) (h1 : α₁ < 1) (T : ι → ℝ) :
    discUpperExp p α T ≤ discUpperExp p α₁ T := by
  have hstep := (discRangeExp_mono_partition hp hα0 hα₁ h1 le_rfl T).2
  simpa [discRangeExp_def, discUpperExp_def, discTailIntegral_one hp T] using hstep

/-- Also `discRangeExp p α γ T` is non-decreasing in the upper endpoint `γ` for fixed `α`. -/
theorem discRangeExp_mono_right [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α γ₁ γ₂ : ℝ}
    (hα0 : 0 ≤ α) (hγ₁ : α < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1) (T : ι → ℝ) :
    discRangeExp p α γ₁ T ≤ discRangeExp p α γ₂ T := by
  rcases hγ₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (discRangeExp_mono_partition hp hα0 hγ₁ hlt hγ₂ T).1

/-- Also `discRangeExp p α γ T` is non-decreasing in the lower endpoint `α` for fixed `γ`. -/
theorem discRangeExp_mono_left' [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α₁ α₂ γ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hγ : α₂ < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    discRangeExp p α₁ γ T ≤ discRangeExp p α₂ γ T := by
  rcases hα₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (discRangeExp_mono_partition hp hα₁ hlt hγ hγ1 T).2

private lemma fin2_tailIntegral_half_eq {β : ℝ} (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β ≤ 1) :
    discTailIntegral (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) β ![0, 1] = 1 - β := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let T : Fin 2 → ℝ := ![0, 1]
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  let w0 : Fin 2 → ℝ := ![0, 2 * (1 - β)]
  have hw0 : w0 ∈ weightPolytope p β := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨by change 0 ≤ 2 * (1 - β); linarith,
          by change 2 * (1 - β) ≤ 1; linarith⟩
    · simp [w0, p, Fin.sum_univ_two]; ring
  refine le_antisymm ?_ (le_csSup (bddAbove_weightPolytope_obj hp.nonneg β T) ⟨w0, hw0, ?_⟩)
  · refine csSup_le ((nonempty_weightPolytope hp.sum_eq_one ⟨by linarith, hβ_hi⟩).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hsum := hw.2
    dsimp only [p, T] at hsum ⊢
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum ⊢
    linarith [(hw.1 0).1]
  · dsimp only [w0, p, T]
    simp [Fin.sum_univ_two]; ring

/-- Flat-quantile counterexample to strict monotonicity of `discRangeExp`: on `Fin 2` with
`p = (1/2, 1/2)` (`p > 0`) and non-constant `T = ![0, 1]`, equality holds across
`α = 1/2 < α₁ = 3/4 < γ = 1`. -/
theorem not_strict_discRangeExp_mono_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let T : Fin 2 → ℝ := ![0, 1]
    IsProbDist p ∧ (∀ i, 0 < p i) ∧ T 0 ≠ T 1 ∧
      discRangeExp p (1 / 2) (3 / 4) T = discRangeExp p (1 / 2) 1 T ∧
      discRangeExp p (1 / 2) 1 T = discRangeExp p (3 / 4) 1 T := by
  intro p T
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have h1 := fin2_tailIntegral_half_eq (β := 1 / 2) (by norm_num) (by norm_num)
  have h2 := fin2_tailIntegral_half_eq (β := 3 / 4) (by norm_num) (by norm_num)
  have h3 := fin2_tailIntegral_half_eq (β := 1) (by norm_num) (by norm_num)
  refine ⟨hp, fun _ ↦ by norm_num, by norm_num [T], ?_, ?_⟩ <;>
  · dsimp only [p, T]
    simp only [discRangeExp_def]
    rw [h1, h2, h3]
    norm_num

/-- Flat-quantile counterexample to strict monotonicity of `discUpperExp`: on `Fin 2` with
`p = (1/2, 1/2)` and `T = ![0, 1]`, `discUpperExp p (1/2) T = discUpperExp p (3/4) T = 1`. -/
theorem not_strict_discUpperExp_mono_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let T : Fin 2 → ℝ := ![0, 1]
    discUpperExp p (1 / 2) T = 1 ∧ discUpperExp p (3 / 4) T = 1 := by
  intro p T
  dsimp only [p, T]
  simp only [discUpperExp_def]
  rw [fin2_tailIntegral_half_eq (by norm_num) (by norm_num),
    fin2_tailIntegral_half_eq (by norm_num) (by norm_num)]
  constructor <;> norm_num

end MonotonicityAndErratum3

/-! ### Repaired Lemma 2 (optimal weight ordering) and Erratum 4 counterexample -/

section OptimalWeightOrderAndErratum4

variable {ι : Type*}

private lemma sum_indicator_eq_sum_filter' [Fintype ι] (p : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] :
    (∑ i : ι, {i | P i}.indicator p i) = ∑ i ∈ Finset.univ.filter P, p i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P (fun i ↦ {i | P i}.indicator p i)]
  have h1 : ∑ i ∈ Finset.univ.filter P, {i | P i}.indicator p i =
      ∑ i ∈ Finset.univ.filter P, p i :=
    Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (Finset.mem_filter.mp hi).2 p
  have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i), {i | P i}.indicator p i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 p
  rw [h1, h2, add_zero]

private lemma complementary_slackness_finVaR [Fintype ι] {p : ι → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (T w : ι → ℝ)
    (hw : w ∈ weightPolytope p β) (hopt : ∑ i, T i * w i * p i = discTailIntegral p β T) :
    ∀ i, 0 < p i → (T i < finVaR p β T → w i = 0) ∧ (finVaR p β T < T i → w i = 1) := by
  have : Nonempty ι := hp.nonempty
  set s := finVaR p β T
  let θ : ι → ℝ := fun i ↦ p i * max (T i - s) 0
  have hq : (s, θ) ∈ stPolytope p T := by
    refine ⟨fun i ↦ ?_, fun i ↦ mul_nonneg (hp.nonneg i) (le_max_right _ _)⟩
    have h := mul_le_mul_of_nonneg_left (le_max_left (T i - s) 0) (hp.nonneg i)
    dsimp only [θ]; linarith
  have hD : discTailIntegral p β T = (1 - β) * s + ∑ i, θ i := by
    rw [discTailIntegral_eq_mul_finCVaR hp ⟨hβ0.le, hβ1⟩ T,
      finCVaR_of_mem_Ioo p ⟨hβ0, hβ1⟩ T, mul_add, mul_inv_cancel_left₀ (sub_pos.mpr hβ1).ne']
  have hterm1 : ∀ i, T i * w i * p i ≤ w i * (θ i + s * p i) := fun i ↦ by
    have h := mul_le_mul_of_nonneg_left (hq.1 i) (hw.1 i).1; linarith
  have hterm2 : ∀ i, w i * (θ i + s * p i) ≤ θ i + s * (w i * p i) := fun i ↦ by
    have h := mul_le_mul_of_nonneg_right (hw.1 i).2 (hq.2 i); linarith
  have hsum_eq : ∑ i, (θ i + s * (w i * p i) - T i * w i * p i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, hopt, hD]; ring
  have hall0 : ∀ i, θ i + s * (w i * p i) - T i * w i * p i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
      ((hterm1 j).trans (hterm2 j))).mp hsum_eq i (Finset.mem_univ i)
  intro i hpi
  have hcs1 : w i * (θ i + s * p i - p i * T i) = 0 := by linarith [hall0 i, hterm1 i, hterm2 i]
  have hcs2 : (1 - w i) * θ i = 0 := by linarith [hall0 i, hterm1 i]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hθ0 : θ i = 0 := by simp [θ, max_eq_right (sub_nonpos.mpr hlt.le)]
    rw [hθ0, zero_add] at hcs1
    have hpos : 0 < s * p i - p i * T i := by nlinarith
    exact (mul_eq_zero.mp hcs1).resolve_right hpos.ne'
  · have hθ_pos : 0 < θ i := by
      dsimp only [θ]; rw [max_eq_left (sub_nonneg.mpr hgt.le)]; exact mul_pos hpi (sub_pos.mpr hgt)
    have h1w : 1 - w i = 0 := (mul_eq_zero.mp hcs2).resolve_right hθ_pos.ne'
    linarith

/-- Saddle-point characterization for `bilinearRangeKernel`: for feasible `w' ∈ W'` and
`w ∈ W`, `(w', w)` is a saddle point of `bilinearRangeKernel p α γ T` on `W' × W` iff both
maximize their respective linear tail objectives. -/
theorem isSaddlePointOn_bilinearRangeKernel_iff [Fintype ι] {p : ι → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {T w' w : ι → ℝ} (hw' : w' ∈ weightPolytope p γ) (hw : w ∈ weightPolytope p α) :
    IsSaddlePointOn (weightPolytope p γ) (weightPolytope p α)
        (bilinearRangeKernel p α γ T) w' w ↔
      ∑ i, T i * w' i * p i = discTailIntegral p γ T ∧
        ∑ i, T i * w i * p i = discTailIntegral p α T := by
  have : Nonempty ι := hp.nonempty
  have hinv_pos : 0 < (γ - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hαγ)
  have hW_ne := nonempty_weightPolytope hp.sum_eq_one ⟨hα0, hαγ.le.trans hγ1⟩
  have hW'_ne := nonempty_weightPolytope hp.sum_eq_one ⟨hα0.trans hαγ.le, hγ1⟩
  refine ⟨fun hs ↦ ?_, fun ⟨hopt', hopt⟩ u hu v hv ↦ ?_⟩
  · have hleft : ∀ u ∈ weightPolytope p γ, ∑ i, T i * u i * p i ≤ ∑ i, T i * w' i * p i := by
      intro u hu
      have hle := hs u hu w hw
      simp only [bilinearRangeKernel_def] at hle
      have h1 := (mul_le_mul_iff_of_pos_left hinv_pos).mp hle
      linarith
    have hright : ∀ v ∈ weightPolytope p α, ∑ i, T i * v i * p i ≤ ∑ i, T i * w i * p i := by
      intro v hv
      have hle := hs w' hw' v hv
      simp only [bilinearRangeKernel_def] at hle
      have h1 := (mul_le_mul_iff_of_pos_left hinv_pos).mp hle
      linarith
    refine ⟨le_antisymm (le_csSup (bddAbove_weightPolytope_obj hp.nonneg γ T) ⟨w', hw', rfl⟩)
        (csSup_le (hW'_ne.image _) ?_),
      le_antisymm (le_csSup (bddAbove_weightPolytope_obj hp.nonneg α T) ⟨w, hw, rfl⟩)
        (csSup_le (hW_ne.image _) ?_)⟩
    · rintro _ ⟨u, hu, rfl⟩; exact hleft u hu
    · rintro _ ⟨v, hv, rfl⟩; exact hright v hv
  · simp only [bilinearRangeKernel_def]
    refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
    have hu' : ∑ i, T i * u i * p i ≤ ∑ i, T i * w' i * p i := by
      rw [hopt']; exact le_csSup (bddAbove_weightPolytope_obj hp.nonneg γ T) ⟨u, hu, rfl⟩
    have hv' : ∑ i, T i * v i * p i ≤ ∑ i, T i * w i * p i := by
      rw [hopt]; exact le_csSup (bddAbove_weightPolytope_obj hp.nonneg α T) ⟨v, hv, rfl⟩
    linarith

private lemma sum_eq_below_eq_above [Fintype ι] (T : ι → ℝ) (s : ℝ) (f : ι → ℝ) :
    ∑ i, f i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ T i < s), f i +
      ∑ i ∈ Finset.univ.filter (fun i ↦ T i = s), f i +
      ∑ i ∈ Finset.univ.filter (fun i ↦ s < T i), f i := by
  classical
  let below := Finset.univ.filter fun i ↦ T i < s
  let eqSet := Finset.univ.filter fun i ↦ T i = s
  let above := Finset.univ.filter fun i ↦ s < T i
  have h1 : Disjoint below eqSet := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1.ne h2
  have h2 : Disjoint (below ∪ eqSet) above :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun i _ hlt hgt ↦ (hlt.trans hgt).false,
       Finset.disjoint_filter.mpr fun i _ heq hgt ↦ hgt.ne heq.symm⟩
  have hunion : below ∪ eqSet ∪ above = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true, below, eqSet, above]
    rcases lt_trichotomy (T i) s with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  conv_lhs => rw [← hunion, Finset.sum_union h2, Finset.sum_union h1]

/-- Optimal weight ordering: for `0 ≤ α < γ ≤ 1` and `IsProbDist p`, every optimal weight
`w' ∈ weightPolytope p γ` admits an optimal weight `w ∈ weightPolytope p α` satisfying
`w' i ≤ w i` for all `i`. -/
theorem exists_optimal_weight_ge_of_optimal_weight' [Fintype ι] {p : ι → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {T w' : ι → ℝ} (hw' : w' ∈ weightPolytope p γ)
    (hopt' : ∑ i, T i * w' i * p i = discTailIntegral p γ T) :
    ∃ w ∈ weightPolytope p α, ∑ i, T i * w i * p i = discTailIntegral p α T ∧
      ∀ i, w' i ≤ w i := by
  classical
  have : Nonempty ι := hp.nonempty
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · obtain ⟨w₀, hw₀, _, _, hP₀, _⟩ :=
      exists_optimal_discTailIntegral hp ⟨hα0, hαγ.le⟩ T
    let w : ι → ℝ := fun i ↦ if p i = 0 then 1 else w₀ i
    have hw_mem : w ∈ weightPolytope p α := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [w]; split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hw₀.1 i
      · calc ∑ i, w i * p i = ∑ i, w₀ i * p i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [w]; split_ifs with hpi <;> simp [hpi]
          _ = 1 - α := hw₀.2
    have hsum0 : ∑ i, w' i * p i = 0 := by simpa using hw'.2
    have hw'0 : ∀ i, 0 < p i → w' i = 0 := fun i hpi ↦ by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hw'.1 j).1 (hp.nonneg j)).mp hsum0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hzero).resolve_right hpi.ne'
    refine ⟨w, hw_mem, ?_, fun i ↦ ?_⟩
    · calc ∑ i, T i * w i * p i = ∑ i, T i * w₀ i * p i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [w]; split_ifs with hpi <;> simp [hpi]
        _ = discTailIntegral p α T := hP₀
    · dsimp only [w]; split_ifs with hpi
      · exact (hw'.1 i).2
      · rw [hw'0 i (lt_of_le_of_ne (hp.nonneg i) (Ne.symm hpi))]; exact (hw₀.1 i).1
  · rcases hα0.eq_or_lt with rfl | hα_pos
    · refine ⟨fun _ ↦ 1, ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp [hp.sum_eq_one]⟩, ?_,
        fun i ↦ (hw'.1 i).2⟩
      obtain ⟨w₀, hw₀, _, _, hP₀, _⟩ :=
        exists_optimal_discTailIntegral hp ⟨le_rfl, zero_le_one⟩ T
      have h0 : ∑ i, (1 - w₀ i) * p i = 0 := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hp.sum_eq_one, hw₀.2]; ring
      have hw0_eq : ∀ i, w₀ i * p i = p i := fun i ↦ by
        have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (1 - w₀ j) * p j := fun j _ ↦
          mul_nonneg (sub_nonneg.mpr (hw₀.1 j).2) (hp.nonneg j)
        have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)
        linarith
      calc ∑ i, T i * (1 : ℝ) * p i = ∑ i, T i * (w₀ i * p i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_one, hw0_eq i]
        _ = ∑ i, T i * w₀ i * p i := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = discTailIntegral p 0 T := hP₀
    · have hα_lt1 : α < 1 := hαγ.trans hγ_lt
      have hγ_pos : 0 < γ := hα_pos.trans hαγ
      set s := finVaR p α T
      set s' := finVaR p γ T
      have hs_le : s ≤ s' := finVaR_mono hp hα_pos hαγ.le hγ_lt.le T
      rcases hs_le.eq_or_lt with hss' | hss'
      · let eqSet := Finset.univ.filter fun i ↦ T i = s
        let above := Finset.univ.filter fun i ↦ s < T i
        let below := Finset.univ.filter fun i ↦ T i < s
        have hcs' := complementary_slackness_finVaR hp hγ_pos hγ_lt T w' hw' hopt'
        have hw'_below : ∀ i, 0 < p i → T i < s → w' i = 0 := fun i hpi hlt ↦
          (hcs' i hpi).1 (by change T i < s'; rw [← hss']; exact hlt)
        have hw'_above : ∀ i, 0 < p i → s < T i → w' i = 1 := fun i hpi hgt ↦
          (hcs' i hpi).2 (by change s' < T i; rw [← hss']; exact hgt)
        have hbelow_lt : ∑ i ∈ below, p i < α := by
          simpa only [below, ← sum_indicator_eq_sum_filter' p (fun i ↦ T i < s)] using
            sum_lt_finVaR_lt hp ⟨hα_pos, hα_lt1.le⟩ T
        have hpart : (∑ i ∈ below, p i) + (∑ i ∈ eqSet, p i) + (∑ i ∈ above, p i) = 1 := by
          rw [← sum_eq_below_eq_above T s p, hp.sum_eq_one]
        have hw'_above_sum : ∑ i ∈ above, w' i * p i = ∑ i ∈ above, p i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rcases (hp.nonneg i).eq_or_lt with hpi | hpi
          · simp [← hpi]
          · rw [hw'_above i hpi (Finset.mem_filter.mp hi).2, one_mul]
        have hw'_below_sum : ∑ i ∈ below, w' i * p i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rcases (hp.nonneg i).eq_or_lt with hpi | hpi
          · simp [← hpi]
          · rw [hw'_below i hpi (Finset.mem_filter.mp hi).2, zero_mul]
        have hw'_eq_sum : ∑ i ∈ eqSet, w' i * p i = 1 - γ - ∑ i ∈ above, p i := by
          have h1 : (∑ i ∈ below, w' i * p i) + (∑ i ∈ eqSet, w' i * p i) +
              (∑ i ∈ above, w' i * p i) = 1 - γ := by
            rw [← sum_eq_below_eq_above T s (fun i ↦ w' i * p i), hw'.2]
          linarith
        let slack := ∑ i ∈ eqSet, (1 - w' i) * p i
        have hslack_eq : slack = (∑ i ∈ eqSet, p i + ∑ i ∈ above, p i) - (1 - γ) := by
          dsimp only [slack]
          simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hw'_eq_sum]
          ring
        have hslack_gt : γ - α < slack := by linarith
        have hslack_pos : 0 < slack := (sub_pos.mpr hαγ).trans hslack_gt
        let θ : ℝ := (γ - α) / slack
        have hθ0 : 0 ≤ θ := div_nonneg (sub_pos.mpr hαγ).le hslack_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one hslack_pos).mpr hslack_gt.le
        let w : ι → ℝ := fun i ↦
          if p i = 0 then 1
          else if s < T i then 1
          else if T i = s then w' i + θ * (1 - w' i)
          else 0
        have hw_mem : w ∈ weightPolytope p α := by
          refine ⟨fun i ↦ ?_, ?_⟩
          · dsimp only [w]
            split_ifs
            · exact ⟨zero_le_one, le_rfl⟩
            · exact ⟨zero_le_one, le_rfl⟩
            · have hw'i := hw'.1 i
              have h1w : 0 ≤ 1 - w' i := sub_nonneg.mpr hw'i.2
              exact ⟨le_add_of_le_of_nonneg hw'i.1 (mul_nonneg hθ0 h1w),
                by nlinarith [mul_le_of_le_one_left h1w hθ1]⟩
            · exact ⟨le_rfl, zero_le_one⟩
          · have hdiff : ∑ i, (w i - w' i) * p i = ∑ i ∈ eqSet, θ * ((1 - w' i) * p i) := by
              have hsplit : ∑ i, (w i - w' i) * p i =
                  ∑ i ∈ below, (w i - w' i) * p i + ∑ i ∈ eqSet, (w i - w' i) * p i +
                    ∑ i ∈ above, (w i - w' i) * p i :=
                sum_eq_below_eq_above T s (fun i ↦ (w i - w' i) * p i)
              have hb0 : ∑ i ∈ below, (w i - w' i) * p i = 0 := by
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                rcases (hp.nonneg i).eq_or_lt with hpi | hpi
                · simp [← hpi]
                · have hlt := (Finset.mem_filter.mp hi).2
                  have hw0 : w i = 0 := by simp [w, hpi.ne', hlt.not_gt, hlt.ne]
                  rw [hw0, hw'_below i hpi hlt, sub_self, zero_mul]
              have ha0 : ∑ i ∈ above, (w i - w' i) * p i = 0 := by
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                rcases (hp.nonneg i).eq_or_lt with hpi | hpi
                · simp [← hpi]
                · have hgt := (Finset.mem_filter.mp hi).2
                  have hw1 : w i = 1 := by simp [w, hpi.ne', hgt]
                  rw [hw1, hw'_above i hpi hgt, sub_self, zero_mul]
              have heq_s : ∑ i ∈ eqSet, (w i - w' i) * p i =
                  ∑ i ∈ eqSet, θ * ((1 - w' i) * p i) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rcases (hp.nonneg i).eq_or_lt with hpi | hpi
                · simp [← hpi]
                · have heq := (Finset.mem_filter.mp hi).2
                  have hwi : w i = w' i + θ * (1 - w' i) := by
                    simp [w, hpi.ne', heq]
                  rw [hwi]; ring
              rw [hsplit, hb0, ha0, heq_s, zero_add, add_zero]
            have hdiff_val : ∑ i, (w i - w' i) * p i = γ - α := by
              rw [hdiff, ← Finset.mul_sum]
              dsimp only [θ]
              exact div_mul_cancel₀ _ hslack_pos.ne'
            have hsplit : ∑ i, (w i - w' i) * p i = ∑ i, w i * p i - ∑ i, w' i * p i := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]
            linarith [hw'.2]
        refine ⟨w, hw_mem, ?_, fun i ↦ ?_⟩
        · let θ_dual : ι → ℝ := fun i ↦ p i * max (T i - s) 0
          have hdual_val : (1 - α) * s + ∑ i, θ_dual i = discTailIntegral p α T := by
            rw [discTailIntegral_eq_mul_finCVaR hp ⟨hα_pos.le, hα_lt1⟩ T,
              finCVaR_of_mem_Ioo p ⟨hα_pos, hα_lt1⟩ T, mul_add,
              mul_inv_cancel_left₀ (sub_pos.mpr hα_lt1).ne']
          have hterm : ∀ i, T i * w i * p i = s * (w i * p i) + θ_dual i := fun i ↦ by
            rcases (hp.nonneg i).eq_or_lt with hpi | hpi
            · simp [θ_dual, ← hpi]
            · by_cases hgt : s < T i
              · have hw1 : w i = 1 := by simp [w, hpi.ne', hgt]
                simp [θ_dual, hw1, max_eq_left (sub_nonneg.mpr hgt.le)]; ring
              · by_cases heq : T i = s
                · simp [θ_dual, heq]; ring
                · have hw0 : w i = 0 := by simp [w, hpi.ne', hgt, heq]
                  simp [θ_dual, hw0, max_eq_right (sub_nonpos.mpr (le_of_not_gt hgt))]
          calc ∑ i, T i * w i * p i = ∑ i, (s * (w i * p i) + θ_dual i) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
            _ = (1 - α) * s + ∑ i, θ_dual i := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_mem.2]; ring
            _ = discTailIntegral p α T := hdual_val
        · dsimp only [w]
          split_ifs with h1 h2 h3
          · exact (hw'.1 i).2
          · exact (hw'.1 i).2
          · exact le_add_of_nonneg_right (mul_nonneg hθ0 (sub_nonneg.mpr (hw'.1 i).2))
          · have hpi : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm h1)
            have hlt : T i < s := lt_of_le_of_ne (le_of_not_gt h2) h3
            rw [hw'_below i hpi hlt]
      · obtain ⟨w₀, hw₀, _, _, hP₀, _⟩ :=
          exists_optimal_discTailIntegral hp ⟨hα_pos.le, hα_lt1.le⟩ T
        have hcs := complementary_slackness_finVaR hp hα_pos hα_lt1 T w₀ hw₀ hP₀
        have hcs' := complementary_slackness_finVaR hp hγ_pos hγ_lt T w' hw' hopt'
        let w : ι → ℝ := fun i ↦ if p i = 0 then 1 else w₀ i
        have hw_mem : w ∈ weightPolytope p α := by
          refine ⟨fun i ↦ ?_, ?_⟩
          · dsimp only [w]; split_ifs
            · exact ⟨zero_le_one, le_rfl⟩
            · exact hw₀.1 i
          · calc ∑ i, w i * p i = ∑ i, w₀ i * p i := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  dsimp only [w]; split_ifs with hpi <;> simp [hpi]
              _ = 1 - α := hw₀.2
        refine ⟨w, hw_mem, ?_, fun i ↦ ?_⟩
        · calc ∑ i, T i * w i * p i = ∑ i, T i * w₀ i * p i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [w]; split_ifs with hpi <;> simp [hpi]
            _ = discTailIntegral p α T := hP₀
        · dsimp only [w]
          split_ifs with hpi
          · exact (hw'.1 i).2
          · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm hpi)
            rcases lt_or_ge (T i) s' with hlt | hge
            · rw [(hcs' i hpi_pos).1 hlt]; exact (hw₀.1 i).1
            · rw [(hcs i hpi_pos).2 (hss'.trans_le hge)]; exact (hw'.1 i).2

/-- Saddle-point version of optimal weight ordering: every optimal `w' ∈ weightPolytope p γ`
pairs with an optimal `w ∈ weightPolytope p α` to form a saddle point `(w', w)` of
`bilinearRangeKernel` with `w' i ≤ w i` for all `i`. -/
theorem exists_saddlePointOn_bilinearRangeKernel_weight_le [Fintype ι] {p : ι → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {T w' : ι → ℝ} (hw' : w' ∈ weightPolytope p γ)
    (hopt' : ∑ i, T i * w' i * p i = discTailIntegral p γ T) :
    ∃ w ∈ weightPolytope p α,
      IsSaddlePointOn (weightPolytope p γ) (weightPolytope p α)
        (bilinearRangeKernel p α γ T) w' w ∧ ∀ i, w' i ≤ w i := by
  obtain ⟨w, hw, hopt, hle⟩ :=
    exists_optimal_weight_ge_of_optimal_weight' hp hα0 hαγ hγ1 hw' hopt'
  exact ⟨w, hw, (isSaddlePointOn_bilinearRangeKernel_iff hp hα0 hαγ hγ1 hw' hw).mpr ⟨hopt', hopt⟩,
    hle⟩

/-- Tie-breaking counterexample to universal optimal weight ordering: on `Fin 3` with strictly
positive `p = (1/3, 1/3, 1/3)`, non-constant `T = ![1, 1, 0]`, and `α = 2/3 < γ = 5/6`,
`(w' = ![1/2, 0, 0], w = ![0, 1, 0])` is a feasible saddle point of `bilinearRangeKernel`, yet
`w 0 < w' 0`. -/
theorem exists_saddlePoint_weight_lt_witness :
    let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let T : Fin 3 → ℝ := ![1, 1, 0]
    let α : ℝ := 2 / 3
    let γ : ℝ := 5 / 6
    let w' : Fin 3 → ℝ := ![1 / 2, 0, 0]
    let w : Fin 3 → ℝ := ![0, 1, 0]
    IsProbDist p ∧ (∀ i, 0 < p i) ∧ T 0 ≠ T 2 ∧
      w' ∈ weightPolytope p γ ∧ w ∈ weightPolytope p α ∧
      IsSaddlePointOn (weightPolytope p γ) (weightPolytope p α)
        (bilinearRangeKernel p α γ T) w' w ∧ w 0 < w' 0 := by
  intro p T α γ w' w
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hw' : w' ∈ weightPolytope p γ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w']
    · simp [w', p, γ, Fin.sum_univ_three]; norm_num
  have hw : w ∈ weightPolytope p α := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · simp [w, p, α, Fin.sum_univ_three]; norm_num
  have hopt' : ∑ i, T i * w' i * p i = discTailIntegral p γ T := by
    refine le_antisymm (le_csSup (bddAbove_weightPolytope_obj hp.nonneg γ T) ⟨w', hw', rfl⟩) ?_
    refine csSup_le
      ((nonempty_weightPolytope hp.sum_eq_one ⟨by norm_num [γ], by norm_num [γ]⟩).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ∀ i, T i * u i * p i ≤ u i * p i := fun i ↦ by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (hu.1 i).1 (hp.nonneg i))
        (by fin_cases i <;> norm_num [T])
    calc ∑ i, T i * u i * p i ≤ ∑ i, u i * p i := Finset.sum_le_sum fun i _ ↦ hu1 i
      _ = 1 - γ := hu.2
      _ = ∑ i, T i * w' i * p i := by simp [T, w', p, γ, Fin.sum_univ_three]; norm_num
  have hopt : ∑ i, T i * w i * p i = discTailIntegral p α T := by
    refine le_antisymm (le_csSup (bddAbove_weightPolytope_obj hp.nonneg α T) ⟨w, hw, rfl⟩) ?_
    refine csSup_le
      ((nonempty_weightPolytope hp.sum_eq_one ⟨by norm_num [α], by norm_num [α]⟩).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ∀ i, T i * v i * p i ≤ v i * p i := fun i ↦ by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (hv.1 i).1 (hp.nonneg i))
        (by fin_cases i <;> norm_num [T])
    calc ∑ i, T i * v i * p i ≤ ∑ i, v i * p i := Finset.sum_le_sum fun i _ ↦ hv1 i
      _ = 1 - α := hv.2
      _ = ∑ i, T i * w i * p i := by simp [T, w, p, α, Fin.sum_univ_three]; norm_num
  refine ⟨hp, fun _ ↦ by norm_num, by norm_num [T], hw', hw, ?_, by norm_num [w, w']⟩
  exact (isSaddlePointOn_bilinearRangeKernel_iff hp (by norm_num [α]) (by norm_num [α, γ])
    (by norm_num [γ]) hw' hw).mpr ⟨hopt', hopt⟩

end OptimalWeightOrderAndErratum4

end Papers.arxiv_2511_23175
