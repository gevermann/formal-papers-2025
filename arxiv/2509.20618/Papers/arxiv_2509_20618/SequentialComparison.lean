module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.Defs
public import Papers.arxiv_2509_20618.SequentialDefs
public import Papers.arxiv_2509_20618.SequentialCovering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparisons Between Sequential Gapped Dimension and Sequential Fat-Shattering Dimension

Formalization of Section 3.3 and Appendix B.2 of `arXiv:2509.20618v1`:

- **Sequential fat-shattering monotonicity and weighted Littlestone dimension bridge**
  (`SeqScaleShatters.nonempty`, `SeqScaleShatters.anti_alpha`, `seqScaleSensitiveDim_mono_set`,
  `seqScaleSensitiveDim_anti_alpha`, `seqScaleSensitiveDim_toNat_eq_weightedLittlestoneDim`).
- **Proposition 6 (`prop: d-less-f`)**: midpoint-witness upper bound
  `d_seq(F, α, β) ≤ sfat(F, α - 2β)` (`seqRealGappedDim_le_seqScaleSensitiveDim`).
- **Proposition 7 (`prop: f-less-d`)**: tree packing lower bound
  `2^n ≤ N_∞^seq(F, x, δ)` (`two_pow_le_seqRealCoveringNumber_of_seqScaleShatters`) and converse
  dimension bound `sfat(F, 3(α + β)) ≤ 4 d_seq(F, α, β) log(12 d_seq(F, α, β) / β)`
  (`seqScaleSensitiveDim_le_seqRealGappedDim_mul_log`) with explicit finiteness (`≠ ⊤`).
- **Proposition 8 (`prop: log-necessary`)**: sharp threshold counterexample proving
  `2 ≤ d_seq(F, α, β)` for all `0 < α ≤ 1` with `α ≤ 4β`
  (`two_le_seqRealGappedDim_singleton_of_le_four_mul`) and refuting `d_seq = 1` at `α = 3/4,
  β = 1/4` (`seqRealGappedDim_unit_three_quarters_quarter_ne_one`), together with the sharp
  repaired Proposition 8 for `0 < 4β < α < 1`
  (`seqRealGappedDim_singleton_eq_one_and_seqScaleSensitiveDim_ge`) and finiteness
  (`seqScaleSensitiveDim_singleton_ne_top`).

## Main declarations

- `Papers.arxiv_2509_20618.seqScaleSensitiveDim_toNat_eq_weightedLittlestoneDim`
- `Papers.arxiv_2509_20618.seqRealGappedDim_le_seqScaleSensitiveDim`
- `Papers.arxiv_2509_20618.two_pow_le_seqRealCoveringNumber_of_seqScaleShatters`
- `Papers.arxiv_2509_20618.seqScaleSensitiveDim_le_seqRealGappedDim_mul_log`
- `Papers.arxiv_2509_20618.two_le_seqRealGappedDim_singleton_of_le_four_mul`
- `Papers.arxiv_2509_20618.seqRealGappedDim_unit_three_quarters_quarter_ne_one`
- `Papers.arxiv_2509_20618.seqRealGappedDim_singleton_eq_one_and_seqScaleSensitiveDim_ge`
- `Papers.arxiv_2509_20618.seqScaleSensitiveDim_singleton_ne_top`

## Source correspondence

Section 3.3 and Appendix B.2 of `arXiv:2509.20618v1`
(`natarajan.tex`):
- `\label{prop: d-less-f}` (`natarajan.tex:349-352`, proof Appendix B.2 `L794-806`):
  `seqRealGappedDim_le_seqScaleSensitiveDim`.
- `\label{prop: f-less-d}` (`natarajan.tex:354-357`, proof Appendix B.2 `L808-854`, including
  `\label{eq: N-lower-bound}` at `L811`): `two_pow_le_seqRealCoveringNumber_of_seqScaleShatters`
  and `seqScaleSensitiveDim_le_seqRealGappedDim_mul_log`.
- `\label{prop: log-necessary}` (`natarajan.tex:359-362`, proof Appendix B.2 `L856-868`):
  `two_le_seqRealGappedDim_singleton_of_le_four_mul`,
  `seqRealGappedDim_unit_three_quarters_quarter_ne_one`,
  `seqRealGappedDim_singleton_eq_one_and_seqScaleSensitiveDim_ge`, and
  `seqScaleSensitiveDim_singleton_ne_top`.

## Formalization Notes

- **Sharp threshold `0 < 4β < α < 1` in Proposition 8 (`README.md#formalization-notes` item 5)**:
  `\label{prop: log-necessary}` (`natarajan.tex:359-362`, `L856-860`) assumes `0 < 2β < α < 1`,
  but its proof only gives `|s_2(1, 1)[1] - s_2(1, -1)[-1]| ≤ 4β` rather than `≤ 2β`. Whenever
  `0 < α ≤ min(1, 4β)` a depth-2 tree is shattered
  (`two_le_seqRealGappedDim_singleton_of_le_four_mul`), refuting `d_seq(F, 3/4, 1/4) = 1` at
  `α = 3/4, β = 1/4` (`seqRealGappedDim_unit_three_quarters_quarter_ne_one`). The repaired
  conclusion holds for `0 < 4β < α < 1`
  (`seqRealGappedDim_singleton_eq_one_and_seqScaleSensitiveDim_ge`).
- **Appendix B.2 sign typo (`README.md#formalization-notes` item 6)**: `natarajan.tex:866` prints
  `- ∑_{i=t+1}^d ε_i ε_t 2^{d-i}` instead of `+ ∑_{i=t+1}^d ε_i ε_t 2^{d-i}` (the margin
  inequality `≥ α` remains valid and is proved in `dyadic_margin_ge`).
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset Filter ProbabilityTheory Real Set

/-! ### 1. Monotonicity APIs and `weightedLittlestoneDim` Bridge -/

section ScaleSensitiveAPI

variable {X : Type*}

/-- Nonemptiness of `F` from `SeqScaleShatters`. -/
theorem SeqScaleShatters.nonempty {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} {x : MistakeTree X d}
    (h : SeqScaleShatters F α x) : F.Nonempty := by
  obtain ⟨_, _, hreal⟩ := seqScaleShatters_iff.mp h
  obtain ⟨f, hf, _⟩ := hreal (fun _ ↦ false)
  exact ⟨f, hf⟩

/-- Antitonicity of `SeqScaleShatters` in `α`. -/
theorem SeqScaleShatters.anti_alpha {F : Set (X → ℝ)} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {d : ℕ}
    {x : MistakeTree X d} (h : SeqScaleShatters F α₂ x) : SeqScaleShatters F α₁ x := by
  obtain ⟨v, hvI, hreal⟩ := seqScaleShatters_iff.mp h
  exact seqScaleShatters_iff.mpr
    ⟨v, hvI, fun b ↦ let ⟨f, hf, hge⟩ := hreal b; ⟨f, hf, fun t ↦ by linarith [hge t]⟩⟩

/-- Nonemptiness of `F` from `HasSeqScaleDimGe`. -/
theorem HasSeqScaleDimGe.nonempty {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (h : HasSeqScaleDimGe F α d) : F.Nonempty :=
  hasSeqScaleDimGe_zero_iff.mp (h.anti_depth (Nat.zero_le d))

/-- Antitonicity of `HasSeqScaleDimGe` in `α`. -/
theorem HasSeqScaleDimGe.anti_alpha {F : Set (X → ℝ)} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {d : ℕ}
    (h : HasSeqScaleDimGe F α₂ d) : HasSeqScaleDimGe F α₁ d := by
  obtain ⟨x, hx⟩ := hasSeqScaleDimGe_iff.mp h
  exact hasSeqScaleDimGe_iff.mpr ⟨x, hx.anti_alpha hα⟩

/-- Monotonicity of `seqScaleSensitiveDim` in `F`. -/
theorem seqScaleSensitiveDim_mono_set {F G : Set (X → ℝ)} (hsub : F ⊆ G) (α : ℝ) :
    seqScaleSensitiveDim F α ≤ seqScaleSensitiveDim G α := by
  rw [seqScaleSensitiveDim_def, seqScaleSensitiveDim_def]
  refine sSup_le_sSup fun _ hm ↦ ?_
  obtain ⟨d, hd_eq, hd⟩ := mem_ofPred_eq.mp hm
  exact ⟨d, hd_eq, hd.mono_set hsub⟩

/-- Antitonicity of `seqScaleSensitiveDim` in `α`. -/
theorem seqScaleSensitiveDim_anti_alpha (F : Set (X → ℝ)) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    seqScaleSensitiveDim F α₂ ≤ seqScaleSensitiveDim F α₁ := by
  rw [seqScaleSensitiveDim_def, seqScaleSensitiveDim_def]
  refine sSup_le_sSup fun _ hm ↦ ?_
  obtain ⟨d, hd_eq, hd⟩ := mem_ofPred_eq.mp hm
  exact ⟨d, hd_eq, hd.anti_alpha hα⟩

/-- Exact agreement between `(seqScaleSensitiveDim F α).toNat` and
`ProbabilityTheory.weightedLittlestoneDim F α` whenever `F ⊆ [-1, 1]^X`, `0 ≤ α`, and
`seqScaleSensitiveDim F α ≠ ⊤`. -/
theorem seqScaleSensitiveDim_toNat_eq_weightedLittlestoneDim {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α : ℝ} (hα : 0 ≤ α)
    (hfin : seqScaleSensitiveDim F α ≠ ⊤) :
    (seqScaleSensitiveDim F α).toNat = weightedLittlestoneDim F α := by
  set D := (seqScaleSensitiveDim F α).toNat
  have hD_eq : seqScaleSensitiveDim F α = (D : ℕ∞) := (ENat.natCast_toNat hfin).symm
  rcases eq_empty_or_nonempty F with rfl | hFne
  · have hD0 : D = 0 := by
      have hle0 : seqScaleSensitiveDim (∅ : Set (X → ℝ)) α ≤ 0 :=
        seqScaleSensitiveDim_le_nat_iff.mpr fun h ↦ by
          obtain ⟨_, hf⟩ := h.nonempty
          exact notMem_empty _ hf
      exact Nat.le_zero.mp (Nat.cast_le.mp (hD_eq ▸ hle0))
    have hS0 : { d : ℕ | HasWeightedLittlestoneDimGe (∅ : Set (X → ℝ)) α d } = ∅ := by
      ext d
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hd
      obtain ⟨_, hf⟩ := hd.nonempty
      exact notMem_empty _ hf
    rw [hD0, weightedLittlestoneDim_def, hS0, csSup_empty, bot_eq_zero]
  · have hbdd : BddAbove { k : ℕ | HasWeightedLittlestoneDimGe F α k } := by
      refine ⟨D, fun k hk ↦ ?_⟩
      have hk' := (hasSeqScaleDimGe_iff_hasWeightedLittlestoneDimGe hF hα k).mpr hk
      exact Nat.cast_le.mp (hk'.le_seqScaleSensitiveDim.trans_eq hD_eq)
    refine le_antisymm ?_ ?_
    · rcases Nat.eq_zero_or_pos D with hD0 | hDpos
      · omega
      · have hshat : HasSeqScaleDimGe F α D :=
          (natCast_le_seqScaleSensitiveDim_iff hDpos).mp hD_eq.symm.le
        exact (le_weightedLittlestoneDim_iff hFne hbdd).mpr
          ((hasSeqScaleDimGe_iff_hasWeightedLittlestoneDimGe hF hα D).mp hshat)
    · rw [← Nat.lt_add_one_iff, weightedLittlestoneDim_lt_iff hFne hbdd,
        ← hasSeqScaleDimGe_iff_hasWeightedLittlestoneDimGe hF hα (D + 1)]
      exact seqScaleSensitiveDim_le_nat_iff.mp hD_eq.le

end ScaleSensitiveAPI

/-! ### 2. Proposition 6 and Proposition 7: Two-Sided Sequential Dimension Comparisons -/

section DimensionComparisons

variable {X : Type*}

private lemma exists_first_diff_queryAt₃ {Y Z : Type*} {d : ℕ}
    (T₁ : MistakeTree X d) (T₂ : MistakeTree Y d) (T₃ : MistakeTree Z d)
    {b₁ b₂ : Fin d → Bool} (hne : b₁ ≠ b₂) :
    ∃ r : Fin d, b₁ r ≠ b₂ r ∧ T₁.queryAt b₁ r = T₁.queryAt b₂ r ∧
      T₂.queryAt b₁ r = T₂.queryAt b₂ r ∧ T₃.queryAt b₁ r = T₃.queryAt b₂ r := by
  have hex : ∃ i : Fin d, b₁ i ≠ b₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ b₁ i ≠ b₂ i
  have hSne : S.Nonempty :=
    let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let r : Fin d := S.min' hSne
  have hpre : ∀ j : Fin d, j.1 < r.1 → b₁ j = b₂ j := fun j hj ↦ by
    by_contra hjb
    exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb⟩))
      (not_le_of_gt hj)
  exact ⟨r, (Finset.mem_filter.mp (S.min'_mem hSne)).2, queryAt_eq_of_eq_lt T₁ hpre,
    queryAt_eq_of_eq_lt T₂ hpre, queryAt_eq_of_eq_lt T₃ hpre⟩

private lemma hasSeqScaleDimGe_of_hasSeqRealGappedDimGe {F : Set (X → ℝ)} {α β : ℝ}
    {d : ℕ} (h : HasSeqRealGappedDimGe (fun a b ↦ |a - b|) F α β d) :
    HasSeqScaleDimGe F (α - 2 * β) d := by
  induction d generalizing F with
  | zero => exact hasSeqScaleDimGe_zero_iff.mpr (hasSeqRealGappedDimGe_zero_iff.mp h)
  | succ k ih =>
    obtain ⟨x₀, s₀, hs₀I, hs₀α, hL, hR⟩ := hasSeqRealGappedDimGe_succ_iff.mp h
    have hv₀I : (s₀.1 + s₀.2) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hs₀I.1.1, hs₀I.2.1], by linarith [hs₀I.1.2, hs₀I.2.2]⟩
    have hstep : ∀ {p q : ℝ}, p + q = s₀.1 + s₀.2 → α ≤ q - p →
        HasSeqScaleDimGe {f ∈ F | |f x₀ - p| ≤ β} (α - 2 * β) k →
        HasSeqScaleDimGe {f ∈ F | |f x₀ - q| ≤ β} (α - 2 * β) k →
        HasSeqScaleDimGe F (α - 2 * β) (k + 1) := fun {p q} hsum hdiff hp hq ↦
      hasSeqScaleDimGe_succ_iff.mpr ⟨x₀, (s₀.1 + s₀.2) / 2, hv₀I,
        hp.mono_set (fun f hf ↦ by
          obtain ⟨hfF, hle⟩ := Set.mem_sep_iff.mp hf
          exact Set.mem_sep_iff.mpr ⟨hfF, by linarith [(abs_le.mp hle).2]⟩),
        hq.mono_set (fun f hf ↦ by
          obtain ⟨hfF, hle⟩ := Set.mem_sep_iff.mp hf
          exact Set.mem_sep_iff.mpr ⟨hfF, by linarith [(abs_le.mp hle).1]⟩)⟩
    rcases le_total s₀.1 s₀.2 with hord | hord
    · exact hstep rfl (by simpa [abs_of_nonneg (sub_nonneg.mpr hord)] using hs₀α) (ih hL) (ih hR)
    · exact hstep (add_comm _ _)
        (by simpa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord)] using hs₀α) (ih hR) (ih hL)

/-- Midpoint-witness dimension upper bound: under `c(a, b) = |a - b|`, for any `F : Set (X → ℝ)`
and any `α β : ℝ`, `d_seq(F, α, β) ≤ sfat(F, α - 2β)`. -/
theorem seqRealGappedDim_le_seqScaleSensitiveDim (F : Set (X → ℝ)) (α β : ℝ) :
    seqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ seqScaleSensitiveDim F (α - 2 * β) := by
  rw [seqRealGappedDim_def, seqScaleSensitiveDim_def]
  refine sSup_le_sSup fun _ hm ↦ ?_
  obtain ⟨d, hd_eq, hd⟩ := mem_ofPred_eq.mp hm
  exact ⟨d, hd_eq, hasSeqScaleDimGe_of_hasSeqRealGappedDimGe hd⟩

/-- Exponential sequential covering lower bound on fat-shattered trees: if `F` sequentially
`(3 * δ)`-fat shatters a depth-`n` tree `x` with `0 < δ`, then `2^n ≤ N_∞^seq(F, x, δ)`. -/
theorem two_pow_le_seqRealCoveringNumber_of_seqScaleShatters {F : Set (X → ℝ)} {δ : ℝ}
    (hδ : 0 < δ) {n : ℕ} {x : MistakeTree X n} (hx : SeqScaleShatters F (3 * δ) x) :
    (2 ^ n : ℕ∞) ≤ seqRealCoveringNumber (fun a b ↦ |a - b|) F x δ := by
  classical
  obtain ⟨vWit, _, hreal⟩ := seqScaleShatters_iff.mp hx
  rw [seqRealCoveringNumber_def]
  refine le_sInf fun k ⟨V, hk, hV⟩ ↦ hk ▸ Nat.cast_le.mpr ?_
  have hVc := isSeqRealCover_iff.mp hV
  let φ : (Fin n → Bool) → V := fun b ↦
    ⟨(hVc (hreal b).choose (hreal b).choose_spec.1 b).choose,
     (hVc (hreal b).choose (hreal b).choose_spec.1 b).choose_spec.1⟩
  have hinj : Function.Injective φ := fun b₁ b₂ hEq ↦ by
    by_contra hne
    obtain ⟨r, hr, hqx, hqvW, hqv⟩ := exists_first_diff_queryAt₃ x vWit (φ b₁).1 hne
    let f₁ := (hreal b₁).choose
    let f₂ := (hreal b₂).choose
    have hf₁_shat : 3 * δ / 2 ≤ (if b₁ r then (1 : ℝ) else -1) *
        (f₁ (x.queryAt b₁ r) - vWit.queryAt b₁ r) := (hreal b₁).choose_spec.2 r
    have hf₂_shat : 3 * δ / 2 ≤ (if b₂ r then (1 : ℝ) else -1) *
        (f₂ (x.queryAt b₂ r) - vWit.queryAt b₂ r) := (hreal b₂).choose_spec.2 r
    have hf₁_cov : |f₁ (x.queryAt b₁ r) - (φ b₁).1.queryAt b₁ r| ≤ δ :=
      (hVc f₁ (hreal b₁).choose_spec.1 b₁).choose_spec.2 r
    have hf₂_cov : |f₂ (x.queryAt b₂ r) - (φ b₂).1.queryAt b₂ r| ≤ δ :=
      (hVc f₂ (hreal b₂).choose_spec.1 b₂).choose_spec.2 r
    rw [hqx, hqv, Subtype.ext_iff.mp hEq] at hf₁_cov
    rw [hqx, hqvW] at hf₁_shat
    have htri := abs_sub_le (f₁ (x.queryAt b₂ r)) ((φ b₂).1.queryAt b₂ r) (f₂ (x.queryAt b₂ r))
    rw [abs_sub_comm ((φ b₂).1.queryAt b₂ r)] at htri
    obtain ⟨htri_lo, htri_hi⟩ := abs_le.mp (htri.trans (add_le_add hf₁_cov hf₂_cov))
    cases hb1 : b₁ r <;> cases hb2 : b₂ r
    · exact hr (hb1.trans hb2.symm)
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hf₁_shat
      simp only [hb2, ↓reduceIte, one_mul] at hf₂_shat
      linarith
    · simp only [hb1, ↓reduceIte, one_mul] at hf₁_shat
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hf₂_shat
      linarith
    · exact hr (hb1.trans hb2.symm)
  simpa using Fintype.card_le_of_injective φ hinj

private lemma log_le_sqrt_of_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ Real.sqrt u := by
  let y : ℝ := Real.sqrt (Real.sqrt u)
  have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu)
  have hy2 : y ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have hy4 : y ^ 4 = u := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, Real.sq_sqrt hu.le]
  rw [show Real.log u = 4 * Real.log y by rw [← hy4, Real.log_pow]; norm_num, ← hy2]
  linarith [Real.log_le_sub_one_of_pos hy, sq_nonneg (y - 2)]

private lemma exists_root_pair_of_seqScaleShatters {F : Set (X → ℝ)} {γ : ℝ}
    {n : ℕ} (hn : 0 < n) {x : MistakeTree X n} (hx : SeqScaleShatters F γ x) :
    ∃ (z₀ : X) (f₁ : X → ℝ) (f₂ : X → ℝ), f₁ ∈ F ∧ f₂ ∈ F ∧ γ ≤ f₂ z₀ - f₁ z₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases x with
  | node x₀ _ _ =>
    rw [seqScaleShatters_node] at hx
    obtain ⟨_, _, hL, hR⟩ := hx
    obtain ⟨f₁, hf₁⟩ := hL.nonempty
    obtain ⟨f₂, hf₂⟩ := hR.nonempty
    obtain ⟨hf₁F, hle₁⟩ := Set.mem_sep_iff.mp hf₁
    obtain ⟨hf₂F, hle₂⟩ := Set.mem_sep_iff.mp hf₂
    exact ⟨x₀, f₁, f₂, hf₁F, hf₂F, by linarith⟩

/-- Converse sequential dimension bound: for `F ⊆ [-1, 1]^X`, `0 < α`, `0 < β`, and
`d_seq(F, α, β) = d`, `seqScaleSensitiveDim F (3 * (α + β)) ≠ ⊤` and
`sfat(F, 3(α + β)) ≤ 4 d log(12 d / β)`. -/
theorem seqScaleSensitiveDim_le_seqRealGappedDim_mul_log {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {d : ℕ} (hd : seqRealGappedDim (fun a b ↦ |a - b|) F α β = d) :
    seqScaleSensitiveDim F (3 * (α + β)) ≠ ⊤ ∧
      ((seqScaleSensitiveDim F (3 * (α + β))).toNat : ℝ) ≤
        4 * (d : ℝ) * Real.log (12 * (d : ℝ) / β) := by
  have hrhs_nonneg : 0 ≤ 4 * (d : ℝ) * Real.log (12 * (d : ℝ) / β) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    · have hβ_lt : β < 2 := lt_two_of_seqRealGappedDim_eq_nat hF hd_pos hd
      exact mul_nonneg (by positivity) (Real.log_nonneg
        ((le_div_iff₀ hβ).mpr (by linarith [(by exact_mod_cast hd_pos : (1 : ℝ) ≤ d)])))
  have hle_floor : seqScaleSensitiveDim F (3 * (α + β)) ≤
      (Nat.floor (4 * (d : ℝ) * Real.log (12 * (d : ℝ) / β)) : ℕ∞) := by
    rw [seqScaleSensitiveDim_def]
    refine sSup_le fun _ hm' ↦ ?_
    obtain ⟨n, hm, hn⟩ := mem_ofPred_eq.mp hm'
    refine hm ▸ Nat.cast_le.mpr (Nat.le_floor ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using hrhs_nonneg
    obtain ⟨x, hx⟩ := hasSeqScaleDimGe_iff.mp hn
    obtain ⟨z₀, f₁, f₂, hf₁, hf₂, hdiff⟩ := exists_root_pair_of_seqScaleShatters hn_pos hx
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact False.elim ((seqRealGappedDim_le_nat_iff.mp hd.le)
        (hasSeqRealGappedDimGe_iff.mpr ⟨.node z₀ .leaf .leaf,
          seqRealGappedShatters_node.mpr ⟨(f₁ z₀, f₂ z₀), ⟨hF f₁ hf₁ z₀, hF f₂ hf₂ z₀⟩,
            le_trans (by linarith) (le_abs_self (f₂ z₀ - f₁ z₀)),
            seqRealGappedShatters_leaf.mpr ⟨f₁, Set.mem_sep_iff.mpr ⟨hf₁, by simpa using hβ.le⟩⟩,
            seqRealGappedShatters_leaf.mpr ⟨f₂, Set.mem_sep_iff.mpr ⟨hf₂, by simpa using hβ.le⟩⟩⟩⟩))
    have h2pow_le := two_pow_le_seqRealCoveringNumber_of_seqScaleShatters (by positivity) hx
    obtain ⟨hcov_ne_top, hcov_le⟩ := log_seqRealCoveringNumber_le F hF hα hβ hd hn_pos x
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hn_log2 : (n : ℝ) * Real.log 2 ≤
        Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) (by
        exact_mod_cast Nat.cast_le.mp
          (h2pow_le.trans_eq (ENat.natCast_toNat hcov_ne_top).symm) : (2 : ℝ) ^ n ≤ _)
    have hstep1 : (n : ℝ) ≤ 2 * (d : ℝ) * Real.log (6 * (n : ℝ) / β) := by
      have hlog_le := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (by nlinarith [Real.exp_one_lt_d9] : 2 * Real.exp 1 * (n : ℝ) ≤ 6 * (n : ℝ)) hβ.le)
      have h1 : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
      have h2 := mul_le_mul_of_nonneg_left hlog_le hd_posR.le
      linarith
    have hle_sq : (n : ℝ) ^ 2 ≤ (2 * (d : ℝ) * Real.sqrt (6 * (n : ℝ) / β)) ^ 2 :=
      pow_le_pow_left₀ hn_posR.le (hstep1.trans
        (mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos (by positivity)) (by positivity))) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hle_sq
    have hn_ub : (n : ℝ) ≤ 24 * (d : ℝ) ^ 2 / β := by
      by_contra! hgt
      have : (24 * (d : ℝ) ^ 2 / β) * (n : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      linarith [show (2 * (d : ℝ)) ^ 2 * (6 * (n : ℝ) / β) =
        (24 * (d : ℝ) ^ 2 / β) * (n : ℝ) by ring]
    have hlog_sq : Real.log (6 * (n : ℝ) / β) ≤ 2 * Real.log (12 * (d : ℝ) / β) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ub (by norm_num))
          hβ.le).trans_eq (by ring) : 6 * (n : ℝ) / β ≤ (12 * (d : ℝ) / β) ^ 2)
    calc (n : ℝ) ≤ 2 * (d : ℝ) * Real.log (6 * (n : ℝ) / β) := hstep1
      _ ≤ 2 * (d : ℝ) * (2 * Real.log (12 * (d : ℝ) / β)) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = 4 * (d : ℝ) * Real.log (12 * (d : ℝ) / β) := by ring
  have hne_top : seqScaleSensitiveDim F (3 * (α + β)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_floor
  exact ⟨hne_top, (Nat.cast_le.mpr
    (Nat.cast_le.mp ((ENat.natCast_toNat hne_top).trans_le hle_floor))).trans
    (Nat.floor_le hrhs_nonneg)⟩

end DimensionComparisons

/-! ### 3. Proposition 8: Counterexample at `α ≤ 4β` and Sharp Repaired Separation -/

section SingletonSeparation

private def dyadicWitnessTree (c α : ℝ) : ∀ k : ℕ, MistakeTree ℝ k
  | 0 => .leaf
  | k + 1 => .node c (dyadicWitnessTree (c - 2 ^ k * α) α k)
      (dyadicWitnessTree (c + 2 ^ k * α) α k)

private def dyadicRealizer (c α : ℝ) : ∀ k : ℕ, (Fin k → Bool) → ℝ
  | 0, _ => c
  | k + 1, b => if b 0 then dyadicRealizer (c + 2 ^ k * α) α k (fun j ↦ b j.succ)
      else dyadicRealizer (c - 2 ^ k * α) α k (fun j ↦ b j.succ)

private lemma abs_sub_shift_le {x c s B α : ℝ}
    (hx : |x - (c + s)| ≤ (B - 1) * α) (hs : |s| ≤ B * α) :
    |x - c| ≤ (2 * B - 1) * α := by
  rw [show x - c = (x - (c + s)) + s by ring]
  linarith [abs_add_le (x - (c + s)) s]

private lemma dyadicRealizer_abs_sub_le {c α : ℝ} (hα : 0 ≤ α) (k : ℕ) (b : Fin k → Bool) :
    |dyadicRealizer c α k b - c| ≤ ((2 : ℝ) ^ k - 1) * α := by
  induction k generalizing c with
  | zero => simp [dyadicRealizer]
  | succ m ih =>
    rw [dyadicRealizer]
    cases hb0 : b 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := ih (c := c - 2 ^ m * α) (fun j ↦ b j.succ)
      rw [sub_eq_add_neg] at h1
      simpa [pow_succ'] using abs_sub_shift_le h1 (by rw [abs_neg, abs_of_nonneg (by positivity)])
    · simp only [↓reduceIte]
      simpa [pow_succ'] using abs_sub_shift_le (ih (c := c + 2 ^ m * α) (fun j ↦ b j.succ))
        (le_of_eq (abs_of_nonneg (by positivity)))

private lemma dyadicWitnessTree_queryAt_abs_sub_le {c α : ℝ} (hα : 0 ≤ α) (k : ℕ)
    (b : Fin k → Bool) (t : Fin k) :
    |(dyadicWitnessTree c α k).queryAt b t - c| ≤ ((2 : ℝ) ^ k - 1) * α := by
  induction k generalizing c with
  | zero => exact t.elim0
  | succ m ih =>
    refine Fin.cases (by
      rw [dyadicWitnessTree, MistakeTree.queryAt_node_zero, sub_self, abs_zero]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      nlinarith) (fun j ↦ ?_) t
    rw [dyadicWitnessTree, MistakeTree.queryAt_node_succ]
    cases hb0 : b 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := ih (c := c - 2 ^ m * α) (fun i ↦ b i.succ) j
      rw [sub_eq_add_neg] at h1
      simpa [pow_succ'] using abs_sub_shift_le h1 (by rw [abs_neg, abs_of_nonneg (by positivity)])
    · simp only [↓reduceIte]
      simpa [pow_succ'] using abs_sub_shift_le (ih (c := c + 2 ^ m * α) (fun i ↦ b i.succ) j)
        (le_of_eq (abs_of_nonneg (by positivity)))

private lemma dyadic_margin_ge {c α : ℝ} (hα : 0 ≤ α) (k : ℕ) (b : Fin k → Bool) (t : Fin k) :
    α ≤ (if b t then (1 : ℝ) else -1) *
      (dyadicRealizer c α k b - (dyadicWitnessTree c α k).queryAt b t) := by
  induction k generalizing c with
  | zero => exact t.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) t
    · rw [dyadicWitnessTree, MistakeTree.queryAt_node_zero, dyadicRealizer]
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        linarith [(abs_le.mp (dyadicRealizer_abs_sub_le hα m (fun i ↦ b i.succ)
          (c := c - 2 ^ m * α))).2]
      · simp only [↓reduceIte, one_mul]
        linarith [(abs_le.mp (dyadicRealizer_abs_sub_le hα m (fun i ↦ b i.succ)
          (c := c + 2 ^ m * α))).1]
    · rw [dyadicWitnessTree, MistakeTree.queryAt_node_succ, dyadicRealizer]
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (c := c - 2 ^ m * α) (fun i ↦ b i.succ) j
      · simp only [↓reduceIte]
        exact ih (c := c + 2 ^ m * α) (fun i ↦ b i.succ) j

/-- Sharp threshold lower bound on a singleton domain `[Unique X]`: for
`F = {f : X → ℝ | ∀ x, f x ∈ [-1, 1]}` and all `0 < α ≤ 1` with `α ≤ 4 * β`,
`2 ≤ d_seq(F, α, β)` (witnessed by root `(-α/2, α/2)`, children `(-α, 0)` and `(0, α)`, and
constant realizers `±α/4, ±3α/4`). -/
theorem two_le_seqRealGappedDim_singleton_of_le_four_mul {X : Type*} [Unique X]
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hα4β : α ≤ 4 * β) :
    (2 : ℕ∞) ≤ seqRealGappedDim (fun a b ↦ |a - b|)
      {f : X → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1} α β := by
  let x₀ : X := default
  let F : Set (X → ℝ) := {f : X → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
  have hshat : SeqRealGappedShatters (fun a b ↦ |a - b|) F α β
      (.node x₀ (.node x₀ .leaf .leaf) (.node x₀ .leaf .leaf)) := by
    rw [seqRealGappedShatters_node]
    refine ⟨(-α / 2, α / 2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      by rw [show α / 2 - -α / 2 = α by ring, abs_of_pos hα0], ?_, ?_⟩
    · rw [seqRealGappedShatters_node]
      refine ⟨(-α, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by rw [show (0 : ℝ) - -α = α by ring, abs_of_pos hα0], ?_, ?_⟩
      · refine seqRealGappedShatters_leaf.mpr ⟨fun _ ↦ -3 * α / 4, Set.mem_sep_iff.mpr
          ⟨Set.mem_sep_iff.mpr ⟨fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩⟩
        · rw [show -3 * α / 4 - -α / 2 = -(α / 4) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith
        · rw [show -3 * α / 4 - -α = α / 4 by ring, abs_of_pos (by linarith)]
          linarith
      · refine seqRealGappedShatters_leaf.mpr ⟨fun _ ↦ -α / 4, Set.mem_sep_iff.mpr
          ⟨Set.mem_sep_iff.mpr ⟨fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩⟩
        · rw [show -α / 4 - -α / 2 = α / 4 by ring, abs_of_pos (by linarith)]
          linarith
        · rw [show -α / 4 - 0 = -(α / 4) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith
    · rw [seqRealGappedShatters_node]
      refine ⟨(0, α), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by rw [sub_zero, abs_of_pos hα0], ?_, ?_⟩
      · refine seqRealGappedShatters_leaf.mpr ⟨fun _ ↦ α / 4, Set.mem_sep_iff.mpr
          ⟨Set.mem_sep_iff.mpr ⟨fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩⟩
        · rw [show α / 4 - α / 2 = -(α / 4) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith
        · rw [sub_zero, abs_of_pos (by linarith)]
          linarith
      · refine seqRealGappedShatters_leaf.mpr ⟨fun _ ↦ 3 * α / 4, Set.mem_sep_iff.mpr
          ⟨Set.mem_sep_iff.mpr ⟨fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩⟩
        · rw [show 3 * α / 4 - α / 2 = α / 4 by ring, abs_of_pos (by linarith)]
          linarith
        · rw [show 3 * α / 4 - α = -(α / 4) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith
  exact (natCast_le_seqRealGappedDim_iff (by decide : 1 ≤ 2)).mpr
    (hasSeqRealGappedDimGe_iff.mpr ⟨_, hshat⟩)

/-- Concrete refutation of `d_seq(F, α, β) = 1` under the weaker threshold `0 < 2β < α < 1`: on
`X = Unit` with `F = {f : Unit → ℝ | ∀ x, f x ∈ [-1, 1]}`, `α = 3 / 4` and `β = 1 / 4` satisfy
`0 < 2β < α < 1`, yet `2 ≤ d_seq(F, 3/4, 1/4)` and hence `d_seq(F, 3/4, 1/4) ≠ 1`. -/
theorem seqRealGappedDim_unit_three_quarters_quarter_ne_one :
    let F : Set (Unit → ℝ) := {f : Unit → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
    (0 : ℝ) < 2 * (1 / 4 : ℝ) ∧ 2 * (1 / 4 : ℝ) < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1 ∧
      (2 : ℕ∞) ≤ seqRealGappedDim (fun a b ↦ |a - b|) F (3 / 4) (1 / 4) ∧
      seqRealGappedDim (fun a b ↦ |a - b|) F (3 / 4) (1 / 4) ≠ 1 := by
  intro F
  have hge2 : (2 : ℕ∞) ≤ seqRealGappedDim (fun a b ↦ |a - b|) F (3 / 4) (1 / 4) :=
    two_le_seqRealGappedDim_singleton_of_le_four_mul (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, hge2, ?_⟩
  intro hEq
  rw [hEq] at hge2
  norm_num at hge2

private lemma seqRealGappedDim_singleton_eq_one_aux {X : Type*} [Unique X] {α β : ℝ}
    (hβ : 0 < 4 * β) (h4βα : 4 * β < α) (hα1 : α ≤ 1) :
    seqRealGappedDim (fun a b ↦ |a - b|) {f : X → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1} α β = 1 := by
  let x₀ : X := default
  let F : Set (X → ℝ) := {f : X → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
  refine le_antisymm (seqRealGappedDim_le_nat_iff.mpr fun hge2 ↦ ?_) ?_
  · obtain ⟨x, hx⟩ := hasSeqRealGappedDimGe_iff.mp hge2
    cases x with
    | node z₀ left right =>
      obtain ⟨s₀, _, _, _, hR⟩ := seqRealGappedShatters_node.mp hx
      cases right with
      | node z₁ rL rR =>
        obtain ⟨s₁, _, hs₁α, hRL, hRR⟩ := seqRealGappedShatters_node.mp hR
        obtain ⟨f₁, hf₁⟩ := hRL.nonempty
        obtain ⟨f₂, hf₂⟩ := hRR.nonempty
        obtain ⟨hf₁R, hf₁s₁⟩ := Set.mem_sep_iff.mp hf₁
        obtain ⟨_, hf₁s₀⟩ := Set.mem_sep_iff.mp hf₁R
        obtain ⟨hf₂R, hf₂s₁⟩ := Set.mem_sep_iff.mp hf₂
        obtain ⟨_, hf₂s₀⟩ := Set.mem_sep_iff.mp hf₂R
        rw [Subsingleton.elim z₁ z₀] at hf₁s₁ hf₂s₁
        have h1 := abs_le.mp hf₁s₀
        have h2 := abs_le.mp hf₁s₁
        have h3 := abs_le.mp hf₂s₀
        have h4 := abs_le.mp hf₂s₁
        have habs : |s₁.2 - s₁.1| ≤ 4 * β := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
  · refine (natCast_le_seqRealGappedDim_iff le_rfl).mpr
      (hasSeqRealGappedDimGe_iff.mpr ⟨.node x₀ .leaf .leaf,
        seqRealGappedShatters_node.mpr ⟨(-α / 2, α / 2),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          by rw [show α / 2 - -α / 2 = α by ring, abs_of_pos (by linarith)],
          seqRealGappedShatters_leaf.mpr ⟨fun _ ↦ -α / 2, Set.mem_sep_iff.mpr
            ⟨fun _ ↦ ⟨by linarith, by linarith⟩, by simpa using (by linarith : 0 ≤ β)⟩⟩,
          seqRealGappedShatters_leaf.mpr ⟨fun _ ↦ α / 2, Set.mem_sep_iff.mpr
            ⟨fun _ ↦ ⟨by linarith, by linarith⟩, by simpa using (by linarith : 0 ≤ β)⟩⟩⟩⟩)

/-- Sharp singleton separation under `0 < 4β < α < 1`: on any singleton domain `[Unique X]` with
`F = {f : X → ℝ | ∀ x, f x ∈ [-1, 1]}`, `0 < 4 * β < α < 1` implies `d_seq(F, α, β) = 1` and
`⌊log₂(1 / α)⌋ ≤ sfat(F, α)`. -/
theorem seqRealGappedDim_singleton_eq_one_and_seqScaleSensitiveDim_ge {X : Type*} [Unique X]
    {α β : ℝ} (hβ : 0 < 4 * β) (h4βα : 4 * β < α) (hα1 : α < 1) :
    let F : Set (X → ℝ) := {f : X → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
    seqRealGappedDim (fun a b ↦ |a - b|) F α β = 1 ∧
      (Nat.floor (Real.logb 2 (1 / α)) : ℕ∞) ≤ seqScaleSensitiveDim F α := by
  intro F
  refine ⟨seqRealGappedDim_singleton_eq_one_aux hβ h4βα hα1.le, ?_⟩
  have hα0 : 0 < α := by linarith
  let d := Nat.floor (Real.logb 2 (1 / α))
  have hlog_pos : 0 < Real.logb 2 (1 / α) :=
    Real.logb_pos (by norm_num) ((one_lt_div hα0).mpr hα1)
  have h2d_le : (2 : ℝ) ^ d ≤ 1 / α := by
    have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.floor_le hlog_pos.le)
    rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hrpow
  have h2d_mul : (2 : ℝ) ^ d * α ≤ 1 := (le_div_iff₀ hα0).mp h2d_le
  have hbound : ((2 : ℝ) ^ d - 1) * α ≤ 1 := by nlinarith
  let x : MistakeTree X d := mapMistakeTree (fun _ ↦ default) (dyadicWitnessTree 0 α d)
  refine HasSeqScaleDimGe.le_seqScaleSensitiveDim (hasSeqScaleDimGe_iff.mpr
    ⟨x, seqScaleShatters_iff.mpr ⟨dyadicWitnessTree 0 α d, fun b t ↦ ?_,
      fun b ↦ ⟨fun _ ↦ dyadicRealizer 0 α d b, ?_, fun t ↦ ?_⟩⟩⟩)
  · have habs := dyadicWitnessTree_queryAt_abs_sub_le (c := 0) hα0.le d b t
    rw [sub_zero] at habs
    exact abs_le.mp (habs.trans hbound)
  · have habs := dyadicRealizer_abs_sub_le (c := 0) hα0.le d b
    rw [sub_zero] at habs
    exact fun _ ↦ abs_le.mp (habs.trans hbound)
  · simpa [x] using (by linarith : α / 2 ≤ α).trans (dyadic_margin_ge (c := 0) hα0.le d b t)

/-- Finiteness of sequential fat-shattering dimension on a singleton domain: on `[Unique X]`,
`F = {f : X → ℝ | ∀ x, f x ∈ [-1, 1]}` satisfies `seqScaleSensitiveDim F α ≠ ⊤` for every
`0 < α`. -/
theorem seqScaleSensitiveDim_singleton_ne_top {X : Type*} [Unique X] {α : ℝ} (hα : 0 < α) :
    seqScaleSensitiveDim {f : X → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1} α ≠ ⊤ := by
  let F : Set (X → ℝ) := {f : X → ℝ | ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
  set γ : ℝ := min α (1 / 2)
  have hγ0 : 0 < γ := lt_min hα (by norm_num)
  have hγ1 : γ ≤ 1 / 2 := min_le_right _ _
  have hγ_le_α : γ ≤ α := min_le_left _ _
  have hd1 : seqRealGappedDim (fun a b ↦ |a - b|) F (γ / 4) (γ / 20) = 1 :=
    seqRealGappedDim_singleton_eq_one_aux (by linarith) (by linarith) (by linarith)
  have hfin := (seqScaleSensitiveDim_le_seqRealGappedDim_mul_log (F := F)
    (fun _ hf z ↦ mem_ofPred_eq.mp hf z) (by linarith : 0 < γ / 4)
    (by linarith : 0 < γ / 20) hd1).1
  exact ne_top_of_le_ne_top hfin
    (seqScaleSensitiveDim_anti_alpha F (by linarith : 3 * (γ / 4 + γ / 20) ≤ α))

end SingletonSeparation

end Papers.arxiv_2509_20618
