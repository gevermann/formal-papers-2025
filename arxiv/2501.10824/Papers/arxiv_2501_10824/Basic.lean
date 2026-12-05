module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Pocze, "The Information Content and Entropy of Finite Patterns from a Combinatorial
Perspective", arXiv:2501.10824 (v1), https://arxiv.org/abs/2501.10824. Original paper
copyright (c) 2025 Zsolt Pocze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_10824.EncodingAndKolmogorov

/-!
# Combinatorial Information Content of Finite Patterns: Core Measures & Edge Cases

Empirical symbol frequencies, constant-pattern information $I_{\mathrm{const}}(A)$, random-pattern
information $I_{\mathrm{rand}}(A)$, minimum/maximum pattern information $I_{\min}(A)$ and
$I_{\max}(A)$, and Appendix II's `MinInfo` and `MaxInfo` listings, corresponding to Sections 1–3,
Section 5.1 (Definition 3), and Appendix II of Zsolt Pocze, *"The Information Content and Entropy
of Finite Patterns from a Combinatorial Perspective"* (`arXiv:2501.10824v1`).

## Main declarations

- **Empirical frequencies & constant patterns**: `relFreq`, `sum_relFreq_eq_one`, `empiricalPMF`,
  `empiricalPMF_apply`, `toReal_empiricalPMF_apply`, `IsConstantPattern`,
  `IsConstantPattern.exists_eq_replicate`.
- **Constant-pattern information $I_{\mathrm{const}}(A)$**: `constInfo`, `constInfo_nil`,
  `constInfo_singleton`, `constInfo_nonneg`, `constInfo_strictMono_length`, `constInfo_mono_length`,
  `constInfo_eq_zero_iff`, `constInfo_append_le`, `constPatternsLe`, `card_constPatternsLe`,
  `constInfo_eq_logb_card_constPatternsLe`, `not_logb_two_le_logb_one_add`,
  `constInfo_subadditivity_table2`.
- **Random-pattern information $I_{\mathrm{rand}}(A)$**: `randomInfo`, `randomInfo_nil`,
  `randomInfo_nonneg`, `randomInfo_mono_length`, `randomInfo_eq_constInfo_of_card_eq_one`,
  `randomInfo_eq_logb_geom`, `randomInfo_append_le`, `mul_logb_card_le_randomInfo`,
  `randomInfo_le_mul_logb_card_add`, `tendsto_randomInfo_div_length`.
- **Min/max information & Appendix II algorithms**: `minInfo`, `maxInfo`, `minInfo_le_maxInfo`,
  `minInfo_lt_maxInfo`, `minInfoAlgo`, `minInfoAlgo_eq_minInfo`, `maxInfoAlgo`,
  `maxInfoAlgo_eq_maxInfo`, `maxInfoAlgo_le_maxInfo`,
  `exists_maxInfoAlgo_ne_maxInfo_of_incomplete_alphabet`,
  `exists_maxInfoAlgo_ne_maxInfo_of_cutoff`.

## Source correspondence

- **Section 1 (Empirical frequencies)**: `relFreq`, `empiricalPMF`, `IsConstantPattern`.
- **Section 2 (Constant Patterns, Eq. 3, Tables 1–2)**: `constInfo`, `constPatternsLe`,
  `card_constPatternsLe`, `not_logb_two_le_logb_one_add`, `constInfo_subadditivity_table2`.
- **Section 3 (Uniformly Distributed Random Patterns, Eq. 4)**: `randomInfo`,
  `randomInfo_eq_constInfo_of_card_eq_one`, `randomInfo_eq_logb_geom`,
  `mul_logb_card_le_randomInfo`, `randomInfo_le_mul_logb_card_add`,
  `tendsto_randomInfo_div_length`.
- **Section 5.1 (Def. 3)**: `minInfo`, `maxInfo`, `minInfo_le_maxInfo`, `minInfo_lt_maxInfo`.
- **Appendix II (`MinInfo`, `MaxInfo`)**: `minInfoAlgo`, `minInfoAlgo_eq_minInfo`, `maxInfoAlgo`,
  `maxInfoAlgo_eq_maxInfo`.

## Formalization notes

- **Appendix II (`MaxInfo.maxInfo`) vs. Definition 3 ($I_{\max}$)**: In `arXiv:2501.10824v1`
  Appendix II, `MaxInfo.maxInfo(values)` sets `k` to `A.toFinset.card` rather than `Fintype.card α`
  and returns `|A| * log₂ k` for `|A| * log₂ k > 500`. `maxInfoAlgo_eq_maxInfo` proves agreement
  when `A ≠ [] → A.toFinset.card = Fintype.card α` and `|A| * log₂ |α| ≤ 500`, while
  `exists_maxInfoAlgo_ne_maxInfo_of_incomplete_alphabet` and
  `exists_maxInfoAlgo_ne_maxInfo_of_cutoff` witness both discrepancies.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter Topology

namespace Papers.arxiv_2501_10824

open Computability InformationTheory

section RelativeFrequencyAndEmpiricalPMF

/-- Relative frequency $f_{\mathrm{rel}}(x) = f(x) / |A|$ of element `x : α` in pattern
`A : List α` (evaluating to `0` when `A = []`). -/
noncomputable def relFreq {α : Type*} [DecidableEq α] (A : List α) (x : α) : ℝ :=
  (A.count x : ℝ) / (A.length : ℝ)

lemma relFreq_def {α : Type*} [DecidableEq α] (A : List α) (x : α) :
    relFreq A x = (A.count x : ℝ) / (A.length : ℝ) := rfl

@[simp, grind =] lemma relFreq_nil {α : Type*} [DecidableEq α] (x : α) :
    relFreq ([] : List α) x = 0 := by simp [relFreq]

/-- Relative frequencies are always nonnegative. -/
theorem relFreq_nonneg {α : Type*} [DecidableEq α] (A : List α) (x : α) :
    0 ≤ relFreq A x := by
  rw [relFreq_def]; positivity

/-- Relative frequencies are always at most `1`. -/
theorem relFreq_le_one {α : Type*} [DecidableEq α] (A : List α) (x : α) :
    relFreq A x ≤ 1 := by
  rw [relFreq_def]
  rcases eq_or_ne A.length 0 with hlen | hlen
  · simp [hlen]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr List.count_le_length)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)).le

private lemma sum_count_eq_length {α : Type*} [Fintype α] [DecidableEq α] (A : List α) :
    ∑ x : α, A.count x = A.length := by
  induction A with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons, ih, beq_iff_eq]
    have h1 : (∑ x : α, if a = x then 1 else 0) = 1 := by simp
    omega

/-- Relative frequencies across a finite alphabet `α` sum to `1` for every nonempty pattern
`A ≠ []`. -/
theorem sum_relFreq_eq_one {α : Type*} [Fintype α] [DecidableEq α] (A : List α) (hA : A ≠ []) :
    ∑ x : α, relFreq A x = 1 := by
  simp only [relFreq_def, ← Finset.sum_div]
  have hsum : (∑ x : α, (A.count x : ℝ)) = (A.length : ℝ) := by
    exact_mod_cast sum_count_eq_length A
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hA).ne')]

@[simp, grind =] theorem relFreq_reverse {α : Type*} [DecidableEq α] (A : List α) (x : α) :
    relFreq A.reverse x = relFreq A x := by simp [relFreq_def]

theorem relFreq_replicate_self {α : Type*} [DecidableEq α] {n : ℕ} (hn : n ≠ 0) (a : α) :
    relFreq (List.replicate n a) a = 1 := by
  simp [relFreq_def, Nat.cast_ne_zero.mpr hn]

theorem relFreq_replicate_of_ne {α : Type*} [DecidableEq α] (n : ℕ) {a x : α} (hxa : x ≠ a) :
    relFreq (List.replicate n a) x = 0 := by
  simp [relFreq_def, List.count_replicate, hxa.symm]

/-- Empirical probability mass function induced by a nonempty finite pattern `A ≠ []` over a
finite alphabet `α`. -/
noncomputable def empiricalPMF {α : Type*} [Fintype α] [DecidableEq α] (A : List α)
    (hA : A ≠ []) : PMF α :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (relFreq A x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ relFreq_nonneg A x,
      sum_relFreq_eq_one A hA, ENNReal.ofReal_one])

lemma empiricalPMF_def {α : Type*} [Fintype α] [DecidableEq α] (A : List α) (hA : A ≠ []) :
    empiricalPMF A hA =
      PMF.ofFintype (fun x ↦ ENNReal.ofReal (relFreq A x)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ relFreq_nonneg A x,
          sum_relFreq_eq_one A hA, ENNReal.ofReal_one]) := rfl

@[simp, grind =] lemma empiricalPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A : List α) (hA : A ≠ []) (x : α) :
    empiricalPMF A hA x = ENNReal.ofReal (relFreq A x) := rfl

lemma toReal_empiricalPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A : List α) (hA : A ≠ []) (x : α) :
    (empiricalPMF A hA x).toReal = relFreq A x := by
  rw [empiricalPMF_apply, ENNReal.toReal_ofReal (relFreq_nonneg A x)]

/-- The empirical PMF of a nonempty constant pattern `List.replicate n a` (`n ≠ 0`) is
`PMF.pure a`. -/
theorem empiricalPMF_replicate {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : n ≠ 0)
    (a : α) :
    empiricalPMF (List.replicate n a) (by simp [hn]) = PMF.pure a := by
  ext x
  by_cases hx : x = a
  · subst hx
    simp [relFreq_replicate_self hn]
  · simp [hx, relFreq_replicate_of_ne n hx]

/-- If every symbol of `α` has equal relative frequency `(Fintype.card α)⁻¹` in `A`, then
`empiricalPMF A hA` coincides with `PMF.uniformFintype α`. -/
theorem empiricalPMF_eq_uniformFintype {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) (hunif : ∀ x : α, relFreq A x = (Fintype.card α : ℝ)⁻¹) :
    empiricalPMF A hA = PMF.uniformFintype α := by
  ext x
  rw [empiricalPMF_apply, PMF.uniformFintype_apply, hunif x,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- Predicate asserting that a finite pattern `A : List α` is constant (all entries equal to some
single symbol `a : α`). -/
def IsConstantPattern {α : Type*} (A : List α) : Prop :=
  ∃ a : α, ∀ x ∈ A, x = a

lemma isConstantPattern_def {α : Type*} (A : List α) :
    IsConstantPattern A = ∃ a : α, ∀ x ∈ A, x = a := rfl

lemma isConstantPattern_iff {α : Type*} {A : List α} :
    IsConstantPattern A ↔ ∃ a : α, ∀ x ∈ A, x = a := Iff.rfl

@[simp] lemma isConstantPattern_replicate {α : Type*} (n : ℕ) (a : α) :
    IsConstantPattern (List.replicate n a) :=
  ⟨a, fun _ hx ↦ List.eq_of_mem_replicate hx⟩

@[simp] lemma isConstantPattern_nil {α : Type*} [Nonempty α] :
    IsConstantPattern ([] : List α) :=
  Nonempty.elim ‹Nonempty α› fun a ↦ ⟨a, by simp⟩

lemma isConstantPattern_nil_iff {α : Type*} :
    IsConstantPattern ([] : List α) ↔ Nonempty α :=
  ⟨fun ⟨a, _⟩ ↦ ⟨a⟩, fun ⟨a⟩ ↦ ⟨a, by simp⟩⟩

@[simp] lemma isConstantPattern_singleton {α : Type*} (a : α) :
    IsConstantPattern [a] :=
  ⟨a, fun _ hx ↦ by simpa using hx⟩

/-- Every constant pattern `A` equals `List.replicate A.length a` for some symbol `a : α`. -/
theorem IsConstantPattern.exists_eq_replicate {α : Type*} {A : List α}
    (hA : IsConstantPattern A) : ∃ a : α, A = List.replicate A.length a := by
  rcases hA with ⟨a, ha⟩
  exact ⟨a, List.eq_replicate_iff.mpr ⟨rfl, ha⟩⟩

theorem isConstantPattern_iff_exists_eq_replicate {α : Type*} {A : List α} :
    IsConstantPattern A ↔ ∃ a : α, A = List.replicate A.length a :=
  ⟨IsConstantPattern.exists_eq_replicate, fun ⟨a, ha⟩ ↦ ha ▸ isConstantPattern_replicate _ a⟩

@[simp] theorem isConstantPattern_reverse {α : Type*} {A : List α} :
    IsConstantPattern A.reverse ↔ IsConstantPattern A := by
  simp [IsConstantPattern]

end RelativeFrequencyAndEmpiricalPMF

section ConstantPatternInfo

/-- Constant-pattern information content $I_{\mathrm{const}}(A) = \log_2(|A| + 1)$ (Eq. 3). -/
noncomputable def constInfo {α : Type*} (A : List α) : ℝ := Real.logb 2 (A.length + 1 : ℝ)

lemma constInfo_def {α : Type*} (A : List α) : constInfo A = Real.logb 2 (A.length + 1 : ℝ) := rfl

@[simp, grind =] theorem constInfo_nil {α : Type*} : constInfo ([] : List α) = 0 := by
  simp [constInfo_def]

@[simp, grind =] theorem constInfo_singleton {α : Type*} (a : α) : constInfo [a] = 1 := by
  rw [constInfo_def]; norm_num

/-- Constant-pattern information content is always nonnegative. -/
theorem constInfo_nonneg {α : Type*} (A : List α) : 0 ≤ constInfo A := by
  rw [constInfo_def]; exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos A.length)

/-- Constant-pattern information content is strictly monotone in pattern length. -/
theorem constInfo_strictMono_length {α β : Type*} {A : List α} {B : List β}
    (h : A.length < B.length) : constInfo A < constInfo B := by
  rw [constInfo_def, constInfo_def]
  exact Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)

/-- Constant-pattern information content is monotone in pattern length. -/
theorem constInfo_mono_length {α β : Type*} {A : List α} {B : List β}
    (h : A.length ≤ B.length) : constInfo A ≤ constInfo B := by
  rw [constInfo_def, constInfo_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

@[simp, grind =] theorem constInfo_eq_zero_iff {α : Type*} {A : List α} :
    constInfo A = 0 ↔ A = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ constInfo_nil⟩
  by_contra hne
  have hpos : (0 : ℝ) < constInfo A :=
    constInfo_nil (α := α) ▸ constInfo_strictMono_length (List.length_pos_iff.mpr hne)
  linarith

/-- Subadditivity of constant-pattern information under concatenation:
`I_const (A ++ B) ≤ I_const A + I_const B`. -/
theorem constInfo_append_le {α : Type*} (A B : List α) :
    constInfo (A ++ B) ≤ constInfo A + constInfo B := by
  rw [constInfo_def, constInfo_def, constInfo_def, List.length_append,
    ← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  push_cast; nlinarith

/-- Per-symbol asymptotic rate of constant-pattern information vanishes:
`lim_{m → ∞} I_const (A m) / (A m).length = 0`. -/
theorem tendsto_constInfo_div_length {α : Type*} {A : ℕ → List α}
    (hlen : Tendsto (fun m ↦ (A m).length) atTop atTop) :
    Tendsto (fun m ↦ constInfo (A m) / (A m).length) atTop (𝓝 0) := by
  have hreal : Tendsto (fun m ↦ ((A m).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlen
  have hlog1 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / (x + 1)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hdiv_x : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) atTop (𝓝 0) := by
    have hev : ∀ᶠ x : ℝ in atTop,
        Real.log (x + 1) / x = (Real.log (x + 1) / (x + 1)) * (1 + x⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : x + 1 ≠ 0 := by linarith
      field_simp
    refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    simpa using hlog1.mul ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero)
  have hdiv_log2 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x / Real.log 2) atTop (𝓝 0) := by
    simpa using hdiv_x.div_const (Real.log 2)
  have hcongr : (fun m ↦ constInfo (A m) / ((A m).length : ℝ)) =
      fun m ↦ Real.log (((A m).length : ℝ) + 1) / ((A m).length : ℝ) / Real.log 2 := by
    ext m; rw [constInfo_def, Real.logb]; ring
  rw [hcongr]
  exact hdiv_log2.comp hreal

/-- Asymptotic combinatorial entropy of constant patterns vanishes:
`lim_{m → ∞} I_const (A m) / ((A m).length + 1) = 0`. -/
theorem tendsto_constInfo_div_length_add_one {α : Type*} {A : ℕ → List α}
    (hlen : Tendsto (fun m ↦ (A m).length) atTop atTop) :
    Tendsto (fun m ↦ constInfo (A m) / ((A m).length + 1 : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun m ↦ ((A m).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlen
  have hlog1 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / (x + 1) / Real.log 2) atTop (𝓝 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).div_const (Real.log 2)
  have hcongr : (fun m ↦ constInfo (A m) / ((A m).length + 1 : ℝ)) =
      fun m ↦ Real.log (((A m).length : ℝ) + 1) / (((A m).length : ℝ) + 1) / Real.log 2 := by
    ext m; rw [constInfo_def, Real.logb]; ring
  rw [hcongr]
  exact hlog1.comp hreal

/-- Table 1 enumeration: finite set of constant patterns over `a : α` of length at most `n`,
including the empty pattern `[]`. -/
def constPatternsLe (α : Type*) [DecidableEq α] (a : α) (n : ℕ) : Finset (List α) :=
  (Finset.range (n + 1)).image (fun i ↦ List.replicate i a)

lemma constPatternsLe_def (α : Type*) [DecidableEq α] (a : α) (n : ℕ) :
    constPatternsLe α a n = (Finset.range (n + 1)).image (fun i ↦ List.replicate i a) := rfl

@[simp, grind =] lemma mem_constPatternsLe {α : Type*} [DecidableEq α] {a : α} {n : ℕ}
    {A : List α} : A ∈ constPatternsLe α a n ↔ ∃ i ≤ n, A = List.replicate i a := by
  simp only [constPatternsLe_def, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Table 1 count: `constPatternsLe α a n` has exact cardinality `n + 1`. -/
@[simp, grind =] theorem card_constPatternsLe (α : Type*) [DecidableEq α] (a : α) (n : ℕ) :
    (constPatternsLe α a n).card = n + 1 := by
  rw [constPatternsLe_def, Finset.card_image_of_injective _
    (fun _ _ h ↦ by simpa using congr_arg List.length h), Finset.card_range]

/-- Combinatorial counting interpretation (Table 1): `constInfo A` equals
`log₂ (constPatternsLe α a A.length).card`. -/
theorem constInfo_eq_logb_card_constPatternsLe {α : Type*} [DecidableEq α] (a : α) (A : List α) :
    constInfo A = Real.logb 2 ((constPatternsLe α a A.length).card : ℝ) := by
  rw [card_constPatternsLe, constInfo_def]; push_cast; rfl

/-- Subadditivity of `constInfo` on concatenated constant patterns of lengths `n₁` and `n₂`. -/
theorem constInfo_replicate_append_le {α : Type*} (a : α) (n₁ n₂ : ℕ) :
    constInfo (List.replicate n₁ a ++ List.replicate n₂ a) ≤
      constInfo (List.replicate n₁ a) + constInfo (List.replicate n₂ a) :=
  constInfo_append_le _ _

/-- Section 2 remark: unshifted `log₂ n` violates subadditivity on unit-length patterns
(`log₂ 2 ≰ log₂ 1 + log₂ 1`). -/
theorem not_logb_two_le_logb_one_add :
    ¬ (Real.logb 2 2 ≤ Real.logb 2 1 + Real.logb 2 1) := by
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_one]
  norm_num

private lemma logb2_add_one_subadd {n₁ n₂ : ℕ} (h : n₁ + n₂ + 1 ≤ (n₁ + 1) * (n₂ + 1)) :
    Real.logb 2 ((n₁ + n₂ + 1 : ℕ) : ℝ) ≤
      Real.logb 2 ((n₁ + 1 : ℕ) : ℝ) + Real.logb 2 ((n₂ + 1 : ℕ) : ℝ) := by
  rw [← Real.logb_mul (by positivity) (by positivity)]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)

/-- Table 2 concrete subadditivity checks for
`(n₁, n₂) ∈ {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)}`. -/
theorem constInfo_subadditivity_table2 :
    Real.logb 2 1 ≤ Real.logb 2 1 + Real.logb 2 1 ∧
    Real.logb 2 2 ≤ Real.logb 2 1 + Real.logb 2 2 ∧
    Real.logb 2 3 ≤ Real.logb 2 2 + Real.logb 2 2 ∧
    Real.logb 2 4 ≤ Real.logb 2 2 + Real.logb 2 3 ∧
    Real.logb 2 5 ≤ Real.logb 2 3 + Real.logb 2 3 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · simpa using logb2_add_one_subadd (n₁ := 1) (n₂ := 1) (by decide)
  · simpa using logb2_add_one_subadd (n₁ := 1) (n₂ := 2) (by decide)
  · simpa using logb2_add_one_subadd (n₁ := 2) (n₂ := 2) (by decide)

end ConstantPatternInfo

section RandomPatternInfo

/-- Uniformly distributed random-pattern information content
$I_{\mathrm{rand}}(A) = \log_2 \sum_{i=0}^{|A|} |X|^i$ (Eq. 4). -/
noncomputable def randomInfo (α : Type*) [Fintype α] (A : List α) : ℝ :=
  Real.logb 2 (∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i)

lemma randomInfo_def (α : Type*) [Fintype α] (A : List α) :
    randomInfo α A =
      Real.logb 2 (∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i) := rfl

private lemma one_le_sum_card_pow (α : Type*) [Fintype α] (n : ℕ) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), (Fintype.card α : ℝ) ^ i := by
  have hsingle := Finset.single_le_sum (f := fun i ↦ (Fintype.card α : ℝ) ^ i)
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos n))
  simpa using hsingle

@[simp, grind =] theorem randomInfo_nil (α : Type*) [Fintype α] :
    randomInfo α [] = 0 := by simp [randomInfo_def]

/-- Random-pattern information content is always nonnegative. -/
theorem randomInfo_nonneg (α : Type*) [Fintype α] (A : List α) :
    0 ≤ randomInfo α A := by
  rw [randomInfo_def]
  exact Real.logb_nonneg (by norm_num) (one_le_sum_card_pow α A.length)

/-- Random-pattern information content is monotone in pattern length. -/
theorem randomInfo_mono_length (α : Type*) [Fintype α] {A B : List α}
    (h : A.length ≤ B.length) : randomInfo α A ≤ randomInfo α B := by
  rw [randomInfo_def, randomInfo_def]
  have hpos : 0 < ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_card_pow α A.length)
  have hsum : ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i ≤
      ∑ i ∈ Finset.range (B.length + 1), (Fintype.card α : ℝ) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
      fun _ _ _ ↦ by positivity
  exact Real.logb_le_logb_of_le (by norm_num) hpos hsum

/-- Over a nonempty alphabet, random-pattern information is strictly monotone in length. -/
theorem randomInfo_strictMono_length (α : Type*) [Fintype α] [Nonempty α] {A B : List α}
    (h : A.length < B.length) : randomInfo α A < randomInfo α B := by
  rw [randomInfo_def, randomInfo_def]
  have hposA : 0 < ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_card_pow α A.length)
  have hterm_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ (A.length + 1) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hsum_lt := Finset.sum_lt_sum_of_subset (f := fun i ↦ (Fintype.card α : ℝ) ^ i)
    (Finset.range_mono (Nat.succ_le_succ h.le))
    (Finset.mem_range.mpr (Nat.succ_lt_succ h))
    Finset.notMem_range_self hterm_pos (fun _ _ _ ↦ by positivity)
  exact Real.logb_lt_logb (by norm_num) hposA hsum_lt

/-- Reduction at $|X| = 1$: when `Fintype.card α = 1`, `randomInfo α A = constInfo A`. -/
theorem randomInfo_eq_constInfo_of_card_eq_one {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 1) (A : List α) :
    randomInfo α A = constInfo A := by
  rw [randomInfo_def, constInfo_def, hcard]
  simp

/-- Closed-form geometric series for $|X| \ge 2$:
`randomInfo α A = Real.logb 2 (((Fintype.card α : ℝ) ^ (A.length + 1) - 1) / (|α| - 1))`. -/
theorem randomInfo_eq_logb_geom {α : Type*} [Fintype α] (hcard : 1 < Fintype.card α)
    (A : List α) :
    randomInfo α A =
      Real.logb 2 (((Fintype.card α : ℝ) ^ (A.length + 1) - 1) /
        ((Fintype.card α : ℝ) - 1)) := by
  have hk_ne_one : (Fintype.card α : ℝ) ≠ 1 := by exact_mod_cast (by omega : Fintype.card α ≠ 1)
  rw [randomInfo_def, geom_sum_eq hk_ne_one (A.length + 1)]

private lemma sum_range_add_le_mul_sum_range (k : ℝ) (hk : 0 ≤ k) (n m : ℕ) :
    ∑ i ∈ Finset.range (n + m + 1), k ^ i ≤
      (∑ i ∈ Finset.range (n + 1), k ^ i) * (∑ j ∈ Finset.range (m + 1), k ^ j) := by
  induction m with
  | zero => simp
  | succ m' ihm =>
    have hsplit_lhs : ∑ i ∈ Finset.range (n + (m' + 1) + 1), k ^ i =
        (∑ i ∈ Finset.range (n + m' + 1), k ^ i) + k ^ (n + m' + 1) := by
      rw [show n + (m' + 1) + 1 = (n + m' + 1) + 1 by omega, Finset.sum_range_succ]
    have hkn : k ^ n ≤ ∑ i ∈ Finset.range (n + 1), k ^ i :=
      Finset.single_le_sum (f := fun i : ℕ ↦ k ^ i) (fun _ _ ↦ pow_nonneg hk _)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hk_pow_le : k ^ (n + m' + 1) ≤
        (∑ i ∈ Finset.range (n + 1), k ^ i) * k ^ (m' + 1) := by
      rw [show n + m' + 1 = n + (m' + 1) by omega, pow_add]
      exact mul_le_mul_of_nonneg_right hkn (pow_nonneg hk _)
    rw [hsplit_lhs, Finset.sum_range_succ (fun j ↦ k ^ j) (m' + 1), mul_add]
    exact add_le_add ihm hk_pow_le

/-- Subadditivity of random-pattern information under concatenation:
`I_rand (A ++ B) ≤ I_rand A + I_rand B`. -/
theorem randomInfo_append_le (α : Type*) [Fintype α] (A B : List α) :
    randomInfo α (A ++ B) ≤ randomInfo α A + randomInfo α B := by
  rw [randomInfo_def, randomInfo_def, randomInfo_def, List.length_append]
  have hSA_pos : 0 < ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_card_pow α A.length)
  have hSB_pos : 0 < ∑ j ∈ Finset.range (B.length + 1), (Fintype.card α : ℝ) ^ j :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_card_pow α B.length)
  have hSAB_pos : 0 < ∑ i ∈ Finset.range (A.length + B.length + 1), (Fintype.card α : ℝ) ^ i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_card_pow α (A.length + B.length))
  rw [← Real.logb_mul hSA_pos.ne' hSB_pos.ne']
  exact Real.logb_le_logb_of_le (by norm_num) hSAB_pos
    (sum_range_add_le_mul_sum_range (Fintype.card α) (Nat.cast_nonneg _) A.length B.length)

/-- Lower bound on random-pattern information: `|A| * log₂ |α| ≤ I_rand A` for any nonempty
alphabet `α`. -/
theorem mul_logb_card_le_randomInfo (α : Type*) [Fintype α] [Nonempty α] (A : List α) :
    (A.length : ℝ) * Real.logb 2 (Fintype.card α) ≤ randomInfo α A := by
  have hk_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ A.length := pow_pos hk_pos A.length
  have hle : (Fintype.card α : ℝ) ^ A.length ≤
      ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i :=
    Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self A.length))
  rw [randomInfo_def, ← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num) hpow_pos hle

/-- Strict lower bound `|A| * log₂ |α| < I_rand A` for any nonempty pattern `A ≠ []` over a
nonempty alphabet `α`. -/
theorem mul_logb_card_lt_randomInfo (α : Type*) [Fintype α] [Nonempty α]
    {A : List α} (hA : A ≠ []) :
    (A.length : ℝ) * Real.logb 2 (Fintype.card α) < randomInfo α A := by
  have hk_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ A.length := pow_pos hk_pos A.length
  have h0_mem : 0 ∈ Finset.range A.length := Finset.mem_range.mpr (List.length_pos_iff.mpr hA)
  have hsum_ge1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range A.length, (Fintype.card α : ℝ) ^ i := by
    simpa using Finset.single_le_sum (f := fun i ↦ (Fintype.card α : ℝ) ^ i)
      (fun i _ ↦ by positivity) h0_mem
  have hlt : (Fintype.card α : ℝ) ^ A.length <
      ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i := by
    rw [Finset.sum_range_succ]
    linarith
  rw [randomInfo_def, ← Real.logb_pow]
  exact Real.logb_lt_logb (by norm_num) hpow_pos hlt

/-- Strict upper bound on random-pattern information for `1 < Fintype.card α`:
`I_rand A < |A| * log₂ |α| + log₂ (|α| / (|α| - 1))`. -/
theorem randomInfo_lt_mul_logb_card_add (α : Type*) [Fintype α]
    (hcard : 1 < Fintype.card α) (A : List α) :
    randomInfo α A <
      (A.length : ℝ) * Real.logb 2 (Fintype.card α) +
        Real.logb 2 ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) := by
  rw [randomInfo_eq_logb_geom hcard A]
  set k : ℝ := (Fintype.card α : ℝ)
  have hk_gt1 : (1 : ℝ) < k := Nat.one_lt_cast.mpr hcard
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have hpow_gt1 : 1 < k ^ (A.length + 1) := one_lt_pow₀ hk_gt1 (Nat.succ_ne_zero A.length)
  have hlhs_pos : 0 < (k ^ (A.length + 1) - 1) / (k - 1) := div_pos (by linarith) hk1_pos
  have hratio_pos : 0 < k / (k - 1) := div_pos hk_pos hk1_pos
  have hlt : (k ^ (A.length + 1) - 1) / (k - 1) < k ^ A.length * (k / (k - 1)) := by
    rw [div_lt_iff₀ hk1_pos]
    have heq : k ^ A.length * (k / (k - 1)) * (k - 1) = k ^ (A.length + 1) := by
      have hk1_ne : k - 1 ≠ 0 := hk1_pos.ne'
      rw [pow_succ]
      field_simp
    linarith
  have hlog_lt := Real.logb_lt_logb (b := 2) (by norm_num) hlhs_pos hlt
  rw [Real.logb_mul (pow_ne_zero A.length hk_pos.ne') hratio_pos.ne', Real.logb_pow] at hlog_lt
  exact hlog_lt

/-- Upper bound on random-pattern information for `1 < Fintype.card α`:
`I_rand A ≤ |A| * log₂ |α| + log₂ (|α| / (|α| - 1))`. -/
theorem randomInfo_le_mul_logb_card_add (α : Type*) [Fintype α]
    (hcard : 1 < Fintype.card α) (A : List α) :
    randomInfo α A ≤
      (A.length : ℝ) * Real.logb 2 (Fintype.card α) +
        Real.logb 2 ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) :=
  (randomInfo_lt_mul_logb_card_add α hcard A).le

/-- Asymptotic per-symbol rate of random-pattern information: for any sequence `A : ℕ → List α`
with `(A m).length → ∞`, `I_rand (A m) / (A m).length → log₂ |α|`. -/
theorem tendsto_randomInfo_div_length (α : Type*) [Fintype α] {A : ℕ → List α}
    (hlen : Tendsto (fun m ↦ (A m).length) atTop atTop) :
    Tendsto (fun m ↦ randomInfo α (A m) / (A m).length) atTop
      (𝓝 (Real.logb 2 (Fintype.card α))) := by
  rcases Nat.lt_trichotomy (Fintype.card α) 1 with h0 | h1 | hgt1
  · have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp (by omega)
    have hnil : ∀ m, (A m).length = 0 := fun m ↦ by
      cases hAm : A m with | nil => rfl | cons x _ => exact False.elim (hempty.false x)
    exfalso
    rcases Filter.mem_atTop_sets.mp (hlen (Filter.mem_atTop 1)) with ⟨N, hN⟩
    have hN1 := hN N le_rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnil N] at hN1; omega
  · have hcongr : (fun m ↦ randomInfo α (A m) / ((A m).length : ℝ)) =
        fun m ↦ constInfo (A m) / ((A m).length : ℝ) := by
      ext m; rw [randomInfo_eq_constInfo_of_card_eq_one h1 (A m)]
    rw [hcongr, h1]; simpa using tendsto_constInfo_div_length hlen
  · have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    set C : ℝ := Real.logb 2 ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1))
    have hreal : Tendsto (fun m ↦ ((A m).length : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hlen
    have hupper_lim : Tendsto (fun m ↦ Real.logb 2 (Fintype.card α) + C / (A m).length)
        atTop (𝓝 (Real.logb 2 (Fintype.card α))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hreal)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [hreal (Filter.mem_atTop (1 : ℝ))] with m hm
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hm
      have hm_pos : (0 : ℝ) < (A m).length := by linarith
      rw [le_div_iff₀ hm_pos, mul_comm]
      exact mul_logb_card_le_randomInfo α (A m)
    · filter_upwards [hreal (Filter.mem_atTop (1 : ℝ))] with m hm
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hm
      have hm_pos : (0 : ℝ) < (A m).length := by linarith
      have hup := randomInfo_le_mul_logb_card_add α hgt1 (A m)
      rw [div_le_iff₀ hm_pos]
      calc
        randomInfo α (A m) ≤ ((A m).length : ℝ) * Real.logb 2 (Fintype.card α) + C := hup
        _ = (Real.logb 2 (Fintype.card α) + C / (A m).length) * (A m).length := by field_simp

end RandomPatternInfo

section MinMaxInfoAndAlgorithms

/-- Minimum information content $I_{\min}(A) = \log_2(|A| + 1)$ (Definition 3). -/
noncomputable def minInfo {α : Type*} (A : List α) : ℝ := constInfo A

lemma minInfo_def {α : Type*} (A : List α) : minInfo A = constInfo A := rfl

/-- Maximum information content $I_{\max}(A) = \log_2 \sum_{i=0}^{|A|} |X|^i$ (Definition 3). -/
noncomputable def maxInfo (α : Type*) [Fintype α] (A : List α) : ℝ := randomInfo α A

lemma maxInfo_def (α : Type*) [Fintype α] (A : List α) : maxInfo α A = randomInfo α A := rfl

/-- Over any nonempty finite alphabet `α`, `minInfo A ≤ maxInfo α A` for every pattern `A`. -/
theorem minInfo_le_maxInfo {α : Type*} [Fintype α] [Nonempty α] (A : List α) :
    minInfo A ≤ maxInfo α A := by
  rw [minInfo_def, maxInfo_def, constInfo_def, randomInfo_def]
  have hk_ge1 : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.mpr Fintype.card_pos
  have hsum : (A.length + 1 : ℝ) ≤
      ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i := by
    have h1 : (∑ _ ∈ Finset.range (A.length + 1), (1 : ℝ)) = (A.length + 1 : ℝ) := by simp
    rw [← h1]; exact Finset.sum_le_sum fun i _ ↦ one_le_pow₀ hk_ge1
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hsum

/-- Over an alphabet with `1 < Fintype.card α`, `minInfo A < maxInfo α A` strictly for every
nonempty pattern `A ≠ []`. -/
theorem minInfo_lt_maxInfo {α : Type*} [Fintype α] (hcard : 1 < Fintype.card α)
    {A : List α} (hA : A ≠ []) : minInfo A < maxInfo α A := by
  rw [minInfo_def, maxInfo_def, constInfo_def, randomInfo_def]
  have hk_ge1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast (by omega : 1 ≤ Fintype.card α)
  have hk_gt1 : (1 : ℝ) < Fintype.card α := Nat.one_lt_cast.mpr hcard
  have hlen_pos : 0 < A.length := List.length_pos_iff.mpr hA
  have hsum : (A.length + 1 : ℝ) <
      ∑ i ∈ Finset.range (A.length + 1), (Fintype.card α : ℝ) ^ i := by
    have h1 : (∑ _ ∈ Finset.range (A.length + 1), (1 : ℝ)) = (A.length + 1 : ℝ) := by simp
    rw [← h1]
    exact Finset.sum_lt_sum (fun i _ ↦ one_le_pow₀ hk_ge1)
      ⟨1, Finset.mem_range.mpr (by omega), by simpa using hk_gt1⟩
  exact Real.logb_lt_logb (by norm_num) (by positivity) hsum

/-- Algorithmic minimum information `minInfoAlgo` from Appendix II (`MinInfo.minInfo`). -/
noncomputable def minInfoAlgo {α : Type*} (A : List α) : ℝ :=
  if A = [] then 0
  else if A.length = 1 then 1
  else Real.logb 2 (A.length + 1 : ℝ)

lemma minInfoAlgo_def {α : Type*} (A : List α) :
    minInfoAlgo A =
      if A = [] then 0
      else if A.length = 1 then 1
      else Real.logb 2 (A.length + 1 : ℝ) := rfl

/-- Appendix II's `minInfoAlgo` coincides identically with `minInfo` on all finite patterns
`A : List α`. -/
theorem minInfoAlgo_eq_minInfo {α : Type*} (A : List α) :
    minInfoAlgo A = minInfo A := by
  rw [minInfoAlgo_def, minInfo_def]
  split_ifs with hnil hlen1
  · subst hnil; exact constInfo_nil.symm
  · rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩; exact (constInfo_singleton a).symm
  · rfl

/-- Algorithmic maximum information `maxInfoAlgo` from Appendix II (`MaxInfo.maxInfo`), using
the observed distinct-symbol count `k = A.toFinset.card` and overflow cutoff `n * log₂ k > 500`. -/
noncomputable def maxInfoAlgo {α : Type*} [DecidableEq α] (A : List α) : ℝ :=
  if A = [] then 0
  else if A.length = 1 then 1
  else
    let k := A.toFinset.card
    let n := A.length
    let v := (n : ℝ) * Real.logb 2 k
    if 500 < v then v
    else if k = 1 then Real.logb 2 (n + 1 : ℝ)
    else Real.logb 2 (((k : ℝ) ^ (n + 1) - 1) / ((k : ℝ) - 1))

lemma maxInfoAlgo_def {α : Type*} [DecidableEq α] (A : List α) :
    maxInfoAlgo A =
      if A = [] then 0
      else if A.length = 1 then 1
      else
        let k := A.toFinset.card
        let n := A.length
        let v := (n : ℝ) * Real.logb 2 k
        if 500 < v then v
        else if k = 1 then Real.logb 2 (n + 1 : ℝ)
        else Real.logb 2 (((k : ℝ) ^ (n + 1) - 1) / ((k : ℝ) - 1)) := rfl

/-- Whenever `(A.length : ℝ) * Real.logb 2 A.toFinset.card ≤ 500`, `maxInfoAlgo A` computes the
exact random-pattern formula over the observed symbol count `k = A.toFinset.card`. -/
theorem maxInfoAlgo_eq_observed_randomInfo {α : Type*} [DecidableEq α] (A : List α)
    (hv : (A.length : ℝ) * Real.logb 2 A.toFinset.card ≤ 500) :
    maxInfoAlgo A =
      Real.logb 2 (∑ i ∈ Finset.range (A.length + 1), (A.toFinset.card : ℝ) ^ i) := by
  rw [maxInfoAlgo_def]
  by_cases hnil : A = []
  · subst hnil; simp
  · rw [ite_eq_right hnil]
    by_cases hlen1 : A.length = 1
    · rw [ite_eq_left hlen1]
      rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩
      simp
    · rw [ite_eq_right hlen1, ite_eq_right (not_lt.mpr hv)]
      by_cases hk1 : A.toFinset.card = 1
      · rw [ite_eq_left hk1, hk1]; simp
      · rw [ite_eq_right hk1, geom_sum_eq (Nat.cast_ne_one.mpr hk1) (A.length + 1)]

/-- Agreement of Appendix II's `maxInfoAlgo` with `maxInfo α A`: when `A` realizes all symbols of
`α` (`A ≠ [] → A.toFinset.card = Fintype.card α`) and lies below the cutoff
`(A.length : ℝ) * Real.logb 2 (Fintype.card α) ≤ 500`, `maxInfoAlgo A = maxInfo α A`. -/
theorem maxInfoAlgo_eq_maxInfo {α : Type*} [Fintype α] [DecidableEq α] (A : List α)
    (hfull : A ≠ [] → A.toFinset.card = Fintype.card α)
    (hv : (A.length : ℝ) * Real.logb 2 (Fintype.card α) ≤ 500) :
    maxInfoAlgo A = maxInfo α A := by
  by_cases hnil : A = []
  · subst hnil; simp [maxInfoAlgo_def, maxInfo_def]
  · have hcard : A.toFinset.card = Fintype.card α := hfull hnil
    have hv' : (A.length : ℝ) * Real.logb 2 A.toFinset.card ≤ 500 := by rwa [hcard]
    rw [maxInfoAlgo_eq_observed_randomInfo A hv', maxInfo_def, randomInfo_def, hcard]

/-- Appendix II's `maxInfoAlgo A` never exceeds `maxInfo α A`. -/
theorem maxInfoAlgo_le_maxInfo {α : Type*} [Fintype α] [DecidableEq α] (A : List α) :
    maxInfoAlgo A ≤ maxInfo α A := by
  by_cases hnil : A = []
  · subst hnil; simp [maxInfoAlgo_def, maxInfo_def]
  · have hk_le : A.toFinset.card ≤ Fintype.card α := Finset.card_le_univ A.toFinset
    have hk_pos : 0 < A.toFinset.card := by
      rcases List.exists_mem_of_ne_nil A hnil with ⟨a, ha⟩
      exact Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr ha⟩
    have hne : Nonempty α := Fintype.card_pos_iff.mp (lt_of_lt_of_le hk_pos hk_le)
    by_cases hv : (A.length : ℝ) * Real.logb 2 A.toFinset.card ≤ 500
    · rw [maxInfoAlgo_eq_observed_randomInfo A hv, maxInfo_def, randomInfo_def]
      have hpos : 0 < ∑ i ∈ Finset.range (A.length + 1), (A.toFinset.card : ℝ) ^ i := by
        have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (A.length + 1), (A.toFinset.card : ℝ) ^ i := by
          simpa using Finset.single_le_sum (f := fun i ↦ (A.toFinset.card : ℝ) ^ i)
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos A.length))
        linarith
      exact Real.logb_le_logb_of_le (by norm_num) hpos
        (Finset.sum_le_sum fun i _ ↦ by gcongr)
    · have hv_gt : 500 < (A.length : ℝ) * Real.logb 2 A.toFinset.card := lt_of_not_ge hv
      have hlen1 : A.length ≠ 1 := by
        rintro h1
        have hk_le_len : A.toFinset.card ≤ 1 := by simpa [h1] using A.toFinset_card_le
        have hk1 : A.toFinset.card = 1 := by omega
        rw [h1, hk1] at hv_gt; norm_num at hv_gt
      rw [maxInfoAlgo_def, ite_eq_right hnil, ite_eq_right hlen1, ite_eq_left hv_gt]
      have hlog_le : Real.logb 2 A.toFinset.card ≤ Real.logb 2 (Fintype.card α) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hk_pos) (Nat.cast_le.mpr hk_le)
      exact (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)).trans
        (mul_logb_card_le_randomInfo α A)

/-- Counterexample witnessing that Appendix II's `maxInfoAlgo` strictly underestimates
`maxInfo` when `A` does not contain every symbol of `α`. -/
theorem exists_maxInfoAlgo_ne_maxInfo_of_incomplete_alphabet :
    ∃ A : List Bool, maxInfoAlgo A ≠ maxInfo Bool A := by
  refine ⟨[false, false], ?_⟩
  have h1 : maxInfoAlgo ([false, false] : List Bool) = Real.logb 2 3 := by
    rw [maxInfoAlgo_eq_observed_randomInfo _ (by norm_num)]; norm_num
  have h2 : maxInfo Bool ([false, false] : List Bool) = Real.logb 2 7 := by
    rw [maxInfo_def, randomInfo_def]; norm_num [Finset.sum_range_succ]
  rw [h1, h2]
  intro heq
  have hinj := Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) (by norm_num : (7 : ℝ) ∈ Set.Ioi 0) heq
  norm_num at hinj

/-- Counterexample witnessing that Appendix II's `maxInfoAlgo` strictly underestimates
`maxInfo` above the `500`-bit cutoff even when `A` uses all symbols of `α`. -/
theorem exists_maxInfoAlgo_ne_maxInfo_of_cutoff :
    ∃ A : List Bool, A.toFinset = Finset.univ ∧ maxInfoAlgo A ≠ maxInfo Bool A := by
  let A : List Bool := List.replicate 501 false ++ [true]
  have hmemF : false ∈ A := List.mem_append_left [true] (List.mem_replicate.mpr ⟨by decide, rfl⟩)
  have hmemT : true ∈ A := List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have huniv : A.toFinset = Finset.univ := by
    ext b; cases b <;> simp [List.mem_toFinset, hmemF, hmemT]
  have hcard : A.toFinset.card = 2 := by rw [huniv]; simp
  have hlen : A.length = 502 := by
    dsimp only [A]; rw [List.length_append, List.length_replicate, List.length_singleton]
  have hne : A ≠ [] := fun h ↦ by have := congr_arg List.length h; rw [hlen] at this; simp at this
  refine ⟨A, huniv, ?_⟩
  have hv : 500 < (A.length : ℝ) * Real.logb 2 A.toFinset.card := by rw [hlen, hcard]; norm_num
  have halgo : maxInfoAlgo A = 502 := by
    rw [maxInfoAlgo_def, ite_eq_right hne, ite_eq_right (by omega), ite_eq_left hv, hlen, hcard]
    norm_num
  have hlt : (502 : ℝ) < maxInfo Bool A := by
    rw [maxInfo_def]; simpa [hlen] using mul_logb_card_lt_randomInfo Bool hne
  linarith

end MinMaxInfoAndAlgorithms

end Papers.arxiv_2501_10824

end
