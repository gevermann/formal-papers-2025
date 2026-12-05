module

public import PaperLib.Analysis.LocallyConvex.LocallyConvexCone

/-!
# Pexiderized Cauchy Functional Equation Stability in Locally Convex Cones

This module formalizes Section 2 (Lemma 2.1, Corollary 2.2, Lemma 2.3, and Theorem 2.6) of
Jafar Mohammadpour, Abbas Najati, and Iz-iddine EL-Fassi, *Hyers-Ulam Type Stability of the
Pexiderized Cauchy Functional Equation in Locally Convex Cones* (`arXiv:2504.07546`, Section 2,
lines 148–330 of `main.tex`).

## Main declarations

- `Papers.arxiv_2504_07546.lemma_2_1`: Keimel–Roth symmetric neighborhood separation
  (`a ≤ b + v` and `b ≤ a + v` for all `v ∈ V` implies `a = b` in a separated locally convex
  cone; compiled `\label{Lem.ab}`).
- `Papers.arxiv_2504_07546.corollary_2_2`: additive absorption cancellation (`a + v = b + v` for
  all `v ∈ V` implies `a = b`).
- `Papers.arxiv_2504_07546.lemma_2_3_mp` and `Papers.arxiv_2504_07546.lemma_2_3_mpr`: bounded
  elements characterized via symmetric convergence `lam n • a → 0` for `lam n → 0` in `ℝ≥0`
  (compiled `\label{Lem.con}`).
- `Papers.arxiv_2504_07546.pexiderHyersSeq`, `Papers.arxiv_2504_07546.pexiderHyersLimit`,
  `Papers.arxiv_2504_07546.pexiderHyersLimit_spec`: canonical Hyers dyadic sequence
  `2⁻ⁿ • f (2ⁿ • x)` and its symmetric limit in a separated, sequentially symmetrically complete
  full locally convex cone.
- `Papers.arxiv_2504_07546.theorem_2_6`: Hyers–Ulam stability of `f(x + y) ∈ v(g(x) + h(y))v`
  in locally convex cones (compiled `\label{Px}`, together with all intermediate steps
  `\eqref{p.Px.1}`–`\eqref{p.Px.14}`).

## Source correspondence

- `\label{Lem.ab}` (`main.tex:150-156`): `Papers.arxiv_2504_07546.lemma_2_1`.
- Corollary 2.2 (`main.tex:158-160`): `Papers.arxiv_2504_07546.corollary_2_2`.
- `\label{Lem.con}` (`main.tex:163-165`): `Papers.arxiv_2504_07546.lemma_2_3_mp` and
  `Papers.arxiv_2504_07546.lemma_2_3_mpr`.
- `\label{Px}` (`main.tex:193-330`): `Papers.arxiv_2504_07546.theorem_2_6` and intermediate
  lemmas `pexider_sub_eval_zero` (`\eqref{p.Px.1}`, `\eqref{p.Px.2}`), `pexider_f_superadd`
  (`\eqref{p.Px.3}`), `pexider_f_subadd` (`\eqref{p.Px.4}`), `pexider_f_symm` (`\eqref{p.Px.5}`),
  `pexider_double_bound` (`\eqref{p.Px.6}`, `\eqref{p.Px.6+}`), `pexider_dyadic_upper`
  (`\eqref{p.Px.7}`), `pexider_dyadic_lower` (`\eqref{p.Px.8}`), `pexider_dyadic_shift_le`
  (`\eqref{p.Px.9}`, `\eqref{p.Px.10}`), `pexiderHyersSeq_cauchy`, `pexiderHyersLimit_spec`,
  `pexiderHyersLimit_f_bound` (`\eqref{p.Px.11}`, `\eqref{p.Px.fA}`),
  `pexiderHyersLimit_additive` (`\eqref{p.Px.12}`, `\eqref{p.Px.13}`),
  `pexiderHyersLimit_g_bound`, `pexiderHyersLimit_h_bound`, and `pexiderHyersLimit_unique`
  (`\eqref{p.Px.14}`).

## Formalization Notes

- In Lemma 2.3 (`\label{Lem.con}`, `main.tex:163-165`), the reverse implication (`λ_n a → 0`
  symmetrically implies `a` is bounded) requires `0 < λ_n` frequently (otherwise the identically
  zero sequence `λ_n = 0` gives `0 • a = 0 → 0` for any unbounded element `a`, such as `⊤` in
  `ExtendedRealCone`). See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology ConvexCone
open scoped NNReal

namespace Papers.arxiv_2504_07546

/-! ### 1. Separation and Boundedness Lemmas (Lemma 2.1, Corollary 2.2, Lemma 2.3) -/

/-- **Lemma 2.1:** In a separated locally convex cone `C`, if `a ≤ b + v` and
`b ≤ a + v` hold for every `v ∈ C.ambient.zeroNhds`, then `a = b`. -/
theorem lemma_2_1 (C : LocallyConvexCone)
    (hsep : IsSeparatedCone C.ambient.zeroNhds (C.subcone : Set C.ambient.Carrier))
    {a b : C}
    (h : ∀ v ∈ C.ambient.zeroNhds,
      (a : C.ambient.Carrier) ≤ (b : C.ambient.Carrier) + v ∧
      (b : C.ambient.Carrier) ≤ (a : C.ambient.Carrier) + v) :
    a = b := by
  apply Subtype.ext
  exact hsep.eq_of_forall_le_add C.ambient.isAbstractZeroNhds a.2 b.2 h

/-- **Corollary 2.2:** In a separated locally convex cone `C`, if `a + v = b + v` for every
`v ∈ C.ambient.zeroNhds`, then `a = b`. -/
theorem corollary_2_2 (C : LocallyConvexCone)
    (hsep : IsSeparatedCone C.ambient.zeroNhds (C.subcone : Set C.ambient.Carrier))
    {a b : C}
    (h : ∀ v ∈ C.ambient.zeroNhds,
      (a : C.ambient.Carrier) + v = (b : C.ambient.Carrier) + v) :
    a = b := by
  apply Subtype.ext
  exact hsep.eq_of_forall_add_eq C.ambient.isAbstractZeroNhds a.2 b.2 h

/-- **Lemma 2.3 (`\label{Lem.con}`, forward direction):** In a locally convex cone `C`, if `a` is
`C.ambient.zeroNhds`-bounded and `lam n → 0` in `ℝ≥0`, then `lam n • a → 0` symmetrically. -/
theorem lemma_2_3_mp (C : LocallyConvexCone) {a : C}
    (ha : IsConeBounded C.ambient.zeroNhds (a : C.ambient.Carrier))
    {lam : ℕ → ℝ≥0} (hlam : Tendsto lam atTop (nhds 0)) :
    ConeTendsto C.ambient.zeroNhds atTop (fun n ↦ lam n • (a : C.ambient.Carrier)) 0 :=
  ha.coneTendsto_smul_zero C.ambient.isAbstractZeroNhds hlam

/-- **Lemma 2.3 (`\label{Lem.con}`, converse direction):** If `lam n → 0` in `ℝ≥0` with `0 < lam n`
frequently and `lam n • a → 0` symmetrically, then `a` is `C.ambient.zeroNhds`-bounded. -/
theorem lemma_2_3_mpr (C : LocallyConvexCone) {a : C} {lam : ℕ → ℝ≥0}
    (hlam : Tendsto lam atTop (nhds 0)) (hpos : ∃ᶠ n in atTop, 0 < lam n)
    (hconv : ConeTendsto C.ambient.zeroNhds atTop (fun n ↦ lam n • (a : C.ambient.Carrier)) 0) :
    IsConeBounded C.ambient.zeroNhds (a : C.ambient.Carrier) :=
  (isConeBounded_iff_coneTendsto_smul_zero C.ambient.isAbstractZeroNhds
    (a : C.ambient.Carrier) hlam hpos).2 hconv

/-! ### 2. Pexider Inequalities and Hyers Dyadic Sequence (Proof of Theorem 2.6) -/

section PexiderSteps

variable {C₁ : LocallyConvexCone} {C₂ : FullLocallyConvexCone}

private lemma inv_pow2_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0) ^ n)⁻¹) atTop (nhds 0) := by
  rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  push_cast
  have h2n : (N : ℝ) < (2 : ℝ) ^ n := by
    have hnat : N < 2 ^ n := lt_of_le_of_lt hn Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [inv_lt_comm₀ hpos hε]
  exact lt_trans hN h2n

private lemma inv_pow2_geom (n : ℕ) :
    (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ * (1 - ((2 : ℝ≥0) ^ n)⁻¹) = 1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
  have hle1 : ((2 : ℝ≥0) ^ (n + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hle2 : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  ext
  push_cast
  rw [NNReal.coe_sub hle1, NNReal.coe_sub hle2]
  push_cast
  ring

private lemma smul_le_of_le_one {a : C₂} (ha : 0 ≤ a) {r : ℝ≥0} (hr : r ≤ 1) :
    r • a ≤ a := by
  have hdiff : (1 - r) • (0 : C₂) ≤ (1 - r) • a :=
    IsPreorderedCone.smul_le_smul_of_nonneg (1 - r) 0 a ha
  rw [smul_zero] at hdiff
  have h1 : r • a + (1 - r) • a = a := by
    rw [← add_smul, add_tsub_cancel_of_le hr, one_smul]
  have hle := IsPreorderedCone.add_le_add_right 0 ((1 - r) • a) (r • a) hdiff
  rw [zero_add, add_comm] at hle
  exact le_trans hle (le_of_eq h1)

/-- **Equations `\eqref{p.Px.1}` and `\eqref{p.Px.2}`:** Evaluating `f(x + y) ∈ v(g(x) + h(y))v` at
`y = 0` and at `x = 0`. -/
theorem pexider_sub_eval_zero {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y)) (x : C₁) :
    f x ∈ symmConeNhds v (g x + h 0) ∧ f x ∈ symmConeNhds v (g 0 + h x) := by
  refine ⟨?_, ?_⟩
  · simpa using hpex x 0
  · simpa using hpex 0 x

/-- **Equation `\eqref{p.Px.3}`:** `f(0) + f(x + y) ≤ (4 : ℝ≥0) • v + f(x) + f(y)`. -/
theorem pexider_f_superadd {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y)) (x y : C₁) :
    f 0 + f (x + y) ≤ (4 : ℝ≥0) • v + f x + f y := by
  have h00 : f 0 ≤ g 0 + h 0 + v := by
    have h := (hpex 0 0).1
    simpa using h
  have hxy : f (x + y) ≤ g x + h y + v := (hpex x y).1
  have hx : g x + h 0 ≤ f x + v := (pexider_sub_eval_zero hpex x).1.2
  have hy : g 0 + h y ≤ f y + v := (pexider_sub_eval_zero hpex y).2.2
  have h4v : (4 : ℝ≥0) • v = v + v + v + v := by
    have h4 : (4 : ℝ≥0) = 1 + 1 + 1 + 1 := by norm_num
    rw [h4, add_smul, add_smul, add_smul, one_smul]
  calc f 0 + f (x + y)
      ≤ (g 0 + h 0 + v) + (g x + h y + v) := IsPreorderedCone.add_le_add h00 hxy
    _ = (g x + h 0) + (g 0 + h y) + (v + v) := by ac_rfl
    _ ≤ (f x + v) + (f y + v) + (v + v) :=
        IsPreorderedCone.add_le_add_right _ _ (v + v) (IsPreorderedCone.add_le_add hx hy)
    _ = (4 : ℝ≥0) • v + f x + f y := by
        rw [h4v]
        ac_rfl

/-- **Equation `\eqref{p.Px.4}`:** `f(x) + f(y) ≤ (4 : ℝ≥0) • v + f(x + y) + f(0)`. -/
theorem pexider_f_subadd {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y)) (x y : C₁) :
    f x + f y ≤ (4 : ℝ≥0) • v + f (x + y) + f 0 := by
  have hx : f x ≤ g x + h 0 + v := (pexider_sub_eval_zero hpex x).1.1
  have hy : f y ≤ g 0 + h y + v := (pexider_sub_eval_zero hpex y).2.1
  have hxy : g x + h y ≤ f (x + y) + v := (hpex x y).2
  have h00 : g 0 + h 0 ≤ f 0 + v := by
    have h := (hpex 0 0).2
    simpa using h
  have h4v : (4 : ℝ≥0) • v = v + v + v + v := by
    have h4 : (4 : ℝ≥0) = 1 + 1 + 1 + 1 := by norm_num
    rw [h4, add_smul, add_smul, add_smul, one_smul]
  calc f x + f y
      ≤ (g x + h 0 + v) + (g 0 + h y + v) := IsPreorderedCone.add_le_add hx hy
    _ = (g x + h y) + (g 0 + h 0) + (v + v) := by ac_rfl
    _ ≤ (f (x + y) + v) + (f 0 + v) + (v + v) :=
        IsPreorderedCone.add_le_add_right _ _ (v + v) (IsPreorderedCone.add_le_add hxy h00)
    _ = (4 : ℝ≥0) • v + f (x + y) + f 0 := by
        rw [h4v]
        ac_rfl

/-- **Equation `\eqref{p.Px.5}`:**
`f(0) + f(x + y) ∈ symmConeNhds ((4 : ℝ≥0) • v) (f(x) + f(y))`. -/
theorem pexider_f_symm {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y)) (x y : C₁) :
    f 0 + f (x + y) ∈ symmConeNhds ((4 : ℝ≥0) • v) (f x + f y) := by
  rw [mem_symmConeNhds_iff]
  refine ⟨?_, ?_⟩
  · calc f 0 + f (x + y) ≤ (4 : ℝ≥0) • v + f x + f y := pexider_f_superadd hpex x y
      _ = (f x + f y) + (4 : ℝ≥0) • v := by ac_rfl
  · calc f x + f y ≤ (4 : ℝ≥0) • v + f (x + y) + f 0 := pexider_f_subadd hpex x y
      _ = (f 0 + f (x + y)) + (4 : ℝ≥0) • v := by ac_rfl

/-- **Equations `\eqref{p.Px.6}` and `\eqref{p.Px.6+}`:** Doubling estimates for `f(x + x)` when
`f(0) ≤ lam • ((4 : ℝ≥0) • v)` and `0 ≤ f(0) + lam • ((4 : ℝ≥0) • v)`. -/
theorem pexider_double_bound {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    {lam : ℝ≥0} (hlam_up : f 0 ≤ lam • ((4 : ℝ≥0) • v))
    (hlam_lo : 0 ≤ f 0 + lam • ((4 : ℝ≥0) • v)) (x : C₁) :
    f (x + x) ≤ ((lam + 1) • ((4 : ℝ≥0) • v)) + (f x + f x) ∧
    f x + f x ≤ ((lam + 1) • ((4 : ℝ≥0) • v)) + f (x + x) := by
  have hxx := pexider_f_symm hpex x x
  rw [mem_symmConeNhds_iff] at hxx
  have hw_expand : (lam + 1) • ((4 : ℝ≥0) • v) =
      lam • ((4 : ℝ≥0) • v) + (4 : ℝ≥0) • v := by
    rw [add_smul, one_smul]
  refine ⟨?_, ?_⟩
  · calc f (x + x) = 0 + f (x + x) := (zero_add _).symm
      _ ≤ (f 0 + lam • ((4 : ℝ≥0) • v)) + f (x + x) :=
          IsPreorderedCone.add_le_add_right 0 _ (f (x + x)) hlam_lo
      _ = (f 0 + f (x + x)) + lam • ((4 : ℝ≥0) • v) := by ac_rfl
      _ ≤ (f x + f x + (4 : ℝ≥0) • v) + lam • ((4 : ℝ≥0) • v) :=
          IsPreorderedCone.add_le_add_right _ _ (lam • ((4 : ℝ≥0) • v)) hxx.1
      _ = ((lam + 1) • ((4 : ℝ≥0) • v)) + (f x + f x) := by
          rw [hw_expand]
          ac_rfl
  · calc f x + f x ≤ f 0 + f (x + x) + (4 : ℝ≥0) • v := hxx.2
      _ ≤ (lam • ((4 : ℝ≥0) • v) + f (x + x)) + (4 : ℝ≥0) • v :=
          IsPreorderedCone.add_le_add_right _ _ ((4 : ℝ≥0) • v)
            (IsPreorderedCone.add_le_add_right (f 0) _ (f (x + x)) hlam_up)
      _ = ((lam + 1) • ((4 : ℝ≥0) • v)) + f (x + x) := by
          rw [hw_expand]
          ac_rfl

/-- **Equation `\eqref{p.Px.7}`:** Upper dyadic bound for `2⁻ⁿ • f(2ⁿ • x)` for all `n : ℕ`. -/
theorem pexider_dyadic_upper {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    {lam : ℝ≥0} (hlam_up : f 0 ≤ lam • ((4 : ℝ≥0) • v))
    (hlam_lo : 0 ≤ f 0 + lam • ((4 : ℝ≥0) • v)) (n : ℕ) (x : C₁) :
    ((2 : ℝ≥0) ^ n)⁻¹ • f ((2 ^ n) • x) ≤
      f x + (1 - ((2 : ℝ≥0) ^ n)⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hpow : (2 ^ (n + 1)) • x = (2 ^ n) • (x + x) := by
      rw [pow_succ', mul_comm 2, mul_smul, two_smul]
    have hcoeff : ((2 : ℝ≥0) ^ (n + 1))⁻¹ = (2 : ℝ≥0)⁻¹ * ((2 : ℝ≥0) ^ n)⁻¹ := by
      rw [pow_succ', mul_inv]
    have h1 := IsPreorderedCone.smul_le_smul_of_nonneg (2 : ℝ≥0)⁻¹ _ _ (ih (x + x))
    rw [smul_add (2 : ℝ≥0)⁻¹ (f (x + x))
      ((1 - ((2 : ℝ≥0) ^ n)⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)))] at h1
    rw [← mul_smul (2 : ℝ≥0)⁻¹ (1 - ((2 : ℝ≥0) ^ n)⁻¹)] at h1
    have hfx_half : (2 : ℝ≥0)⁻¹ • (f x + f x) = f x := by
      rw [← two_smul ℝ≥0 (f x), ← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    have hstep2 : (2 : ℝ≥0)⁻¹ • f (x + x) ≤
        f x + (2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
      have hs := IsPreorderedCone.smul_le_smul_of_nonneg (2 : ℝ≥0)⁻¹ _ _
        (pexider_double_bound hpex hlam_up hlam_lo x).1
      rw [smul_add, hfx_half, add_comm ((2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)))] at hs
      exact hs
    calc ((2 : ℝ≥0) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x)
        = (2 : ℝ≥0)⁻¹ • (((2 : ℝ≥0) ^ n)⁻¹ • f ((2 ^ n) • (x + x))) := by
            rw [hpow, hcoeff, mul_smul]
      _ ≤ (2 : ℝ≥0)⁻¹ • f (x + x) +
            ((2 : ℝ≥0)⁻¹ * (1 - ((2 : ℝ≥0) ^ n)⁻¹)) • ((lam + 1) • ((4 : ℝ≥0) • v)) := h1
      _ ≤ (f x + (2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v))) +
            ((2 : ℝ≥0)⁻¹ * (1 - ((2 : ℝ≥0) ^ n)⁻¹)) • ((lam + 1) • ((4 : ℝ≥0) • v)) :=
            IsPreorderedCone.add_le_add_right _ _ _ hstep2
      _ = f x + (1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
            rw [add_assoc, ← add_smul, inv_pow2_geom]

/-- **Equation `\eqref{p.Px.8}`:** Lower dyadic bound for `f(x)` in terms of `2⁻ⁿ • f(2ⁿ • x)`
for all `n : ℕ`. -/
theorem pexider_dyadic_lower {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    {lam : ℝ≥0} (hlam_up : f 0 ≤ lam • ((4 : ℝ≥0) • v))
    (hlam_lo : 0 ≤ f 0 + lam • ((4 : ℝ≥0) • v)) (n : ℕ) (x : C₁) :
    f x ≤ ((2 : ℝ≥0) ^ n)⁻¹ • f ((2 ^ n) • x) +
      (1 - ((2 : ℝ≥0) ^ n)⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hpow : (2 ^ (n + 1)) • x = (2 ^ n) • (x + x) := by
      rw [pow_succ', mul_comm 2, mul_smul, two_smul]
    have hcoeff : ((2 : ℝ≥0) ^ (n + 1))⁻¹ = (2 : ℝ≥0)⁻¹ * ((2 : ℝ≥0) ^ n)⁻¹ := by
      rw [pow_succ', mul_inv]
    have hfx_half : (2 : ℝ≥0)⁻¹ • (f x + f x) = f x := by
      rw [← two_smul ℝ≥0 (f x), ← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    have hstep1 : f x ≤ (2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) +
        (2 : ℝ≥0)⁻¹ • f (x + x) := by
      have hs := IsPreorderedCone.smul_le_smul_of_nonneg (2 : ℝ≥0)⁻¹ _ _
        (pexider_double_bound hpex hlam_up hlam_lo x).2
      rw [hfx_half, smul_add] at hs
      exact hs
    have h2 := IsPreorderedCone.smul_le_smul_of_nonneg (2 : ℝ≥0)⁻¹ _ _ (ih (x + x))
    rw [smul_add, ← mul_smul] at h2
    have h2' : (2 : ℝ≥0)⁻¹ • f (x + x) ≤
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x) +
          ((2 : ℝ≥0)⁻¹ * (1 - ((2 : ℝ≥0) ^ n)⁻¹)) • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
      rwa [← hpow, ← mul_smul, ← hcoeff] at h2
    calc f x
        ≤ (2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) + (2 : ℝ≥0)⁻¹ • f (x + x) := hstep1
      _ ≤ (2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) +
            (((2 : ℝ≥0) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x) +
              ((2 : ℝ≥0)⁻¹ * (1 - ((2 : ℝ≥0) ^ n)⁻¹)) • ((lam + 1) • ((4 : ℝ≥0) • v))) :=
            IsPreorderedCone.add_le_add
              (le_refl ((2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)))) h2'
      _ = ((2 : ℝ≥0) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x) +
            (1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
            calc (2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) +
                  (((2 : ℝ≥0) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x) +
                    ((2 : ℝ≥0)⁻¹ * (1 - ((2 : ℝ≥0) ^ n)⁻¹)) • ((lam + 1) • ((4 : ℝ≥0) • v)))
                = ((2 : ℝ≥0) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x) +
                    ((2 : ℝ≥0)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) +
                      ((2 : ℝ≥0)⁻¹ * (1 - ((2 : ℝ≥0) ^ n)⁻¹)) •
                        ((lam + 1) • ((4 : ℝ≥0) • v))) := by ac_rfl
              _ = ((2 : ℝ≥0) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x) +
                    (1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
                    rw [← add_smul, inv_pow2_geom]

/-- The canonical Hyers dyadic sequence `n ↦ (2ⁿ)⁻¹ • f (2ⁿ • x)` for a mapping `f : C₁ → C₂`. -/
@[expose]
noncomputable def pexiderHyersSeq (f : C₁ → C₂) (x : C₁) (n : ℕ) : C₂ :=
  ((2 : ℝ≥0) ^ n)⁻¹ • f ((2 ^ n) • x)

/-- Definitional unfolding of `pexiderHyersSeq`. -/
theorem pexiderHyersSeq_def (f : C₁ → C₂) (x : C₁) (n : ℕ) :
    pexiderHyersSeq f x n = ((2 : ℝ≥0) ^ n)⁻¹ • f ((2 ^ n) • x) := rfl

@[simp]
theorem pexiderHyersSeq_zero (f : C₁ → C₂) (x : C₁) :
    pexiderHyersSeq f x 0 = f x := by
  simp [pexiderHyersSeq_def]

/-- **Equations `\eqref{p.Px.9}` and `\eqref{p.Px.10}`:** Two-sided dyadic shift bound between
`pexiderHyersSeq f x (n + m)` and `pexiderHyersSeq f x m`. -/
theorem pexider_dyadic_shift_le {f g h : C₁ → C₂} {v : C₂} (hv : v ∈ C₂.zeroNhds)
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    {lam : ℝ≥0} (hlam_up : f 0 ≤ lam • ((4 : ℝ≥0) • v))
    (hlam_lo : 0 ≤ f 0 + lam • ((4 : ℝ≥0) • v)) (x : C₁) (m n : ℕ) :
    pexiderHyersSeq f x (n + m) ≤
      pexiderHyersSeq f x m + ((2 : ℝ≥0) ^ m)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) ∧
    pexiderHyersSeq f x m ≤
      pexiderHyersSeq f x (n + m) + ((2 : ℝ≥0) ^ m)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) := by
  have hv0 : (0 : C₂) ≤ v := le_of_lt (C₂.isAbstractZeroNhds.zero_lt v hv)
  have hw0 : (0 : C₂) ≤ (lam + 1) • ((4 : ℝ≥0) • v) := by
    have h1 : ((lam + 1) * 4) • (0 : C₂) ≤ ((lam + 1) * 4) • v :=
      IsPreorderedCone.smul_le_smul_of_nonneg ((lam + 1) * 4) 0 v hv0
    rwa [smul_zero, mul_smul] at h1
  have htail_le : (1 - ((2 : ℝ≥0) ^ n)⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)) ≤
      (lam + 1) • ((4 : ℝ≥0) • v) :=
    smul_le_of_le_one hw0 tsub_le_self
  have hpow : (2 ^ (n + m)) • x = (2 ^ n) • ((2 ^ m) • x) := by
    rw [pow_add, mul_smul]
  have hcoeff : ((2 : ℝ≥0) ^ (n + m))⁻¹ = ((2 : ℝ≥0) ^ m)⁻¹ * ((2 : ℝ≥0) ^ n)⁻¹ := by
    rw [pow_add, mul_comm ((2 : ℝ≥0) ^ n), mul_inv]
  refine ⟨?_, ?_⟩
  · have hup := pexider_dyadic_upper hpex hlam_up hlam_lo n ((2 ^ m) • x)
    have hup' : ((2 : ℝ≥0) ^ n)⁻¹ • f ((2 ^ n) • ((2 ^ m) • x)) ≤
        f ((2 ^ m) • x) + (lam + 1) • ((4 : ℝ≥0) • v) :=
      le_trans hup (IsPreorderedCone.add_le_add (le_refl _) htail_le)
    have hs := IsPreorderedCone.smul_le_smul_of_nonneg ((2 : ℝ≥0) ^ m)⁻¹ _ _ hup'
    rw [smul_add] at hs
    rw [pexiderHyersSeq_def, pexiderHyersSeq_def, hpow, hcoeff, mul_smul]
    exact hs
  · have hlo := pexider_dyadic_lower hpex hlam_up hlam_lo n ((2 ^ m) • x)
    have hlo' : f ((2 ^ m) • x) ≤
        ((2 : ℝ≥0) ^ n)⁻¹ • f ((2 ^ n) • ((2 ^ m) • x)) + (lam + 1) • ((4 : ℝ≥0) • v) :=
      le_trans hlo (IsPreorderedCone.add_le_add (le_refl _) htail_le)
    have hs := IsPreorderedCone.smul_le_smul_of_nonneg ((2 : ℝ≥0) ^ m)⁻¹ _ _ hlo'
    rw [smul_add] at hs
    rw [pexiderHyersSeq_def, pexiderHyersSeq_def, hpow, hcoeff, mul_smul]
    exact hs

/-- The Hyers dyadic sequence `pexiderHyersSeq f x` is symmetrically Cauchy in `C₂`. -/
theorem pexiderHyersSeq_cauchy {f g h : C₁ → C₂} {v : C₂} (hv : v ∈ C₂.zeroNhds)
    (hv_bdd : IsConeBounded C₂.zeroNhds v) (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0))
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y)) (x : C₁) :
    IsConeCauchyNet C₂.zeroNhds atTop (pexiderHyersSeq f x) := by
  have hw_mem : (4 : ℝ≥0) • v ∈ C₂.zeroNhds :=
    C₂.isAbstractZeroNhds.smul_mem v hv 4 (by norm_num)
  obtain ⟨ρ, _, hlam_lo⟩ := hf0_bdd.1 _ hw_mem
  obtain ⟨l, _, hlam_up⟩ := hf0_bdd.2 _ hw_mem
  let lam : ℝ≥0 := max ρ l
  have hlam_up' : f 0 ≤ lam • ((4 : ℝ≥0) • v) := by
    have hdiff : (lam - l) • (0 : C₂) ≤ (lam - l) • ((4 : ℝ≥0) • v) :=
      IsPreorderedCone.smul_le_smul_of_nonneg (lam - l) 0 _
        (le_of_lt (C₂.isAbstractZeroNhds.zero_lt _ hw_mem))
    rw [smul_zero] at hdiff
    have h1 : l • ((4 : ℝ≥0) • v) + (lam - l) • ((4 : ℝ≥0) • v) = lam • ((4 : ℝ≥0) • v) := by
      rw [← add_smul, add_tsub_cancel_of_le (le_max_right ρ l)]
    have h2 := IsPreorderedCone.add_le_add_right 0 _ (l • ((4 : ℝ≥0) • v)) hdiff
    rw [zero_add, add_comm] at h2
    exact le_trans hlam_up (le_trans h2 (le_of_eq h1))
  have hlam_lo' : 0 ≤ f 0 + lam • ((4 : ℝ≥0) • v) := by
    have hdiff : (lam - ρ) • (0 : C₂) ≤ (lam - ρ) • ((4 : ℝ≥0) • v) :=
      IsPreorderedCone.smul_le_smul_of_nonneg (lam - ρ) 0 _
        (le_of_lt (C₂.isAbstractZeroNhds.zero_lt _ hw_mem))
    rw [smul_zero] at hdiff
    have h1 : ρ • ((4 : ℝ≥0) • v) + (lam - ρ) • ((4 : ℝ≥0) • v) = lam • ((4 : ℝ≥0) • v) := by
      rw [← add_smul, add_tsub_cancel_of_le (le_max_left ρ l)]
    have h2 := IsPreorderedCone.add_le_add_right 0 _ (ρ • ((4 : ℝ≥0) • v)) hdiff
    rw [zero_add, add_comm] at h2
    have h3 := IsPreorderedCone.add_le_add_right _ _ (f 0) (le_trans h2 (le_of_eq h1))
    rw [add_comm _ (f 0), add_comm _ (f 0)] at h3
    exact le_trans hlam_lo h3
  have hw_bdd : IsConeBounded C₂.zeroNhds ((lam + 1) • ((4 : ℝ≥0) • v)) :=
    (hv_bdd.smul C₂.isAbstractZeroNhds 4).smul C₂.isAbstractZeroNhds (lam + 1)
  have hconv := hw_bdd.coneTendsto_smul_zero C₂.isAbstractZeroNhds inv_pow2_tendsto_zero
  intro u hu
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hconv u hu)
  refine Filter.eventually_prod_iff.2 ⟨fun i ↦ N ≤ i, Filter.eventually_ge_atTop N,
    fun j ↦ N ≤ j, Filter.eventually_ge_atTop N, fun {i} hi {j} hj ↦ ?_⟩
  dsimp only
  rcases le_total i j with hij | hji
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_comm i k]
    have hshift := pexider_dyadic_shift_le hv hpex hlam_up' hlam_lo' x i k
    have hnu : ((2 : ℝ≥0) ^ i)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) ≤ u := by
      have h := (hN i hi).1
      rwa [mem_upperConeNhds_iff, zero_add] at h
    rw [mem_symmConeNhds_iff]
    refine ⟨?_, ?_⟩
    · exact le_trans hshift.2
        (IsPreorderedCone.add_le_add (le_refl (pexiderHyersSeq f x (k + i))) hnu)
    · exact le_trans hshift.1
        (IsPreorderedCone.add_le_add (le_refl (pexiderHyersSeq f x i)) hnu)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [Nat.add_comm j k]
    have hshift := pexider_dyadic_shift_le hv hpex hlam_up' hlam_lo' x j k
    have hnu : ((2 : ℝ≥0) ^ j)⁻¹ • ((lam + 1) • ((4 : ℝ≥0) • v)) ≤ u := by
      have h := (hN j hj).1
      rwa [mem_upperConeNhds_iff, zero_add] at h
    rw [mem_symmConeNhds_iff]
    refine ⟨?_, ?_⟩
    · exact le_trans hshift.1
        (IsPreorderedCone.add_le_add (le_refl (pexiderHyersSeq f x j)) hnu)
    · exact le_trans hshift.2
        (IsPreorderedCone.add_le_add (le_refl (pexiderHyersSeq f x (k + j))) hnu)

/-- The unique symmetric limit `A(x) = lim_{n → ∞} 2⁻ⁿ • f(2ⁿ • x)` in a separated, sequentially
symmetrically complete full locally convex cone. -/
noncomputable def pexiderHyersLimit (_hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    (f : C₁ → C₂) (x : C₁) : C₂ :=
  by
    classical
    exact if h : ∃ a : C₂, ConeTendsto C₂.zeroNhds atTop (pexiderHyersSeq f x) a then
      Classical.choose h
    else 0

/-- Symmetric convergence specification for `pexiderHyersLimit`. -/
theorem pexiderHyersLimit_spec {f g h : C₁ → C₂} {v : C₂} (hv : v ∈ C₂.zeroNhds)
    (hv_bdd : IsConeBounded C₂.zeroNhds v) (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0))
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ) (x : C₁) :
    ConeTendsto C₂.zeroNhds atTop (pexiderHyersSeq f x) (pexiderHyersLimit hcomp f x) := by
  classical
  obtain ⟨a, _, ha⟩ := hcomp (pexiderHyersSeq f x) (fun _ ↦ trivial)
    (pexiderHyersSeq_cauchy hv hv_bdd hf0_bdd hpex x)
  have hex : ∃ a : C₂, ConeTendsto C₂.zeroNhds atTop (pexiderHyersSeq f x) a := ⟨a, ha⟩
  rw [pexiderHyersLimit, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- **Equations `\eqref{p.Px.11}` and `\eqref{p.Px.fA}`:** Approximation bound between
`pexiderHyersLimit` and `f(x)` with explicit `δ > 0`. -/
theorem pexiderHyersLimit_f_bound {f g h : C₁ → C₂} {v : C₂} (hv : v ∈ C₂.zeroNhds)
    (hv_bdd : IsConeBounded C₂.zeroNhds v) (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0))
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x : C₁,
      pexiderHyersLimit hcomp f x ∈ symmConeNhds (δ • v) (f x) := by
  have hw_mem : (4 : ℝ≥0) • v ∈ C₂.zeroNhds :=
    C₂.isAbstractZeroNhds.smul_mem v hv 4 (by norm_num)
  obtain ⟨ρ, _, hlam_lo⟩ := hf0_bdd.1 _ hw_mem
  obtain ⟨l, _, hlam_up⟩ := hf0_bdd.2 _ hw_mem
  let lam : ℝ≥0 := max ρ l
  have hlam_up' : f 0 ≤ lam • ((4 : ℝ≥0) • v) := by
    have hdiff : (lam - l) • (0 : C₂) ≤ (lam - l) • ((4 : ℝ≥0) • v) :=
      IsPreorderedCone.smul_le_smul_of_nonneg (lam - l) 0 _
        (le_of_lt (C₂.isAbstractZeroNhds.zero_lt _ hw_mem))
    rw [smul_zero] at hdiff
    have h1 : l • ((4 : ℝ≥0) • v) + (lam - l) • ((4 : ℝ≥0) • v) = lam • ((4 : ℝ≥0) • v) := by
      rw [← add_smul, add_tsub_cancel_of_le (le_max_right ρ l)]
    have h2 := IsPreorderedCone.add_le_add_right 0 _ (l • ((4 : ℝ≥0) • v)) hdiff
    rw [zero_add, add_comm] at h2
    exact le_trans hlam_up (le_trans h2 (le_of_eq h1))
  have hlam_lo' : 0 ≤ f 0 + lam • ((4 : ℝ≥0) • v) := by
    have hdiff : (lam - ρ) • (0 : C₂) ≤ (lam - ρ) • ((4 : ℝ≥0) • v) :=
      IsPreorderedCone.smul_le_smul_of_nonneg (lam - ρ) 0 _
        (le_of_lt (C₂.isAbstractZeroNhds.zero_lt _ hw_mem))
    rw [smul_zero] at hdiff
    have h1 : ρ • ((4 : ℝ≥0) • v) + (lam - ρ) • ((4 : ℝ≥0) • v) = lam • ((4 : ℝ≥0) • v) := by
      rw [← add_smul, add_tsub_cancel_of_le (le_max_left ρ l)]
    have h2 := IsPreorderedCone.add_le_add_right 0 _ (ρ • ((4 : ℝ≥0) • v)) hdiff
    rw [zero_add, add_comm] at h2
    have h3 := IsPreorderedCone.add_le_add_right _ _ (f 0) (le_trans h2 (le_of_eq h1))
    rw [add_comm _ (f 0), add_comm _ (f 0)] at h3
    exact le_trans hlam_lo h3
  have hw0 : (0 : C₂) ≤ (lam + 1) • ((4 : ℝ≥0) • v) := by
    have h1 : ((lam + 1) * 4) • (0 : C₂) ≤ ((lam + 1) * 4) • v :=
      IsPreorderedCone.smul_le_smul_of_nonneg ((lam + 1) * 4) 0 v
        (le_of_lt (C₂.isAbstractZeroNhds.zero_lt v hv))
    rwa [smul_zero, mul_smul] at h1
  have htail_le : ∀ n : ℕ,
      (1 - ((2 : ℝ≥0) ^ n)⁻¹) • ((lam + 1) • ((4 : ℝ≥0) • v)) ≤
        (lam + 1) • ((4 : ℝ≥0) • v) :=
    fun _ ↦ smul_le_of_le_one hw0 tsub_le_self
  refine ⟨4 * (lam + 2), by positivity, fun x ↦ ?_⟩
  have hconv := pexiderHyersLimit_spec hv hv_bdd hf0_bdd hpex hcomp x ((4 : ℝ≥0) • v) hw_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hconv
  have hlimN := hN N le_rfl
  rw [mem_symmConeNhds_iff] at hlimN
  have hup := le_trans (pexider_dyadic_upper hpex hlam_up' hlam_lo' N x)
    (IsPreorderedCone.add_le_add (le_refl (f x)) (htail_le N))
  have hlo := le_trans (pexider_dyadic_lower hpex hlam_up' hlam_lo' N x)
    (IsPreorderedCone.add_le_add (le_refl (pexiderHyersSeq f x N)) (htail_le N))
  have hdelta_v : (4 * (lam + 2)) • v = (lam + 1) • ((4 : ℝ≥0) • v) + (4 : ℝ≥0) • v := by
    have h4 : (4 * (lam + 2)) • v = (lam + 2) • ((4 : ℝ≥0) • v) := by
      rw [mul_comm 4 (lam + 2), mul_smul]
    rw [h4]
    have hsplit : lam + 2 = (lam + 1) + 1 := by ring
    rw [hsplit, add_smul, one_smul]
  rw [mem_symmConeNhds_iff]
  refine ⟨?_, ?_⟩
  · calc pexiderHyersLimit hcomp f x
        ≤ pexiderHyersSeq f x N + (4 : ℝ≥0) • v := hlimN.2
      _ ≤ (f x + (lam + 1) • ((4 : ℝ≥0) • v)) + (4 : ℝ≥0) • v :=
          IsPreorderedCone.add_le_add_right _ _ ((4 : ℝ≥0) • v) hup
      _ = f x + (4 * (lam + 2)) • v := by
          rw [hdelta_v, add_assoc]
  · calc f x
        ≤ pexiderHyersSeq f x N + (lam + 1) • ((4 : ℝ≥0) • v) := hlo
      _ ≤ (pexiderHyersLimit hcomp f x + (4 : ℝ≥0) • v) + (lam + 1) • ((4 : ℝ≥0) • v) :=
          IsPreorderedCone.add_le_add_right _ _ ((lam + 1) • ((4 : ℝ≥0) • v)) hlimN.1
      _ = pexiderHyersLimit hcomp f x + (4 * (lam + 2)) • v := by
          rw [hdelta_v]
          ac_rfl

/-- **Equations `\eqref{p.Px.12}` and `\eqref{p.Px.13}` and additivity of `pexiderHyersLimit`:**
`A(x + y) = A(x) + A(y)` in a separated, sequentially symmetrically complete full locally convex
cone. -/
theorem pexiderHyersLimit_additive {f g h : C₁ → C₂} {v : C₂} (hv : v ∈ C₂.zeroNhds)
    (hv_bdd : IsConeBounded C₂.zeroNhds v) (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0))
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ) (x y : C₁) :
    pexiderHyersLimit hcomp f (x + y) =
      pexiderHyersLimit hcomp f x + pexiderHyersLimit hcomp f y := by
  refine hsep.eq_of_forall_le_add C₂.isAbstractZeroNhds trivial trivial fun u hu ↦ ?_
  have hu5 : (1 / 5 : ℝ≥0) • u ∈ C₂.zeroNhds :=
    C₂.isAbstractZeroNhds.smul_mem u hu (1 / 5 : ℝ≥0) (by norm_num)
  have h5u : (1 / 5 : ℝ≥0) • u + (1 / 5 : ℝ≥0) • u + (1 / 5 : ℝ≥0) • u +
      (1 / 5 : ℝ≥0) • u + (1 / 5 : ℝ≥0) • u = u := by
    rw [← add_smul, ← add_smul, ← add_smul, ← add_smul]
    norm_num
  have hcx := pexiderHyersLimit_spec hv hv_bdd hf0_bdd hpex hcomp x _ hu5
  have hcy := pexiderHyersLimit_spec hv hv_bdd hf0_bdd hpex hcomp y _ hu5
  have hcxy := pexiderHyersLimit_spec hv hv_bdd hf0_bdd hpex hcomp (x + y) _ hu5
  have hf0_conv := hf0_bdd.coneTendsto_smul_zero C₂.isAbstractZeroNhds inv_pow2_tendsto_zero _ hu5
  have h4v_bdd : IsConeBounded C₂.zeroNhds ((4 : ℝ≥0) • v) :=
    hv_bdd.smul C₂.isAbstractZeroNhds 4
  have h4v_conv := h4v_bdd.coneTendsto_smul_zero C₂.isAbstractZeroNhds inv_pow2_tendsto_zero _ hu5
  obtain ⟨n, ⟨⟨⟨hnx, hny⟩, hnxy⟩, hnf0⟩, hn4v⟩ :=
    (((((hcx.and hcy).and hcxy).and hf0_conv).and h4v_conv).exists)
  rw [mem_symmConeNhds_iff] at hnx hny hnxy
  rw [mem_symmConeNhds_iff, zero_add] at hnf0 hn4v
  have hpow_add : (2 ^ n) • (x + y) = (2 ^ n) • x + (2 ^ n) • y := smul_add (2 ^ n) x y
  have hp12 : ((2 : ℝ≥0) ^ n)⁻¹ • f 0 + pexiderHyersSeq f (x + y) n ≤
      ((2 : ℝ≥0) ^ n)⁻¹ • ((4 : ℝ≥0) • v) + pexiderHyersSeq f x n + pexiderHyersSeq f y n := by
    have hs := IsPreorderedCone.smul_le_smul_of_nonneg ((2 : ℝ≥0) ^ n)⁻¹ _ _
      (pexider_f_superadd hpex ((2 ^ n) • x) ((2 ^ n) • y))
    rw [smul_add, smul_add, smul_add, ← hpow_add] at hs
    exact hs
  have hp13 : pexiderHyersSeq f x n + pexiderHyersSeq f y n ≤
      ((2 : ℝ≥0) ^ n)⁻¹ • ((4 : ℝ≥0) • v) + pexiderHyersSeq f (x + y) n +
        ((2 : ℝ≥0) ^ n)⁻¹ • f 0 := by
    have hs := IsPreorderedCone.smul_le_smul_of_nonneg ((2 : ℝ≥0) ^ n)⁻¹ _ _
      (pexider_f_subadd hpex ((2 ^ n) • x) ((2 ^ n) • y))
    rw [smul_add, smul_add, smul_add, ← hpow_add] at hs
    exact hs
  set u' : C₂ := (1 / 5 : ℝ≥0) • u
  refine ⟨?_, ?_⟩
  · calc pexiderHyersLimit hcomp f (x + y)
        = 0 + pexiderHyersLimit hcomp f (x + y) := (zero_add _).symm
      _ ≤ (((2 : ℝ≥0) ^ n)⁻¹ • f 0 + u') + (pexiderHyersSeq f (x + y) n + u') :=
          IsPreorderedCone.add_le_add hnf0.2 hnxy.2
      _ = (((2 : ℝ≥0) ^ n)⁻¹ • f 0 + pexiderHyersSeq f (x + y) n) + (u' + u') := by ac_rfl
      _ ≤ (((2 : ℝ≥0) ^ n)⁻¹ • ((4 : ℝ≥0) • v) + pexiderHyersSeq f x n + pexiderHyersSeq f y n) +
            (u' + u') :=
          IsPreorderedCone.add_le_add_right _ _ (u' + u') hp12
      _ ≤ (u' + (pexiderHyersLimit hcomp f x + u') + (pexiderHyersLimit hcomp f y + u')) +
            (u' + u') :=
          IsPreorderedCone.add_le_add_right _ _ (u' + u')
            (IsPreorderedCone.add_le_add (IsPreorderedCone.add_le_add hn4v.1 hnx.1) hny.1)
      _ = (pexiderHyersLimit hcomp f x + pexiderHyersLimit hcomp f y) +
            (u' + u' + u' + u' + u') := by ac_rfl
      _ = (pexiderHyersLimit hcomp f x + pexiderHyersLimit hcomp f y) + u := by rw [h5u]
  · calc pexiderHyersLimit hcomp f x + pexiderHyersLimit hcomp f y
        ≤ (pexiderHyersSeq f x n + u') + (pexiderHyersSeq f y n + u') :=
          IsPreorderedCone.add_le_add hnx.2 hny.2
      _ = (pexiderHyersSeq f x n + pexiderHyersSeq f y n) + (u' + u') := by ac_rfl
      _ ≤ (((2 : ℝ≥0) ^ n)⁻¹ • ((4 : ℝ≥0) • v) + pexiderHyersSeq f (x + y) n +
            ((2 : ℝ≥0) ^ n)⁻¹ • f 0) + (u' + u') :=
          IsPreorderedCone.add_le_add_right _ _ (u' + u') hp13
      _ ≤ (u' + (pexiderHyersLimit hcomp f (x + y) + u') + u') + (u' + u') :=
          IsPreorderedCone.add_le_add_right _ _ (u' + u')
            (IsPreorderedCone.add_le_add (IsPreorderedCone.add_le_add hn4v.1 hnxy.1) hnf0.1)
      _ = pexiderHyersLimit hcomp f (x + y) + (u' + u' + u' + u' + u') := by ac_rfl
      _ = pexiderHyersLimit hcomp f (x + y) + u := by rw [h5u]

/-- Approximation bound between `A(x)` and `g(x) + h(0)` with neighborhood `(1 + δ) • v`. -/
theorem pexiderHyersLimit_g_bound {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    {A : C₁ → C₂} {δ : ℝ≥0} (hA : ∀ x : C₁, A x ∈ symmConeNhds (δ • v) (f x)) (x : C₁) :
    A x ∈ symmConeNhds ((1 + δ) • v) (g x + h 0) := by
  have h1 := (pexider_sub_eval_zero hpex x).1
  have htr := mem_symmConeNhds_trans h1 (hA x)
  have h1d : v + δ • v = (1 + δ) • v := by rw [add_smul, one_smul]
  rwa [h1d] at htr

/-- Approximation bound between `A(x)` and `h(x) + g(0)` with neighborhood `(1 + δ) • v`. -/
theorem pexiderHyersLimit_h_bound {f g h : C₁ → C₂} {v : C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    {A : C₁ → C₂} {δ : ℝ≥0} (hA : ∀ x : C₁, A x ∈ symmConeNhds (δ • v) (f x)) (x : C₁) :
    A x ∈ symmConeNhds ((1 + δ) • v) (h x + g 0) := by
  have h1 := (pexider_sub_eval_zero hpex x).2
  rw [add_comm (g 0) (h x)] at h1
  have htr := mem_symmConeNhds_trans h1 (hA x)
  have h1d : v + δ • v = (1 + δ) • v := by rw [add_smul, one_smul]
  rwa [h1d] at htr

/-- **Equation `\eqref{p.Px.14}` and uniqueness of the additive approximation:** Any additive
mapping `A' : C₁ → C₂` within `symmConeNhds (δ' • v)` of `f` agrees with `pexiderHyersLimit`. -/
theorem pexiderHyersLimit_unique {f g h : C₁ → C₂} {v : C₂} (hv : v ∈ C₂.zeroNhds)
    (hv_bdd : IsConeBounded C₂.zeroNhds v) (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0))
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    {A' : C₁ → C₂} (hA'_add : ∀ x y : C₁, A' (x + y) = A' x + A' y)
    {δ' : ℝ≥0} (hA'_bound : ∀ x : C₁, A' x ∈ symmConeNhds (δ' • v) (f x)) :
    A' = pexiderHyersLimit hcomp f := by
  have hA'_nsmul : ∀ (k : ℕ) (x : C₁), A' ((k + 1) • x) = (k + 1) • A' x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (k + 1 + 1) • x = (k + 1) • x + x := by
        simpa [one_smul] using add_nsmul x (k + 1) 1
      have hk' : (k + 1 + 1) • A' x = (k + 1) • A' x + A' x := by
        simpa [one_smul] using add_nsmul (A' x) (k + 1) 1
      rw [hk, hA'_add, ih, hk']
  have hA'_pow2 : ∀ (n : ℕ) (x : C₁), A' ((2 ^ n) • x) = ((2 : ℝ≥0) ^ n) • A' x := by
    intro n x
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (by norm_num : (2 : ℕ) ≠ 0))
    have h1 := hA'_nsmul k x
    have h2 : A' ((2 ^ n) • x) = (2 ^ n) • A' x := by
      simpa [hk] using h1
    rw [h2, ← Nat.cast_smul_eq_nsmul ℝ≥0 (2 ^ n) (A' x), Nat.cast_pow, Nat.cast_ofNat]
  ext x
  refine hsep.eq_of_forall_le_add C₂.isAbstractZeroNhds trivial trivial fun u hu ↦ ?_
  have hu2 : (1 / 2 : ℝ≥0) • u ∈ C₂.zeroNhds :=
    C₂.isAbstractZeroNhds.smul_mem u hu (1 / 2 : ℝ≥0) (by norm_num)
  have h2u : (1 / 2 : ℝ≥0) • u + (1 / 2 : ℝ≥0) • u = u := by
    rw [← add_smul]
    norm_num
  have hdv_bdd : IsConeBounded C₂.zeroNhds (δ' • v) :=
    hv_bdd.smul C₂.isAbstractZeroNhds δ'
  have hdv_conv := hdv_bdd.coneTendsto_smul_zero C₂.isAbstractZeroNhds inv_pow2_tendsto_zero _ hu2
  have hlim_conv := pexiderHyersLimit_spec hv hv_bdd hf0_bdd hpex hcomp x _ hu2
  obtain ⟨n, hndv, hnlim⟩ := (hdv_conv.and hlim_conv).exists
  rw [mem_symmConeNhds_iff, zero_add] at hndv
  rw [mem_symmConeNhds_iff] at hnlim
  have hp14 := smul_mem_symmConeNhds ((2 : ℝ≥0) ^ n)⁻¹ (hA'_bound ((2 ^ n) • x))
  rw [hA'_pow2, ← mul_smul ((2 : ℝ≥0) ^ n)⁻¹ ((2 : ℝ≥0) ^ n)] at hp14
  have hcancel : ((2 : ℝ≥0) ^ n)⁻¹ * (2 : ℝ≥0) ^ n = 1 :=
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  rw [hcancel, one_smul] at hp14
  rw [mem_symmConeNhds_iff] at hp14
  set u' : C₂ := (1 / 2 : ℝ≥0) • u
  refine ⟨?_, ?_⟩
  · calc A' x ≤ pexiderHyersSeq f x n + ((2 : ℝ≥0) ^ n)⁻¹ • (δ' • v) := hp14.1
      _ ≤ (pexiderHyersLimit hcomp f x + u') + u' :=
          IsPreorderedCone.add_le_add hnlim.1 hndv.1
      _ = pexiderHyersLimit hcomp f x + (u' + u') := add_assoc _ _ _
      _ = pexiderHyersLimit hcomp f x + u := by rw [h2u]
  · calc pexiderHyersLimit hcomp f x ≤ pexiderHyersSeq f x n + u' := hnlim.2
      _ ≤ (A' x + ((2 : ℝ≥0) ^ n)⁻¹ • (δ' • v)) + u' :=
          IsPreorderedCone.add_le_add_right _ _ u' hp14.2
      _ ≤ (A' x + u') + u' :=
          IsPreorderedCone.add_le_add_right _ _ u'
            (by simpa [add_comm] using IsPreorderedCone.add_le_add_right _ u' (A' x) hndv.1)
      _ = A' x + (u' + u') := add_assoc _ _ _
      _ = A' x + u := by rw [h2u]

/-- **Theorem 2.6:** Hyers–Ulam stability of the Pexiderized Cauchy functional
equation `f(x + y) ∈ v(g(x) + h(y))v` in locally convex cones. Given `C₁` a locally convex cone,
`C₂` a separated, sequentially symmetrically complete full locally convex cone, `v ∈ C₂.zeroNhds`
bounded, and `f, g, h : C₁ → C₂` satisfying `f(x + y) ∈ v(g(x) + h(y))v` with `f(0)` bounded,
there exists a unique additive mapping `A : C₁ → C₂` and a positive scalar `δ : ℝ≥0` such that
`A(x) ∈ (δ v)(f(x))(δ v)`, `A(x) ∈ ((1 + δ) v)(g(x) + h(0))((1 + δ) v)`, and
`A(x) ∈ ((1 + δ) v)(h(x) + g(0))((1 + δ) v)` for all `x : C₁`. -/
theorem theorem_2_6 (C₁ : LocallyConvexCone) (C₂ : FullLocallyConvexCone)
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    {v : C₂} (hv : v ∈ C₂.zeroNhds) (hv_bdd : IsConeBounded C₂.zeroNhds v)
    {f g h : C₁ → C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y))
    (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0)) :
    ∃! A : C₁ → C₂,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x : C₁,
        A x ∈ symmConeNhds (δ • v) (f x) ∧
        A x ∈ symmConeNhds ((1 + δ) • v) (g x + h 0) ∧
        A x ∈ symmConeNhds ((1 + δ) • v) (h x + g 0) := by
  obtain ⟨δ, hδ, hAf⟩ := pexiderHyersLimit_f_bound hv hv_bdd hf0_bdd hpex hcomp
  refine ⟨pexiderHyersLimit hcomp f, ⟨?_, δ, hδ, fun x ↦ ⟨hAf x, ?_, ?_⟩⟩, ?_⟩
  · exact pexiderHyersLimit_additive hv hv_bdd hf0_bdd hpex hsep hcomp
  · exact pexiderHyersLimit_g_bound hpex hAf x
  · exact pexiderHyersLimit_h_bound hpex hAf x
  · rintro A' ⟨hA'_add, δ', _, hA'_bound⟩
    exact pexiderHyersLimit_unique hv hv_bdd hf0_bdd hpex hsep hcomp hA'_add
      fun x ↦ (hA'_bound x).1

end PexiderSteps

end Papers.arxiv_2504_07546
