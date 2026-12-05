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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2509_20618.Defs
public import Papers.arxiv_2509_20618.NonSequentialCovering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Non-Sequential Gapped vs. Scale-Sensitive Dimension Comparisons

Two-sided comparisons between the real-valued non-sequential gapped scale-sensitive dimension
$d_{\mathrm{non}}(F, \alpha, \beta)$, the classical scale-sensitive (fat-shattering) dimension
$\mathrm{vc}(F, \alpha)$, and the fixed-scale dimension $\mathrm{vc}_{\mathrm{fix}}(F, \alpha)$
for `arXiv:2509.20618v1`.

## Main declarations

- `Papers.arxiv_2509_20618.nonseqRealGappedDim_le_scaleSensitiveDim`: upper bound
  $d_{\mathrm{non}}(F, \alpha, \beta) \le \mathrm{vc}(F, \alpha - 2\beta)$.
- `Papers.arxiv_2509_20618.two_pow_le_nonseqRealCoveringNumber_of_nonseqScaleShatters`,
  `Papers.arxiv_2509_20618.scaleSensitiveDim_ne_top_of_nonseqRealGappedDim_le`,
  `Papers.arxiv_2509_20618.scaleSensitiveDim_le_nonseqRealGappedDim_mul_log_sq`: packing lower
  bound $\mathcal{N}_\infty(F, x, \alpha / 3) \ge 2^d$ and squared-logarithmic upper bound
  $\mathrm{vc}(F, 3(\alpha + \beta)) \le 288 d \log^2(384 d / \beta)$.
- `Papers.arxiv_2509_20618.fixedScaleSensitiveDim_eq_scaleSensitiveDim_of_convex`,
  `Papers.arxiv_2509_20618.scaleSensitiveDim_le_nonseqRealGappedDim_of_convex`: exact agreement
  $\mathrm{vc}_{\mathrm{fix}}(F, \alpha) = \mathrm{vc}(F, \alpha)$ for convex classes at
  $\alpha > 0$ and sharp bound $\mathrm{vc}(F, \alpha) \le d_{\mathrm{non}}(F, \alpha, \beta)$ for
  convex $[-1, 1]$-valued classes when $0 < \beta$ and $2\beta < \alpha$.
- `Papers.arxiv_2509_20618.paperLogSepClass`,
  `Papers.arxiv_2509_20618.nonseqRealGappedDim_paperLogSepClass_eq_zero`,
  `Papers.arxiv_2509_20618.paperLogSepClass_three_quarters_counterexample`,
  `Papers.arxiv_2509_20618.paperLogSepClass_eq_one_and_scaleSensitiveDim_ge`,
  `Papers.arxiv_2509_20618.exists_finite_nonseqRealGappedDim_eq_one_and_scaleSensitiveDim_ge`:
  logarithmic separation between $\mathrm{vc}(F, \alpha)$ and $d_{\mathrm{non}}(F, \alpha, \beta)$.

## Source correspondence

Corresponds to Section 2.3, Appendix A.3, and Appendix A.4 of `arXiv:2509.20618v1`:
- `\label{prop: d-less-f-non}` (`natarajan.tex:189-192`, proof `L509-517`):
  `nonseqRealGappedDim_le_scaleSensitiveDim`.
- `\label{prop: f-less-d-non}` (`natarajan.tex:193-198`, proof `L518-547`):
  `two_pow_le_nonseqRealCoveringNumber_of_nonseqScaleShatters`,
  `scaleSensitiveDim_ne_top_of_nonseqRealGappedDim_le`,
  `scaleSensitiveDim_le_nonseqRealGappedDim_mul_log_sq`,
  `scaleSensitiveDim_le_nonseqRealGappedDim_of_convex`.
- `\label{prop: log-necessary-non}` (`natarajan.tex:202-205`, proof `L550-566`):
  `paperLogSepAmp`, `paperLogSepFn`, `paperLogSepClass`,
  `nonseqRealGappedDim_paperLogSepClass_eq_zero`,
  `paperLogSepClass_three_quarters_counterexample`,
  `paperLogSepClass_eq_one_and_scaleSensitiveDim_ge`,
  `exists_finite_nonseqRealGappedDim_eq_one_and_scaleSensitiveDim_ge`.
- `\label{prop: fat-equivalence}` (`natarajan.tex:577-579`, proof `L581-616`):
  `fixedScaleSensitiveDim_eq_scaleSensitiveDim_of_convex`.

## Formalization Notes

In `\label{prop: log-necessary-non}` (`natarajan.tex:202-205`) and its proof (`L550-566`) of
`arXiv:2509.20618v1`:
1. The proof constructs $d = \lfloor \log_2(1/\alpha) \rfloor$, $\mathcal{X} = \{x_1, \dots, x_d\}$,
   and $\mathcal{F} = \{f^{\boldsymbol{\epsilon}} : \boldsymbol{\epsilon} \in \{-1, 1\}^d\}$
   depending on $\alpha$, rather than a single $(\mathcal{X}, \mathcal{F})$ independent of $\alpha$.
2. On $\alpha \in (1/2, 1)$, $d = \lfloor \log_2(1/\alpha) \rfloor = 0$, so the literal domain
   $\mathrm{Fin}\,d$ in `L551` is empty and has $d_{\mathrm{non}}(\mathcal{F}_\alpha, \alpha, \beta)
   = 0 \ne 1$ (`nonseqRealGappedDim_paperLogSepClass_eq_zero`,
   `paperLogSepClass_three_quarters_counterexample`), whereas on $\alpha \in (0, 1/2]$ the literal
   construction satisfies $d_{\mathrm{non}}(\mathcal{F}_\alpha, \alpha, \beta) = 1$ and
   $\mathrm{vc}(\mathcal{F}_\alpha, \alpha) \ge \lfloor \log_2(1/\alpha) \rfloor$
   (`paperLogSepClass_eq_one_and_scaleSensitiveDim_ge`). Using a nonempty singleton domain on
   $\alpha \in (1/2, 1)$ yields the conclusion for all $0 < 2\beta < \alpha < 1$
   (`exists_finite_nonseqRealGappedDim_eq_one_and_scaleSensitiveDim_ge`).
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset Filter Real Set

/-! ### 1. Upper Bound on Gapped Dimension via Fat-Shattering -/

section UpperBound

variable {X : Type*}

private lemma sSup_natDim_le_floor_of_forall {P : ℕ → Prop} {B : ℝ}
    (h : ∀ d : ℕ, P d → (d : ℝ) ≤ B) :
    sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ≤ (Nat.floor B : ℕ∞) :=
  sSup_le fun _ ⟨d, hEq, hd⟩ ↦ hEq ▸ Nat.cast_le.mpr (Nat.le_floor (h d hd))

/-- **Upper Bound on Gapped Dimension via Classical Scale-Sensitive Dimension**: for any function
class $F \subseteq (X \to \mathbb{R})$ and real parameters $\alpha, \beta \in \mathbb{R}$ (in
particular for $0 < 2\beta < \alpha$ where $\alpha - 2\beta > 0$),
$d_{\mathrm{non}}(F, \alpha, \beta) \le \mathrm{vc}(F, \alpha - 2\beta)$. -/
theorem nonseqRealGappedDim_le_scaleSensitiveDim (F : Set (X → ℝ)) (α β : ℝ) :
    nonseqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ scaleSensitiveDim F (α - 2 * β) := by
  classical
  rw [nonseqRealGappedDim_def]
  refine sSup_le fun _ ⟨d, hEq, hx⟩ ↦ hEq ▸ ?_
  obtain ⟨x, hx'⟩ := hasNonseqRealGappedDimGe_iff.mp hx
  obtain ⟨hinj, s, hsI, hsα, hreal⟩ := nonseqRealGappedShatters_iff.mp hx'
  refine (hasNonseqScaleDimGe_iff.mpr ⟨x, nonseqScaleShatters_iff.mpr ?_⟩).le_scaleSensitiveDim
  refine ⟨hinj, fun t ↦ ((s t).1 + (s t).2) / 2,
    fun t ↦ ⟨by linarith [(hsI t).1.1, (hsI t).2.1], by linarith [(hsI t).1.2, (hsI t).2.2]⟩,
    fun ε ↦ ?_⟩
  let ε' : Fin d → Bool := fun t ↦ if (s t).1 ≤ (s t).2 then ε t else !(ε t)
  obtain ⟨f, hf, hle⟩ := hreal ε'
  refine ⟨f, hf, fun t ↦ ?_⟩
  have hlt := hle t; have hgap : α ≤ |(s t).2 - (s t).1| := hsα t
  by_cases hord : (s t).1 ≤ (s t).2
  · simp only [ε', hord, ↓reduceIte] at hlt
    have hsub : α ≤ (s t).2 - (s t).1 := by simpa [abs_of_nonneg (sub_nonneg.mpr hord)] using hgap
    cases hb : ε t <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at hlt ⊢ <;>
      linarith [abs_le.mp hlt]
  · have hord' : (s t).2 < (s t).1 := not_le.mp hord
    simp only [ε', hord, ↓reduceIte] at hlt
    have hsub : α ≤ (s t).1 - (s t).2 := by simpa [abs_of_neg (sub_neg.mpr hord')] using hgap
    cases hb : ε t <;>
      simp only [hb, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        one_mul, neg_mul] at hlt ⊢ <;>
      linarith [abs_le.mp hlt]

end UpperBound

/-! ### 2. Covering Lower Bound and Squared-Logarithmic Upper Bound on Fat-Shattering -/

section SquaredLogBound

variable {X : Type*}

/-- Exponential covering lower bound under $\alpha$-fat shattering: if $F$ shatters
$x : \mathrm{Fin}\,d \to X$ at scale $\alpha > 0$, then
$2^d \le \mathcal{N}_\infty(F, x, \alpha / 3)$. -/
theorem two_pow_le_nonseqRealCoveringNumber_of_nonseqScaleShatters {F : Set (X → ℝ)} {α : ℝ}
    (hα : 0 < α) {d : ℕ} {x : Fin d → X} (h : NonseqScaleShatters F α d x) :
    ((2 ^ d : ℕ) : ℕ∞) ≤ nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α / 3) := by
  classical
  obtain ⟨_, s, _, hreal⟩ := nonseqScaleShatters_iff.mp h
  rw [nonseqRealCoveringNumber_def]
  refine le_sInf fun _ ⟨V, hVeq, hVcov⟩ ↦ hVeq ▸ Nat.cast_le.mpr ?_
  obtain ⟨_, hV⟩ := isNonseqRealCover_iff.mp hVcov
  let ψ : (Fin d → Bool) → V := fun ε ↦
    ⟨(hV (hreal ε).choose (hreal ε).choose_spec.1).choose,
     (hV (hreal ε).choose (hreal ε).choose_spec.1).choose_spec.1⟩
  have hinj : Function.Injective ψ := fun ε₁ ε₂ hEq ↦ funext fun t ↦ by
    by_contra hne
    have h1 := (hreal ε₁).choose_spec.2 t; have h2 := (hreal ε₂).choose_spec.2 t
    have hv1 := (hV (hreal ε₁).choose (hreal ε₁).choose_spec.1).choose_spec.2 t
    have hv2 := (hV (hreal ε₂).choose (hreal ε₂).choose_spec.1).choose_spec.2 t
    have hvEq : (ψ ε₁).1 t = (ψ ε₂).1 t := congrFun (Subtype.ext_iff.mp hEq) t
    have hsep : α ≤ |(hreal ε₁).choose (x t) - (hreal ε₂).choose (x t)| := by
      cases b1 : ε₁ t <;> cases b2 : ε₂ t <;>
        simp only [b1, b2, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at h1 h2
      · exact False.elim (hne (b1.trans b2.symm))
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
      · exact False.elim (hne (b1.trans b2.symm))
    have htri : |(hreal ε₁).choose (x t) - (hreal ε₂).choose (x t)| ≤
        |(hreal ε₁).choose (x t) - (ψ ε₁).1 t| + |(ψ ε₂).1 t - (hreal ε₂).choose (x t)| := by
      rw [← hvEq]; exact abs_sub_le ((hreal ε₁).choose (x t)) ((ψ ε₁).1 t) ((hreal ε₂).choose (x t))
    rw [abs_sub_comm ((ψ ε₂).1 t) _] at htri; linarith
  calc 2 ^ d = Fintype.card (Fin d → Bool) := by simp
    _ ≤ Fintype.card V := Fintype.card_le_of_injective ψ hinj
    _ = V.card := Fintype.card_coe V

private lemma log_le_sqrt_two_mul_rpow_one_third {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ Real.sqrt 2 * u ^ ((1 : ℝ) / 3) := by
  let t : ℝ := u ^ ((1 : ℝ) / 3); have ht : 0 < t := Real.rpow_pos_of_pos hu _
  have hu_eq : u = t ^ 3 := by rw [← Real.rpow_natCast t 3, ← Real.rpow_mul hu.le]; norm_num
  have hlog_u : Real.log u = 3 * Real.log t := by rw [hu_eq, Real.log_pow]; norm_num
  let c : ℝ := Real.sqrt 2 / 3; have hc : 0 < c := by positivity
  have hc_exp : 1 ≤ c * Real.exp 1 := by
    have hexp : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hsqrt2 : 1.4 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [c]; nlinarith
  have hlogc : 0 ≤ Real.log c + 1 := by
    have h1 := Real.log_le_log zero_lt_one hc_exp
    rw [Real.log_one, Real.log_mul hc.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1; linarith
  have hlog_ct := Real.log_le_sub_one_of_pos (mul_pos hc ht)
  rw [Real.log_mul hc.ne' ht.ne'] at hlog_ct
  rw [hlog_u]; dsimp [c] at *; linarith

private lemma natCast_le_of_nonseqRealGappedDim_le_aux {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {d : ℕ} (hd : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ d)
    {n : ℕ} (hn : HasNonseqScaleDimGe F (3 * (α + β)) n) :
    (n : ℝ) ≤ 288 * (d : ℝ) * (Real.log (384 * (d : ℝ) / β)) ^ 2 := by
  classical
  have hrhs_nonneg : 0 ≤ 288 * (d : ℝ) * (Real.log (384 * (d : ℝ) / β)) ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using hrhs_nonneg
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨x, hx_shat⟩ := hasNonseqScaleDimGe_iff.mp hn
  obtain ⟨_, s, _, hreal⟩ := nonseqScaleShatters_iff.mp hx_shat
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨f₁, hf₁, h₁⟩ := hreal (fun _ ↦ false); obtain ⟨f₂, hf₂, h₂⟩ := hreal (fun _ ↦ true)
    have h1 : (-1 : ℝ) * (f₁ (x 0) - s 0) ≥ 3 * (α + β) / 2 := by simpa using h₁ 0
    have h2 : (1 : ℝ) * (f₂ (x 0) - s 0) ≥ 3 * (α + β) / 2 := by simpa using h₂ 0
    have hgap : α ≤ |f₂ (x 0) - f₁ (x 0)| := le_trans (by linarith) (le_abs_self _)
    have hshat1 : HasNonseqRealGappedDimGe (fun a b ↦ |a - b|) F α β 1 :=
      hasNonseqRealGappedDimGe_iff.mpr ⟨fun _ ↦ x 0, nonseqRealGappedShatters_iff.mpr
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ (f₁ (x 0), f₂ (x 0)),
          fun _ ↦ ⟨hF f₁ hf₁ (x 0), hF f₂ hf₂ (x 0)⟩, fun _ ↦ hgap, fun ε ↦ by
            cases hb : ε 0
            · refine ⟨f₁, hf₁, fun u ↦ ?_⟩; obtain rfl : u = 0 := Subsingleton.elim _ _
              simp [hb, hβ.le]
            · refine ⟨f₂, hf₂, fun u ↦ ?_⟩; obtain rfl : u = 0 := Subsingleton.elim _ _
              simp [hb, hβ.le]⟩⟩
    exact False.elim ((nonseqRealGappedDim_le_nat_iff.mp hd) hshat1)
  have h2pow_le : ((2 ^ n : ℕ) : ℕ∞) ≤
      nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β) := by
    have hlow := two_pow_le_nonseqRealCoveringNumber_of_nonseqScaleShatters
      (by positivity : 0 < 3 * (α + β)) hx_shat
    rwa [show 3 * (α + β) / 3 = α + β by ring] at hlow
  obtain ⟨hne_top, hcov_le⟩ := log_nonseqRealCoveringNumber_le hF hα hβ hd x
  have h2pow_nat : 2 ^ n ≤
      (nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne_top]; exact h2pow_le
  have hnlog2 : (n : ℝ) * Real.log 2 ≤
      Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) := by
    have hcast : ((2 ^ n : ℕ) : ℝ) ≤
        ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) := by
      exact_mod_cast h2pow_nat
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hcast
  have h3ab : 3 * (α + β) ≤ 2 := by
    obtain ⟨f₁, hf₁, h₁⟩ := hreal (fun _ ↦ false); obtain ⟨f₂, hf₂, h₂⟩ := hreal (fun _ ↦ true)
    have h1 := h₁ 0; have h2 := h₂ 0; simp at h1 h2
    linarith [(hF f₁ hf₁ (x 0)).1, (hF f₂ hf₂ (x 0)).2]
  have hβ2 : β ≤ 2 := by linarith
  set uVal : ℝ := 6 * (n : ℝ) / β; have hu_pos : 0 < uVal := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hdiv2β : 1 ≤ 2 / β := (one_le_div hβ).mpr hβ2
  have hu3 : 3 ≤ uVal := by
    calc (3 : ℝ) = 3 * 1 * 1 := by ring
      _ ≤ 3 * n * (2 / β) := by gcongr
      _ = uVal := by dsimp [uVal]; ring
  have harg_ge1 : 1 ≤ 2 * Real.exp 1 * n / β := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
      _ ≤ Real.exp 1 * n * (2 / β) := by gcongr
      _ = 2 * Real.exp 1 * n / β := by ring
  have harg_le_u : 2 * Real.exp 1 * n / β ≤ uVal := by
    have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc 2 * Real.exp 1 * n / β ≤ 2 * 3 * n / β := by gcongr
      _ = uVal := by dsimp [uVal]; ring
  have hlog_u_nonneg : 0 ≤ Real.log uVal := Real.log_nonneg (by linarith)
  have hlog_sq_u : (Real.log (2 * Real.exp 1 * n / β)) ^ 2 ≤ (Real.log uVal) ^ 2 :=
    sq_le_sq' (by linarith [Real.log_nonneg harg_ge1, hlog_u_nonneg])
      (Real.log_le_log (by positivity) harg_le_u)
  have hn_le_u : (n : ℝ) ≤ 32 * (d : ℝ) * (Real.log uVal) ^ 2 := by
    have hlog2 := Real.log_two_gt_d9
    have h1 : (n : ℝ) * Real.log 2 ≤ 16 * (d : ℝ) * (Real.log uVal) ^ 2 :=
      hnlog2.trans (hcov_le.trans (mul_le_mul_of_nonneg_left hlog_sq_u (by positivity)))
    nlinarith
  have hlog_u_sq : (Real.log uVal) ^ 2 ≤ 2 * uVal ^ ((2 : ℝ) / 3) := by
    have h2 := log_le_sqrt_two_mul_rpow_one_third hu_pos
    have hrhs : 0 ≤ Real.sqrt 2 * uVal ^ ((1 : ℝ) / 3) := by positivity
    have hsq := sq_le_sq' (by linarith) h2
    calc (Real.log uVal) ^ 2
        ≤ (Real.sqrt 2) ^ 2 * (uVal ^ ((1 : ℝ) / 3)) ^ 2 := by simpa [mul_pow] using hsq
      _ = 2 * uVal ^ ((2 : ℝ) / 3) := by
          rw [Real.sq_sqrt (by norm_num), ← Real.rpow_natCast (uVal ^ ((1 : ℝ) / 3)) 2,
            ← Real.rpow_mul hu_pos.le]; norm_num
  have hu_le_rpow : uVal ≤ (384 * (d : ℝ) / β) * uVal ^ ((2 : ℝ) / 3) := by
    calc uVal = (6 / β) * (n : ℝ) := by dsimp [uVal]; ring
      _ ≤ (6 / β) * (32 * (d : ℝ) * (2 * uVal ^ ((2 : ℝ) / 3))) := by
          gcongr; exact hn_le_u.trans (mul_le_mul_of_nonneg_left hlog_u_sq (by positivity))
      _ = (384 * (d : ℝ) / β) * uVal ^ ((2 : ℝ) / 3) := by ring
  have hmul : uVal ^ ((1 : ℝ) / 3) * uVal ^ ((2 : ℝ) / 3) ≤
      (384 * (d : ℝ) / β) * uVal ^ ((2 : ℝ) / 3) := by
    calc uVal ^ ((1 : ℝ) / 3) * uVal ^ ((2 : ℝ) / 3)
        = uVal := by rw [← Real.rpow_add hu_pos]; norm_num
      _ ≤ (384 * (d : ℝ) / β) * uVal ^ ((2 : ℝ) / 3) := hu_le_rpow
  have hrpow13_le : uVal ^ ((1 : ℝ) / 3) ≤ 384 * (d : ℝ) / β :=
    le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hu_pos _)
  have hu_cube : uVal ≤ (384 * (d : ℝ) / β) ^ 3 := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hu_pos.le _) hrpow13_le 3
    have hu_c : (uVal ^ ((1 : ℝ) / 3)) ^ 3 = uVal := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hu_pos.le]; norm_num
    rwa [hu_c] at hpow
  have hlog_u_le : Real.log uVal ≤ 3 * Real.log (384 * (d : ℝ) / β) := by
    simpa [Real.log_pow] using Real.log_le_log hu_pos hu_cube
  have hlog_u_sq9 : (Real.log uVal) ^ 2 ≤ 9 * (Real.log (384 * (d : ℝ) / β)) ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hlog_u_le; linarith
  calc (n : ℝ) ≤ 32 * (d : ℝ) * (Real.log uVal) ^ 2 := hn_le_u
    _ ≤ 32 * (d : ℝ) * (9 * (Real.log (384 * (d : ℝ) / β)) ^ 2) := by gcongr
    _ = 288 * (d : ℝ) * (Real.log (384 * (d : ℝ) / β)) ^ 2 := by ring

/-- **Squared-Logarithmic Upper Bound on Fat-Shattering via Gapped Dimension**: for any function
class $F \subseteq (X \to [-1, 1])$, scales $\alpha, \beta > 0$, and
$d \ge d_{\mathrm{non}}(F, \alpha, \beta)$ under $|a - b|$, the classical scale-sensitive dimension
at scale $3(\alpha + \beta)$ is finite and satisfies
$\mathrm{vc}(F, 3(\alpha + \beta)) \le 288 d \log^2(384 d / \beta)$. -/
theorem scaleSensitiveDim_le_nonseqRealGappedDim_mul_log_sq {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {d : ℕ} (hd : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ d) :
    scaleSensitiveDim F (3 * (α + β)) ≠ ⊤ ∧
      ((scaleSensitiveDim F (3 * (α + β))).toNat : ℝ) ≤
        288 * (d : ℝ) * (Real.log (384 * (d : ℝ) / β)) ^ 2 := by
  set B : ℝ := 288 * (d : ℝ) * (Real.log (384 * (d : ℝ) / β)) ^ 2
  have hB_nonneg : 0 ≤ B := by positivity
  have hle : scaleSensitiveDim F (3 * (α + β)) ≤ (Nat.floor B : ℕ∞) := by
    rw [scaleSensitiveDim_def]
    exact sSup_natDim_le_floor_of_forall fun _ hn ↦
      natCast_le_of_nonseqRealGappedDim_le_aux hF hα hβ hd hn
  have hne : scaleSensitiveDim F (3 * (α + β)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  have hnat : (scaleSensitiveDim F (3 * (α + β))).toNat ≤ Nat.floor B := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]; exact hle
  exact ⟨hne, (Nat.cast_le.mpr hnat).trans (Nat.floor_le hB_nonneg)⟩

/-- Finiteness of `scaleSensitiveDim F (3 * (α + β))` for `F ⊆ (X → [-1, 1])`, `0 < α`,
`0 < β`, and `nonseqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ d`. -/
theorem scaleSensitiveDim_ne_top_of_nonseqRealGappedDim_le {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {d : ℕ} (hd : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ d) :
    scaleSensitiveDim F (3 * (α + β)) ≠ ⊤ :=
  (scaleSensitiveDim_le_nonseqRealGappedDim_mul_log_sq hF hα hβ hd).1

end SquaredLogBound

/-! ### 3. Fixed-Scale Equivalence and Sharp Convex Comparison -/

section ConvexComparison

variable {X : Type*}

private lemma exists_convex_comb_between {y₁ y₂ target : ℝ}
    (h : (y₁ ≤ target ∧ target ≤ y₂) ∨ (y₂ ≤ target ∧ target ≤ y₁)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * y₁ + b * y₂ = target := by
  by_cases heq : y₁ = y₂
  · refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · refine ⟨(target - y₂) / (y₁ - y₂), (y₁ - target) / (y₁ - y₂), ?_, ?_, ?_, ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    · field_simp [sub_ne_zero.mpr heq]; ring
    · field_simp [sub_ne_zero.mpr heq]; ring

private lemma sign_mul_sub_eq_iff (b : Bool) (y s r : ℝ) :
    (if b then (1 : ℝ) else -1) * (y - s) = r ↔ y = s + if b then r else -r := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    constructor <;> intro h <;> linarith
  · simp only [↓reduceIte, one_mul]
    constructor <;> intro h <;> linarith

/-- **Fixed-Scale Equivalence for Convex Classes**: if $F \subseteq (X \to \mathbb{R})$ is convex,
then $\mathrm{vc}_{\mathrm{fix}}(F, \alpha) = \mathrm{vc}(F, \alpha)$ for every $\alpha > 0$. -/
theorem fixedScaleSensitiveDim_eq_scaleSensitiveDim_of_convex {F : Set (X → ℝ)}
    (hconv : Convex ℝ F) {α : ℝ} (hα : 0 < α) :
    fixedScaleSensitiveDim F α = scaleSensitiveDim F α := by
  refine le_antisymm (fixedScaleSensitiveDim_le_scaleSensitiveDim F α) ?_
  rw [scaleSensitiveDim_def]
  refine sSup_le fun _ ⟨d, hEq, hx_ge⟩ ↦ hEq ▸ ?_
  obtain ⟨x, hx_shat⟩ := hasNonseqScaleDimGe_iff.mp hx_ge
  obtain ⟨hx, s, hsI, hreal⟩ := nonseqScaleShatters_iff.mp hx_shat
  classical
  have hind : ∀ i : ℕ, i ≤ d → ∃ Φ : (Fin d → Bool) → (X → ℝ),
      (∀ ε, Φ ε ∈ F) ∧
      (∀ ε (t : Fin d), t.val < i →
        (if ε t then (1 : ℝ) else -1) * (Φ ε (x t) - s t) = α / 2) ∧
      (∀ ε (t : Fin d), i ≤ t.val →
        (if ε t then (1 : ℝ) else -1) * (Φ ε (x t) - s t) ≥ α / 2) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun ε ↦ (hreal ε).choose, fun ε ↦ (hreal ε).choose_spec.1,
        fun _ _ ht ↦ False.elim (Nat.not_lt_zero _ ht), fun ε t _ ↦ (hreal ε).choose_spec.2 t⟩
    | succ i ih =>
      intro hi; obtain ⟨Φ, hΦF, hΦeq, hΦge⟩ := ih (Nat.le_of_succ_le hi)
      let idx : Fin d := ⟨i, hi⟩
      have hpair : ∀ ε : Fin d → Bool, ∃ ab : ℝ × ℝ,
          0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 + ab.2 = 1 ∧
          ab.1 * Φ ε (x idx) + ab.2 * Φ (Function.update ε idx (!(ε idx))) (x idx) =
            s idx + if ε idx then α / 2 else -(α / 2) := by
        intro ε; let ε' := Function.update ε idx (!(ε idx))
        have h1 := hΦge ε idx le_rfl; have h2 := hΦge ε' idx le_rfl
        have hbet : (Φ ε (x idx) ≤ (s idx + if ε idx then α / 2 else -(α / 2)) ∧
              (s idx + if ε idx then α / 2 else -(α / 2)) ≤ Φ ε' (x idx)) ∨
            (Φ ε' (x idx) ≤ (s idx + if ε idx then α / 2 else -(α / 2)) ∧
              (s idx + if ε idx then α / 2 else -(α / 2)) ≤ Φ ε (x idx)) := by
          cases hb : ε idx
          · have hε' : ε' idx = true := by simp [ε', hb]
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            simp only [hε', ↓reduceIte] at h2; exact Or.inl ⟨by linarith, by linarith⟩
          · have hε' : ε' idx = false := by simp [ε', hb]
            simp only [hb, ↓reduceIte] at h1 ⊢
            simp only [hε', Bool.false_eq_true, ↓reduceIte] at h2
            exact Or.inr ⟨by linarith, by linarith⟩
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := exists_convex_comb_between hbet
        exact ⟨(a, b), ha, hb, hab, hcomb⟩
      let Φ' : (Fin d → Bool) → (X → ℝ) := fun ε ↦
        (hpair ε).choose.1 • Φ ε + (hpair ε).choose.2 • Φ (Function.update ε idx (!(ε idx)))
      refine ⟨Φ', fun ε ↦ ?_, fun ε t ht ↦ ?_, fun ε t ht ↦ ?_⟩
      · obtain ⟨ha, hb, hab, _⟩ := (hpair ε).choose_spec
        exact hconv (hΦF ε) (hΦF _) ha hb hab
      · obtain ⟨_, _, hab, hcomb⟩ := (hpair ε).choose_spec
        rw [sign_mul_sub_eq_iff]
        by_cases hti : t.val < i
        · have hne : t ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
          have hεt : Function.update ε idx (!(ε idx)) t = ε t := Function.update_of_ne hne _ _
          have heq1 := (sign_mul_sub_eq_iff (ε t) (Φ ε (x t)) (s t) (α / 2)).mp (hΦeq ε t hti)
          have heq2 := (sign_mul_sub_eq_iff (ε t)
            (Φ (Function.update ε idx (!(ε idx))) (x t)) (s t) (α / 2)).mp
            (hεt ▸ hΦeq (Function.update ε idx (!(ε idx))) t hti)
          simp only [Φ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq1, heq2]
          linear_combination (s t + if ε t then α / 2 else -(α / 2)) * hab
        · obtain rfl : t = idx := Fin.ext (by dsimp [idx]; omega); simpa [Φ'] using hcomb
      · obtain ⟨ha, hb, hab, _⟩ := (hpair ε).choose_spec
        have hne : t ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
        have hεt : Function.update ε idx (!(ε idx)) t = ε t := Function.update_of_ne hne _ _
        have hge1 := hΦge ε t (by omega)
        have hge2 := hεt ▸ hΦge (Function.update ε idx (!(ε idx))) t (by omega)
        let sg : ℝ := if ε t then 1 else -1
        have hid : sg * (Φ' ε (x t) - s t) =
            (hpair ε).choose.1 * (sg * (Φ ε (x t) - s t)) +
            (hpair ε).choose.2 * (sg * (Φ (Function.update ε idx (!(ε idx))) (x t) - s t)) := by
          simp only [Φ', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc sg * ((hpair ε).choose.1 * Φ ε (x t) +
                (hpair ε).choose.2 * Φ (Function.update ε idx (!(ε idx))) (x t) - s t)
              = sg * ((hpair ε).choose.1 * Φ ε (x t) +
                  (hpair ε).choose.2 * Φ (Function.update ε idx (!(ε idx))) (x t) -
                  ((hpair ε).choose.1 + (hpair ε).choose.2) * s t) := by rw [hab, one_mul]
            _ = (hpair ε).choose.1 * (sg * (Φ ε (x t) - s t)) +
                (hpair ε).choose.2 *
                  (sg * (Φ (Function.update ε idx (!(ε idx))) (x t) - s t)) := by ring
        rw [hid]; nlinarith
  obtain ⟨Φ, hΦF, hΦeq, _⟩ := hind d le_rfl
  exact (hasNonseqFixedScaleDimGe_iff.mpr ⟨x, nonseqFixedScaleShatters_iff.mpr
    ⟨hx, s, hsI, fun ε ↦ ⟨Φ ε, hΦF ε, fun t ↦ hΦeq ε t t.isLt⟩⟩⟩).le_fixedScaleSensitiveDim

/-- **Sharp Lower Bound on Gapped Dimension for Convex Classes**: if $F \subseteq (X \to [-1, 1])$
is convex and $0 < \beta$ with $2\beta < \alpha$, then
$\mathrm{vc}(F, \alpha) \le d_{\mathrm{non}}(F, \alpha, \beta)$. -/
theorem scaleSensitiveDim_le_nonseqRealGappedDim_of_convex {F : Set (X → ℝ)}
    (hconv : Convex ℝ F) (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1)
    {α β : ℝ} (hβ : 0 < β) (hα : 2 * β < α) :
    scaleSensitiveDim F α ≤ nonseqRealGappedDim (fun a b ↦ |a - b|) F α β := by
  have hα_pos : 0 < α := by linarith
  rw [← fixedScaleSensitiveDim_eq_scaleSensitiveDim_of_convex hconv hα_pos,
    fixedScaleSensitiveDim_def]
  refine sSup_le fun _ ⟨d, hEq, hx_ge⟩ ↦ hEq ▸ ?_
  obtain ⟨x, hx_shat⟩ := hasNonseqFixedScaleDimGe_iff.mp hx_ge
  obtain ⟨hx, s, _, hreal⟩ := nonseqFixedScaleShatters_iff.mp hx_shat
  refine (hasNonseqRealGappedDimGe_iff.mpr
    ⟨x, nonseqRealGappedShatters_iff.mpr ?_⟩).le_nonseqRealGappedDim
  refine ⟨hx, fun t ↦ (s t - α / 2, s t + α / 2), fun t ↦ ?_, fun _ ↦ by simp [abs_of_pos hα_pos],
    fun ε ↦ ?_⟩
  · obtain ⟨f₀, hf₀, h₀⟩ := hreal (fun _ ↦ false); obtain ⟨f₁, hf₁, h₁⟩ := hreal (fun _ ↦ true)
    have h0' : f₀ (x t) = s t - α / 2 := by
      simpa [sub_eq_add_neg] using (sign_mul_sub_eq_iff false (f₀ (x t)) (s t) (α / 2)).mp (h₀ t)
    have h1' : f₁ (x t) = s t + α / 2 :=
      (sign_mul_sub_eq_iff true (f₁ (x t)) (s t) (α / 2)).mp (h₁ t)
    dsimp; exact ⟨h0' ▸ hF f₀ hf₀ (x t), h1' ▸ hF f₁ hf₁ (x t)⟩
  · obtain ⟨f, hf, hEq_t⟩ := hreal ε
    refine ⟨f, hf, fun t ↦ ?_⟩
    have hft : f (x t) = if ε t then s t + α / 2 else s t - α / 2 := by
      have := (sign_mul_sub_eq_iff (ε t) (f (x t)) (s t) (α / 2)).mp (hEq_t t)
      cases hb : ε t <;> simp_all [sub_eq_add_neg]
    cases hb : ε t <;> simp [hft, hb, hβ.le]

end ConvexComparison

/-! ### 4. Logarithmic Separation Between `vc` and `d_non` -/

section LogarithmicSeparation

private def binVal {d : ℕ} (ε : Fin d → Bool) : ℕ :=
  ∑ j : Fin d, if ε j then 2 ^ j.val else 0

private lemma binVal_lt_two_pow : ∀ {d : ℕ} (ε : Fin d → Bool), binVal ε < 2 ^ d
  | 0, _ => by simp [binVal]
  | d + 1, ε => by
    rw [binVal, Fin.sum_univ_succ]
    have ih := binVal_lt_two_pow (ε ∘ Fin.succ)
    have htail : (∑ x : Fin d, if ε x.succ then 2 ^ x.succ.val else 0) =
        2 * binVal (ε ∘ Fin.succ) := by simp [binVal, Finset.mul_sum, Fin.val_succ, pow_succ']
    rw [htail]; cases ε 0 <;> simp <;> omega

private lemma binVal_injective : ∀ {d : ℕ}, Function.Injective (binVal (d := d))
  | 0, ε₁, ε₂, _ => Subsingleton.elim ε₁ ε₂
  | d + 1, ε₁, ε₂, hEq => by
    have split : ∀ ε : Fin (d + 1) → Bool,
        binVal ε = (if ε 0 then 1 else 0) + 2 * binVal (ε ∘ Fin.succ) := fun ε ↦ by
      rw [binVal, Fin.sum_univ_succ, binVal, Finset.mul_sum]; simp [Fin.val_succ, pow_succ']
    rw [split ε₁, split ε₂] at hEq
    have h0 : ε₁ 0 = ε₂ 0 := by cases b1 : ε₁ 0 <;> cases b2 : ε₂ 0 <;> simp_all <;> omega
    have htail : binVal (ε₁ ∘ Fin.succ) = binVal (ε₂ ∘ Fin.succ) := by
      cases b1 : ε₁ 0 <;> cases b2 : ε₂ 0 <;> simp_all
    ext i; exact Fin.cases h0 (fun j ↦ congrFun (binVal_injective htail) j) i

/-- Binary-coded amplitude $\alpha + \sum_{i : \mathrm{Fin}\,d} \mathbf{1}_{\epsilon_i}
2^i \alpha$ associated with $\alpha \in \mathbb{R}$ and
$\epsilon : \mathrm{Fin}\,d \to \mathrm{Bool}$. -/
def paperLogSepAmp (α : ℝ) {d : ℕ} (ε : Fin d → Bool) : ℝ :=
  α + ∑ i : Fin d, if ε i then (2 : ℝ) ^ i.val * α else 0

/-- Definitional unfolding of `paperLogSepAmp`. -/
lemma paperLogSepAmp_def (α : ℝ) {d : ℕ} (ε : Fin d → Bool) :
    paperLogSepAmp α ε = α + ∑ i : Fin d, if ε i then (2 : ℝ) ^ i.val * α else 0 := by rfl

/-- Signed witness function on $\mathrm{Fin}\,d$ mapping $i$ to $\pm 1$ times
`paperLogSepAmp α ε`, taking sign $+1$ when $\epsilon_i = \mathrm{true}$ and $-1$ when
$\epsilon_i = \mathrm{false}$. -/
def paperLogSepFn (α : ℝ) (d : ℕ) (ε : Fin d → Bool) (i : Fin d) : ℝ :=
  (if ε i then (1 : ℝ) else -1) * paperLogSepAmp α ε

/-- Definitional unfolding of `paperLogSepFn`. -/
lemma paperLogSepFn_def (α : ℝ) (d : ℕ) (ε : Fin d → Bool) (i : Fin d) :
    paperLogSepFn α d ε i = (if ε i then (1 : ℝ) else -1) * paperLogSepAmp α ε := by rfl

/-- Scale-dependent function class on $\mathrm{Fin}\,d$ with $d = \lfloor \log_2(1/\alpha)
\rfloor_+$ (i.e., `Nat.floor (Real.logb 2 (1 / α))`), defined as the range of
`paperLogSepFn α d`. -/
def paperLogSepClass (α : ℝ) : Set (Fin (Nat.floor (Real.logb 2 (1 / α))) → ℝ) :=
  Set.range (paperLogSepFn α (Nat.floor (Real.logb 2 (1 / α))))

/-- Definitional unfolding of `paperLogSepClass`. -/
lemma paperLogSepClass_def (α : ℝ) :
    paperLogSepClass α = Set.range (paperLogSepFn α (Nat.floor (Real.logb 2 (1 / α)))) := by rfl

/-- Membership characterization for `paperLogSepClass`. -/
@[simp, grind =]
theorem mem_paperLogSepClass_iff {α : ℝ}
    {f : Fin (Nat.floor (Real.logb 2 (1 / α))) → ℝ} :
    f ∈ paperLogSepClass α ↔
      ∃ ε : Fin (Nat.floor (Real.logb 2 (1 / α))) → Bool,
        paperLogSepFn α (Nat.floor (Real.logb 2 (1 / α))) ε = f := by rfl

private lemma paperLogSepAmp_eq_mul_binVal (α : ℝ) {d : ℕ} (ε : Fin d → Bool) :
    paperLogSepAmp α ε = α * ((binVal ε + 1 : ℕ) : ℝ) := by
  have hsum : (∑ i : Fin d, if ε i then (2 : ℝ) ^ i.val * α else 0) = (binVal ε : ℝ) * α := by
    rw [binVal, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by cases ε i <;> simp
  rw [paperLogSepAmp_def, hsum, Nat.cast_add, Nat.cast_one]; ring

private lemma paperLogSepFn_mem_Icc {α : ℝ} (hα : 0 < α) {d : ℕ} (h2d : (2 : ℝ) ^ d * α ≤ 1)
    (ε : Fin d → Bool) (i : Fin d) : paperLogSepFn α d ε i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hcoded : ((binVal ε + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast binVal_lt_two_pow ε
  have habs : |paperLogSepFn α d ε i| ≤ 1 := by
    rw [paperLogSepFn_def, paperLogSepAmp_eq_mul_binVal, abs_mul, abs_mul]
    have hsg : |(if ε i then (1 : ℝ) else -1)| = 1 := by cases ε i <;> simp
    rw [hsg, one_mul, abs_of_pos hα, abs_of_nonneg (Nat.cast_nonneg _)]
    calc α * ((binVal ε + 1 : ℕ) : ℝ)
        ≤ α * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hcoded hα.le
      _ = (2 : ℝ) ^ d * α := mul_comm _ _
      _ ≤ 1 := h2d
  exact abs_le.mp habs

private lemma paperLogSepFn_abs_sub_ge {α : ℝ} (hα : 0 < α) {d : ℕ} {ε₀ ε₁ : Fin d → Bool}
    (hne : ε₀ ≠ ε₁) (i : Fin d) :
    α ≤ |paperLogSepFn α d ε₀ i - paperLogSepFn α d ε₁ i| := by
  have hcode_ne : binVal ε₀ ≠ binVal ε₁ := fun h ↦ hne (binVal_injective h)
  by_cases hsg : ε₀ i = ε₁ i
  · have hsub : paperLogSepFn α d ε₀ i - paperLogSepFn α d ε₁ i =
        (if ε₀ i then (1 : ℝ) else -1) * α * ((binVal ε₀ : ℝ) - (binVal ε₁ : ℝ)) := by
      simp only [paperLogSepFn_def, paperLogSepAmp_eq_mul_binVal, hsg]; push_cast; ring
    rw [hsub, abs_mul, abs_mul]
    have h1 : |(if ε₀ i then (1 : ℝ) else -1)| = 1 := by cases ε₀ i <;> simp
    have hnat : (1 : ℝ) ≤ |(binVal ε₀ : ℝ) - (binVal ε₁ : ℝ)| := by
      rcases lt_or_gt_of_ne hcode_ne with hlt | hgt
      · have : (binVal ε₀ : ℝ) + 1 ≤ binVal ε₁ := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (binVal ε₁ : ℝ) + 1 ≤ binVal ε₀ := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    rw [h1, one_mul, abs_of_pos hα]; exact le_mul_of_one_le_right hα.le hnat
  · have hc0 : (1 : ℝ) ≤ ((binVal ε₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hc1 : (1 : ℝ) ≤ ((binVal ε₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have ha0 : 0 < α * ((binVal ε₀ + 1 : ℕ) : ℝ) := by positivity
    have ha1 : 0 < α * ((binVal ε₁ + 1 : ℕ) : ℝ) := by positivity
    cases b0 : ε₀ i <;> cases b1 : ε₁ i <;>
      simp only [b0, b1, Bool.false_eq_true, ↓reduceIte, paperLogSepFn_def,
        paperLogSepAmp_eq_mul_binVal, one_mul, neg_mul] at *
    · contradiction
    · rw [abs_of_neg (by linarith)]; nlinarith
    · rw [abs_of_pos (by linarith)]; nlinarith
    · contradiction

/-- When $\alpha > 1/2$, $\lfloor \log_2(1/\alpha) \rfloor_+ = 0$, so the domain
$\mathrm{Fin}\,\lfloor \log_2(1/\alpha) \rfloor_+$ of `paperLogSepClass α` is empty and
$d_{\mathrm{non}}(\mathrm{paperLogSepClass}\,\alpha, \alpha, \beta) = 0$ for every
$\beta \in \mathbb{R}$. -/
theorem nonseqRealGappedDim_paperLogSepClass_eq_zero {α : ℝ} (hα : 1 / 2 < α) (β : ℝ) :
    nonseqRealGappedDim (fun a b ↦ |a - b|) (paperLogSepClass α) α β = 0 := by
  have hα_pos : 0 < α := by linarith
  have hfloor : Nat.floor (Real.logb 2 (1 / α)) = 0 := by
    refine Nat.floor_eq_zero.mpr ?_
    conv_rhs => rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by positivity) ((div_lt_iff₀ hα_pos).mpr (by linarith))
  refine le_antisymm (nonseqRealGappedDim_le_nat_iff.mpr ?_) bot_le
  rw [hasNonseqRealGappedDimGe_iff]; rintro ⟨x, _⟩
  exact Fin.elim0 (hfloor ▸ x 0)

/-- Concrete specialization at $\alpha = 3/4, \beta = 1/4$: all standing hypotheses
($f(x) \in [-1, 1]$ and $0 < 2\beta < \alpha < 1$) hold, yet
$d_{\mathrm{non}}(\mathcal{F}_{3/4}, 3/4, 1/4) = 0 \ne 1$. -/
theorem paperLogSepClass_three_quarters_counterexample :
    (∀ f ∈ paperLogSepClass (3 / 4), ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) ∧
      (0 : ℝ) < 2 * (1 / 4) ∧ 2 * (1 / 4 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
      nonseqRealGappedDim (fun a b ↦ |a - b|) (paperLogSepClass (3 / 4)) (3 / 4) (1 / 4) = 0 ∧
      nonseqRealGappedDim (fun a b ↦ |a - b|) (paperLogSepClass (3 / 4)) (3 / 4) (1 / 4) ≠ 1 := by
  have h0 : nonseqRealGappedDim (fun a b ↦ |a - b|)
      (paperLogSepClass (3 / 4)) (3 / 4) (1 / 4) = 0 :=
    nonseqRealGappedDim_paperLogSepClass_eq_zero (by norm_num) (1 / 4)
  have hfl : Nat.floor (Real.logb 2 (1 / (3 / 4 : ℝ))) = 0 := by
    refine Nat.floor_eq_zero.mpr ?_
    conv_rhs => rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun _ _ x ↦ Fin.elim0 (hfl ▸ x), by norm_num, by norm_num, by norm_num, h0,
    by rw [h0]; exact zero_ne_one⟩

/-- When $0 < 2\beta < \alpha \le 1/2$, the witness class $\mathcal{F}_\alpha =
\mathrm{paperLogSepClass}\,\alpha$ maps into $[-1, 1]$ and satisfies
$d_{\mathrm{non}}(\mathcal{F}_\alpha, \alpha, \beta) = 1$ and
$\mathrm{vc}(\mathcal{F}_\alpha, \alpha) \ge \lfloor \log_2(1/\alpha) \rfloor$. -/
theorem paperLogSepClass_eq_one_and_scaleSensitiveDim_ge {α β : ℝ}
    (hβ : 0 < 2 * β) (h2β : 2 * β < α) (hα : α ≤ 1 / 2) :
    (∀ f ∈ paperLogSepClass α, ∀ i, f i ∈ Set.Icc (-1 : ℝ) 1) ∧
      nonseqRealGappedDim (fun a b ↦ |a - b|) (paperLogSepClass α) α β = 1 ∧
      (Nat.floor (Real.logb 2 (1 / α)) : ℕ∞) ≤ scaleSensitiveDim (paperLogSepClass α) α := by
  let d : ℕ := Nat.floor (Real.logb 2 (1 / α))
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := by linarith
  have h1_le_logb : 1 ≤ Real.logb 2 (1 / α) := by
    conv_lhs => rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hα_pos).mpr (by linarith))
  have hd_pos : 1 ≤ d := Nat.le_floor (by simpa using h1_le_logb)
  have h2d_mul : (2 : ℝ) ^ d * α ≤ 1 := by
    have hd_le : (d : ℝ) ≤ Real.logb 2 (1 / α) := Nat.floor_le (by linarith)
    have hrpow : (2 : ℝ) ^ (d : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (1 / α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_le
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hrpow
    exact (le_div_iff₀ hα_pos).mp hrpow
  have hIcc : ∀ f ∈ paperLogSepClass α, ∀ i, f i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro f hf i; obtain ⟨ε, rfl⟩ := mem_paperLogSepClass_iff.mp hf
    exact paperLogSepFn_mem_Icc hα_pos h2d_mul ε i
  refine ⟨hIcc, le_antisymm ?_ ?_, ?_⟩
  · refine nonseqRealGappedDim_le_nat_iff.mpr ?_
    rw [hasNonseqRealGappedDimGe_iff]; rintro ⟨x, hx_shat⟩
    obtain ⟨_, s, _, hsα, hreal⟩ := nonseqRealGappedShatters_iff.mp hx_shat
    obtain ⟨f₀, hf₀, h₀⟩ := hreal (fun _ ↦ false)
    obtain ⟨f₁, hf₁, h₁⟩ := hreal (fun t ↦ decide (t = 1))
    obtain ⟨ε₀, rfl⟩ := mem_paperLogSepClass_iff.mp hf₀
    obtain ⟨ε₁, rfl⟩ := mem_paperLogSepClass_iff.mp hf₁
    have hdiff0 : |paperLogSepFn α d ε₀ (x 0) - paperLogSepFn α d ε₁ (x 0)| ≤ 2 * β := by
      have ha : |paperLogSepFn α d ε₀ (x 0) - (s 0).1| ≤ β := by simpa using h₀ 0
      have hb : |(s 0).1 - paperLogSepFn α d ε₁ (x 0)| ≤ β := by
        rw [abs_sub_comm]; simpa using h₁ 0
      linarith [abs_sub_le (paperLogSepFn α d ε₀ (x 0)) (s 0).1 (paperLogSepFn α d ε₁ (x 0))]
    have hε_eq : ε₀ = ε₁ := by
      by_contra hε_ne; linarith [paperLogSepFn_abs_sub_ge hα_pos hε_ne (x 0)]
    subst hε_eq
    have ha1 : |paperLogSepFn α d ε₀ (x 1) - (s 1).1| ≤ β := by simpa using h₀ 1
    have hb1 : |(s 1).2 - paperLogSepFn α d ε₀ (x 1)| ≤ β := by
      rw [abs_sub_comm]; simpa using h₁ 1
    linarith [abs_sub_le (s 1).2 (paperLogSepFn α d ε₀ (x 1)) (s 1).1, hsα 1]
  · refine (natCast_le_nonseqRealGappedDim_iff le_rfl).mpr (hasNonseqRealGappedDimGe_iff.mpr ?_)
    let i₀ : Fin d := ⟨0, hd_pos⟩
    let εF : Fin d → Bool := fun _ ↦ false; let εT : Fin d → Bool := fun _ ↦ true
    refine ⟨fun _ ↦ i₀, nonseqRealGappedShatters_iff.mpr
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
        fun _ ↦ (paperLogSepFn α d εF i₀, paperLogSepFn α d εT i₀),
        fun _ ↦ ⟨paperLogSepFn_mem_Icc hα_pos h2d_mul εF i₀,
          paperLogSepFn_mem_Icc hα_pos h2d_mul εT i₀⟩,
        fun _ ↦ ?_, fun ε ↦ ?_⟩⟩
    · simp only [paperLogSepFn_def, paperLogSepAmp_eq_mul_binVal, εT, εF, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_mul]
      have hcF : (1 : ℝ) ≤ ((binVal εF + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have hcT : (1 : ℝ) ≤ ((binVal εT + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      rw [abs_of_pos (by nlinarith)]; nlinarith
    · cases hb : ε 0
      · refine ⟨paperLogSepFn α d εF, mem_paperLogSepClass_iff.mpr ⟨εF, rfl⟩, fun u ↦ ?_⟩
        obtain rfl : u = 0 := Subsingleton.elim _ _; simp [hb, hβ_pos.le]
      · refine ⟨paperLogSepFn α d εT, mem_paperLogSepClass_iff.mpr ⟨εT, rfl⟩, fun u ↦ ?_⟩
        obtain rfl : u = 0 := Subsingleton.elim _ _; simp [hb, hβ_pos.le]
  · refine (hasNonseqScaleDimGe_iff.mpr ⟨id, nonseqScaleShatters_iff.mpr ?_⟩).le_scaleSensitiveDim
    refine ⟨Function.injective_id, fun _ ↦ 0, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun ε ↦ ⟨paperLogSepFn α d ε, mem_paperLogSepClass_iff.mpr ⟨ε, rfl⟩, fun t ↦ ?_⟩⟩
    have hc1 : (1 : ℝ) ≤ ((binVal ε + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    cases hb : ε t <;>
      simp only [paperLogSepFn_def, paperLogSepAmp_eq_mul_binVal, hb, Bool.false_eq_true,
        ↓reduceIte, id_eq, sub_zero] <;>
      nlinarith

/-- **Scale-Dependent Logarithmic Separation**: for all $\alpha, \beta \in \mathbb{R}$ with
$0 < 2\beta < \alpha < 1$, there exist a finite nonempty domain $X$ and a finite $[-1, 1]$-valued
function class $F \subseteq (X \to [-1, 1])$ satisfying $d_{\mathrm{non}}(F, \alpha, \beta) = 1$
and $\mathrm{vc}(F, \alpha) \ge \lfloor \log_2(1/\alpha) \rfloor$. -/
theorem exists_finite_nonseqRealGappedDim_eq_one_and_scaleSensitiveDim_ge
    {α β : ℝ} (hβ : 0 < 2 * β) (h2β : 2 * β < α) (hα : α < 1) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (F : Set (X → ℝ)),
      F.Finite ∧
      (∀ f ∈ F, ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) ∧
      nonseqRealGappedDim (fun a b ↦ |a - b|) F α β = 1 ∧
      (Nat.floor (Real.logb 2 (1 / α)) : ℕ∞) ≤ scaleSensitiveDim F α := by
  by_cases hα_half : α ≤ 1 / 2
  · obtain ⟨hIcc, hdim1, hvc⟩ := paperLogSepClass_eq_one_and_scaleSensitiveDim_ge hβ h2β hα_half
    have hα_pos : 0 < α := by linarith
    have h1_le : 1 ≤ Nat.floor (Real.logb 2 (1 / α)) := by
      refine Nat.le_floor ?_; rw [Nat.cast_one]
      conv_lhs => rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        ((le_div_iff₀ hα_pos).mpr (by linarith))
    exact ⟨Fin (Nat.floor (Real.logb 2 (1 / α))), inferInstance, ⟨⟨0, h1_le⟩⟩,
      paperLogSepClass α, Set.finite_range _, hIcc, hdim1, hvc⟩
  · have hhalf_lt : 1 / 2 < α := not_le.mp hα_half
    have hβ_pos : 0 < β := by linarith
    have hα_pos : 0 < α := by linarith
    have hfl : Nat.floor (Real.logb 2 (1 / α)) = 0 := by
      refine Nat.floor_eq_zero.mpr ?_
      conv_rhs => rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_lt_logb (by norm_num) (by positivity)
        ((div_lt_iff₀ hα_pos).mpr (by linarith))
    let F₁ : Set (Fin 1 → ℝ) := {fun _ ↦ -α, fun _ ↦ α}
    have hIcc₁ : ∀ f ∈ F₁, ∀ x : Fin 1, f x ∈ Set.Icc (-1 : ℝ) 1 := by
      intro f hf _; rcases hf with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hdim₁ : nonseqRealGappedDim (fun a b ↦ |a - b|) F₁ α β = 1 := by
      refine le_antisymm (nonseqRealGappedDim_le_nat_iff.mpr ?_) ?_
      · rw [hasNonseqRealGappedDimGe_iff]; rintro ⟨x, hx⟩
        have hcard := Fintype.card_le_of_injective x (nonseqRealGappedShatters_iff.mp hx).1
        simp at hcard
      · refine (natCast_le_nonseqRealGappedDim_iff le_rfl).mpr (hasNonseqRealGappedDimGe_iff.mpr ?_)
        refine ⟨id, nonseqRealGappedShatters_iff.mpr ⟨Function.injective_id,
          fun _ ↦ (-α, α), fun _ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          fun _ ↦ by rw [abs_of_pos (by linarith)]; linarith, fun ε ↦ ?_⟩⟩
        cases hb : ε 0
        · refine ⟨fun _ ↦ -α, Or.inl rfl, fun u ↦ ?_⟩
          obtain rfl : u = 0 := Subsingleton.elim _ _; simp [hb, hβ_pos.le]
        · refine ⟨fun _ ↦ α, Or.inr rfl, fun u ↦ ?_⟩
          obtain rfl : u = 0 := Subsingleton.elim _ _; simp [hb, hβ_pos.le]
    exact ⟨Fin 1, inferInstance, ⟨0⟩, F₁, (Set.finite_singleton _).insert _, hIcc₁, hdim₁,
      by rw [hfl, Nat.cast_zero]; exact bot_le⟩

end LogarithmicSeparation

end Papers.arxiv_2509_20618
