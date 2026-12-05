module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.DualFormulation
public import Papers.arxiv_2502_09432.Projections

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Search Robust Policy Evaluation (Algorithm 1)

This module formalizes Section 3.2 (`main:rs:RPE:binSearch`, Algorithm 1 `alg:RPE`, and its linear
convergence theorem), Appendix C.1 (`app:rs:fracProg:opt:cond`), and Appendix E
(`app:rs:RPE:binSearch`) of
*Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes* (`arXiv:2502.09432`).

## Main definitions

- `rpeMatrix`, `rpeCenteredMatrix`: the uncentered operator
  $\gamma (v^\pi (d^\pi)^\top - \lambda D^\pi) H^\pi b$ and the centered operator
  $E^\pi_\lambda b = \Phi \, \gamma (v^\pi (d^\pi)^\top - \lambda D^\pi) H^\pi b$.
- `rpeFixedPointFn`: the repaired general-$p$ fixed-point functional
  $F_{\mathrm{true}}(\lambda) = \sup_{b \in \mathcal{B}_p(\beta)}
  \sigma_q(\gamma (v^\pi (d^\pi)^\top - \lambda D^\pi) H^\pi b)$.
- `rpeLiteralFn`: the paper's centered-norm functional
  $F(\lambda) = \sup_{b \in \mathcal{B}_p(\beta)} \|E^\pi_\lambda b\|_q$ (exact for $p = 2$).
- `bisectionStep`, `rpeBisectionInterval`, `rpeLambdaSeq`, `rpeReturnSeq`: exact formalization of
  Algorithm 1 (`alg:RPE`).

## Main results

- `fracProg_eval_opt_eq_zero`, `fracProg_eval_nonneg_iff`, `fracProg_eval_pos_iff`,
  `fracProg_eval_eq_zero_iff`: Proposition `app:rs:fracProg:opt:cond` (`main.tex:987–1007`).
- `rpeFixedPointFn_fixedPoint`, `rpeFixedPointFn_gt_iff`, `rpeFixedPointFn_ge_iff`,
  `rpeFixedPointFn_eq_iff`: repaired Lemma `main:rs:RPE:binSearch` / `app:rs:RPE:binSearch`
  for all Hölder conjugates $p, q \in [1, \infty]$.
- `rpeFixedPointFn_two_eq_literal`: exact equivalence $F_{\mathrm{true}} = F$ for $p = q = 2$.
- `binSearch_flipped_ineq_counterexample`: counterexample refuting the flipped inequality
  $F(\lambda) > \lambda \iff \lambda > \lambda^*$ at `main.tex:455, 1249`.
- `binSearch_literal_p_ne_two_counterexample`: counterexample on a valid 3-state MDP with
  $p = 1, q = \infty$ showing $\lambda^* < F(\lambda^*)$ for the centered-norm functional.
- `algRPE_linear_convergence`, `algRPE_linear_convergence_unit`: Theorem (`main.tex:472–476`)
  proving linear convergence $|J_n - J^\pi_{\mathcal{U}_p}| \le \frac{1}{1 - \gamma} 2^{-(n+1)}$.
-/

public section

open scoped BigOperators ENNReal Matrix Pointwise

namespace Papers.arxiv_2502_09432

section FractionalProgramming

variable {α : Type*}

/-- Helper: if `f` attains its maximum on `C` at `x0 ∈ C`, then `sSup (f '' C) = f x0`. -/
private theorem sSup_image_eq_of_isMax {C : Set α} {f : α → ℝ} {x0 : α}
    (hx0 : x0 ∈ C) (hmax : ∀ x ∈ C, f x ≤ f x0) :
    sSup (f '' C) = f x0 := by
  apply le_antisymm
  · refine csSup_le ⟨_, x0, hx0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; exact hmax x hx
  · exact le_csSup ⟨f x0, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩ ⟨x0, hx0, rfl⟩

/-- **Proposition `app:rs:fracProg:opt:cond` (`main.tex:987–1007`), part 1:**
For `λ* = max_{x ∈ C} g(x) / h(x)` with `h > 0` on `C` and attained maximum,
`F(λ*) := sup_{x ∈ C} (g(x) - λ* h(x)) = 0`. -/
theorem fracProg_eval_opt_eq_zero {C : Set α} {g h : α → ℝ} {xstar : α}
    (hpos : ∀ x ∈ C, 0 < h x) (hxstar : xstar ∈ C)
    (hmax : ∀ x ∈ C, g x / h x ≤ g xstar / h xstar) :
    let lamStar := sSup ((fun x ↦ g x / h x) '' C)
    sSup ((fun x ↦ g x - lamStar * h x) '' C) = 0 := by
  intro lamStar
  have hlam : lamStar = g xstar / h xstar := sSup_image_eq_of_isMax hxstar hmax
  have hle0 : ∀ x ∈ C, g x - lamStar * h x ≤ 0 := by
    intro x hx
    have h1 := (div_le_iff₀ (hpos x hx)).mp (hlam ▸ hmax x hx)
    linarith
  have heq0 : g xstar - lamStar * h xstar = 0 := by
    rw [hlam, div_mul_cancel₀ _ (ne_of_gt (hpos xstar hxstar)), sub_self]
  rw [sSup_image_eq_of_isMax hxstar (fun x hx ↦ (hle0 x hx).trans heq0.symm.le), heq0]

/-- **Proposition `app:rs:fracProg:opt:cond` (`main.tex:987–1007`), part 2:**
`F(λ) ≥ 0 ↔ λ ≤ λ*` when the suprema defining `λ*` and `F(λ)` are attained on `C`. -/
theorem fracProg_eval_nonneg_iff {C : Set α} {g h : α → ℝ} {lam : ℝ} {xstar xlam : α}
    (hpos : ∀ x ∈ C, 0 < h x) (hxstar : xstar ∈ C)
    (hmax : ∀ x ∈ C, g x / h x ≤ g xstar / h xstar)
    (hxlam : xlam ∈ C) (hmaxLam : ∀ x ∈ C, g x - lam * h x ≤ g xlam - lam * h xlam) :
    let lamStar := sSup ((fun x ↦ g x / h x) '' C)
    0 ≤ sSup ((fun x ↦ g x - lam * h x) '' C) ↔ lam ≤ lamStar := by
  intro lamStar
  rw [sSup_image_eq_of_isMax hxlam hmaxLam, show lamStar = g xstar / h xstar from
    sSup_image_eq_of_isMax hxstar hmax]
  constructor
  · intro hnn
    have h1 : lam ≤ g xlam / h xlam := (le_div_iff₀ (hpos xlam hxlam)).mpr (by linarith)
    exact h1.trans (hmax xlam hxlam)
  · intro hle
    have h1 : 0 ≤ g xstar - lam * h xstar := by
      have := (le_div_iff₀ (hpos xstar hxstar)).mp hle
      linarith
    exact h1.trans (hmaxLam xstar hxstar)

/-- **Proposition `app:rs:fracProg:opt:cond` (`main.tex:987–1007`), strict version:**
`F(λ) > 0 ↔ λ < λ*` when the suprema defining `λ*` and `F(λ)` are attained on `C`. -/
theorem fracProg_eval_pos_iff {C : Set α} {g h : α → ℝ} {lam : ℝ} {xstar xlam : α}
    (hpos : ∀ x ∈ C, 0 < h x) (hxstar : xstar ∈ C)
    (hmax : ∀ x ∈ C, g x / h x ≤ g xstar / h xstar)
    (hxlam : xlam ∈ C) (hmaxLam : ∀ x ∈ C, g x - lam * h x ≤ g xlam - lam * h xlam) :
    let lamStar := sSup ((fun x ↦ g x / h x) '' C)
    0 < sSup ((fun x ↦ g x - lam * h x) '' C) ↔ lam < lamStar := by
  intro lamStar
  rw [sSup_image_eq_of_isMax hxlam hmaxLam, show lamStar = g xstar / h xstar from
    sSup_image_eq_of_isMax hxstar hmax]
  constructor
  · intro hgt
    have h1 : lam < g xlam / h xlam := (lt_div_iff₀ (hpos xlam hxlam)).mpr (by linarith)
    exact lt_of_lt_of_le h1 (hmax xlam hxlam)
  · intro hlt
    have h1 : 0 < g xstar - lam * h xstar := by
      have := (lt_div_iff₀ (hpos xstar hxstar)).mp hlt
      linarith
    exact lt_of_lt_of_le h1 (hmaxLam xstar hxstar)

/-- **Proposition `app:rs:fracProg:opt:cond` (`main.tex:987–1007`), uniqueness:**
`F(λ) = 0 ↔ λ = λ*`. -/
theorem fracProg_eval_eq_zero_iff {C : Set α} {g h : α → ℝ} {lam : ℝ} {xstar xlam : α}
    (hpos : ∀ x ∈ C, 0 < h x) (hxstar : xstar ∈ C)
    (hmax : ∀ x ∈ C, g x / h x ≤ g xstar / h xstar)
    (hxlam : xlam ∈ C) (hmaxLam : ∀ x ∈ C, g x - lam * h x ≤ g xlam - lam * h xlam) :
    let lamStar := sSup ((fun x ↦ g x / h x) '' C)
    sSup ((fun x ↦ g x - lam * h x) '' C) = 0 ↔ lam = lamStar := by
  intro lamStar
  have hge := fracProg_eval_nonneg_iff hpos hxstar hmax hxlam hmaxLam
  have hgt := fracProg_eval_pos_iff hpos hxstar hmax hxlam hmaxLam
  constructor
  · intro h0
    have hle : lam ≤ lamStar := hge.mp (le_of_eq h0.symm)
    have hnotlt : ¬lam < lamStar := mt hgt.mpr (by linarith)
    linarith
  · intro heq
    subst heq
    exact fracProg_eval_opt_eq_zero hpos hxstar hmax

end FractionalProgramming

section BinarySearchFunctional

variable {S A : Type*}

/-- The uncentered binary-search matrix action
`(C^π_λ b)(s) = γ ((d^π ⬝ᵥ b^π) v^π_R(s) - λ v^π_b(s))` (`main.tex:1265–1266`). -/
noncomputable def rpeMatrix [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    (lam : ℝ) (b : S → A → ℝ) : S → ℝ :=
  fun s ↦ γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * valueFn Phat R π γ s -
    lam * valueFn Phat b π γ s)

/-- Pointwise evaluation of `rpeMatrix`. -/
theorem rpeMatrix_apply [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    (lam : ℝ) (b : S → A → ℝ) (s : S) :
    rpeMatrix Phat R π γ μ lam b s =
      γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * valueFn Phat R π γ s -
        lam * valueFn Phat b π γ s) := by
  rfl

/-- The centered binary-search operator `E^π_λ b = (I - (1/|S|) 1 1ᵀ) C^π_λ b`
(`main.tex:449, 1250`). -/
noncomputable def rpeCenteredMatrix [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    (lam : ℝ) (b : S → A → ℝ) : S → ℝ :=
  centeringMatrix S *ᵥ rpeMatrix Phat R π γ μ lam b

/-- The repaired general-`p` binary-search functional
`F_true(λ) = sup_{b ∈ B_p(β)} σ_q(C^π_λ b)` (exact for all `1 ≤ p ≤ ∞`). -/
noncomputable def rpeFixedPointFn [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (p q : ℝ≥0∞) (β : ℝ) (R : S → A → ℝ) (π : S → A → ℝ)
    (γ : ℝ) (μ : S → ℝ) (lam : ℝ) : ℝ :=
  sSup ((fun b ↦ gstd q (rpeMatrix Phat R π γ μ lam b)) '' radiusBallSet p β)

/-- The paper's literal centered-norm binary-search functional
`F(λ) = sup_{b ∈ B_p(β)} ‖E^π_λ b‖_q` (`main.tex:446, 1250`), which coincides with
`rpeFixedPointFn` for `p = q = 2` but not in general for `p ≠ 2`. -/
noncomputable def rpeLiteralFn [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (p q : ℝ≥0∞) (β : ℝ) (R : S → A → ℝ) (π : S → A → ℝ)
    (γ : ℝ) (μ : S → ℝ) (lam : ℝ) : ℝ :=
  sSup ((fun b ↦ lpNorm q (rpeCenteredMatrix Phat R π γ μ lam b)) '' radiusBallSet p β)

/-- Exact equivalence `F_true(λ) = F(λ)` for `p = q = 2` (`main.tex:446, 1261–1262`). -/
theorem rpeFixedPointFn_two_eq_literal [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (β : ℝ) (R : S → A → ℝ) (π : S → A → ℝ)
    (γ : ℝ) (μ : S → ℝ) (lam : ℝ) :
    rpeFixedPointFn Phat 2 2 β R π γ μ lam = rpeLiteralFn Phat 2 2 β R π γ μ lam := by
  unfold rpeFixedPointFn rpeLiteralFn rpeCenteredMatrix
  congr 1
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
  rw [gstd_two_eq_lpNorm_centering]

/-- Algebraic identity connecting `k ⬝ᵥ rpeMatrix Phat R π γ μ lam b - lam` to the fractional
programming numerator `γ ⟨d^π, b^π⟩ ⟨k, v^π_R⟩ - lam (1 + γ ⟨k, v^π_b⟩)`. -/
theorem dotProduct_rpeMatrix_sub [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    (lam : ℝ) (b : S → A → ℝ) (k : S → ℝ) :
    k ⬝ᵥ rpeMatrix Phat R π γ μ lam b - lam =
      γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * (k ⬝ᵥ valueFn Phat R π γ)) -
        lam * (1 + γ * (k ⬝ᵥ valueFn Phat b π γ)) := by
  have h1 : ∑ s, k s * (γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * valueFn Phat R π γ s)) =
      γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * (k ⬝ᵥ valueFn Phat R π γ)) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 : ∑ s, k s * (γ * (lam * valueFn Phat b π γ s)) =
      lam * (γ * (k ⬝ᵥ valueFn Phat b π γ)) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have h0 : k ⬝ᵥ rpeMatrix Phat R π γ μ lam b =
      (∑ s, k s * (γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * valueFn Phat R π γ s))) -
        ∑ s, k s * (γ * (lam * valueFn Phat b π γ s)) := by
    simp only [dotProduct, rpeMatrix_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h0, h1, h2]
  ring

/-- The robust evaluation penalty `λ* = J^π - J^π_{U_p(β)}`. -/
noncomputable def rpePenalty [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (p : ℝ≥0∞) (β : ℝ) (R : S → A → ℝ) (π : S → A → ℝ)
    (γ : ℝ) (μ : S → ℝ) : ℝ :=
  returnVal Phat R π γ μ - robustReturn (nonRectSet Phat p β) R π γ μ

/-- Direct identity `J^π_{U_p(β)} = J^π - λ*` (`main.tex:452`). -/
theorem robustReturn_eq_sub_rpePenalty [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (p : ℝ≥0∞) (β : ℝ) (R : S → A → ℝ) (π : S → A → ℝ)
    (γ : ℝ) (μ : S → ℝ) :
    robustReturn (nonRectSet Phat p β) R π γ μ =
      returnVal Phat R π γ μ - rpePenalty Phat p β R π γ μ := by
  unfold rpePenalty
  ring

/-- Helper: `rpeFixedPointFn ... lam - lam` equals the fractional programming supremum over
`B_p(β) × K_p`. -/
private theorem rpeFixedPointFn_sub_eq_sSup [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ} (hβ : 0 ≤ β)
    (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) (lam : ℝ) :
    rpeFixedPointFn Phat p q β R π γ μ lam - lam =
      sSup ((fun bk : (S → A → ℝ) × (S → ℝ) ↦
        γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π bk.1) * (bk.2 ⬝ᵥ valueFn Phat R π γ)) -
          lam * (1 + γ * (bk.2 ⬝ᵥ valueFn Phat bk.1 π γ))) ''
        (radiusBallSet p β ×ˢ pertDirSet p)) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  let f : (S → A → ℝ) × (S → ℝ) → ℝ := fun bk ↦
    bk.2 ⬝ᵥ rpeMatrix Phat R π γ μ lam bk.1
  have hcont_f : Continuous f := by
    have hEq : f = fun bk ↦ ∑ s, bk.2 s * (γ *
        ((∑ t, occMeasure Phat π γ μ t * ∑ a, π t a * bk.1 t a) * valueFn Phat R π γ s -
          lam * ∑ t, occupancyMatrix Phat π γ s t * ∑ a, π t a * bk.1 t a)) := by
      funext ⟨b, k⟩
      simp only [f, dotProduct, rpeMatrix_apply, policyAvg_apply, valueFn_eq_mulVec (R := b),
        Matrix.mulVec]
    rw [hEq]; fun_prop
  have hcomp : IsCompact (radiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet (S := S) p) :=
    (isCompact_radiusBallSet p β).prod (isCompact_pertDirSet p)
  have hne : (radiusBallSet (S := S) (A := A) p β ×ˢ pertDirSet (S := S) p).Nonempty :=
    (nonempty_radiusBallSet hβ).prod (nonempty_pertDirSet (S := S) p)
  obtain ⟨⟨b₀, k₀⟩, _, hmax_f⟩ := hcomp.exists_isMaxOn hne hcont_f.continuousOn
  have hsup_eq : rpeFixedPointFn Phat p q β R π γ μ lam =
      sSup (f '' (radiusBallSet p β ×ˢ pertDirSet p)) := by
    unfold rpeFixedPointFn
    have hBddProd : BddAbove (f '' (radiusBallSet p β ×ˢ pertDirSet p)) :=
      ⟨f (b₀, k₀), by rintro _ ⟨bk, hbk, rfl⟩; exact hmax_f hbk⟩
    have hBddOuter : BddAbove ((fun b ↦ gstd q (rpeMatrix Phat R π γ μ lam b)) ''
        radiusBallSet p β) := by
      refine ⟨f (b₀, k₀), ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨k, hk, hkeq⟩ := gstd_exists_dual_maximizer hpq (rpeMatrix Phat R π γ μ lam b)
      dsimp only
      rw [← hkeq]
      exact hmax_f (a := (b, k)) ⟨hb, hk⟩
    apply le_antisymm
    · refine csSup_le ((nonempty_radiusBallSet hβ).image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨k, hk, hkeq⟩ := gstd_exists_dual_maximizer hpq (rpeMatrix Phat R π γ μ lam b)
      dsimp only
      rw [← hkeq]
      exact le_csSup hBddProd ⟨(b, k), ⟨hb, hk⟩, rfl⟩
    · refine csSup_le (hne.image f) ?_
      rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩
      exact (dotProduct_le_gstd_of_mem_pertDirSet hpq hk _).trans
        (le_csSup hBddOuter ⟨b, hb, rfl⟩)
  rw [hsup_eq]
  have hshift :
      ((fun bk : (S → A → ℝ) × (S → ℝ) ↦
          γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π bk.1) * (bk.2 ⬝ᵥ valueFn Phat R π γ)) -
            lam * (1 + γ * (bk.2 ⬝ᵥ valueFn Phat bk.1 π γ))) ''
        (radiusBallSet p β ×ˢ pertDirSet p)) =
      (fun x ↦ x + (-lam)) '' (f '' (radiusBallSet p β ×ˢ pertDirSet p)) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨⟨b, k⟩, hbk, rfl⟩
      refine ⟨f (b, k), ⟨(b, k), hbk, rfl⟩, ?_⟩
      have hd := dotProduct_rpeMatrix_sub Phat R π γ μ lam b k
      dsimp only [f]
      linarith
    · rintro ⟨_, ⟨⟨b, k⟩, hbk, rfl⟩, rfl⟩
      refine ⟨(b, k), hbk, ?_⟩
      have hd := dotProduct_rpeMatrix_sub Phat R π γ μ lam b k
      dsimp only [f]
      linarith
  rw [hshift, sub_eq_add_neg]
  have hbdd_f : BddAbove (f '' (radiusBallSet p β ×ˢ pertDirSet p)) :=
    ⟨f (b₀, k₀), by rintro _ ⟨bk, hbk, rfl⟩; exact hmax_f hbk⟩
  have hne_f : (f '' (radiusBallSet p β ×ˢ pertDirSet p)).Nonempty := hne.image f
  apply le_antisymm
  · have : sSup (f '' (radiusBallSet p β ×ˢ pertDirSet p)) ≤
        sSup ((fun x ↦ x + -lam) '' (f '' (radiusBallSet p β ×ˢ pertDirSet p))) + lam := by
      refine csSup_le hne_f ?_
      rintro x hx
      have hbdd2 : BddAbove ((fun x ↦ x + -lam) '' (f '' (radiusBallSet p β ×ˢ pertDirSet p))) := by
        obtain ⟨M, hM⟩ := hbdd_f
        refine ⟨M + -lam, ?_⟩
        rintro _ ⟨z, hz, rfl⟩; linarith [hM hz]
      have hle := le_csSup hbdd2 ⟨x, hx, rfl⟩
      linarith
    linarith
  · refine csSup_le (hne_f.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle := le_csSup hbdd_f hx
    linarith

/-- Helper expressing `rpePenalty` as the fractional programming supremum over `B_p(β) × K_p`. -/
private theorem rpePenalty_eq_fracSup [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    rpePenalty Phat p β R π γ μ =
      sSup ((fun bk : (S → A → ℝ) × (S → ℝ) ↦
        (γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π bk.1) * (bk.2 ⬝ᵥ valueFn Phat R π γ))) /
          (1 + γ * (bk.2 ⬝ᵥ valueFn Phat bk.1 π γ))) ''
        (radiusBallSet p β ×ˢ pertDirSet p)) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  unfold rpePenalty
  rw [robustReturn_nonRectSet_dual hpq hPhat hβ hValid R hπ hμ hγ0 hγ1, sub_sub_cancel]
  have hEq :
      ((fun bk : (S → A → ℝ) × (S → ℝ) ↦
          (γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π bk.1) * (bk.2 ⬝ᵥ valueFn Phat R π γ))) /
            (1 + γ * (bk.2 ⬝ᵥ valueFn Phat bk.1 π γ))) ''
        (radiusBallSet p β ×ˢ pertDirSet p)) =
      γ • ((fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) ''
        (radiusBallSet p β ×ˢ pertDirSet p)) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, dualPenalty_eq, mul_div_assoc]
    exact ⟨fun ⟨bk, hbk, hy⟩ ↦ ⟨_, ⟨bk, hbk, rfl⟩, hy⟩,
      fun ⟨_, ⟨bk, hbk, rfl⟩, hy⟩ ↦ ⟨bk, hbk, hy⟩⟩
  rw [hEq, Real.sSup_smul_of_nonneg hγ0, smul_eq_mul]

/-- **Lemma `main:rs:RPE:binSearch` / `app:rs:RPE:binSearch` (repaired for all `1 ≤ p ≤ ∞` and
correct bisection direction, `main.tex:450–457, 1247–1268`):**
`F_true(λ) > λ ↔ λ < λ*`, `F_true(λ) ≥ λ ↔ λ ≤ λ*`, and `F_true(λ) = λ ↔ λ = λ*` where
`λ* = J^π - J^π_{U_p(β)}`. -/
theorem rpeFixedPointFn_bisection_props [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (lam : ℝ) :
    let lamStar := rpePenalty Phat p β R π γ μ
    let F := rpeFixedPointFn Phat p q β R π γ μ
    (F lam > lam ↔ lam < lamStar) ∧
    (F lam ≥ lam ↔ lam ≤ lamStar) ∧
    (F lam = lam ↔ lam = lamStar) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro lamStar F
  let C : Set ((S → A → ℝ) × (S → ℝ)) := radiusBallSet p β ×ˢ pertDirSet p
  let g : (S → A → ℝ) × (S → ℝ) → ℝ := fun bk ↦
    γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π bk.1) * (bk.2 ⬝ᵥ valueFn Phat R π γ))
  let h : (S → A → ℝ) × (S → ℝ) → ℝ := fun bk ↦ 1 + γ * (bk.2 ⬝ᵥ valueFn Phat bk.1 π γ)
  have hpos : ∀ x ∈ C, 0 < h x := fun ⟨b, k⟩ ⟨hb, hk⟩ ↦
    denom_pos_of_nonRect hPhat hb hValid hk hπ hγ0 hγ1
  have hcomp : IsCompact C := (isCompact_radiusBallSet p β).prod (isCompact_pertDirSet p)
  have hne : C.Nonempty := (nonempty_radiusBallSet hβ).prod (nonempty_pertDirSet (S := S) p)
  have hcont_g : Continuous g := by
    have hEq : g = fun bk ↦ γ * ((∑ s, occMeasure Phat π γ μ s * ∑ a, π s a * bk.1 s a) *
        ∑ s, bk.2 s * valueFn Phat R π γ s) := by
      funext ⟨b, k⟩; simp only [g, dotProduct, policyAvg_apply]
    rw [hEq]; fun_prop
  have hcont_h : Continuous h := by
    have hEq : h = fun bk ↦ 1 + γ * ∑ s, bk.2 s *
        ∑ t, occupancyMatrix Phat π γ s t * ∑ a, π t a * bk.1 t a := by
      funext ⟨b, k⟩; simp only [h, dotProduct, valueFn_eq_mulVec (R := b), Matrix.mulVec,
        policyAvg_apply]
    rw [hEq]; fun_prop
  have hcont_rat : ContinuousOn (fun x ↦ g x / h x) C :=
    hcont_g.continuousOn.div hcont_h.continuousOn fun x hx ↦ ne_of_gt (hpos x hx)
  obtain ⟨xstar, hxstar, hmax⟩ := hcomp.exists_isMaxOn hne hcont_rat
  have hcont_lin : ContinuousOn (fun x ↦ g x - lam * h x) C :=
    (hcont_g.sub (continuous_const.mul hcont_h)).continuousOn
  obtain ⟨xlam, hxlam, hmaxLam⟩ := hcomp.exists_isMaxOn hne hcont_lin
  have hlam_eq : lamStar = sSup ((fun x ↦ g x / h x) '' C) :=
    rpePenalty_eq_fracSup hpq hPhat hβ hValid R hπ hμ hγ0 hγ1
  have hF_eq : F lam - lam = sSup ((fun x ↦ g x - lam * h x) '' C) :=
    rpeFixedPointFn_sub_eq_sSup hpq hβ R π γ μ lam
  have hpos_iff := fracProg_eval_pos_iff hpos hxstar (fun x hx ↦ hmax hx) hxlam
    (fun x hx ↦ hmaxLam hx)
  have hnn_iff := fracProg_eval_nonneg_iff hpos hxstar (fun x hx ↦ hmax hx) hxlam
    (fun x hx ↦ hmaxLam hx)
  have hzero_iff := fracProg_eval_eq_zero_iff hpos hxstar (fun x hx ↦ hmax hx) hxlam
    (fun x hx ↦ hmaxLam hx)
  rw [← hlam_eq, ← hF_eq] at hpos_iff hnn_iff hzero_iff
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro hyp
    · exact hpos_iff.mp (by linarith)
    · linarith [hpos_iff.mpr hyp]
  · constructor <;> intro hyp
    · exact hnn_iff.mp (by linarith)
    · linarith [hnn_iff.mpr hyp]
  · constructor <;> intro hyp
    · exact hzero_iff.mp (by linarith)
    · linarith [hzero_iff.mpr hyp]

/-- Fixed-point characterization of the robust penalty: `F_true(λ*) = λ*`. -/
theorem rpeFixedPointFn_fixedPoint [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    rpeFixedPointFn Phat p q β R π γ μ (rpePenalty Phat p β R π γ μ) =
      rpePenalty Phat p β R π γ μ :=
  (rpeFixedPointFn_bisection_props hpq hPhat hβ hValid R hπ hμ hγ0 hγ1
    (rpePenalty Phat p β R π γ μ)).2.2.mpr rfl

/-- Bisection criterion: `F_true(λ) > λ ↔ λ < λ*`. -/
theorem rpeFixedPointFn_gt_iff [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (lam : ℝ) :
    rpeFixedPointFn Phat p q β R π γ μ lam > lam ↔ lam < rpePenalty Phat p β R π γ μ :=
  (rpeFixedPointFn_bisection_props hpq hPhat hβ hValid R hπ hμ hγ0 hγ1 lam).1

/-- **Counterexample to the flipped inequality in Lemma `main:rs:RPE:binSearch` /
`app:rs:RPE:binSearch` (`main.tex:455, 1249`):**
Even at `p = q = 2` (where `F = F_true`), there is a valid 2-state MDP with `0 < λ*` where
`F(0) > 0` despite `0 < λ*`, refuting the literal claim `F(λ) > λ ↔ λ > λ*`. -/
theorem binSearch_flipped_ineq_counterexample :
    ∃ (Phat : Fin 2 → Fin 1 → Fin 2 → ℝ) (R : Fin 2 → Fin 1 → ℝ) (π : Fin 2 → Fin 1 → ℝ)
      (μ : Fin 2 → ℝ),
      IsTransitionKernel Phat ∧ IsPolicy π ∧ IsProbDist μ ∧
      ValidUncertaintySet (nonRectSet Phat 2 (1 / 10)) ∧
      let lamStar := rpePenalty Phat 2 (1 / 10) R π (1 / 2) μ
      let F := rpeLiteralFn Phat 2 2 (1 / 10) R π (1 / 2) μ
      0 < lamStar ∧ F 0 > 0 ∧ ¬(F 0 > 0 ↔ (0 : ℝ) > lamStar) := by
  obtain ⟨Phat, R, π, μ, hPhat, hπ, hμ, hValid, hrob_lt, _⟩ := dual_literal_min_counterexample
  have h22 : (2 : ℝ≥0∞).HolderConjugate 2 :=
    ⟨by
      rw [← two_mul, inv_one]
      exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)⟩
  refine ⟨Phat, R, π, μ, hPhat, hπ, hμ, hValid, ?_⟩
  dsimp only
  have hpos : 0 < rpePenalty Phat 2 (1 / 10) R π (1 / 2) μ := by
    unfold rpePenalty; linarith
  have hgt : rpeLiteralFn Phat 2 2 (1 / 10) R π (1 / 2) μ 0 > 0 := by
    rw [← rpeFixedPointFn_two_eq_literal]
    exact (rpeFixedPointFn_gt_iff h22 hPhat.hasUnitRowSums (by norm_num) hValid R hπ hμ
      (by norm_num) (by norm_num) 0).mpr hpos
  refine ⟨hpos, hgt, ?_⟩
  intro hiff
  have hlt : (0 : ℝ) > rpePenalty Phat 2 (1 / 10) R π (1 / 2) μ := hiff.mp hgt
  linarith

/-- **Counterexample to the literal centered-norm fixed point for `p ≠ 2`
(`main.tex:446–456, 1247–1268`):**
On a valid 3-state, 1-action discounted MDP with `p = 1, q = ∞`, uniform nominal kernel
`Phat = 1/3`, `R = (1, 0, 0)`, `π = 1`, `μ = (1/3, 1/3, 1/3)`, `γ = 1/2`, `β = 1/10`,
the true robust penalty satisfies `λ* ≤ 2/117 < 1/45 ≤ F(λ*)`, so `λ*` is NOT a fixed point of
the centered-norm functional `F(λ) = sup_{b ∈ B_1(β)} ‖E^π_λ b‖_∞`. -/
theorem binSearch_literal_p_ne_two_counterexample :
    ∃ (Phat : Fin 3 → Fin 1 → Fin 3 → ℝ) (R : Fin 3 → Fin 1 → ℝ) (π : Fin 3 → Fin 1 → ℝ)
      (μ : Fin 3 → ℝ),
      IsTransitionKernel Phat ∧ IsPolicy π ∧ IsProbDist μ ∧
      ValidUncertaintySet (nonRectSet Phat 1 (1 / 10)) ∧
      rpePenalty Phat 1 (1 / 10) R π (1 / 2) μ <
        rpeLiteralFn Phat 1 ∞ (1 / 10) R π (1 / 2) μ
          (rpePenalty Phat 1 (1 / 10) R π (1 / 2) μ) := by
  let Phat : Fin 3 → Fin 1 → Fin 3 → ℝ := fun _ _ _ ↦ 1 / 3
  let R : Fin 3 → Fin 1 → ℝ := fun s _ ↦ if s = 0 then 1 else 0
  let π : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hPhat : IsTransitionKernel Phat := by
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [Phat], by simp [Phat]⟩
  have hπ : IsPolicy π := by
    rw [isPolicy_iff]; intro s; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [π], by simp [π]⟩
  have hμ : IsProbDist μ := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [μ], by simp [μ]⟩
  have hValid : ValidUncertaintySet (nonRectSet Phat 1 (1 / 10)) := by
    rw [validUncertaintySet_iff]; intro P hP
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    refine ⟨fun s' ↦ ?_, hasUnitRowSums_iff.mp (mem_nonRectSet.mp hP).1 s a⟩
    have hle : |P s a s' - Phat s a s'| ≤ 1 / 10 :=
      (abs_le_lpNorm (p := 1) (fun sas' : (Fin 3 × Fin 1) × Fin 3 ↦
        P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) ((s, a), s')).trans
        (mem_nonRectSet.mp hP).2
    have h2 := neg_abs_le (P s a s' - Phat s a s')
    dsimp only [Phat] at hle h2
    linarith
  have h1top : (1 : ℝ≥0∞).HolderConjugate ∞ :=
    ⟨by simp⟩
  -- Exact nominal value function: v^π_R = ![4/3, 1/3, 1/3]
  have hvR : valueFn Phat R π (1 / 2) = ![4 / 3, 1 / 3, 1 / 3] := by
    symm
    refine valueFn_unique hPhat hπ R (by norm_num) (by norm_num) ?_
    ext s
    fin_cases s <;>
      simp [Phat, R, π, policyAvg_apply, Matrix.mulVec, dotProduct, policyKernel_apply,
        Fin.sum_univ_three] <;>
      norm_num
  -- Exact nominal occupation measure: d^π = ![2/3, 2/3, 2/3]
  have hd_eq : ∀ s : Fin 3, occMeasure Phat π (1 / 2) μ s = 2 / 3 := by
    have hvec : (fun _ : Fin 3 ↦ (2 / 3 : ℝ)) ᵥ* (1 - (1 / 2 : ℝ) • policyKernel Phat π) = μ := by
      ext s
      fin_cases s <;>
        simp [Matrix.vecMul, dotProduct, Phat, π, μ, policyKernel_apply, Fin.sum_univ_three] <;>
        norm_num
    have hmul := congr_arg (· ᵥ* occupancyMatrix Phat π (1 / 2)) hvec
    rw [Matrix.vecMul_vecMul, one_sub_mul_occupancyMatrix hPhat hπ (by norm_num) (by norm_num),
      Matrix.vecMul_one, ← occMeasure_eq_vecMul] at hmul
    intro s
    exact (congr_fun hmul s).symm
  -- Exact value function for any b: v^π_b(s) = b s 0 + (1/3) ∑ t, b t 0
  have hvb_formula : ∀ b : Fin 3 → Fin 1 → ℝ,
      valueFn Phat b π (1 / 2) = fun s ↦ b s 0 + (1 / 3) * ∑ t : Fin 3, b t 0 := by
    intro b
    symm
    refine valueFn_unique hPhat hπ b (by norm_num) (by norm_num) ?_
    ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, policyAvg_apply, Matrix.mulVec, dotProduct,
      policyKernel_apply, Phat, π, Fintype.sum_unique, Fin.default_eq_zero, one_mul,
      Fin.sum_univ_three]
    ring
  -- Step 1: Upper bound λ* ≤ 2/117
  have hlam_ub : rpePenalty Phat 1 (1 / 10) R π (1 / 2) μ ≤ 2 / 117 := by
    rw [rpePenalty_eq_fracSup h1top hPhat.hasUnitRowSums (by norm_num) hValid R hπ hμ
      (by norm_num) (by norm_num)]
    refine csSup_le (((nonempty_radiusBallSet (S := Fin 3) (A := Fin 1) (p := 1)
      (by norm_num)).prod (nonempty_pertDirSet (S := Fin 3) 1)).image _) ?_
    rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩
    have hb_nn : ∀ s a, 0 ≤ b s a := (mem_radiusBallSet.mp hb).1
    have hb_sum : ∑ s : Fin 3, b s 0 ≤ 1 / 10 := by
      have h1 := (mem_radiusBallSet.mp hb).2
      rw [lpNorm_one, Fintype.sum_prod_type] at h1
      simp only [Fintype.sum_unique, Fin.default_eq_zero] at h1
      have hEq : ∑ s : Fin 3, |b s 0| = ∑ s : Fin 3, b s 0 :=
        Finset.sum_congr rfl fun s _ ↦ abs_of_nonneg (hb_nn s 0)
      linarith
    have hdb_le : occMeasure Phat π (1 / 2) μ ⬝ᵥ policyAvg π b ≤ 1 / 15 := by
      simp only [dotProduct, hd_eq, policyAvg_apply, π, Fintype.sum_unique, Fin.default_eq_zero,
        one_mul, ← Finset.mul_sum]
      linarith
    have hdb_nn : 0 ≤ occMeasure Phat π (1 / 2) μ ⬝ᵥ policyAvg π b :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (by rw [hd_eq]; norm_num)
        (policyAvg_nonneg hπ hb_nn s)
    have hkvR_le : k ⬝ᵥ valueFn Phat R π (1 / 2) ≤ 1 / 2 := by
      have h1 := dotProduct_le_gstd_of_mem_pertDirSet h1top hk (valueFn Phat R π (1 / 2))
      have hg : gstd ∞ (valueFn Phat R π (1 / 2)) ≤ 1 / 2 := by
        refine (gstd_le (q := ∞) (valueFn Phat R π (1 / 2)) (5 / 6)).trans ?_
        rw [lpNorm_top, hvR]
        refine ciSup_le fun s ↦ ?_
        fin_cases s <;> simp <;> norm_num
      exact h1.trans hg
    have hkvb_lb : -(1 / 20 : ℝ) ≤ k ⬝ᵥ valueFn Phat b π (1 / 2) := by
      have hneg_k : -k ∈ pertDirSet 1 := by
        rw [mem_pertDirSet] at hk ⊢
        exact ⟨by rw [lpNorm_neg]; exact hk.1, by simp [hk.2]⟩
      have h1 := dotProduct_le_gstd_of_mem_pertDirSet h1top hneg_k (valueFn Phat b π (1 / 2))
      rw [neg_dotProduct] at h1
      have hg : gstd ∞ (valueFn Phat b π (1 / 2)) ≤ 1 / 20 := by
        refine (gstd_le (q := ∞) (valueFn Phat b π (1 / 2))
          (1 / 20 + (1 / 3) * ∑ t : Fin 3, b t 0)).trans ?_
        rw [lpNorm_top]
        refine ciSup_le fun s ↦ ?_
        rw [hvb_formula b]
        have hbs_le : b s 0 ≤ 1 / 10 :=
          (Finset.single_le_sum (f := fun t : Fin 3 ↦ b t 0) (fun t _ ↦ hb_nn t 0)
            (Finset.mem_univ s)).trans hb_sum
        have hbs_nn : 0 ≤ b s 0 := hb_nn s 0
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hden_lb : (39 / 40 : ℝ) ≤ 1 + (1 / 2) * (k ⬝ᵥ valueFn Phat b π (1 / 2)) := by linarith
    have hden_pos : 0 < 1 + (1 / 2) * (k ⬝ᵥ valueFn Phat b π (1 / 2)) := by linarith
    rw [div_le_iff₀ hden_pos]
    have hnum_le : (1 / 2 : ℝ) * ((occMeasure Phat π (1 / 2) μ ⬝ᵥ policyAvg π b) *
        (k ⬝ᵥ valueFn Phat R π (1 / 2))) ≤ 1 / 60 := by
      by_cases hkv : 0 ≤ k ⬝ᵥ valueFn Phat R π (1 / 2)
      · nlinarith
      · nlinarith
    linarith
  -- Step 2: Lower bound rpeLiteralFn ... lam ≥ 1/45 for EVERY lam (using constant b_c = 1/30)
  have hF_lb : ∀ lam : ℝ, (1 / 45 : ℝ) ≤ rpeLiteralFn Phat 1 ∞ (1 / 10) R π (1 / 2) μ lam := by
    intro lam
    let bc : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1 / 30
    have hbc_mem : bc ∈ radiusBallSet 1 (1 / 10) := by
      rw [mem_radiusBallSet]
      refine ⟨fun _ _ ↦ by norm_num [bc], ?_⟩
      rw [lpNorm_one, Fintype.sum_prod_type]
      simp [bc]
      norm_num
    have hval_bc : lpNorm ∞ (rpeCenteredMatrix Phat R π (1 / 2) μ lam bc) = 1 / 45 := by
      have hcoord : rpeCenteredMatrix Phat R π (1 / 2) μ lam bc =
          ![1 / 45, -(1 / 90), -(1 / 90)] := by
        ext s
        unfold rpeCenteredMatrix
        rw [centeringMatrix_mulVec_apply]
        have hdbc : occMeasure Phat π (1 / 2) μ ⬝ᵥ policyAvg π bc = 1 / 15 := by
          simp only [dotProduct, hd_eq, policyAvg_apply, π, bc, Fintype.sum_unique,
            Fin.sum_univ_three]
          norm_num
        have hvbc : ∀ t : Fin 3, valueFn Phat bc π (1 / 2) t = 1 / 15 := by
          intro t
          rw [hvb_formula bc]
          simp only [bc, Fin.sum_univ_three]
          norm_num
        simp only [rpeMatrix_apply, Fin.sum_univ_three, hdbc, hvbc, hvR]
        fin_cases s <;> simp <;> ring
      rw [hcoord, lpNorm_top]
      apply le_antisymm
      · refine ciSup_le fun s ↦ ?_
        fin_cases s <;> simp <;> norm_num
      · have h0 := le_ciSup (Set.finite_range
          (fun s : Fin 3 ↦ |(![(1 / 45 : ℝ), -(1 / 90), -(1 / 90)] : Fin 3 → ℝ) s|)).bddAbove 0
        simpa using h0
    have hcont : Continuous (fun b : Fin 3 → Fin 1 → ℝ ↦
        lpNorm ∞ (rpeCenteredMatrix Phat R π (1 / 2) μ lam b)) := by
      have hEq : (fun b : Fin 3 → Fin 1 → ℝ ↦
            lpNorm ∞ (rpeCenteredMatrix Phat R π (1 / 2) μ lam b)) =
          fun b ↦ lpNorm ∞ (fun s ↦
            rpeMatrix Phat R π (1 / 2) μ lam b s -
              (∑ t : Fin 3, rpeMatrix Phat R π (1 / 2) μ lam b t) / 3) := by
        funext b; congr 1; ext s
        unfold rpeCenteredMatrix
        rw [centeringMatrix_mulVec_apply]
        simp
      rw [hEq]
      have hrpe_cont : ∀ s : Fin 3, Continuous (fun b : Fin 3 → Fin 1 → ℝ ↦
          rpeMatrix Phat R π (1 / 2) μ lam b s) := by
        intro s
        have hEq2 : (fun b : Fin 3 → Fin 1 → ℝ ↦ rpeMatrix Phat R π (1 / 2) μ lam b s) =
            fun b ↦ (1 / 2) * ((∑ t, occMeasure Phat π (1 / 2) μ t * ∑ a, π t a * b t a) *
              valueFn Phat R π (1 / 2) s -
              lam * ∑ t, occupancyMatrix Phat π (1 / 2) s t * ∑ a, π t a * b t a) := by
          funext b
          simp only [rpeMatrix_apply, dotProduct, policyAvg_apply, valueFn_eq_mulVec (R := b),
            Matrix.mulVec]
        rw [hEq2]; fun_prop
      exact (continuous_lpNorm ∞).comp (continuous_pi fun s ↦ by fun_prop)
    have hbdd : BddAbove ((fun b ↦ lpNorm ∞ (rpeCenteredMatrix Phat R π (1 / 2) μ lam b)) ''
        radiusBallSet 1 (1 / 10)) :=
      ((isCompact_radiusBallSet 1 (1 / 10)).image hcont).bddAbove
    unfold rpeLiteralFn
    rw [← hval_bc]
    exact le_csSup hbdd ⟨bc, hbc_mem, rfl⟩
  refine ⟨Phat, R, π, μ, hPhat, hπ, hμ, hValid, ?_⟩
  have h1 := hF_lb (rpePenalty Phat 1 (1 / 10) R π (1 / 2) μ)
  linarith

end BinarySearchFunctional

section AlgorithmOne

variable {S A : Type*}

/-- One bisection step of Algorithm 1 (`alg:RPE`, `main.tex:459–471`):
sets `lo := mid` if `F mid > mid`, else `hi := mid`. -/
noncomputable def bisectionStep (F : ℝ → ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (I.1 + I.2) / 2
  if F mid > mid then (mid, I.2) else (I.1, mid)

/-- The bracket `[λ_l, λ_u]` after `n` bisection steps of Algorithm 1 starting from `[lo, hi]`. -/
noncomputable def rpeBisectionInterval (F : ℝ → ℝ) (lo hi : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lo, hi)
  | n + 1 => bisectionStep F (rpeBisectionInterval F lo hi n)

/-- The `n`-th penalty iterate `λ_n = (λ_l + λ_u) / 2` of Algorithm 1 (`main.tex:466`). -/
noncomputable def rpeLambdaSeq (F : ℝ → ℝ) (lo hi : ℝ) (n : ℕ) : ℝ :=
  ((rpeBisectionInterval F lo hi n).1 + (rpeBisectionInterval F lo hi n).2) / 2

/-- The `n`-th robust return iterate `J_n = J^π - λ_n` of Algorithm 1 (`main.tex:468`). -/
noncomputable def rpeReturnSeq (J0 : ℝ) (F : ℝ → ℝ) (lo hi : ℝ) (n : ℕ) : ℝ :=
  J0 - rpeLambdaSeq F lo hi n

/-- Invariant of Algorithm 1: if `lo ≤ λ* ≤ hi` and `∀ lam, F lam > lam ↔ lam < λ*`, then every
bracket contains `λ*`. -/
theorem rpeBisectionInterval_mem {F : ℝ → ℝ} {lo hi lamStar : ℝ}
    (hlo : lo ≤ lamStar) (hhi : lamStar ≤ hi)
    (hbis : ∀ lam, F lam > lam ↔ lam < lamStar) (n : ℕ) :
    (rpeBisectionInterval F lo hi n).1 ≤ lamStar ∧
      lamStar ≤ (rpeBisectionInterval F lo hi n).2 := by
  induction n with
  | zero => exact ⟨hlo, hhi⟩
  | succ k ih =>
    simp only [rpeBisectionInterval, bisectionStep]
    split_ifs with h
    · exact ⟨le_of_lt ((hbis _).mp h), ih.2⟩
    · have hge : lamStar ≤ ((rpeBisectionInterval F lo hi k).1 +
          (rpeBisectionInterval F lo hi k).2) / 2 := by
        by_contra hlt
        push Not at hlt
        exact h ((hbis _).mpr hlt)
      exact ⟨ih.1, hge⟩

/-- Exact halving of the bracket width in Algorithm 1: `λ_u - λ_l = (hi - lo) / 2^n`. -/
theorem rpeBisectionInterval_width (F : ℝ → ℝ) (lo hi : ℝ) (n : ℕ) :
    (rpeBisectionInterval F lo hi n).2 - (rpeBisectionInterval F lo hi n).1 =
      (hi - lo) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [rpeBisectionInterval]
  | succ k ih =>
    simp only [rpeBisectionInterval, bisectionStep]
    split_ifs <;> simp only [] <;> rw [pow_succ, ← div_div] <;> linarith

/-- Midpoint error bound for Algorithm 1: `|λ_n - λ*| ≤ (hi - lo) / 2^(n + 1)`. -/
theorem abs_rpeLambdaSeq_sub_le {F : ℝ → ℝ} {lo hi lamStar : ℝ}
    (hlo : lo ≤ lamStar) (hhi : lamStar ≤ hi)
    (hbis : ∀ lam, F lam > lam ↔ lam < lamStar) (n : ℕ) :
    |rpeLambdaSeq F lo hi n - lamStar| ≤ (hi - lo) / (2 : ℝ) ^ (n + 1) := by
  have ⟨h1, h2⟩ := rpeBisectionInterval_mem hlo hhi hbis n
  have hw := rpeBisectionInterval_width F lo hi n
  unfold rpeLambdaSeq
  rw [pow_succ, ← div_div, abs_le]
  constructor <;> linarith

/-- Bounds on the robust penalty `0 ≤ λ* ≤ (M - m) / (1 - γ)` for rewards `m ≤ R(s, a) ≤ M`. -/
theorem rpePenalty_bounds [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    {R : S → A → ℝ} {m M : ℝ} (hm : ∀ s a, m ≤ R s a) (hM : ∀ s a, R s a ≤ M)
    {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 ≤ rpePenalty Phat p β R π γ μ ∧
      rpePenalty Phat p β R π γ μ ≤ (M - m) / (1 - γ) := by
  have hPhat_mem : Phat ∈ nonRectSet Phat p β := self_mem_nonRectSet hPhat hβ
  have hPhat_ker : IsTransitionKernel Phat := validUncertaintySet_iff.mp hValid Phat hPhat_mem
  have hBdd : BddBelow ((fun P ↦ returnVal P R π γ μ) '' nonRectSet Phat p β) := by
    refine ⟨m / (1 - γ), ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (returnVal_bounds (validUncertaintySet_iff.mp hValid P hP) hπ hμ hm hM hγ0 hγ1).1
  have hrob_le : robustReturn (nonRectSet Phat p β) R π γ μ ≤ returnVal Phat R π γ μ := by
    rw [robustReturn_eq_sInf]
    exact csInf_le hBdd ⟨Phat, hPhat_mem, rfl⟩
  have hrob_ge : m / (1 - γ) ≤ robustReturn (nonRectSet Phat p β) R π γ μ := by
    rw [robustReturn_eq_sInf]
    refine le_csInf ⟨_, Phat, hPhat_mem, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (returnVal_bounds (validUncertaintySet_iff.mp hValid P hP) hπ hμ hm hM hγ0 hγ1).1
  have hnom_le : returnVal Phat R π γ μ ≤ M / (1 - γ) :=
    (returnVal_bounds hPhat_ker hπ hμ hm hM hγ0 hγ1).2
  unfold rpePenalty
  constructor
  · linarith
  · rw [sub_div]
    linarith

/-- **Algorithm 1 Linear Convergence Theorem (`main.tex:472–476`, general bounded rewards):**
For rewards `m ≤ R(s, a) ≤ M`, Algorithm 1 initialized with `[0, (M - m) / (1 - γ)]` converges
linearly: `|J_n - J^π_{U_p(β)}| ≤ ((M - m) / (1 - γ)) / 2^(n + 1)`. -/
theorem algRPE_linear_convergence [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    {R : S → A → ℝ} {m M : ℝ} (hm : ∀ s a, m ≤ R s a) (hM : ∀ s a, R s a ≤ M)
    {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    |rpeReturnSeq (returnVal Phat R π γ μ) (rpeFixedPointFn Phat p q β R π γ μ)
        0 ((M - m) / (1 - γ)) n -
      robustReturn (nonRectSet Phat p β) R π γ μ| ≤
      ((M - m) / (1 - γ)) / (2 : ℝ) ^ (n + 1) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have ⟨h0, hU⟩ := rpePenalty_bounds hPhat hβ hValid hm hM hπ hμ hγ0 hγ1
  have hbis := rpeFixedPointFn_gt_iff hpq hPhat hβ hValid R hπ hμ hγ0 hγ1
  have hlam := abs_rpeLambdaSeq_sub_le h0 hU hbis n
  rw [sub_zero] at hlam
  rw [robustReturn_eq_sub_rpePenalty Phat p β R π γ μ]
  unfold rpeReturnSeq
  have hdiff : returnVal Phat R π γ μ -
      rpeLambdaSeq (rpeFixedPointFn Phat p q β R π γ μ) 0 ((M - m) / (1 - γ)) n -
      (returnVal Phat R π γ μ - rpePenalty Phat p β R π γ μ) =
      -(rpeLambdaSeq (rpeFixedPointFn Phat p q β R π γ μ) 0 ((M - m) / (1 - γ)) n -
        rpePenalty Phat p β R π γ μ) := by ring
  rw [hdiff, abs_neg]
  exact hlam

/-- **Algorithm 1 Linear Convergence Theorem (`main.tex:472–476`, `[0, 1]`-bounded rewards as in
Section 2 & Algorithm 1 line 1):**
Initialized with `λ_l = 0`, `λ_u = 1 / (1 - γ)`, Algorithm 1 satisfies
`|J_n - J^π_{U_p(β)}| ≤ (1 / (1 - γ)) / 2^(n + 1)`. -/
theorem algRPE_linear_convergence_unit [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : 0 ≤ β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    {R : S → A → ℝ} (hR0 : ∀ s a, 0 ≤ R s a) (hR1 : ∀ s a, R s a ≤ 1)
    {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    |rpeReturnSeq (returnVal Phat R π γ μ) (rpeFixedPointFn Phat p q β R π γ μ)
        0 (1 / (1 - γ)) n -
      robustReturn (nonRectSet Phat p β) R π γ μ| ≤
      (1 / (1 - γ)) / (2 : ℝ) ^ (n + 1) := by
  simpa using algRPE_linear_convergence hpq hPhat hβ hValid hR0 hR1 hπ hμ hγ0 hγ1 n

end AlgorithmOne

end Papers.arxiv_2502_09432
