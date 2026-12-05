module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Villa-Morales, Manuel Ramírez-Aranda,
   "An Application of Fractional Calculus to Column Theory", arXiv:2507.00021 (v1),
   https://arxiv.org/abs/2507.00021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00021.CaputoPowerSeries

/-!
# Gamma-Ratio Monotonicity, Series Bracketing, and Root-Free Bounds

Formalizes Section 3 and Section 4.1 of José Villa-Morales and Manuel Ramírez-Aranda,
*An Application of Fractional Calculus to Column Theory* (`arXiv:2507.00021v1`):

1. **Monotonicity of Gamma ratios**: defines $f(n) = \frac{\Gamma(n + 1)}{\Gamma(n - \alpha)}$ and
   $g(n) = \frac{n}{n + 1} \frac{\Gamma(2n + 4)}{\Gamma(2n + 3 - \alpha)}$ for $\alpha \in (0, 1]$
   and proves strict monotonicity on $\{n \in \mathbb{N} \mid n \ge 1\}$ (for $g$, and for $f$ when
   $n > \alpha$).
2. **Smallest positive root predicate and Assumption A**: defines `IsSmallestPosRoot f r` and
   `AssumptionA α n₀ r₀` requiring $n_0$ even, $r_0$ to be the smallest positive root of
   $p_{n_0}$, and $\frac{\Gamma(2n_0 + 6)}{\Gamma(2n_0 + 5 - \alpha)} \ge r_0$.
3. **Alternating series and partial-sum comparison**: proves that under `AssumptionA α n₀ r₀`,
   $p_{n_0 + 2n + 1}(x) < p_\infty(x) < p_{n_0 + 2m}(x)$ for all $n, m \in \mathbb{N}$ and
   $x \in (0, r_0]$, that $m \mapsto p_{n_0 + 2m}(x)$ is strictly decreasing for positive even
   offsets while $n \mapsto p_{n_0 + 2n + 1}(x)$ is strictly increasing for positive odd offsets on
   $(0, r_0]$, and establishes the odd-truncation no-root criterion on $[0, r_{2n+1}]$.

## Main declarations

- `Papers.arxiv_2507_00021.gammaRatioF`, `Papers.arxiv_2507_00021.gammaRatioG`,
  `Papers.arxiv_2507_00021.gammaRatioF_strictMono`,
  `Papers.arxiv_2507_00021.gammaRatioG_strictMono`: Gamma-ratio sequences $f$ and $g$ and their
  strict monotonicity.
- `Papers.arxiv_2507_00021.IsSmallestPosRoot`,
  `Papers.arxiv_2507_00021.exists_isSmallestPosRoot_of_nonpos`: smallest positive root predicate
  and intermediate-value existence on $[0, b]$.
- `Papers.arxiv_2507_00021.AssumptionA`: structural hypothesis on an even-degree truncation
  $p_{n_0}$ and its smallest positive root $r_{n_0}$.
- `Papers.arxiv_2507_00021.approxPoly_odd_lt_limitSeries`,
  `Papers.arxiv_2507_00021.limitSeries_lt_approxPoly_even`: two-sided bracketing of $p_\infty$ by
  odd and even truncations on $(0, r_{n_0}]$.
- `Papers.arxiv_2507_00021.approxPoly_even_strictAnti`,
  `Papers.arxiv_2507_00021.approxPoly_odd_strictMono`: parity-separated monotonicity of
  $(p_{n_0 + k})_{k \ge 1}$ on $(0, r_{n_0}]$.
- `Papers.arxiv_2507_00021.no_root_limitSeries_of_odd_root_le`: analytical no-root criterion
  for $p_\infty$ on $[0, r_{2n+1}]$.

## Source correspondence

- `Vigas2_v2.tex` Section 3: `gammaRatioF`, `gammaRatioG`,
  `gammaRatioF_strictMono`, `gammaRatioG_strictMono`.
- `Vigas2_v2.tex` Section 3 (`Assumption A`):
  `IsSmallestPosRoot`, `AssumptionA`, `approxPoly_odd_lt_limitSeries`,
  `limitSeries_lt_approxPoly_even`, `approxPoly_even_strictAnti`, `approxPoly_odd_strictMono`.
- `Vigas2_v2.tex` Section 4.1 (eq. `\label{cplab}`): `no_root_limitSeries_of_odd_root_le`.

-/

@[expose] public section

namespace Papers.arxiv_2507_00021

open Filter Set
open scoped Topology

/-! ### Strict Monotonicity of the Gamma Ratios (`Lemma 3.2`) -/

/-- Gamma ratio $f(n) = \frac{\Gamma(n + 1)}{\Gamma(n - \alpha)}$ for $n \in \mathbb{N}$ and
$\alpha \in (0, 1]$. -/
noncomputable def gammaRatioF (α : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - α)

/-- Weighted Gamma ratio $g(n) = \frac{n}{n + 1} \frac{\Gamma(2n + 4)}{\Gamma(2n + 3 - \alpha)}$
for $n \in \mathbb{N}$ and $\alpha \in (0, 1]$. -/
noncomputable def gammaRatioG (α : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) + 1)) *
    (Real.Gamma (2 * (n : ℝ) + 4) / Real.Gamma (2 * (n : ℝ) + 3 - α))

/-- Definitional expansion of `gammaRatioG`. -/
theorem gammaRatioG_def (α : ℝ) (n : ℕ) :
    gammaRatioG α n =
      ((n : ℝ) / ((n : ℝ) + 1)) *
        (Real.Gamma (2 * (n : ℝ) + 4) / Real.Gamma (2 * (n : ℝ) + 3 - α)) :=
  rfl

/-- Positivity of `gammaRatioF α n` whenever $n > \alpha$. -/
theorem gammaRatioF_pos {α : ℝ} {n : ℕ} (hα : α < (n : ℝ)) : 0 < gammaRatioF α n := by
  unfold gammaRatioF
  have h1 : 0 < Real.Gamma ((n : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : 0 < Real.Gamma ((n : ℝ) - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
  exact div_pos h1 h2

/-- Step inequality $f(n) < f(n + 1)$ for $\alpha > 0$ and $n \in \mathbb{N}$ with
$n > \alpha$. -/
theorem gammaRatioF_lt_succ {α : ℝ} (hα0 : 0 < α) {n : ℕ}
    (hn : α < (n : ℝ)) : gammaRatioF α n < gammaRatioF α (n + 1) := by
  have hf_pos : 0 < gammaRatioF α n := gammaRatioF_pos hn
  have hna : 0 < (n : ℝ) - α := sub_pos.mpr hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG_num : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) =
      ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
    push_cast
    rw [show (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hn1]
  have hG_den : Real.Gamma (((n + 1 : ℕ) : ℝ) - α) =
      ((n : ℝ) - α) * Real.Gamma ((n : ℝ) - α) := by
    push_cast
    rw [show (n : ℝ) + 1 - α = ((n : ℝ) - α) + 1 by ring, Real.Gamma_add_one hna.ne']
  have hstep : gammaRatioF α (n + 1) = (((n : ℝ) + 1) / ((n : ℝ) - α)) * gammaRatioF α n := by
    unfold gammaRatioF
    rw [hG_num, hG_den]
    have hG_den_pos : 0 < Real.Gamma ((n : ℝ) - α) := Real.Gamma_pos_of_pos hna
    field_simp [hna.ne', hG_den_pos.ne']
  have hgt1 : 1 < ((n : ℝ) + 1) / ((n : ℝ) - α) := by
    rw [one_lt_div hna]
    linarith
  rw [hstep]
  nlinarith

/-- Strict monotonicity of $n \mapsto \frac{\Gamma(n + 1)}{\Gamma(n - \alpha)}$ on
$\{n \in \mathbb{N} \mid \alpha < n\}$ (in particular for all $n \ge 1$ when $0 < \alpha < 1$,
and all $n \ge 2$ when $0 < \alpha \le 1$). -/
theorem gammaRatioF_strictMono {α : ℝ} (hα0 : 0 < α) {m n : ℕ}
    (hm : α < (m : ℝ)) (hmn : m < n) : gammaRatioF α m < gammaRatioF α n := by
  induction hmn with
  | refl => exact gammaRatioF_lt_succ hα0 hm
  | step hlt ih =>
    rename_i k
    have hk : α < (k : ℝ) := hm.trans (Nat.cast_lt.mpr hlt)
    exact ih.trans (gammaRatioF_lt_succ hα0 hk)

/-- Positivity of `gammaRatioG α n` for all $n \ge 1$ and $\alpha \le 1$. -/
theorem gammaRatioG_pos {α : ℝ} (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < gammaRatioG α n := by
  unfold gammaRatioG
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < Real.Gamma (2 * (n : ℝ) + 4) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (2 * (n : ℝ) + 3 - α) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Step inequality $g(n) < g(n + 1)$ for $\alpha \in (0, 1]$ and $n \ge 1$. -/
theorem gammaRatioG_lt_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    gammaRatioG α n < gammaRatioG α (n + 1) := by
  have hg_pos : 0 < gammaRatioG α n := gammaRatioG_pos hα1 hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : 0 < 2 * (n : ℝ) + 3 - α := by linarith
  have hd2 : 0 < 2 * (n : ℝ) + 4 - α := by linarith
  have hG_num : Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) + 4) =
      (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 4) * Real.Gamma (2 * (n : ℝ) + 4) := by
    push_cast
    have hg1 := Real.Gamma_add_one (show 2 * (n : ℝ) + 4 ≠ 0 by linarith)
    have hg2 := Real.Gamma_add_one (show 2 * (n : ℝ) + 5 ≠ 0 by linarith)
    rw [show 2 * ((n : ℝ) + 1) + 4 = (2 * (n : ℝ) + 5) + 1 by ring, hg2,
      show 2 * (n : ℝ) + 5 = (2 * (n : ℝ) + 4) + 1 by ring, hg1]
    ring
  have hG_den : Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) + 3 - α) =
      (2 * (n : ℝ) + 4 - α) * (2 * (n : ℝ) + 3 - α) * Real.Gamma (2 * (n : ℝ) + 3 - α) := by
    push_cast
    have hg1 := Real.Gamma_add_one hd1.ne'
    have hg2 := Real.Gamma_add_one hd2.ne'
    rw [show 2 * ((n : ℝ) + 1) + 3 - α = (2 * (n : ℝ) + 4 - α) + 1 by ring, hg2,
      show 2 * (n : ℝ) + 4 - α = (2 * (n : ℝ) + 3 - α) + 1 by ring, hg1]
    ring
  set r : ℝ := ((n + 1 : ℝ) ^ 2 * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 4)) /
    ((n : ℝ) * ((n : ℝ) + 2) * (2 * (n : ℝ) + 4 - α) * (2 * (n : ℝ) + 3 - α))
  have hstep : gammaRatioG α (n + 1) = r * gammaRatioG α n := by
    unfold gammaRatioG
    dsimp only [r]
    rw [hG_num, hG_den]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [h2]
    field_simp [hn_pos.ne', h1, hd1.ne', hd2.ne',
      (show (n : ℝ) + 2 ≠ 0 by linarith)]
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div (by positivity)]
    have hprod_lt : (2 * (n : ℝ) + 4 - α) * (2 * (n : ℝ) + 3 - α) <
        (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) := by
      nlinarith
    have hcoeff_pos : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
    have h1 : (n : ℝ) * ((n : ℝ) + 2) *
        ((2 * (n : ℝ) + 4 - α) * (2 * (n : ℝ) + 3 - α)) <
        (n : ℝ) * ((n : ℝ) + 2) * ((2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3)) :=
      mul_lt_mul_of_pos_left hprod_lt hcoeff_pos
    have h2 : (n : ℝ) * ((n : ℝ) + 2) * ((2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3)) <
        ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 4) := by
      nlinarith
    linarith
  rw [hstep]
  nlinarith

/-- Strict monotonicity of $g(n) = \frac{n}{n + 1} \frac{\Gamma(2n + 4)}{\Gamma(2n + 3 - \alpha)}$
on $\{n \in \mathbb{N} \mid 1 \le n\}$ for every $\alpha \in (0, 1]$. -/
theorem gammaRatioG_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) : gammaRatioG α m < gammaRatioG α n := by
  induction hmn with
  | refl => exact gammaRatioG_lt_succ hα0 hα1 hm
  | step hlt ih =>
    rename_i k
    have hk : 1 ≤ k := le_trans hm (Nat.le_of_succ_le hlt)
    exact ih.trans (gammaRatioG_lt_succ hα0 hα1 hk)

/-! ### Smallest Positive Root Predicate and Assumption A -/

/-- Predicate expressing that $r > 0$ is the smallest positive root of
$f : \mathbb{R} \to \mathbb{R}$. -/
def IsSmallestPosRoot (f : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ f r = 0 ∧ ∀ x : ℝ, 0 < x → x < r → f x ≠ 0

/-- Uniqueness of the smallest positive root of any function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem IsSmallestPosRoot.unique {f : ℝ → ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsSmallestPosRoot f r₁) (h₂ : IsSmallestPosRoot f r₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 r₁ h₁.1 hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 r₂ h₂.1 hgt)

/-- If $r$ is the smallest positive root of a continuous function $f$ on $[0, r]$ with $f(0) > 0$,
then $f(x) > 0$ for all $x \in [0, r)$. -/
theorem IsSmallestPosRoot.pos_of_lt {f : ℝ → ℝ} {r x : ℝ}
    (hr : IsSmallestPosRoot f r) (hf : ContinuousOn f (Icc 0 r)) (hf0 : 0 < f 0)
    (hx0 : 0 ≤ x) (hxr : x < r) : 0 < f x := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · linarith
    · exact hr.2.2 x hx_pos hxr heq
  · have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · linarith
      · exact hpos
    have hivt := intermediate_value_Icc' hx_pos.le (hf.mono (Icc_subset_Icc_right hxr.le))
    obtain ⟨c, hc_mem, hc_eq⟩ := hivt ⟨hlt.le, hf0.le⟩
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc_mem.1 with rfl | hpos
      · linarith
      · exact hpos
    exact hr.2.2 c hc_pos (hc_mem.2.trans_lt hxr) hc_eq

/-- Existence of a smallest positive root in $(0, b]$ for any continuous function $f$ on $[0, b]$
satisfying $f(0) > 0$ and $f(b) \le 0$. -/
theorem exists_isSmallestPosRoot_of_nonpos {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hf : ContinuousOn f (Icc 0 b)) (hf0 : 0 < f 0) (hfb : f b ≤ 0) :
    ∃ r ∈ Ioc 0 b, IsSmallestPosRoot f r := by
  let Z : Set ℝ := {x ∈ Icc 0 b | f x = 0}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hb.le hf ⟨hfb, hf0.le⟩
    exact ⟨c, hc_mem, hc_eq⟩
  have hZ_closed : IsClosed Z := by
    refine isSeqClosed_iff_isClosed.mp fun u x hu hx ↦ ?_
    have hx_mem : x ∈ Icc 0 b := isClosed_Icc.isSeqClosed (fun n ↦ (hu n).1) hx
    have hlim : Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
      (hf x hx_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hx
        (Eventually.of_forall fun n ↦ (hu n).1))
    have hconst : (f ∘ u) = fun _ ↦ 0 := funext fun n ↦ (hu n).2
    rw [hconst] at hlim
    exact ⟨hx_mem, (tendsto_const_nhds_iff.mp hlim).symm⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun x hx ↦ hx.1.1⟩
  set r : ℝ := sInf Z
  have hr_mem : r ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1.1 with heq | hpos
    · have : f 0 = 0 := by simpa [heq] using hr_mem.2
      linarith
    · exact hpos
  refine ⟨r, ⟨hr_pos, hr_mem.1.2⟩, hr_pos, hr_mem.2, fun x hx0 hxr hfx ↦ ?_⟩
  have hxZ : x ∈ Z := ⟨⟨hx0.le, hxr.le.trans hr_mem.1.2⟩, hfx⟩
  exact not_lt_of_ge (csInf_le hZ_bdd hxZ) hxr

/-- **Assumption A**: there exists an even degree $n_0 \in \mathbb{N}$ such that $p_{n_0}$ has a
smallest positive root $r_{n_0}$ satisfying
$\frac{\Gamma(2n_0 + 6)}{\Gamma(2n_0 + 5 - \alpha)} \ge r_{n_0}$. -/
structure AssumptionA (α : ℝ) (n₀ : ℕ) (r₀ : ℝ) : Prop where
  even_n₀ : Even n₀
  isRoot : IsSmallestPosRoot (approxPoly α n₀) r₀
  ratio_ge : Real.Gamma (2 * (n₀ : ℝ) + 6) / Real.Gamma (2 * (n₀ : ℝ) + 5 - α) ≥ r₀

/-! ### Two-Sided Bracketing and Parity Monotonicity (`Lemmas 3.3` and `3.4`) -/

private lemma ratio_bound_of_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m₀ : ℕ} (hm₀ : 5 ≤ m₀) {r₀ : ℝ} (hr_ge : r₀ ≤ gammaRatioF α m₀)
    {m : ℕ} (hm : m₀ ≤ m) {x : ℝ} (hxr : x ≤ r₀) :
    (Real.Gamma ((m : ℝ) - α) / Real.Gamma ((m : ℝ) + 1)) * x ≤ 1 ∧
      (m₀ < m → (Real.Gamma ((m : ℝ) - α) / Real.Gamma ((m : ℝ) + 1)) * x < 1) := by
  have hm₀_gt : α < (m₀ : ℝ) := by
    have : (5 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
    linarith
  have hm_gt : α < (m : ℝ) := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hm₀.trans hm)
    linarith
  have hG_num : 0 < Real.Gamma ((m : ℝ) - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hm_gt)
  have hG_den : 0 < Real.Gamma ((m : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h_le_all : x ≤ gammaRatioF α m := by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact hxr.trans hr_ge
    · exact hxr.trans (hr_ge.trans (gammaRatioF_strictMono hα0 hm₀_gt hlt).le)
  have hnon_strict : (Real.Gamma ((m : ℝ) - α) / Real.Gamma ((m : ℝ) + 1)) * x ≤ 1 := by
    have h1 : x ≤ Real.Gamma ((m : ℝ) + 1) / Real.Gamma ((m : ℝ) - α) := h_le_all
    rw [le_div_iff₀ hG_num] at h1
    rw [div_mul_eq_mul_div, div_le_one hG_den]
    linarith
  refine ⟨hnon_strict, fun hlt ↦ ?_⟩
  have h_lt_all : x < gammaRatioF α m :=
    hxr.trans_lt (hr_ge.trans_lt (gammaRatioF_strictMono hα0 hm₀_gt hlt))
  have h1 : x < Real.Gamma ((m : ℝ) + 1) / Real.Gamma ((m : ℝ) - α) := h_lt_all
  rw [lt_div_iff₀ hG_num] at h1
  rw [div_mul_eq_mul_div, div_lt_one hG_den]
  linarith

/-- Pairing consecutive even and odd terms in a summable real series:
$\sum_{k=0}^\infty f(k) = \sum_{j=0}^\infty (f(2j) + f(2j + 1))$. -/
theorem tsum_eq_tsum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun j : ℕ ↦ f (2 * j) + f (2 * j + 1)) ∧
      (∑' k : ℕ, f k) = ∑' j : ℕ, (f (2 * j) + f (2 * j + 1)) := by
  have he : Summable fun j : ℕ ↦ f (2 * j) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun j : ℕ ↦ f (2 * j + 1) :=
    hf.comp_injective (fun a b h ↦ by omega)
  refine ⟨he.add ho, ?_⟩
  rw [(he.hasSum.even_add_odd ho.hasSum).tsum_eq, he.tsum_add ho]

private lemma odd_pair_term_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} (hn₀ : Even n₀) {r₀ : ℝ}
    (hr_ge : Real.Gamma (2 * (n₀ : ℝ) + 8) / Real.Gamma (2 * (n₀ : ℝ) + 7 - α) ≥ r₀)
    (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    0 ≤ (-1 : ℝ) ^ (n₀ + 2 * j + 2) * seriesCoeff α (n₀ + 2 * j + 2) * x ^ (n₀ + 2 * j + 2) +
      (-1 : ℝ) ^ (n₀ + 2 * j + 3) * seriesCoeff α (n₀ + 2 * j + 3) * x ^ (n₀ + 2 * j + 3) ∧
      (1 ≤ j →
        0 < (-1 : ℝ) ^ (n₀ + 2 * j + 2) * seriesCoeff α (n₀ + 2 * j + 2) * x ^ (n₀ + 2 * j + 2) +
          (-1 : ℝ) ^ (n₀ + 2 * j + 3) * seriesCoeff α (n₀ + 2 * j + 3) *
            x ^ (n₀ + 2 * j + 3)) := by
  rcases hn₀ with ⟨k₀, rfl⟩
  have heven : Even (k₀ + k₀ + 2 * j + 2) := ⟨k₀ + j + 1, by omega⟩
  have hodd : Odd (k₀ + k₀ + 2 * j + 3) := ⟨k₀ + j + 1, by omega⟩
  rw [heven.neg_one_pow, hodd.neg_one_pow, seriesCoeff_succ α (k₀ + k₀ + 2 * j + 2)]
  have ha_pos : 0 < seriesCoeff α (k₀ + k₀ + 2 * j + 2) :=
    seriesCoeff_pos (by linarith) _
  have hx_pos : 0 < x ^ (k₀ + k₀ + 2 * j + 2) := pow_pos hx0 _
  have hr_ge' : r₀ ≤ gammaRatioF α (2 * (k₀ + k₀) + 7) := by
    unfold gammaRatioF
    push_cast at hr_ge ⊢
    have hc1 : 2 * ((k₀ : ℝ) + (k₀ : ℝ)) + 7 + 1 = 2 * ((k₀ : ℝ) + (k₀ : ℝ)) + 8 := by ring
    rw [hc1]
    exact hr_ge
  have hbound := ratio_bound_of_ge hα0 hα1 (by omega : 5 ≤ 2 * (k₀ + k₀) + 7) hr_ge'
    (m := 2 * (k₀ + k₀ + 2 * j + 2) + 3) (by omega) hxr
  push_cast at hbound ⊢
  have hfac : 1 * seriesCoeff α (k₀ + k₀ + 2 * j + 2) * x ^ (k₀ + k₀ + 2 * j + 2) +
      -1 * (seriesCoeff α (k₀ + k₀ + 2 * j + 2) *
        (Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α) /
          Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4))) *
        x ^ (k₀ + k₀ + 2 * j + 3) =
      seriesCoeff α (k₀ + k₀ + 2 * j + 2) * x ^ (k₀ + k₀ + 2 * j + 2) *
        (1 - (Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α) /
          Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4)) * x) := by
    rw [pow_succ]
    ring
  rw [hfac]
  have hc1 : 2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α =
      ((2 * (k₀ + k₀ + 2 * j + 2) + 3 : ℕ) : ℝ) - α := by push_cast; ring
  have hc2 : 2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4 =
      ((2 * (k₀ + k₀ + 2 * j + 2) + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc1, hc2]
  push_cast at hbound ⊢
  refine ⟨mul_nonneg (mul_pos ha_pos hx_pos).le (by linarith [hbound.1]),
    fun hj ↦ mul_pos (mul_pos ha_pos hx_pos) (by linarith [hbound.2 (by omega)])⟩

private lemma even_pair_term_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) (j : ℕ)
    {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    (-1 : ℝ) ^ (n₀ + 2 * j + 1) * seriesCoeff α (n₀ + 2 * j + 1) * x ^ (n₀ + 2 * j + 1) +
      (-1 : ℝ) ^ (n₀ + 2 * j + 2) * seriesCoeff α (n₀ + 2 * j + 2) * x ^ (n₀ + 2 * j + 2) ≤ 0 ∧
      (1 ≤ j →
        (-1 : ℝ) ^ (n₀ + 2 * j + 1) * seriesCoeff α (n₀ + 2 * j + 1) * x ^ (n₀ + 2 * j + 1) +
        (-1 : ℝ) ^ (n₀ + 2 * j + 2) * seriesCoeff α (n₀ + 2 * j + 2) *
          x ^ (n₀ + 2 * j + 2) < 0) := by
  rcases hA.even_n₀ with ⟨k₀, rfl⟩
  have hodd : Odd (k₀ + k₀ + 2 * j + 1) := ⟨k₀ + j, by omega⟩
  have heven : Even (k₀ + k₀ + 2 * j + 2) := ⟨k₀ + j + 1, by omega⟩
  rw [hodd.neg_one_pow, heven.neg_one_pow, seriesCoeff_succ α (k₀ + k₀ + 2 * j + 1)]
  have ha_pos : 0 < seriesCoeff α (k₀ + k₀ + 2 * j + 1) :=
    seriesCoeff_pos (by linarith) _
  have hx_pos : 0 < x ^ (k₀ + k₀ + 2 * j + 1) := pow_pos hx0 _
  have hr_ge' : r₀ ≤ gammaRatioF α (2 * (k₀ + k₀) + 5) := by
    have h := hA.ratio_ge
    unfold gammaRatioF
    push_cast at h ⊢
    have hc1 : 2 * ((k₀ : ℝ) + (k₀ : ℝ)) + 5 + 1 = 2 * ((k₀ : ℝ) + (k₀ : ℝ)) + 6 := by ring
    rw [hc1]
    exact h
  have hbound := ratio_bound_of_ge hα0 hα1 (by omega : 5 ≤ 2 * (k₀ + k₀) + 5) hr_ge'
    (m := 2 * (k₀ + k₀ + 2 * j + 1) + 3) (by omega) hxr
  push_cast at hbound ⊢
  have hfac : -1 * seriesCoeff α (k₀ + k₀ + 2 * j + 1) * x ^ (k₀ + k₀ + 2 * j + 1) +
      1 * (seriesCoeff α (k₀ + k₀ + 2 * j + 1) *
        (Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 1) + 3 - α) /
          Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 1) + 4))) *
        x ^ (k₀ + k₀ + 2 * j + 2) =
      seriesCoeff α (k₀ + k₀ + 2 * j + 1) * x ^ (k₀ + k₀ + 2 * j + 1) *
        ((Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 1) + 3 - α) /
          Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 1) + 4)) * x - 1) := by
    rw [pow_succ]
    ring
  rw [hfac]
  have hc1 : 2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 1) + 3 - α =
      ((2 * (k₀ + k₀ + 2 * j + 1) + 3 : ℕ) : ℝ) - α := by push_cast; ring
  have hc2 : 2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 1) + 4 =
      ((2 * (k₀ + k₀ + 2 * j + 1) + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc1, hc2]
  push_cast at hbound ⊢
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (mul_pos ha_pos hx_pos).le (by linarith [hbound.1]),
    fun hj ↦ mul_neg_of_pos_of_neg (mul_pos ha_pos hx_pos)
      (by linarith [hbound.2 (by omega)])⟩

private lemma approxPoly_odd_lt_limitSeries_of_ratio_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} (hn₀ : Even n₀) {r₀ : ℝ}
    (hr_ge : Real.Gamma (2 * (n₀ : ℝ) + 8) / Real.Gamma (2 * (n₀ : ℝ) + 7 - α) ≥ r₀)
    (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    approxPoly α (n₀ + 2 * n + 1) x < limitSeries α x := by
  have htail := limitSeries_sub_approxPoly hα0 hα1 (n₀ + 2 * n + 1) x
  have hs_shift : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (n₀ + 2 * n + 1 + 1 + k) * seriesCoeff α (n₀ + 2 * n + 1 + 1 + k) *
        x ^ (n₀ + 2 * n + 1 + 1 + k) := by
    have h1 := (summable_nat_add_iff (n₀ + 2 * n + 1 + 1)).mpr (summable_limitSeries_term hα0 hα1 x)
    refine h1.congr fun k ↦ ?_
    rw [Nat.add_comm k]
  obtain ⟨hpair_sum, hpair_eq⟩ := tsum_eq_tsum_even_add_odd hs_shift
  have hcongr_term : ∀ j : ℕ,
      ((-1 : ℝ) ^ (n₀ + 2 * n + 1 + 1 + 2 * j) *
          seriesCoeff α (n₀ + 2 * n + 1 + 1 + 2 * j) * x ^ (n₀ + 2 * n + 1 + 1 + 2 * j) +
        (-1 : ℝ) ^ (n₀ + 2 * n + 1 + 1 + (2 * j + 1)) *
          seriesCoeff α (n₀ + 2 * n + 1 + 1 + (2 * j + 1)) *
          x ^ (n₀ + 2 * n + 1 + 1 + (2 * j + 1))) =
      ((-1 : ℝ) ^ (n₀ + 2 * (n + j) + 2) * seriesCoeff α (n₀ + 2 * (n + j) + 2) *
          x ^ (n₀ + 2 * (n + j) + 2) +
        (-1 : ℝ) ^ (n₀ + 2 * (n + j) + 3) * seriesCoeff α (n₀ + 2 * (n + j) + 3) *
          x ^ (n₀ + 2 * (n + j) + 3)) := by
    intro j
    have hi1 : n₀ + 2 * n + 1 + 1 + 2 * j = n₀ + 2 * (n + j) + 2 := by omega
    have hi2 : n₀ + 2 * n + 1 + 1 + (2 * j + 1) = n₀ + 2 * (n + j) + 3 := by omega
    rw [hi1, hi2]
  have hsum_pos : 0 < ∑' j : ℕ,
      ((-1 : ℝ) ^ (n₀ + 2 * (n + j) + 2) * seriesCoeff α (n₀ + 2 * (n + j) + 2) *
          x ^ (n₀ + 2 * (n + j) + 2) +
        (-1 : ℝ) ^ (n₀ + 2 * (n + j) + 3) * seriesCoeff α (n₀ + 2 * (n + j) + 3) *
          x ^ (n₀ + 2 * (n + j) + 3)) := by
    refine (hpair_sum.congr hcongr_term).tsum_pos
      (fun j ↦ (odd_pair_term_nonneg hα0 hα1 hn₀ hr_ge (n + j) hx0 hxr).1) 1
      ((odd_pair_term_nonneg hα0 hα1 hn₀ hr_ge (n + 1) hx0 hxr).2 (by omega))
  rw [hpair_eq, tsum_congr hcongr_term] at htail
  rw [← htail] at hsum_pos
  exact sub_pos.mp hsum_pos

/-- **Lower bracketing of $p_\infty$ by odd truncations**: under `AssumptionA α n₀ r₀` with
$\alpha \in (0, 1]$, for every $n \in \mathbb{N}$ and $x \in (0, r_0]$,
$p_{n_0 + 2n + 1}(x) < p_\infty(x)$. -/
theorem approxPoly_odd_lt_limitSeries {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) (n : ℕ)
    {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    approxPoly α (n₀ + 2 * n + 1) x < limitSeries α x := by
  have hr_ge8 : Real.Gamma (2 * (n₀ : ℝ) + 8) / Real.Gamma (2 * (n₀ : ℝ) + 7 - α) ≥ r₀ := by
    have hlt := gammaRatioF_strictMono hα0 (m := 2 * n₀ + 5) (n := 2 * n₀ + 7)
      (by have : (5 : ℝ) ≤ ((2 * n₀ + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * n₀ + 5)
          linarith) (by omega)
    unfold gammaRatioF at hlt
    push_cast at hlt
    have hc1 : 2 * (n₀ : ℝ) + 5 + 1 = 2 * (n₀ : ℝ) + 6 := by ring
    have hc2 : 2 * (n₀ : ℝ) + 7 + 1 = 2 * (n₀ : ℝ) + 8 := by ring
    rw [hc1, hc2] at hlt
    exact hA.ratio_ge.trans hlt.le
  exact approxPoly_odd_lt_limitSeries_of_ratio_ge hα0 hα1 hA.even_n₀ hr_ge8 n hx0 hxr

/-- **Upper bracketing of $p_\infty$ by even truncations**: under `AssumptionA α n₀ r₀` with
$\alpha \in (0, 1]$, for every $m \in \mathbb{N}$ and $x \in (0, r_0]$,
$p_\infty(x) < p_{n_0 + 2m}(x)$. -/
theorem limitSeries_lt_approxPoly_even {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) (m : ℕ)
    {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    limitSeries α x < approxPoly α (n₀ + 2 * m) x := by
  have htail := limitSeries_sub_approxPoly hα0 hα1 (n₀ + 2 * m) x
  have hs_shift : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (n₀ + 2 * m + 1 + k) * seriesCoeff α (n₀ + 2 * m + 1 + k) *
        x ^ (n₀ + 2 * m + 1 + k) := by
    have h1 := (summable_nat_add_iff (n₀ + 2 * m + 1)).mpr (summable_limitSeries_term hα0 hα1 x)
    refine h1.congr fun k ↦ ?_
    rw [Nat.add_comm k]
  obtain ⟨hpair_sum, hpair_eq⟩ := tsum_eq_tsum_even_add_odd hs_shift
  have hcongr_term : ∀ j : ℕ,
      ((-1 : ℝ) ^ (n₀ + 2 * m + 1 + 2 * j) *
          seriesCoeff α (n₀ + 2 * m + 1 + 2 * j) * x ^ (n₀ + 2 * m + 1 + 2 * j) +
        (-1 : ℝ) ^ (n₀ + 2 * m + 1 + (2 * j + 1)) *
          seriesCoeff α (n₀ + 2 * m + 1 + (2 * j + 1)) *
          x ^ (n₀ + 2 * m + 1 + (2 * j + 1))) =
      ((-1 : ℝ) ^ (n₀ + 2 * (m + j) + 1) * seriesCoeff α (n₀ + 2 * (m + j) + 1) *
          x ^ (n₀ + 2 * (m + j) + 1) +
        (-1 : ℝ) ^ (n₀ + 2 * (m + j) + 2) * seriesCoeff α (n₀ + 2 * (m + j) + 2) *
          x ^ (n₀ + 2 * (m + j) + 2)) := by
    intro j
    have hi1 : n₀ + 2 * m + 1 + 2 * j = n₀ + 2 * (m + j) + 1 := by omega
    have hi2 : n₀ + 2 * m + 1 + (2 * j + 1) = n₀ + 2 * (m + j) + 2 := by omega
    rw [hi1, hi2]
  have hpair_sum' := hpair_sum.congr hcongr_term
  have hsum_neg : (∑' j : ℕ,
      ((-1 : ℝ) ^ (n₀ + 2 * (m + j) + 1) * seriesCoeff α (n₀ + 2 * (m + j) + 1) *
          x ^ (n₀ + 2 * (m + j) + 1) +
        (-1 : ℝ) ^ (n₀ + 2 * (m + j) + 2) * seriesCoeff α (n₀ + 2 * (m + j) + 2) *
          x ^ (n₀ + 2 * (m + j) + 2))) < 0 := by
    have hpos := hpair_sum'.neg.tsum_pos
      (fun j ↦ neg_nonneg.mpr (even_pair_term_nonpos hα0 hα1 hA (m + j) hx0 hxr).1) 1
      (neg_pos.mpr ((even_pair_term_nonpos hα0 hα1 hA (m + 1) hx0 hxr).2 (by omega)))
    rw [tsum_neg] at hpos
    exact neg_pos.mp hpos
  rw [hpair_eq, tsum_congr hcongr_term] at htail
  rw [← htail] at hsum_neg
  exact sub_neg.mp hsum_neg

/-- **Strict antitonicity of even-offset truncations**: under `AssumptionA α n₀ r₀` with
$\alpha \in (0, 1]$, for positive even integers $m < n$ and $x \in (0, r_0]$,
$p_{n_0 + n}(x) < p_{n_0 + m}(x)$. -/
theorem approxPoly_even_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) {m n : ℕ}
    (hm_pos : 1 ≤ m) (hmn : m < n) (hm_even : Even m) (hn_even : Even n)
    {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    approxPoly α (n₀ + n) x < approxPoly α (n₀ + m) x := by
  rcases hm_even with ⟨a, rfl⟩
  rcases hn_even with ⟨b, rfl⟩
  have hab : a < b := by omega
  have ha1 : 1 ≤ a := by omega
  clear hm_pos hmn
  induction hab with
  | refl =>
    have h2 := approxPoly_succ α (n₀ + (a + a)) x
    have h3 := approxPoly_succ α (n₀ + (a + a) + 1) x
    have hp := (even_pair_term_nonpos hα0 hα1 hA a hx0 hxr).2 ha1
    have hc1 : n₀ + (a + 1 + (a + 1)) = n₀ + (a + a) + 1 + 1 := by omega
    have hc2 : n₀ + 2 * a + 1 = n₀ + (a + a) + 1 := by omega
    have hc3 : n₀ + 2 * a + 2 = n₀ + (a + a) + 1 + 1 := by omega
    rw [hc1, h3, h2]
    rw [hc2, hc3] at hp
    linarith
  | step hlt ih =>
    rename_i c
    have hc : 1 ≤ c := le_trans ha1 (Nat.le_of_succ_le hlt)
    have h2 := approxPoly_succ α (n₀ + (c + c)) x
    have h3 := approxPoly_succ α (n₀ + (c + c) + 1) x
    have hp := (even_pair_term_nonpos hα0 hα1 hA c hx0 hxr).2 hc
    have hc1 : n₀ + (c + 1 + (c + 1)) = n₀ + (c + c) + 1 + 1 := by omega
    have hc2 : n₀ + 2 * c + 1 = n₀ + (c + c) + 1 := by omega
    have hc3 : n₀ + 2 * c + 2 = n₀ + (c + c) + 1 + 1 := by omega
    rw [hc1, h3, h2]
    rw [hc2, hc3] at hp
    linarith

/-- Non-strict step comparison $p_{n_0 + 2m}(x) \le p_{n_0}(x)$ on $(0, r_0]$ for all
$m \in \mathbb{N}$ under `AssumptionA α n₀ r₀`. -/
theorem approxPoly_even_le_base {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) (m : ℕ)
    {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    approxPoly α (n₀ + 2 * m) x ≤ approxPoly α n₀ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 := approxPoly_succ α (n₀ + 2 * m) x
    have h3 := approxPoly_succ α (n₀ + 2 * m + 1) x
    have hp := (even_pair_term_nonpos hα0 hα1 hA m hx0 hxr).1
    have hc1 : n₀ + 2 * (m + 1) = n₀ + 2 * m + 1 + 1 := by omega
    rw [hc1, h3, h2]
    linarith

private lemma odd_pair_term_pos_of_AssumptionA {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) (j : ℕ)
    {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    0 < (-1 : ℝ) ^ (n₀ + 2 * j + 2) * seriesCoeff α (n₀ + 2 * j + 2) * x ^ (n₀ + 2 * j + 2) +
      (-1 : ℝ) ^ (n₀ + 2 * j + 3) * seriesCoeff α (n₀ + 2 * j + 3) * x ^ (n₀ + 2 * j + 3) := by
  have hr_gt8 : r₀ < gammaRatioF α (2 * n₀ + 7) := by
    have hlt := gammaRatioF_strictMono hα0 (m := 2 * n₀ + 5) (n := 2 * n₀ + 7)
      (by have : (5 : ℝ) ≤ ((2 * n₀ + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * n₀ + 5)
          linarith) (by omega)
    have hr := hA.ratio_ge
    unfold gammaRatioF at hlt ⊢
    push_cast at hr hlt ⊢
    have hc1 : 2 * (n₀ : ℝ) + 5 + 1 = 2 * (n₀ : ℝ) + 6 := by ring
    have hc2 : 2 * (n₀ : ℝ) + 7 + 1 = 2 * (n₀ : ℝ) + 8 := by ring
    rw [hc1] at hlt
    rw [hc2] at hlt ⊢
    exact hr.trans_lt hlt
  rcases hA.even_n₀ with ⟨k₀, rfl⟩
  have heven : Even (k₀ + k₀ + 2 * j + 2) := ⟨k₀ + j + 1, by omega⟩
  have hodd : Odd (k₀ + k₀ + 2 * j + 3) := ⟨k₀ + j + 1, by omega⟩
  rw [heven.neg_one_pow, hodd.neg_one_pow, seriesCoeff_succ α (k₀ + k₀ + 2 * j + 2)]
  have ha_pos : 0 < seriesCoeff α (k₀ + k₀ + 2 * j + 2) := seriesCoeff_pos (by linarith) _
  have hx_pos : 0 < x ^ (k₀ + k₀ + 2 * j + 2) := pow_pos hx0 _
  push_cast
  have hfac : 1 * seriesCoeff α (k₀ + k₀ + 2 * j + 2) * x ^ (k₀ + k₀ + 2 * j + 2) +
      -1 * (seriesCoeff α (k₀ + k₀ + 2 * j + 2) *
        (Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α) /
          Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4))) *
        x ^ (k₀ + k₀ + 2 * j + 3) =
      seriesCoeff α (k₀ + k₀ + 2 * j + 2) * x ^ (k₀ + k₀ + 2 * j + 2) *
        (1 - (Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α) /
          Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4)) * x) := by
    rw [pow_succ]
    ring
  rw [hfac]
  have hG_num : 0 < Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k₀, Nat.cast_nonneg (α := ℝ) j])
  have hG_den : 0 < Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k₀, Nat.cast_nonneg (α := ℝ) j])
  have hx_lt : x < Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4) /
      Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α) := by
    have hmono : gammaRatioF α (2 * (k₀ + k₀) + 7) ≤
        gammaRatioF α (2 * (k₀ + k₀ + 2 * j + 2) + 3) := by
      rcases eq_or_lt_of_le (show 2 * (k₀ + k₀) + 7 ≤ 2 * (k₀ + k₀ + 2 * j + 2) + 3 by omega) with
        heq | hlt
      · exact heq ▸ le_rfl
      · exact (gammaRatioF_strictMono hα0 (by
            have : (5 : ℝ) ≤ ((2 * (k₀ + k₀) + 7 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 5 ≤ 2 * (k₀ + k₀) + 7)
            linarith) hlt).le
    have hlt := hxr.trans_lt (hr_gt8.trans_le hmono)
    unfold gammaRatioF at hlt
    push_cast at hlt
    have hc1 : 2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 + 1 =
        2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4 := by ring
    rw [hc1] at hlt
    exact hlt
  rw [lt_div_iff₀ hG_num] at hx_lt
  have hprod_lt : (Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 3 - α) /
      Real.Gamma (2 * ((k₀ : ℝ) + (k₀ : ℝ) + 2 * (j : ℝ) + 2) + 4)) * x < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hG_den]
    linarith
  exact mul_pos (mul_pos ha_pos hx_pos) (by linarith)

/-- **Strict monotonicity of odd-offset truncations**: under `AssumptionA α n₀ r₀` with
$\alpha \in (0, 1]$, for positive odd integers $m < n$ and $x \in (0, r_0]$,
$p_{n_0 + m}(x) < p_{n_0 + n}(x)$. -/
theorem approxPoly_odd_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) {m n : ℕ}
    (hm_pos : 1 ≤ m) (hmn : m < n) (hm_odd : Odd m) (hn_odd : Odd n)
    {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    approxPoly α (n₀ + m) x < approxPoly α (n₀ + n) x := by
  rcases hm_odd with ⟨a, rfl⟩
  rcases hn_odd with ⟨b, rfl⟩
  have hab : a < b := by omega
  clear hm_pos hmn
  induction hab with
  | refl =>
    have h2 := approxPoly_succ α (n₀ + (2 * a + 1)) x
    have h3 := approxPoly_succ α (n₀ + (2 * a + 1) + 1) x
    have hp := odd_pair_term_pos_of_AssumptionA hα0 hα1 hA a hx0 hxr
    have hc1 : n₀ + (2 * (a + 1) + 1) = n₀ + (2 * a + 1) + 1 + 1 := by omega
    have hc2 : n₀ + 2 * a + 2 = n₀ + (2 * a + 1) + 1 := by omega
    have hc3 : n₀ + 2 * a + 3 = n₀ + (2 * a + 1) + 1 + 1 := by omega
    rw [hc1, h3, h2]
    rw [hc2, hc3] at hp
    linarith
  | step hlt ih =>
    rename_i c
    have h2 := approxPoly_succ α (n₀ + (2 * c + 1)) x
    have h3 := approxPoly_succ α (n₀ + (2 * c + 1) + 1) x
    have hp := odd_pair_term_pos_of_AssumptionA hα0 hα1 hA c hx0 hxr
    have hc1 : n₀ + (2 * (c + 1) + 1) = n₀ + (2 * c + 1) + 1 + 1 := by omega
    have hc2 : n₀ + 2 * c + 2 = n₀ + (2 * c + 1) + 1 := by omega
    have hc3 : n₀ + 2 * c + 3 = n₀ + (2 * c + 1) + 1 + 1 := by omega
    rw [hc1, h3, h2]
    rw [hc2, hc3] at hp
    linarith

/-! ### Analytical No-Root Criterion on $[0, r_{2n+1}]$ (`Section 4.1`) -/

/-- **Odd-truncation no-root criterion**: for $\alpha \in (0, 1]$ and $n \in \mathbb{N}$, if $r > 0$
is the smallest positive root of $p_{2n+1}$ and
$r \le \frac{\Gamma(4n + 8)}{\Gamma(4n + 7 - \alpha)}$, then $p_\infty(x) > 0$ for all
$x \in [0, r]$ (in particular, $p_\infty$ has no root in $[0, r]$). -/
theorem no_root_limitSeries_of_odd_root_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (n : ℕ) {r : ℝ} (hr : IsSmallestPosRoot (approxPoly α (2 * n + 1)) r)
    (hr_le : r ≤ Real.Gamma (4 * (n : ℝ) + 8) / Real.Gamma (4 * (n : ℝ) + 7 - α)) :
    ∀ x ∈ Icc 0 r, 0 < limitSeries α x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · have hr_ge_2n : Real.Gamma (2 * ((2 * n : ℕ) : ℝ) + 8) /
        Real.Gamma (2 * ((2 * n : ℕ) : ℝ) + 7 - α) ≥ r := by
      push_cast
      have hc1 : 2 * (2 * (n : ℝ)) + 8 = 4 * (n : ℝ) + 8 := by ring
      have hc2 : 2 * (2 * (n : ℝ)) + 7 - α = 4 * (n : ℝ) + 7 - α := by ring
      rw [hc1, hc2]
      exact hr_le
    have hlt := approxPoly_odd_lt_limitSeries_of_ratio_ge hα0 hα1 ⟨n, two_mul n⟩ hr_ge_2n 0 hx0 hx.2
    rw [mul_zero, add_zero] at hlt
    rcases eq_or_lt_of_le hx.2 with rfl | hxr
    · linarith [hr.2.1]
    · have hpoly_pos : 0 < approxPoly α (2 * n + 1) x :=
        hr.pos_of_lt (continuous_approxPoly α (2 * n + 1)).continuousOn
          (by simp) hx.1 hxr
      linarith

end Papers.arxiv_2507_00021
