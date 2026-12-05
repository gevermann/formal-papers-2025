module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Kyle Byassee, and Curt Lynch, "Upper and Lower Solution Method for Regular
Discrete Second-Order Single-Variable BVPs", arXiv:2506.16526, https://arxiv.org/abs/2506.16526
(DOI: 10.46787/pump.v9i.6129). Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2506_16526.Problem

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Compact

/-!
# Auxiliary Truncated Nonlinearity and Modified BVP

This module formalizes Step 1 of the proof of Theorem `\ref{Theorem}` in Bandyopadhyay–Byassee–Lynch
(`arXiv:2506.16526`):
- the truncation $\sigma(t, z)$ between $\alpha(t - 1)$ and $\beta(t - 1)$ (`\eqref{sigma}`),
- the modified nonlinearity $\tilde{h}(t, x, y)$ (`\eqref{h_tilde}`),
- continuity and global uniform boundedness $|\tilde{h}(t, x, y)| \le M$ on
  $[1, T + 1] \times \mathbb{R}^2$ (`\eqref{extreme_value}`), and
- the auxiliary boundary value problem (`\eqref{regular_problem}`) and its equivalence with the
  original problem when $\alpha \le u \le \beta$.

## Main declarations

* `Papers.arxiv_2506_16526.sigmaTrunc`, `Papers.arxiv_2506_16526.auxNonlinearity`
* `Papers.arxiv_2506_16526.continuous_sigmaTrunc`,
  `Papers.arxiv_2506_16526.continuous_auxNonlinearity`
* `Papers.arxiv_2506_16526.exists_pos_bound_auxNonlinearity`
* `Papers.arxiv_2506_16526.IsAuxSolution`,
  `Papers.arxiv_2506_16526.isBVPSolution_iff_isAuxSolution_of_between`

## Source correspondence

* `arxiv_version.tex`, Section 4, Step 1:
  - `\eqref{sigma}`: `Papers.arxiv_2506_16526.sigmaTrunc`
  - `\eqref{h_tilde}`: `Papers.arxiv_2506_16526.auxNonlinearity`
  - Continuity & `\eqref{extreme_value}`: `Papers.arxiv_2506_16526.continuous_auxNonlinearity`,
    `Papers.arxiv_2506_16526.exists_pos_bound_auxNonlinearity`
  - `\eqref{regular_problem}` & Remark 4.1: `Papers.arxiv_2506_16526.IsAuxSolution`,
    `Papers.arxiv_2506_16526.isBVPSolution_iff_isAuxSolution_of_between`

## Formalization Notes

None for the mathematical results; line 283 of `arxiv_version.tex` writes $(x, y) \in \mathbb{R}$
for $(x, y) \in \mathbb{R}^2$, and line 297 writes $\alpha(t) \le t \le \beta(t)$ for
$\alpha(t) \le u(t) \le \beta(t)$.
-/

@[expose] public section

namespace Papers.arxiv_2506_16526

/-- Truncation function $\sigma(t, z)$ clamping $z \in \mathbb{R}$ to the interval
$[\alpha(t - 1), \beta(t - 1)]$:
$$
  \sigma(t, z) = \begin{cases}
    \beta(t - 1), & z > \beta(t - 1), \\
    z, & \alpha(t - 1) \le z \le \beta(t - 1), \\
    \alpha(t - 1), & z < \alpha(t - 1).
  \end{cases}
$$ -/
noncomputable def sigmaTrunc (α β : ℕ → ℝ) (t : ℕ) (z : ℝ) : ℝ :=
  if β (t - 1) < z then β (t - 1)
  else if α (t - 1) ≤ z then z
  else α (t - 1)

/-- Definitional equality for `sigmaTrunc`. -/
lemma sigmaTrunc_def (α β : ℕ → ℝ) (t : ℕ) :
    sigmaTrunc α β t = fun z ↦
      if β (t - 1) < z then β (t - 1)
      else if α (t - 1) ≤ z then z
      else α (t - 1) :=
  rfl

/-- Evaluation formula for `sigmaTrunc`. -/
lemma sigmaTrunc_apply (α β : ℕ → ℝ) (t : ℕ) (z : ℝ) :
    sigmaTrunc α β t z =
      if β (t - 1) < z then β (t - 1)
      else if α (t - 1) ≤ z then z
      else α (t - 1) :=
  rfl

/-- When $\alpha(t - 1) \le \beta(t - 1)$, `sigmaTrunc α β t z` equals
`max (α (t - 1)) (min (β (t - 1)) z)`. -/
lemma sigmaTrunc_eq_max_min {α β : ℕ → ℝ} {t : ℕ} (hαβ : α (t - 1) ≤ β (t - 1)) (z : ℝ) :
    sigmaTrunc α β t z = max (α (t - 1)) (min (β (t - 1)) z) := by
  rw [sigmaTrunc_apply]
  split_ifs with h1 h2
  · rw [min_eq_left h1.le, max_eq_right hαβ]
  · rw [min_eq_right (not_lt.mp h1), max_eq_right h2]
  · rw [min_eq_right (not_lt.mp h1), max_eq_left (not_le.mp h2).le]

/-- When $\alpha(t - 1) \le \beta(t - 1)$, `sigmaTrunc α β t z` always lies in
$[\alpha(t - 1), \beta(t - 1)]$. -/
lemma sigmaTrunc_mem_Icc {α β : ℕ → ℝ} {t : ℕ} (hαβ : α (t - 1) ≤ β (t - 1)) (z : ℝ) :
    sigmaTrunc α β t z ∈ Set.Icc (α (t - 1)) (β (t - 1)) := by
  rw [sigmaTrunc_eq_max_min hαβ]
  exact ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩

/-- If $\alpha(t - 1) \le z \le \beta(t - 1)$, then `sigmaTrunc α β t z = z`. -/
@[simp]
lemma sigmaTrunc_of_mem_Icc {α β : ℕ → ℝ} {t : ℕ} {z : ℝ}
    (hz₁ : α (t - 1) ≤ z) (hz₂ : z ≤ β (t - 1)) :
    sigmaTrunc α β t z = z := by
  rw [sigmaTrunc_apply]
  split_ifs <;> linarith

/-- If $z > \beta(t - 1)$, then `sigmaTrunc α β t z = \beta(t - 1)`. -/
lemma sigmaTrunc_of_gt {α β : ℕ → ℝ} {t : ℕ} {z : ℝ} (hz : β (t - 1) < z) :
    sigmaTrunc α β t z = β (t - 1) := by
  rw [sigmaTrunc_apply]
  split_ifs
  rfl

/-- If $z < \alpha(t - 1)$ and $\alpha(t - 1) \le \beta(t - 1)$, then
`sigmaTrunc α β t z = \alpha(t - 1)`. -/
lemma sigmaTrunc_of_lt {α β : ℕ → ℝ} {t : ℕ} (hαβ : α (t - 1) ≤ β (t - 1)) {z : ℝ}
    (hz : z < α (t - 1)) :
    sigmaTrunc α β t z = α (t - 1) := by
  rw [sigmaTrunc_apply]
  split_ifs <;> linarith

/-- Continuity of `sigmaTrunc α β t` in `z : ℝ` when $\alpha(t - 1) \le \beta(t - 1)$. -/
lemma continuous_sigmaTrunc {α β : ℕ → ℝ} {t : ℕ} (hαβ : α (t - 1) ≤ β (t - 1)) :
    Continuous (sigmaTrunc α β t) := by
  have heq : sigmaTrunc α β t = fun z ↦ max (α (t - 1)) (min (β (t - 1)) z) :=
    funext (sigmaTrunc_eq_max_min hαβ)
  rw [heq]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Auxiliary modified nonlinearity $\tilde{h}(t, x, y)$ expressed in terms of $(t, x, y)$ with
$z = x - y$ so that $\tilde{h}(t, x, x - z)$ clamps $x$ between $\alpha(t)$ and $\beta(t)$ and
$z$ via $\sigma(t, z)$:
$$
  \tilde{h}(t, x, y) = \begin{cases}
    h(t, \beta(t), \beta(t) - \sigma(t, x - y)) - \frac{x - \beta(t)}{x - \beta(t) + 1},
      & x > \beta(t), \\
    h(t, x, x - \sigma(t, x - y)),
      & \alpha(t) \le x \le \beta(t), \\
    h(t, \alpha(t), \alpha(t) - \sigma(t, x - y)) + \frac{\alpha(t) - x}{\alpha(t) - x + 1},
      & x < \alpha(t).
  \end{cases}
$$ -/
noncomputable def auxNonlinearity (h : ℕ → ℝ → ℝ → ℝ) (α β : ℕ → ℝ) (t : ℕ) (x y : ℝ) : ℝ :=
  if β t < x then
    h t (β t) (β t - sigmaTrunc α β t (x - y)) - (x - β t) / (x - β t + 1)
  else if α t ≤ x then
    h t x (x - sigmaTrunc α β t (x - y))
  else
    h t (α t) (α t - sigmaTrunc α β t (x - y)) + (α t - x) / (α t - x + 1)

/-- Definitional equality for `auxNonlinearity`. -/
lemma auxNonlinearity_def (h : ℕ → ℝ → ℝ → ℝ) (α β : ℕ → ℝ) (t : ℕ) :
    auxNonlinearity h α β t = fun x y ↦
      if β t < x then
        h t (β t) (β t - sigmaTrunc α β t (x - y)) - (x - β t) / (x - β t + 1)
      else if α t ≤ x then
        h t x (x - sigmaTrunc α β t (x - y))
      else
        h t (α t) (α t - sigmaTrunc α β t (x - y)) + (α t - x) / (α t - x + 1) :=
  rfl

/-- Evaluation formula for `auxNonlinearity`. -/
lemma auxNonlinearity_apply (h : ℕ → ℝ → ℝ → ℝ) (α β : ℕ → ℝ) (t : ℕ) (x y : ℝ) :
    auxNonlinearity h α β t x y =
      if β t < x then
        h t (β t) (β t - sigmaTrunc α β t (x - y)) - (x - β t) / (x - β t + 1)
      else if α t ≤ x then
        h t x (x - sigmaTrunc α β t (x - y))
      else
        h t (α t) (α t - sigmaTrunc α β t (x - y)) + (α t - x) / (α t - x + 1) :=
  rfl

/-- Branch formula for `auxNonlinearity` when $x > \beta(t)$. -/
lemma auxNonlinearity_of_gt {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ} {t : ℕ} {x : ℝ} (y : ℝ)
    (hx : β t < x) :
    auxNonlinearity h α β t x y =
      h t (β t) (β t - sigmaTrunc α β t (x - y)) - (x - β t) / (x - β t + 1) := by
  rw [auxNonlinearity_apply]
  split_ifs
  rfl

/-- Branch formula for `auxNonlinearity` when $\alpha(t) \le x \le \beta(t)$. -/
lemma auxNonlinearity_of_mem_Icc {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ} {t : ℕ} {x : ℝ} (y : ℝ)
    (hx₁ : α t ≤ x) (hx₂ : x ≤ β t) :
    auxNonlinearity h α β t x y = h t x (x - sigmaTrunc α β t (x - y)) := by
  rw [auxNonlinearity_apply]
  split_ifs <;> linarith

/-- Branch formula for `auxNonlinearity` when $x < \alpha(t)$ and $\alpha(t) \le \beta(t)$. -/
lemma auxNonlinearity_of_lt {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ} {t : ℕ}
    (hαβ : α t ≤ β t) {x : ℝ} (y : ℝ) (hx : x < α t) :
    auxNonlinearity h α β t x y =
      h t (α t) (α t - sigmaTrunc α β t (x - y)) + (α t - x) / (α t - x + 1) := by
  rw [auxNonlinearity_apply]
  split_ifs <;> linarith

/-- Coincidence with $h$: if $\alpha(t) \le x \le \beta(t)$ and
$\alpha(t - 1) \le z \le \beta(t - 1)$, then $\tilde{h}(t, x, x - z) = h(t, x, x - z)$. -/
lemma auxNonlinearity_eq_of_bounds {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ} {t : ℕ} {x z : ℝ}
    (hx₁ : α t ≤ x) (hx₂ : x ≤ β t) (hz₁ : α (t - 1) ≤ z) (hz₂ : z ≤ β (t - 1)) :
    auxNonlinearity h α β t x (x - z) = h t x (x - z) := by
  rw [auxNonlinearity_of_mem_Icc (x - z) hx₁ hx₂]
  have hsub : x - (x - z) = z := by ring
  rw [hsub, sigmaTrunc_of_mem_Icc hz₁ hz₂]

/-- Unified clamping formula for `auxNonlinearity`: when $\alpha(t) \le \beta(t)$,
$\tilde{h}(t, x, y)$ equals
$h(t, \mathrm{clamp}(x), \mathrm{clamp}(x) - \sigma(t, x - y)) - \theta_+(x) + \theta_-(x)$,
where $\theta_+(x) = \frac{\max(0, x - \beta(t))}{\max(0, x - \beta(t)) + 1}$ and
$\theta_-(x) = \frac{\max(0, \alpha(t) - x)}{\max(0, \alpha(t) - x) + 1}$. -/
lemma auxNonlinearity_eq_clamped {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ} {t : ℕ}
    (hαβ : α t ≤ β t) (x y : ℝ) :
    auxNonlinearity h α β t x y =
      h t (max (α t) (min (β t) x))
          (max (α t) (min (β t) x) - sigmaTrunc α β t (x - y)) -
        max 0 (x - β t) / (max 0 (x - β t) + 1) +
        max 0 (α t - x) / (max 0 (α t - x) + 1) := by
  rw [auxNonlinearity_apply]
  split_ifs with h1 h2
  · have hc : max (α t) (min (β t) x) = β t := by
      rw [min_eq_left h1.le, max_eq_right hαβ]
    have hp : max 0 (x - β t) = x - β t := max_eq_right (sub_nonneg.mpr h1.le)
    have hn : max 0 (α t - x) = 0 := max_eq_left (sub_nonpos.mpr (hαβ.trans h1.le))
    rw [hc, hp, hn, zero_div, add_zero]
  · have hle : x ≤ β t := not_lt.mp h1
    have hc : max (α t) (min (β t) x) = x := by
      rw [min_eq_right hle, max_eq_right h2]
    have hp : max 0 (x - β t) = 0 := max_eq_left (sub_nonpos.mpr hle)
    have hn : max 0 (α t - x) = 0 := max_eq_left (sub_nonpos.mpr h2)
    rw [hc, hp, hn, zero_div, sub_zero, add_zero]
  · have hlt : x < α t := not_le.mp h2
    have hle : x ≤ β t := hlt.le.trans hαβ
    have hc : max (α t) (min (β t) x) = α t := by
      rw [min_eq_right hle, max_eq_left hlt.le]
    have hp : max 0 (x - β t) = 0 := max_eq_left (sub_nonpos.mpr hle)
    have hn : max 0 (α t - x) = α t - x := max_eq_right (sub_nonneg.mpr hlt.le)
    rw [hc, hp, hn, zero_div, sub_zero]

/-- Continuity of `(x, y) ↦ auxNonlinearity h α β t x y` on $\mathbb{R}^2$ whenever
$h(t, \cdot, \cdot)$ is continuous, $\alpha(t) \le \beta(t)$, and
$\alpha(t - 1) \le \beta(t - 1)$. -/
theorem continuous_auxNonlinearity {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ} {t : ℕ}
    (hh : Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hαβ_t : α t ≤ β t) (hαβ_prev : α (t - 1) ≤ β (t - 1)) :
    Continuous fun p : ℝ × ℝ ↦ auxNonlinearity h α β t p.1 p.2 := by
  have heq :
      (fun p : ℝ × ℝ ↦ auxNonlinearity h α β t p.1 p.2) =
        fun p : ℝ × ℝ ↦
          h t (max (α t) (min (β t) p.1))
              (max (α t) (min (β t) p.1) - sigmaTrunc α β t (p.1 - p.2)) -
            max 0 (p.1 - β t) / (max 0 (p.1 - β t) + 1) +
            max 0 (α t - p.1) / (max 0 (α t - p.1) + 1) := by
    funext p
    exact auxNonlinearity_eq_clamped hαβ_t p.1 p.2
  rw [heq]
  have hclamp : Continuous fun p : ℝ × ℝ ↦ max (α t) (min (β t) p.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hsig : Continuous fun p : ℝ × ℝ ↦ sigmaTrunc α β t (p.1 - p.2) :=
    (continuous_sigmaTrunc hαβ_prev).comp (continuous_fst.sub continuous_snd)
  have hh_comp :
      Continuous fun p : ℝ × ℝ ↦
        h t (max (α t) (min (β t) p.1))
          (max (α t) (min (β t) p.1) - sigmaTrunc α β t (p.1 - p.2)) :=
    hh.comp (hclamp.prodMk (hclamp.sub hsig))
  have hpos_term :
      Continuous fun p : ℝ × ℝ ↦ max 0 (p.1 - β t) / (max 0 (p.1 - β t) + 1) := by
    refine Continuous.div (continuous_const.max (continuous_fst.sub continuous_const))
      ((continuous_const.max (continuous_fst.sub continuous_const)).add continuous_const) ?_
    intro p
    linarith [le_max_left (0 : ℝ) (p.1 - β t)]
  have hneg_term :
      Continuous fun p : ℝ × ℝ ↦ max 0 (α t - p.1) / (max 0 (α t - p.1) + 1) := by
    refine Continuous.div (continuous_const.max (continuous_const.sub continuous_fst))
      ((continuous_const.max (continuous_const.sub continuous_fst)).add continuous_const) ?_
    intro p
    linarith [le_max_left (0 : ℝ) (α t - p.1)]
  exact (hh_comp.sub hpos_term).add hneg_term

/-- For a fixed $t$ with $\alpha(t) \le \beta(t)$ and $\alpha(t - 1) \le \beta(t - 1)$,
if $h(t, \cdot, \cdot)$ is continuous on $\mathbb{R}^2$, then $\tilde{h}(t, \cdot, \cdot)$ is
uniformly bounded on $\mathbb{R}^2$ (via the extreme value theorem on the compact box
$[\alpha(t), \beta(t)] \times [\alpha(t) - \beta(t - 1), \beta(t) - \alpha(t - 1)]$). -/
lemma exists_bound_auxNonlinearity_at {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ} {t : ℕ}
    (hh : Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hαβ_t : α t ≤ β t) (hαβ_prev : α (t - 1) ≤ β (t - 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |auxNonlinearity h α β t x y| ≤ M := by
  let K : Set (ℝ × ℝ) :=
    Set.Icc (α t) (β t) ×ˢ Set.Icc (α t - β (t - 1)) (β t - α (t - 1))
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(α t, α t - β (t - 1)), ⟨le_rfl, hαβ_t⟩, ⟨le_rfl, by linarith⟩⟩
  have hcont_abs : Continuous fun p : ℝ × ℝ ↦ |h t p.1 p.2| := hh.abs
  obtain ⟨p₀, -, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont_abs.continuousOn
  refine ⟨|h t p₀.1 p₀.2| + 1, by positivity, fun x y ↦ ?_⟩
  rw [auxNonlinearity_eq_clamped hαβ_t]
  set cx : ℝ := max (α t) (min (β t) x)
  set sz : ℝ := sigmaTrunc α β t (x - y)
  have hcx_mem : cx ∈ Set.Icc (α t) (β t) :=
    ⟨le_max_left _ _, max_le hαβ_t (min_le_left _ _)⟩
  have hsz_mem : sz ∈ Set.Icc (α (t - 1)) (β (t - 1)) :=
    sigmaTrunc_mem_Icc hαβ_prev (x - y)
  have hp_mem : (cx, cx - sz) ∈ K :=
    ⟨hcx_mem, ⟨by linarith [hcx_mem.1, hsz_mem.2], by linarith [hcx_mem.2, hsz_mem.1]⟩⟩
  have hh_bound : |h t cx (cx - sz)| ≤ |h t p₀.1 p₀.2| := hp₀_max hp_mem
  have h1_nonneg : 0 ≤ max 0 (x - β t) / (max 0 (x - β t) + 1) :=
    div_nonneg (le_max_left 0 _) (by linarith [le_max_left (0 : ℝ) (x - β t)])
  have h1_le : max 0 (x - β t) / (max 0 (x - β t) + 1) ≤ 1 := by
    rw [div_le_one (by linarith [le_max_left (0 : ℝ) (x - β t)])]
    linarith
  have h2_nonneg : 0 ≤ max 0 (α t - x) / (max 0 (α t - x) + 1) :=
    div_nonneg (le_max_left 0 _) (by linarith [le_max_left (0 : ℝ) (α t - x)])
  have h2_le : max 0 (α t - x) / (max 0 (α t - x) + 1) ≤ 1 := by
    rw [div_le_one (by linarith [le_max_left (0 : ℝ) (α t - x)])]
    linarith
  have hdiff_abs :
      |- (max 0 (x - β t) / (max 0 (x - β t) + 1)) +
          max 0 (α t - x) / (max 0 (α t - x) + 1)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |h t cx (cx - sz) - max 0 (x - β t) / (max 0 (x - β t) + 1) +
        max 0 (α t - x) / (max 0 (α t - x) + 1)|
        = |h t cx (cx - sz) + (- (max 0 (x - β t) / (max 0 (x - β t) + 1)) +
            max 0 (α t - x) / (max 0 (α t - x) + 1))| := by ring_nf
    _ ≤ |h t cx (cx - sz)| +
          |- (max 0 (x - β t) / (max 0 (x - β t) + 1)) +
            max 0 (α t - x) / (max 0 (α t - x) + 1)| := abs_add_le _ _
    _ ≤ |h t p₀.1 p₀.2| + 1 := add_le_add hh_bound hdiff_abs

/-- Global extreme-value bound: if $h(t, \cdot, \cdot)$ is continuous on $\mathbb{R}^2$ for
each $t \in [1, T + 1]$ and $\alpha \le \beta$ on $[0, T + 2]$, then there exists $M > 0$ such
that $|\tilde{h}(t, x, y)| \le M$ for all $t \in [1, T + 1]$ and all $(x, y) \in \mathbb{R}^2$. -/
theorem exists_pos_bound_auxNonlinearity {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {α β : ℕ → ℝ}
    (hh_cont : ∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hαβ : ∀ t ∈ discreteDomain T, α t ≤ β t) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ discreteInterior T, ∀ x y : ℝ,
      |auxNonlinearity h α β t x y| ≤ M := by
  classical
  have hloc : ∀ t ∈ discreteInterior T,
      ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |auxNonlinearity h α β t x y| ≤ M := by
    intro t ht
    have ht_dom : t ∈ discreteDomain T := discreteInterior_subset_discreteDomain T ht
    have ht_prev_dom : t - 1 ∈ discreteDomain T := by
      rw [mem_discreteDomain_iff] at ht_dom ⊢
      omega
    exact exists_bound_auxNonlinearity_at (hh_cont t ht) (hαβ t ht_dom) (hαβ (t - 1) ht_prev_dom)
  choose Mfun hMpos hMbound using fun t (ht : t ∈ discreteInterior T) ↦ hloc t ht
  let S : Finset ℕ := Finset.Icc 1 (T + 1)
  let M : ℝ := 1 + ∑ t ∈ S, if ht : t ∈ discreteInterior T then Mfun t ht else 0
  have hM_pos : 0 < M := by
    have hsum_nonneg :
        0 ≤ ∑ t ∈ S, if ht : t ∈ discreteInterior T then Mfun t ht else 0 := by
      refine Finset.sum_nonneg fun t _ ↦ ?_
      split_ifs with ht
      · exact (hMpos t ht).le
      · exact le_rfl
    linarith
  refine ⟨M, hM_pos, fun t ht x y ↦ ?_⟩
  have htS : t ∈ S := by
    rw [mem_discreteInterior_iff] at ht
    exact Finset.mem_Icc.mpr ht
  have hterm_le :
      Mfun t ht ≤ ∑ s ∈ S, if hs : s ∈ discreteInterior T then Mfun s hs else 0 := by
    have heq : Mfun t ht = (if hs : t ∈ discreteInterior T then Mfun t hs else 0) := by
      split_ifs
      rfl
    rw [heq]
    refine Finset.single_le_sum
      (f := fun s ↦ if hs : s ∈ discreteInterior T then Mfun s hs else 0) (fun s _ ↦ ?_) htS
    split_ifs with hs
    · exact (hMpos s hs).le
    · exact le_rfl
  exact (hMbound t ht x y).trans (by linarith)

/-- A function $u : \mathbb{N} \to \mathbb{R}$ is a solution of the auxiliary boundary value
problem on $[0, T + 2]$ if
$$
  u^{\Delta\Delta}(t - 1) + \tilde{h}(t, u(t), u^\Delta(t - 1)) = 0
  \quad \text{for all } t \in [1, T + 1],
$$
together with $u^\Delta(0) = 0$ and $u(T + 2) = g(T + 2)$. -/
def IsAuxSolution (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (α β g u : ℕ → ℝ) : Prop :=
  IsBVPSolution T (auxNonlinearity h α β) g u

/-- Definitional equality for `IsAuxSolution`. -/
lemma isAuxSolution_def (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (α β g u : ℕ → ℝ) :
    IsAuxSolution T h α β g u = IsBVPSolution T (auxNonlinearity h α β) g u :=
  rfl

/-- Characterization of `IsAuxSolution`. -/
@[simp, grind =]
lemma isAuxSolution_iff {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {α β g u : ℕ → ℝ} :
    IsAuxSolution T h α β g u ↔
      (∀ t ∈ discreteInterior T,
        secondDeltaDeriv u (t - 1) +
          auxNonlinearity h α β t (u t) (deltaDeriv u (t - 1)) = 0) ∧
        deltaDeriv u 0 = 0 ∧ u (T + 2) = g (T + 2) :=
  Iff.rfl

/-- For any function $u$ satisfying $\alpha(t) \le u(t) \le \beta(t)$ on $[0, T + 2]$, $u$ solves
the boundary value problem for $h$ if and only if $u$ solves the auxiliary problem for
$\tilde{h}$. -/
theorem isBVPSolution_iff_isAuxSolution_of_between {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ}
    {α β g u : ℕ → ℝ} (hbound : ∀ t ∈ discreteDomain T, α t ≤ u t ∧ u t ≤ β t) :
    IsBVPSolution T h g u ↔ IsAuxSolution T h α β g u := by
  have heq : ∀ t ∈ discreteInterior T,
      auxNonlinearity h α β t (u t) (deltaDeriv u (t - 1)) =
        h t (u t) (deltaDeriv u (t - 1)) := by
    intro t ht
    have ht_dom : t ∈ discreteDomain T := discreteInterior_subset_discreteDomain T ht
    have ht_prev_dom : t - 1 ∈ discreteDomain T := by
      rw [mem_discreteDomain_iff] at ht_dom ⊢
      omega
    have hprev : α (t - 1) ≤ u (t - 1) ∧ u (t - 1) ≤ β (t - 1) := hbound (t - 1) ht_prev_dom
    have hcur : α t ≤ u t ∧ u t ≤ β t := hbound t ht_dom
    have hdelta : deltaDeriv u (t - 1) = u t - u (t - 1) := by
      rw [deltaDeriv_apply, Nat.sub_add_cancel (mem_discreteInterior_iff.mp ht).1]
    rw [hdelta]
    exact auxNonlinearity_eq_of_bounds hcur.1 hcur.2 hprev.1 hprev.2
  simp only [isBVPSolution_iff, isAuxSolution_iff]
  constructor
  · rintro ⟨hde, h0, hT⟩
    exact ⟨fun t ht ↦ by rw [heq t ht]; exact hde t ht, h0, hT⟩
  · rintro ⟨hde, h0, hT⟩
    exact ⟨fun t ht ↦ by rw [← heq t ht]; exact hde t ht, h0, hT⟩

end Papers.arxiv_2506_16526
