module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Logunov and Dmitrii Zakharov,
   "A fractal-like configuration of point-line pairs for the minimal distance problem",
   arXiv:2511.10509 (v1, main.tex), https://arxiv.org/abs/2511.10509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_10509.ConfigurationSpace

/-!
# Vertical Strip Geometry and Exponential Estimates (`arXiv:2511.10509v1`)

This module formalizes, under standard Lean axioms, the sloped vertical strips $T(p, \theta)$,
axis-aligned local exclusion squares $Q(p, r)$, pairwise strip intersection containment inside
$Q(p, \frac{1}{4\sqrt{N}})$, and elementary exponential bounds for $(1 - 2\delta)^k$ used in
the proof of `\label{lem1}` in *A fractal-like configuration of point-line pairs for the minimal
distance problem* by Alexander Logunov and Dmitrii Zakharov (`arXiv:2511.10509v1`).

## Main declarations

- **Vertical strips and local exclusion squares**:
  - `Papers.arxiv_2511_10509.vertStrip`, `Papers.arxiv_2511_10509.vertStrip_def`,
    `Papers.arxiv_2511_10509.mem_vertStrip_iff`, `Papers.arxiv_2511_10509.self_mem_vertStrip`,
    `Papers.arxiv_2511_10509.vertStrip_eq_add`: the sloped vertical strip
    $T(p, \theta) = p + (1, \theta)\mathbb{R} + \{0\} \times [-\delta, \delta]$ of vertical width
    $2\delta$ through $p$.
  - `Papers.arxiv_2511_10509.localSquare`, `Papers.arxiv_2511_10509.localSquare_def`,
    `Papers.arxiv_2511_10509.mem_localSquare_iff`,
    `Papers.arxiv_2511_10509.self_mem_localSquare`: the closed square
    $Q(p, r) = p + [-r, r]^2$ centered at $p$.
  - `Papers.arxiv_2511_10509.vertStrip_inter_subset_localSquare`: pairwise intersection bound
    $T(p, \theta_j) \cap T(p, \theta_{j'}) \subseteq Q(p, \frac{1}{4\sqrt{N}})$ for distinct grid
    slopes $\theta_j = 8 j \delta \sqrt{N}$.
- **Exponential comparison for $(1 - 2\delta)^k$**:
  - `Papers.arxiv_2511_10509.one_sub_two_mul_pow_lt_exp`: shows $(1 - 2\delta)^{N - 1} <
    \exp(-2\delta(N - 1))$ for $\delta \in (0, 1 / 2)$ and $N \ge 2$.
  - `Papers.arxiv_2511_10509.exp_neg_three_mul_le_one_sub_two_mul_pow`: elementary lower bound
    $\exp(-3\delta k) \le (1 - 2\delta)^k$ for $0 \le \delta \le 1 / 6$.

## Source correspondence

- Section 2 (`arXiv:2511.10509v1`, proof of `\label{lem1}`):
  `Papers.arxiv_2511_10509.vertStrip`, `Papers.arxiv_2511_10509.vertStrip_eq_add`,
  `Papers.arxiv_2511_10509.localSquare`,
  `Papers.arxiv_2511_10509.vertStrip_inter_subset_localSquare`,
  `Papers.arxiv_2511_10509.exp_neg_three_mul_le_one_sub_two_mul_pow`.

## Formalization Notes

- In the proof of `\label{lem1}` (`main.tex`, line 219), the displayed estimate writes
  $(1 - 2\delta)^{N - 1} \ge \exp(-2\delta(N - 1))$, which reverses the standard convexity
  inequality $1 - x < e^{-x}$ for $x = 2\delta > 0$
  (`Papers.arxiv_2511_10509.one_sub_two_mul_pow_lt_exp`). For $0 \le \delta \le 1 / 6$, the
  elementary bound $(1 - 2\delta)^k \ge \exp(-3\delta k)$
  (`Papers.arxiv_2511_10509.exp_neg_three_mul_le_one_sub_two_mul_pow`) supplies the valid
  exponential lower bound needed downstream.
-/

public section

namespace Papers.arxiv_2511_10509

open EuclideanGeometry

/-! ### Vertical strips $T(p, \theta)$ and local squares $Q(p, r)$ -/

/-- Vertical strip $T(p, \theta) = \{q \in \mathbb{R}^2 : |q_1 - p_1 - \theta (q_0 - p_0)| \le
\delta\}$ of vertical half-width $\delta$ through $p$ at slope $\theta$. -/
@[expose] def vertStrip (δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | |q 1 - p 1 - θ * (q 0 - p 0)| ≤ δ}

/-- Definitional expansion of `Papers.arxiv_2511_10509.vertStrip`. -/
theorem vertStrip_def (δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    vertStrip δ p θ = {q | |q 1 - p 1 - θ * (q 0 - p 0)| ≤ δ} := rfl

@[simp, grind =]
theorem mem_vertStrip_iff {δ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ vertStrip δ p θ ↔ |q 1 - p 1 - θ * (q 0 - p 0)| ≤ δ := Iff.rfl

/-- For $\delta \ge 0$, the center point $p$ belongs to
`Papers.arxiv_2511_10509.vertStrip δ p θ`. -/
theorem self_mem_vertStrip {δ : ℝ} (hδ : 0 ≤ δ) (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    p ∈ vertStrip δ p θ := by
  simp [hδ]

/-- Equivalence between `Papers.arxiv_2511_10509.vertStrip δ p θ` and the Minkowski-sum
parametrization $p + (1, \theta)\mathbb{R} + \{0\} \times [-\delta, \delta]$. -/
theorem vertStrip_eq_add (δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ vertStrip δ p θ ↔
      ∃ t : ℝ, ∃ s ∈ Set.Icc (-δ) δ, q = planarPoint (p 0 + t) (p 1 + θ * t + s) := by
  rw [mem_vertStrip_iff]
  constructor
  · intro h
    refine ⟨q 0 - p 0, q 1 - p 1 - θ * (q 0 - p 0), abs_le.mp h, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, planarPoint_apply_zero]
      ring
    · simp only [Fin.mk_one, planarPoint_apply_one]
      ring
  · rintro ⟨t, s, hs, rfl⟩
    simp only [planarPoint_apply_zero, planarPoint_apply_one]
    have heq : p 1 + θ * t + s - p 1 - θ * (p 0 + t - p 0) = s := by ring
    rw [heq]
    exact abs_le.mpr hs

/-- Axis-aligned closed square $Q(p, r) = p + [-r, r]^2$ of coordinate radius $r$ centered at $p$
in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def localSquare (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | |q 0 - p 0| ≤ r ∧ |q 1 - p 1| ≤ r}

/-- Definitional expansion of `Papers.arxiv_2511_10509.localSquare`. -/
theorem localSquare_def (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    localSquare p r = {q | |q 0 - p 0| ≤ r ∧ |q 1 - p 1| ≤ r} := rfl

@[simp, grind =]
theorem mem_localSquare_iff {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ localSquare p r ↔ |q 0 - p 0| ≤ r ∧ |q 1 - p 1| ≤ r := Iff.rfl

/-- For $r \ge 0$, the center point $p$ belongs to
`Papers.arxiv_2511_10509.localSquare p r`. -/
theorem self_mem_localSquare (p : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    p ∈ localSquare p r := by
  simp [hr]

private lemma vertStrip_inter_subset_localSquare_of_lt {δ : ℝ} {N M j j' : ℕ}
    (p : EuclideanSpace ℝ (Fin 2)) (hδ : 0 < δ) (hN : 0 < N)
    (hjj' : j < j') (hj'M : j' ≤ M)
    (hM : (M : ℝ) ≤ 1 / (8 * δ * Real.sqrt (N : ℝ))) :
    vertStrip δ p (8 * (j : ℝ) * δ * Real.sqrt (N : ℝ)) ∩
      vertStrip δ p (8 * (j' : ℝ) * δ * Real.sqrt (N : ℝ)) ⊆
        localSquare p (1 / (4 * Real.sqrt (N : ℝ))) := by
  intro q ⟨hqj, hqj'⟩
  rw [mem_vertStrip_iff] at hqj hqj'
  rw [mem_localSquare_iff]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hstep_pos : 0 < 8 * δ * Real.sqrt (N : ℝ) := by positivity
  have hM_mul : (M : ℝ) * (8 * δ * Real.sqrt (N : ℝ)) ≤ 1 :=
    (le_div_iff₀ hstep_pos).mp hM
  have hj_lt : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hjj'
  have hj'_le : (j' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj'M
  set s := Real.sqrt (N : ℝ)
  set θ₁ := 8 * (j : ℝ) * δ * s
  set θ₂ := 8 * (j' : ℝ) * δ * s
  have hθ_diff : 8 * δ * s ≤ θ₂ - θ₁ := by
    have : θ₂ - θ₁ = ((j' : ℝ) - (j : ℝ)) * (8 * δ * s) := by simp only [θ₁, θ₂]; ring
    rw [this]
    nlinarith
  have hdiff_abs : |(θ₂ - θ₁) * (q 0 - p 0)| ≤ 2 * δ := by
    have halg : (θ₂ - θ₁) * (q 0 - p 0) =
        (q 1 - p 1 - θ₁ * (q 0 - p 0)) - (q 1 - p 1 - θ₂ * (q 0 - p 0)) := by ring
    rw [halg]
    exact (abs_sub _ _).trans (by linarith)
  have hx_mul : (8 * δ * s) * |q 0 - p 0| ≤ 2 * δ := by
    have hθ_pos : 0 ≤ θ₂ - θ₁ := by linarith
    rw [abs_mul, abs_of_nonneg hθ_pos] at hdiff_abs
    exact (mul_le_mul_of_nonneg_right hθ_diff (abs_nonneg _)).trans hdiff_abs
  have hx : |q 0 - p 0| ≤ 1 / (4 * s) := by
    rw [le_div_iff₀ (by positivity)]
    have : (2 * δ) * (4 * s) = (8 * δ * s) * 1 := by ring
    nlinarith [abs_nonneg (q 0 - p 0)]
  refine ⟨hx, ?_⟩
  have hθ₁_nonneg : 0 ≤ θ₁ := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    positivity
  have hθ₁_le : θ₁ ≤ 1 - 8 * δ * s := by
    have hθ₂_le : θ₂ ≤ 1 := by
      have : θ₂ = (j' : ℝ) * (8 * δ * s) := by simp only [θ₂]; ring
      rw [this]
      exact (mul_le_mul_of_nonneg_right hj'_le hstep_pos.le).trans hM_mul
    linarith
  have hprod_le : θ₁ * |q 0 - p 0| ≤ (1 - 8 * δ * s) * (1 / (4 * s)) :=
    mul_le_mul hθ₁_le hx (abs_nonneg _) (by linarith)
  have hrhs : δ + (1 - 8 * δ * s) * (1 / (4 * s)) = 1 / (4 * s) - δ := by
    field_simp
    ring
  calc |q 1 - p 1|
      = |(q 1 - p 1 - θ₁ * (q 0 - p 0)) + θ₁ * (q 0 - p 0)| := by congr 1; ring
    _ ≤ |q 1 - p 1 - θ₁ * (q 0 - p 0)| + |θ₁ * (q 0 - p 0)| :=
        abs_add_le (q 1 - p 1 - θ₁ * (q 0 - p 0)) (θ₁ * (q 0 - p 0))
    _ = |q 1 - p 1 - θ₁ * (q 0 - p 0)| + θ₁ * |q 0 - p 0| := by
        rw [abs_mul, abs_of_nonneg hθ₁_nonneg]
    _ ≤ δ + (1 - 8 * δ * s) * (1 / (4 * s)) := add_le_add hqj hprod_le
    _ = 1 / (4 * s) - δ := hrhs
    _ ≤ 1 / (4 * s) := by linarith

/-- For distinct slope indices $j \neq j'$ bounded by $M \le \frac{1}{8\delta\sqrt{N}}$ with
$\delta > 0$ and $N > 0$, the vertical strips at slopes $\theta_j = 8 j \delta \sqrt{N}$ and
$\theta_{j'} = 8 j' \delta \sqrt{N}$ through $p$ intersect only inside the square
`Papers.arxiv_2511_10509.localSquare p (1 / (4 * Real.sqrt N))`. -/
theorem vertStrip_inter_subset_localSquare {δ : ℝ} {N M j j' : ℕ}
    (p : EuclideanSpace ℝ (Fin 2)) (hδ : 0 < δ) (hN : 0 < N)
    (hj : j ≤ M) (hj' : j' ≤ M) (hne : j ≠ j')
    (hM : (M : ℝ) ≤ 1 / (8 * δ * Real.sqrt (N : ℝ))) :
    vertStrip δ p (8 * (j : ℝ) * δ * Real.sqrt (N : ℝ)) ∩
      vertStrip δ p (8 * (j' : ℝ) * δ * Real.sqrt (N : ℝ)) ⊆
        localSquare p (1 / (4 * Real.sqrt (N : ℝ))) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact vertStrip_inter_subset_localSquare_of_lt p hδ hN hlt hj' hM
  · rw [Set.inter_comm]
    exact vertStrip_inter_subset_localSquare_of_lt p hδ hN hgt hj hM

/-! ### Exponential comparison for $(1 - 2\delta)^k$ -/

/-- For $\delta \in (0, 1 / 2)$ and $N \ge 2$, the strict inequality
$(1 - 2\delta)^{N - 1} < \exp(-2\delta(N - 1))$ holds because $1 - 2\delta < \exp(-2\delta)$. -/
theorem one_sub_two_mul_pow_lt_exp {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hN : 2 ≤ N) :
    (1 - 2 * δ) ^ (N - 1) < Real.exp (-2 * δ * ((N - 1 : ℕ) : ℝ)) := by
  have hne : -2 * δ ≠ 0 := by linarith
  have hbase : 1 - 2 * δ < Real.exp (-2 * δ) := by
    have hlt := Real.add_one_lt_exp hne
    linarith
  have hnonneg : 0 ≤ 1 - 2 * δ := by linarith
  have hk : N - 1 ≠ 0 := by omega
  calc (1 - 2 * δ) ^ (N - 1)
      < (Real.exp (-2 * δ)) ^ (N - 1) := pow_lt_pow_left₀ hbase hnonneg hk
    _ = Real.exp (((N - 1 : ℕ) : ℝ) * (-2 * δ)) := (Real.exp_nat_mul (-2 * δ) (N - 1)).symm
    _ = Real.exp (-2 * δ * ((N - 1 : ℕ) : ℝ)) := by congr 1; ring

/-- For $0 \le \delta \le 1 / 6$ and every $k \in \mathbb{N}$,
$\exp(-3\delta k) \le (1 - 2\delta)^k$. -/
theorem exp_neg_three_mul_le_one_sub_two_mul_pow {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 6) (k : ℕ) :
    Real.exp (-3 * δ * (k : ℝ)) ≤ (1 - 2 * δ) ^ k := by
  have hprod : 1 ≤ (1 + 3 * δ) * (1 - 2 * δ) := by nlinarith
  have hexp : 1 + 3 * δ ≤ Real.exp (3 * δ) := by
    linarith [Real.add_one_le_exp (3 * δ)]
  have h12 : 0 ≤ 1 - 2 * δ := by linarith
  have hmul : 1 ≤ Real.exp (3 * δ) * (1 - 2 * δ) :=
    hprod.trans (mul_le_mul_of_nonneg_right hexp h12)
  have hstep : Real.exp (-3 * δ) ≤ 1 - 2 * δ := by
    have h1 := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-3 * δ))
    have hc : Real.exp (-3 * δ) * (Real.exp (3 * δ) * (1 - 2 * δ)) = 1 - 2 * δ := by
      rw [← mul_assoc, ← Real.exp_add]
      norm_num
    linarith
  calc Real.exp (-3 * δ * (k : ℝ))
      = Real.exp ((k : ℝ) * (-3 * δ)) := by congr 1; ring
    _ = (Real.exp (-3 * δ)) ^ k := Real.exp_nat_mul (-3 * δ) k
    _ ≤ (1 - 2 * δ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) hstep k

end Papers.arxiv_2511_10509

end
