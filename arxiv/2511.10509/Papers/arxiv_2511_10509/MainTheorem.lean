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
import Papers.arxiv_2511_10509.ProbabilisticBound
import Papers.arxiv_2511_10509.RecursiveBound

/-!
# Polynomial-Gain Point-Line Configurations in the Unit Square and Cube (`arXiv:2511.10509v1`)

This module formalizes, under standard Lean axioms, the multi-scale amplification proof of the
configuration-space polynomial gain $n(\delta) \ge c \delta^{-1 - \gamma}$, the
two-way quantitative equivalence with Euclidean point-line separation in $[0, 1]^2$, the main
unit-square point-line theorem, and the higher-dimensional generalization to
$[0, 1]^d$ for all $d \ge 2$ from *A fractal-like configuration of point-line pairs for the minimal
distance problem* by Alexander Logunov and Dmitrii Zakharov (`arXiv:2511.10509v1`).

## Main declarations

- **Multi-scale amplification and configuration-space polynomial gain**:
  - `Papers.arxiv_2511_10509.exp_div_pow_mul_le_maxConfigCard`: $m$-fold iteration of a
    single-step amplification $n(\delta) \ge (e / w^2) n(\delta / w^2)$, yielding
    $n(\delta) \ge (\exp(m) / w^{2m}) n(\delta / w^{2m})$ for all $\delta \in (0, w^{2m}]$.
  - `Papers.arxiv_2511_10509.exists_constants_maxConfigCard_rpow_lower`: existence of
    $\gamma, c > 0$ such that $n(\delta) \ge c \delta^{-1 - \gamma}$ for all $\delta \in (0, 1)$.
- **Quantitative equivalence between $[0, 1]^2$ point-line pairs and $n(\delta)$**:
  - `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_of_le_maxConfigCard`: affine
    rescaling from $\Omega = [-1, 1]^2 \times [-1, 1]$ into $[0, 1]^2$ achieving pairwise
    Euclidean point-to-line distance at least $\delta / (2 \sqrt{2})$.
  - `Papers.arxiv_2511_10509.le_two_mul_maxConfigCard_of_unitSquare_point_line`:
    slope/reciprocal-slope pigeonhole partition showing $n \le 2 n(\delta)$ for any $n$ incident
    point-line pairs in $[0, 1]^2$ with pairwise Euclidean distance at least $\delta > 0$.
  - `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_of_maxConfigCard_rpow`,
    `Papers.arxiv_2511_10509.exists_constants_maxConfigCard_rpow_of_unitSquare_point_line`,
    `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_iff_maxConfigCard_rpow`:
    constructive quantitative reductions in both directions and full equivalence between
    polynomial-gain point-line separation in $[0, 1]^2$ and superlinear growth of $n(\delta)$ on
    $\Omega$.
- **Unit-square and unit-cube main theorems**:
  - `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_infDist_ge` and
    `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_infDist_ge_all`: existence of
    $c, \gamma > 0$ such that every $n \ge 2$ (and every $n \in \mathbb{N}$) admits $n$ incident
    point-line pairs in `EuclideanGeometry.unitCoordSquare` with pairwise Euclidean distance at
    least $c n^{\gamma - 1}$.
  - `Papers.arxiv_2511_10509.exists_point_line_pairs_unitCube_infDist_ge`: isometric
    coordinate-plane lifting yielding universal $c, \gamma > 0$ valid across all dimensions
    $d \ge 2$ and all $n \ge 2$ in $[0, 1]^d$.

## Source correspondence

- Abstract (`arXiv:2511.10509v1`, line 129) and Section 1 (`\label{thm:main}` and
  higher-dimensional $[0, 1]^d$ remark):
  `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_infDist_ge`,
  `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_infDist_ge_all`,
  `Papers.arxiv_2511_10509.exists_point_line_pairs_unitCube_infDist_ge`.
- Section 2 (`arXiv:2511.10509v1`, equivalence between `\label{thm:main}` and `\label{thm}`):
  `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_of_le_maxConfigCard`,
  `Papers.arxiv_2511_10509.le_two_mul_maxConfigCard_of_unitSquare_point_line`,
  `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_of_maxConfigCard_rpow`,
  `Papers.arxiv_2511_10509.exists_constants_maxConfigCard_rpow_of_unitSquare_point_line`,
  `Papers.arxiv_2511_10509.exists_point_line_pairs_unitSquare_iff_maxConfigCard_rpow`.
- Section 2 (`arXiv:2511.10509v1`, `\label{thm}` and its proof from `\label{lem1}` and
  `\label{lem2}`):
  `Papers.arxiv_2511_10509.exp_div_pow_mul_le_maxConfigCard`,
  `Papers.arxiv_2511_10509.exists_constants_maxConfigCard_rpow_lower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_10509

open EuclideanGeometry

/-! ### Iterative rescaling amplification and configuration-space polynomial gain -/

/-- Iterating a single-step vertical-separation amplification
$n(\delta) \ge (e / w^2) n(\delta / w^2)$ for $w \in (0, 1)$ across $m$ geometric scales gives
$n(\delta) \ge (\exp(m) / w^{2m}) n(\delta / w^{2m})$ for every $\delta \in (0, w^{2m}]$. -/
theorem exp_div_pow_mul_le_maxConfigCard {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : ∀ δ ∈ Set.Ioc (0 : ℝ) (w ^ 2),
      (Real.exp 1 / w ^ 2) * (maxConfigCard (δ / w ^ 2) : ℝ) ≤ (maxConfigCard δ : ℝ))
    (m : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (w ^ (2 * m))) :
    (Real.exp (m : ℝ) / w ^ (2 * m)) * (maxConfigCard (δ / w ^ (2 * m)) : ℝ) ≤
      (maxConfigCard δ : ℝ) := by
  induction m generalizing δ with
  | zero =>
    simp
  | succ m ih =>
    rcases hw with ⟨hw0, hw1⟩
    rcases hδ with ⟨hδ0, hδ_le⟩
    have hw2_pos : 0 < w ^ 2 := pow_pos hw0 2
    have hw2m_le_one : w ^ (2 * m) ≤ 1 := pow_le_one₀ hw0.le hw1.le
    have hpow_split : w ^ (2 * (m + 1)) = w ^ (2 * m) * w ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    have hδ_le_w2 : δ ≤ w ^ 2 := by
      calc δ ≤ w ^ (2 * (m + 1)) := hδ_le
        _ = w ^ (2 * m) * w ^ 2 := hpow_split
        _ ≤ 1 * w ^ 2 := mul_le_mul_of_nonneg_right hw2m_le_one hw2_pos.le
        _ = w ^ 2 := one_mul _
    have hδ_div : δ / w ^ 2 ∈ Set.Ioc (0 : ℝ) (w ^ (2 * m)) := by
      refine ⟨div_pos hδ0 hw2_pos, ?_⟩
      rw [div_le_iff₀ hw2_pos, ← hpow_split]
      exact hδ_le
    have h1 := hstep δ ⟨hδ0, hδ_le_w2⟩
    have h2 := ih hδ_div
    have hdiv_eq : δ / w ^ 2 / w ^ (2 * m) = δ / w ^ (2 * (m + 1)) := by
      rw [div_div, show w ^ 2 * w ^ (2 * m) = w ^ (2 * m) * w ^ 2 by ring, ← hpow_split]
    rw [hdiv_eq] at h2
    have hcoeff : (Real.exp ((m + 1 : ℕ) : ℝ) / w ^ (2 * (m + 1))) =
        (Real.exp 1 / w ^ 2) * (Real.exp (m : ℝ) / w ^ (2 * m)) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm (m : ℝ) 1, Real.exp_add, hpow_split]
      ring
    calc (Real.exp ((m + 1 : ℕ) : ℝ) / w ^ (2 * (m + 1))) *
          (maxConfigCard (δ / w ^ (2 * (m + 1))) : ℝ)
        = (Real.exp 1 / w ^ 2) *
            ((Real.exp (m : ℝ) / w ^ (2 * m)) *
              (maxConfigCard (δ / w ^ (2 * (m + 1))) : ℝ)) := by
          rw [hcoeff, mul_assoc]
      _ ≤ (Real.exp 1 / w ^ 2) * (maxConfigCard (δ / w ^ 2) : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (maxConfigCard δ : ℝ) := h1

/-- Polynomial improvement for extremal vertically separated configurations in $\Omega$: there
exist constants $\gamma > 0$ and $c > 0$ such that $n(\delta) \ge c \delta^{-1 - \gamma}$ for all
$\delta \in (0, 1)$. -/
theorem exists_constants_maxConfigCard_rpow_lower :
    ∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (maxConfigCard δ : ℝ) ≥ c * δ ^ (-1 - γ) := by
  obtain ⟨c₁, hc₁_pos, hlog_bound⟩ := exists_const_maxConfigCard_log_lower
  obtain ⟨C₂, hC₂_ge, hrescale⟩ := exists_const_maxConfigCard_rescale
  have hC₂_pos : 0 < C₂ := by linarith
  let K : ℝ := Real.exp 1 * c₁⁻¹ * C₂
  have hK_pos : 0 < K := by positivity
  let w : ℝ := (1 / (2 * C₂)) * Real.exp (-K)
  have hw_pos : 0 < w := by positivity
  have hexp_negK_lt_one : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hC₂w_eq : C₂ * w = (1 / 2 : ℝ) * Real.exp (-K) := by
    dsimp only [w]
    field_simp
  have hC₂w_pos : 0 < C₂ * w := by positivity
  have hC₂w_lt_one : C₂ * w < 1 := by
    rw [hC₂w_eq]
    linarith
  have hw_lt_one : w < 1 := by
    have hw_le_C₂w : w ≤ C₂ * w := le_mul_of_one_le_left hw_pos.le hC₂_ge
    exact hw_le_C₂w.trans_lt hC₂w_lt_one
  have hw_mem : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw_pos, hw_lt_one⟩
  have hlog_C₂w : K ≤ Real.log (1 / (C₂ * w)) := by
    have hinv_ge : Real.exp K ≤ 1 / (C₂ * w) := by
      rw [hC₂w_eq]
      have hprod : ((1 / 2 : ℝ) * Real.exp (-K)) * (2 * Real.exp K) = 1 := by
        calc ((1 / 2 : ℝ) * Real.exp (-K)) * (2 * Real.exp K)
            = Real.exp (-K) * Real.exp K := by ring
          _ = Real.exp (-K + K) := (Real.exp_add (-K) K).symm
          _ = 1 := by simp
      have hinv_eq : 1 / ((1 / 2 : ℝ) * Real.exp (-K)) = 2 * Real.exp K := by
        rw [div_eq_iff (by positivity)]
        linarith
      rw [hinv_eq]
      linarith [Real.exp_pos K]
    have hlog := Real.log_le_log (Real.exp_pos K) hinv_ge
    rwa [Real.log_exp] at hlog
  have hn_C₂w : Real.exp 1 * w⁻¹ ≤ (maxConfigCard (C₂ * w) : ℝ) := by
    have hb := hlog_bound (C₂ * w) ⟨hC₂w_pos, hC₂w_lt_one⟩
    have hmul : c₁ * (C₂ * w)⁻¹ * K ≤ c₁ * (C₂ * w)⁻¹ * Real.log (1 / (C₂ * w)) :=
      mul_le_mul_of_nonneg_left hlog_C₂w (by positivity)
    have hsimp : c₁ * (C₂ * w)⁻¹ * K = Real.exp 1 * w⁻¹ := by
      dsimp only [K]
      field_simp
    linarith
  have hstep : ∀ δ ∈ Set.Ioc (0 : ℝ) (w ^ 2),
      (Real.exp 1 / w ^ 2) * (maxConfigCard (δ / w ^ 2) : ℝ) ≤ (maxConfigCard δ : ℝ) := by
    intro δ ⟨hδ0, hδ_le⟩
    have hw2_lt_one : w ^ 2 < 1 := by nlinarith
    have hrec := hrescale w hw_mem δ ⟨hδ0, hδ_le.trans_lt hw2_lt_one⟩ hC₂w_lt_one hδ_le
    have hdiv_pos : 0 < δ / w ^ 2 := div_pos hδ0 (pow_pos hw_pos 2)
    have hcard_nonneg : (0 : ℝ) ≤ (maxConfigCard (δ / w ^ 2) : ℝ) := Nat.cast_nonneg _
    have hcoeff_le : Real.exp 1 / w ^ 2 ≤ w⁻¹ * (maxConfigCard (C₂ * w) : ℝ) := by
      calc Real.exp 1 / w ^ 2
          = w⁻¹ * (Real.exp 1 * w⁻¹) := by field_simp
        _ ≤ w⁻¹ * (maxConfigCard (C₂ * w) : ℝ) :=
            mul_le_mul_of_nonneg_left hn_C₂w (by positivity)
    exact (mul_le_mul_of_nonneg_right hcoeff_le hcard_nonneg).trans hrec
  let B : ℝ := Real.log (1 / w)
  have hB_pos : 0 < B := Real.log_pos (one_lt_one_div hw_pos hw_lt_one)
  let γ : ℝ := 1 / (2 * B)
  have hγ_pos : 0 < γ := by positivity
  let c : ℝ := Real.exp (-1) * w ^ 2
  have hc_pos : 0 < c := by positivity
  refine ⟨γ, hγ_pos, c, hc_pos, fun δ ⟨hδ0, hδ1⟩ ↦ ?_⟩
  let A : ℝ := Real.log (1 / δ)
  have hA_pos : 0 < A := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let m : ℕ := ⌊A / (2 * B)⌋₊
  have hm_le : (m : ℝ) ≤ A / (2 * B) := Nat.floor_le (by positivity)
  have hm_gt : A / (2 * B) - 1 < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (A / (2 * B))]
  have hexp_negB : Real.exp (-B) = w := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hw_pos), one_div, inv_inv]
  have hexp_negA : Real.exp (-A) = δ := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  have hw_pow_eq : ∀ k : ℕ, w ^ k = Real.exp (-(k : ℝ) * B) := by
    intro k
    rw [← hexp_negB, ← Real.exp_nat_mul]
    congr 1; ring
  have hδ_le_pow : δ ≤ w ^ (2 * m) := by
    have h2mB : (m : ℝ) * (2 * B) ≤ A := (le_div_iff₀ (by positivity)).mp hm_le
    rw [← hexp_negA, hw_pow_eq (2 * m)]
    push_cast
    exact Real.exp_le_exp.mpr (by linarith)
  have hiter := exp_div_pow_mul_le_maxConfigCard hw_mem hstep m ⟨hδ0, hδ_le_pow⟩
  have hone_le_rem : (1 : ℝ) ≤ (maxConfigCard (δ / w ^ (2 * m)) : ℝ) := by
    exact_mod_cast one_le_maxConfigCard (div_pos hδ0 (pow_pos hw_pos (2 * m)))
  have hiter' : Real.exp (m : ℝ) / w ^ (2 * m) ≤ (maxConfigCard δ : ℝ) := by
    calc Real.exp (m : ℝ) / w ^ (2 * m)
        = (Real.exp (m : ℝ) / w ^ (2 * m)) * 1 := (mul_one _).symm
      _ ≤ (Real.exp (m : ℝ) / w ^ (2 * m)) * (maxConfigCard (δ / w ^ (2 * m)) : ℝ) :=
          mul_le_mul_of_nonneg_left hone_le_rem (by positivity)
      _ ≤ (maxConfigCard δ : ℝ) := hiter
  have hlhs_exp : Real.exp (m : ℝ) / w ^ (2 * m) = Real.exp ((m : ℝ) + 2 * (m : ℝ) * B) := by
    rw [hw_pow_eq (2 * m), ← Real.exp_sub]
    push_cast
    congr 1; ring
  have hrhs_exp : c * δ ^ (-1 - γ) = Real.exp ((-1 - 2 * B) + (1 + γ) * A) := by
    have hA_eq : A = -Real.log δ := by
      dsimp only [A]
      rw [one_div, Real.log_inv]
    have hw2_exp : w ^ 2 = Real.exp (-2 * B) := by
      simpa using hw_pow_eq 2
    rw [show c = Real.exp (-1) * w ^ 2 from rfl, hw2_exp, Real.rpow_def_of_pos hδ0,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hA_eq]
    ring
  have hexp_ineq : (-1 - 2 * B) + (1 + γ) * A ≤ (m : ℝ) + 2 * (m : ℝ) * B := by
    have h1 : γ * A - 1 < (m : ℝ) := by
      have hγA : γ * A = A / (2 * B) := by dsimp only [γ]; ring
      linarith
    have h2 : A - 2 * B < 2 * (m : ℝ) * B := by
      have hm_mul := mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < 2 * B)
      have hcancel : (A / (2 * B) - 1) * (2 * B) = A - 2 * B := by
        field_simp
      rw [hcancel] at hm_mul
      linarith
    linarith
  calc c * δ ^ (-1 - γ)
      = Real.exp ((-1 - 2 * B) + (1 + γ) * A) := hrhs_exp
    _ ≤ Real.exp ((m : ℝ) + 2 * (m : ℝ) * B) := Real.exp_le_exp.mpr hexp_ineq
    _ = Real.exp (m : ℝ) / w ^ (2 * m) := hlhs_exp.symm
    _ ≤ (maxConfigCard δ : ℝ) := hiter'

/-! ### Quantitative equivalence between $[0, 1]^2$ point-line pairs and $n(\delta)$ -/

/-- Rescaling $\Omega = [-1, 1]^2 \times [-1, 1]$ into $[0, 1]^2$ via
$(x, y) \mapsto ((x + 1) / 2, (y + 1) / 2)$ converts any $\delta$-vertically separated
configuration bound $n \le n(\delta)$ ($\delta > 0$) into $n$ incident point-line pairs in
$[0, 1]^2$ with pairwise Euclidean point-to-line distance at least $\delta / (2 \sqrt{2})$. -/
theorem exists_point_line_pairs_unitSquare_of_le_maxConfigCard {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hn : n ≤ maxConfigCard δ) :
    ∃ (p : Fin n → EuclideanSpace ℝ (Fin 2))
      (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) ∧
      (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
      (∀ i, p i ∈ ℓ i) ∧
      (∀ i j, i ≠ j →
        Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥
          δ / (2 * Real.sqrt 2)) := by
  obtain ⟨X, hX_sub, hX_sep, hX_card⟩ := exists_config_card_eq_maxConfigCard hδ
  have hnX : n ≤ X.card := hX_card ▸ hn
  let e : Fin X.card ≃ X := X.equivFin.symm
  let ω : Fin n → EuclideanSpace ℝ (Fin 2) × ℝ := fun i ↦ (e (Fin.castLE hnX i)).1
  have hω_mem : ∀ i, ω i ∈ X := fun i ↦ (e (Fin.castLE hnX i)).2
  have hω_inj : Function.Injective ω := by
    intro i j hij
    have he := e.injective (Subtype.ext hij)
    exact Fin.castLE_injective hnX he
  let p : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ planarPoint (((ω i).1 0 + 1) / 2) (((ω i).1 1 + 1) / 2)
  let ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ slopeLine (p i) (ω i).2
  refine ⟨p, ℓ, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases mem_configSpace_iff.mp (hX_sub (hω_mem i)) with ⟨hx, hy, -⟩
    rw [EuclideanGeometry.mem_unitCoordSquare_iff]
    simp only [p, planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Icc]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · intro i
    exact finrank_direction_slopeLine (p i) (ω i).2
  · intro i
    exact self_mem_slopeLine (p i) (ω i).2
  · intro i j hij
    rcases mem_configSpace_iff.mp (hX_sub (hω_mem j)) with ⟨-, -, hθj⟩
    have hθ_abs : |(ω j).2| ≤ 1 := abs_le.mpr hθj
    have hsep_ij : δ ≤ vertDist (ω i) (ω j) :=
      hX_sep (ω i) (hω_mem i) (ω j) (hω_mem j) (fun h ↦ hij (hω_inj h))
    have hnum : |p i 1 - p j 1 - (ω j).2 * (p i 0 - p j 0)| = vertDist (ω i) (ω j) / 2 := by
      simp only [p, planarPoint_apply_zero, planarPoint_apply_one, vertDist_def]
      have halg : ((ω i).1 1 + 1) / 2 - ((ω j).1 1 + 1) / 2 -
          (ω j).2 * (((ω i).1 0 + 1) / 2 - ((ω j).1 0 + 1) / 2) =
          ((ω i).1 1 - (ω j).1 1 - (ω j).2 * ((ω i).1 0 - (ω j).1 0)) / 2 := by ring
      rw [halg, abs_div, abs_of_pos (zero_lt_two' ℝ)]
    calc δ / (2 * Real.sqrt 2)
        = (δ / 2) / Real.sqrt 2 := by rw [div_div, mul_comm]
      _ ≤ (vertDist (ω i) (ω j) / 2) / Real.sqrt 2 := by gcongr
      _ = |p i 1 - p j 1 - (ω j).2 * (p i 0 - p j 0)| / Real.sqrt 2 := by rw [hnum]
      _ ≤ Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) :=
          div_sqrt_two_le_infDist_slopeLine hθ_abs

private lemma exists_mem_direction_ne_zero {d : ℕ}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ ℓ.direction = 1) :
    ∃ v ∈ ℓ.direction, v ≠ 0 := by
  have hne : ℓ.direction ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    norm_num at hdim
  exact (Submodule.ne_bot_iff ℓ.direction).mp hne

private lemma card_le_maxConfigCard_of_vertDist_ge {α : Type*} {S : Finset α} {δ : ℝ}
    (hδ : 0 < δ) (ω : α → EuclideanSpace ℝ (Fin 2) × ℝ)
    (hmem : ∀ i ∈ S, ω i ∈ configSpace)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ vertDist (ω i) (ω j)) :
    S.card ≤ maxConfigCard δ := by
  classical
  have hinj : Set.InjOn ω (S : Set α) := by
    intro i hi j hj heq
    by_contra hne
    have hle := hsep i hi j hj hne
    rw [heq, vertDist_self] at hle
    linarith
  let X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) := S.image ω
  have hX_sub : (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact hmem i hi
  have hX_sep : IsVertSeparated δ X := by
    rw [isVertSeparated_iff]
    intro z hz z' hz' hne
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
    exact hsep i hi j hj (fun h ↦ hne (congrArg ω h))
  have hcard : X.card = S.card := Finset.card_image_of_injOn hinj
  exact hcard ▸ le_maxConfigCard hδ hX_sub hX_sep

/-- Partitioning $n$ incident point-line pairs in $[0, 1]^2$ with pairwise Euclidean
point-to-line distance at least $\delta > 0$ into lines of slope in $[-1, 1]$ and lines of
reciprocal slope in $[-1, 1]$ (after coordinate reflection $(x, y) \mapsto (y, x)$) yields
$n \le 2 n(\delta)$. -/
theorem le_two_mul_maxConfigCard_of_unitSquare_point_line {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hp : ∀ i, p i ∈ EuclideanGeometry.unitCoordSquare)
    (hdim : ∀ i, Module.finrank ℝ (ℓ i).direction = 1)
    (hinc : ∀ i, p i ∈ ℓ i)
    (hdist : ∀ i j, i ≠ j →
      Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥ δ) :
    n ≤ 2 * maxConfigCard δ := by
  classical
  let v : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (exists_mem_direction_ne_zero (hdim i)).choose
  have hv_mem : ∀ i, v i ∈ (ℓ i).direction :=
    fun i ↦ (exists_mem_direction_ne_zero (hdim i)).choose_spec.1
  have hv_ne : ∀ i, v i ≠ 0 :=
    fun i ↦ (exists_mem_direction_ne_zero (hdim i)).choose_spec.2
  let H : Finset (Fin n) := Finset.univ.filter (fun i ↦ |v i 1| ≤ |v i 0|)
  let V : Finset (Fin n) := Finset.univ.filter (fun i ↦ ¬ |v i 1| ≤ |v i 0|)
  have hpart : H.card + V.card = n := by
    simpa [H, V, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i ↦ |v i 1| ≤ |v i 0|)
  have hH_card : H.card ≤ maxConfigCard δ := by
    let ωH : Fin n → EuclideanSpace ℝ (Fin 2) × ℝ := fun i ↦ (p i, v i 1 / v i 0)
    refine card_le_maxConfigCard_of_vertDist_ge hδ ωH (fun i hi ↦ ?_) (fun i _ j hj hij ↦ ?_)
    · have hle : |v i 1| ≤ |v i 0| := (Finset.mem_filter.mp hi).2
      have hθ : |v i 1 / v i 0| ≤ 1 := by
        rw [abs_div]
        by_cases hv0 : |v i 0| = 0
        · simp [hv0]
        · exact (div_le_one (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv0))).mpr hle
      rcases EuclideanGeometry.mem_unitCoordSquare_iff.mp (hp i) with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rw [mem_configSpace_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, abs_le.mp hθ⟩
    · have hle : |v j 1| ≤ |v j 0| := (Finset.mem_filter.mp hj).2
      have hv0_ne : v j 0 ≠ 0 := by
        intro hz
        have h1 : |v j 1| ≤ 0 := by simpa [hz] using hle
        have hv1_z : v j 1 = 0 := abs_nonpos_iff.mp h1
        apply hv_ne j
        ext k
        fin_cases k <;> simp [hz, hv1_z]
      have hsub_dist : δ ≤
          Metric.infDist (p i) (slopeLine (p j) (v j 1 / v j 0) : Set (EuclideanSpace ℝ (Fin 2))) :=
        (Metric.le_infDist ⟨p j, self_mem_slopeLine _ _⟩).mpr fun r hr ↦ by
          have hr_eq : r 1 - p j 1 = (v j 1 / v j 0) * (r 0 - p j 0) :=
            (mem_slopeLine_iff r (p j) _).mp hr
          let t : ℝ := (r 0 - p j 0) / v j 0
          have htr : t • v j +ᵥ p j = r := by
            ext k
            fin_cases k
            · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                t]
              field_simp
              ring
            · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
              have hmul : (r 0 - p j 0) / v j 0 * v j 1 = (v j 1 / v j 0) * (r 0 - p j 0) := by
                ring
              linarith
          have hr_mem : r ∈ (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) := by
            rw [← htr]
            exact AffineSubspace.vadd_mem_of_mem_direction
              (Submodule.smul_mem _ t (hv_mem j)) (hinc j)
          exact (hdist i j hij).trans (Metric.infDist_le_dist_of_mem hr_mem)
      exact hsub_dist.trans (infDist_slopeLine_le (p i) (p j) (v j 1 / v j 0))
  have hV_card : V.card ≤ maxConfigCard δ := by
    let swap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ planarPoint (q 1) (q 0)
    let ωV : Fin n → EuclideanSpace ℝ (Fin 2) × ℝ := fun i ↦ (swap (p i), v i 0 / v i 1)
    refine card_le_maxConfigCard_of_vertDist_ge hδ ωV (fun i hi ↦ ?_) (fun i _ j hj hij ↦ ?_)
    · have hlt : |v i 0| < |v i 1| := not_le.mp (Finset.mem_filter.mp hi).2
      have hθ : |v i 0 / v i 1| ≤ 1 := by
        rw [abs_div]
        have hv1_pos : 0 < |v i 1| := lt_of_le_of_lt (abs_nonneg _) hlt
        exact (div_le_one hv1_pos).mpr hlt.le
      rcases EuclideanGeometry.mem_unitCoordSquare_iff.mp (hp i) with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rw [mem_configSpace_iff]
      simp only [ωV, swap, planarPoint_apply_zero, planarPoint_apply_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, abs_le.mp hθ⟩
    · have hlt : |v j 0| < |v j 1| := not_le.mp (Finset.mem_filter.mp hj).2
      have hv1_ne : v j 1 ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hlt
        exact not_lt_of_ge (abs_nonneg _) hlt
      have hsub_dist : δ ≤
          Metric.infDist (swap (p i))
            (slopeLine (swap (p j)) (v j 0 / v j 1) : Set (EuclideanSpace ℝ (Fin 2))) :=
        (Metric.le_infDist ⟨swap (p j), self_mem_slopeLine _ _⟩).mpr fun r hr ↦ by
          have hr_eq : r 1 - p j 0 = (v j 0 / v j 1) * (r 0 - p j 1) := by
            simpa [swap] using (mem_slopeLine_iff r (swap (p j)) _).mp hr
          let t : ℝ := (r 0 - p j 1) / v j 1
          have htr : t • v j +ᵥ p j = swap r := by
            ext k
            fin_cases k
            · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                swap, planarPoint_apply_zero, t]
              have hmul : (r 0 - p j 1) / v j 1 * v j 0 = (v j 0 / v j 1) * (r 0 - p j 1) := by
                ring
              linarith
            · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                swap, planarPoint_apply_one, t]
              field_simp
              ring
          have hr_mem : swap r ∈ (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) := by
            rw [← htr]
            exact AffineSubspace.vadd_mem_of_mem_direction
              (Submodule.smul_mem _ t (hv_mem j)) (hinc j)
          have hdist_eq : dist (p i) (swap r) = dist (swap (p i)) r := by
            conv_lhs => rw [← planarPoint_eta (p i)]
            conv_rhs => rw [← planarPoint_eta r]
            simp only [swap, dist_planarPoint]
            congr 1; ring
          exact (hdist i j hij).trans ((Metric.infDist_le_dist_of_mem hr_mem).trans_eq hdist_eq)
      exact hsub_dist.trans (infDist_slopeLine_le (swap (p i)) (swap (p j)) (v j 0 / v j 1))
  omega

/-- Quantitative forward reduction from a polynomial-gain lower bound
$n(\delta) \ge c_0 \delta^{-1 - \gamma_0}$ on $(0, 1)$ to incident point-line configurations in
$[0, 1]^2$ with pairwise Euclidean point-to-line distance at least $c n^{\gamma - 1}$. -/
theorem exists_point_line_pairs_unitSquare_of_maxConfigCard_rpow {γ₀ c₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hc₀ : 0 < c₀)
    (h : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (maxConfigCard δ : ℝ) ≥ c₀ * δ ^ (-1 - γ₀)) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ (p : Fin n → EuclideanSpace ℝ (Fin 2))
        (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) ∧
        (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
        (∀ i, p i ∈ ℓ i) ∧
        (∀ i j, i ≠ j →
          Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥
            c * (n : ℝ) ^ (γ - 1)) := by
  let c₁ : ℝ := min c₀ 1
  have hc₁_pos : 0 < c₁ := lt_min hc₀ zero_lt_one
  have hc₁_le_one : c₁ ≤ 1 := min_le_right c₀ 1
  have hc₁_le_c₀ : c₁ ≤ c₀ := min_le_left c₀ 1
  let α : ℝ := 1 / (1 + γ₀)
  have hα_pos : 0 < α := by positivity
  let γ : ℝ := γ₀ / (1 + γ₀)
  have hγ_pos : 0 < γ := by positivity
  let c : ℝ := c₁ ^ α / (2 * Real.sqrt 2)
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos hc₁_pos α) (by positivity)
  refine ⟨c, hc_pos, γ, hγ_pos, fun n hn ↦ ?_⟩
  have hn_ge_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hratio_pos : 0 < c₁ / (n : ℝ) := div_pos hc₁_pos hn_pos
  have hratio_lt_one : c₁ / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
  let δ : ℝ := (c₁ / (n : ℝ)) ^ α
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hratio_pos α
  have hδ_lt_one : δ < 1 := Real.rpow_lt_one hratio_pos.le hratio_lt_one hα_pos
  have hδ_rpow : δ ^ (-1 - γ₀) = (n : ℝ) / c₁ := by
    dsimp only [δ, α]
    rw [← Real.rpow_mul hratio_pos.le]
    have hexp : 1 / (1 + γ₀) * (-1 - γ₀) = -1 := by
      have hne : 1 + γ₀ ≠ 0 := by linarith
      field_simp
      ring
    rw [hexp, Real.rpow_neg_one, inv_div]
  have hn_le_real : (n : ℝ) ≤ (maxConfigCard δ : ℝ) := by
    calc (n : ℝ)
        = c₁ * ((n : ℝ) / c₁) := by field_simp
      _ = c₁ * δ ^ (-1 - γ₀) := by rw [hδ_rpow]
      _ ≤ c₀ * δ ^ (-1 - γ₀) :=
          mul_le_mul_of_nonneg_right hc₁_le_c₀ (Real.rpow_nonneg hδ_pos.le _)
      _ ≤ (maxConfigCard δ : ℝ) := h δ ⟨hδ_pos, hδ_lt_one⟩
  have hn_le : n ≤ maxConfigCard δ := Nat.cast_le.mp hn_le_real
  obtain ⟨p, ℓ, hp, hdim, hinc, hdist⟩ :=
    exists_point_line_pairs_unitSquare_of_le_maxConfigCard hδ_pos hn_le
  have hδ_eq : δ / (2 * Real.sqrt 2) = c * (n : ℝ) ^ (γ - 1) := by
    have hγ_sub : γ - 1 = -α := by
      dsimp only [γ, α]
      have hne : 1 + γ₀ ≠ 0 := by linarith
      field_simp
      ring
    dsimp only [δ, c]
    rw [hγ_sub, Real.div_rpow hc₁_pos.le hn_pos.le α, Real.rpow_neg hn_pos.le α]
    ring
  refine ⟨p, ℓ, hp, hdim, hinc, fun i j hij ↦ ?_⟩
  exact hδ_eq ▸ hdist i j hij

/-- Quantitative converse reduction from incident point-line configurations in $[0, 1]^2$ with
pairwise Euclidean point-to-line distance at least $c_0 n^{\gamma_0 - 1}$ to a polynomial-gain
lower bound $n(\delta) \ge c \delta^{-1 - \gamma}$ for all $\delta \in (0, 1)$. -/
theorem exists_constants_maxConfigCard_rpow_of_unitSquare_point_line {c₀ γ₀ : ℝ}
    (hc₀ : 0 < c₀) (hγ₀ : 0 < γ₀)
    (h : ∀ n : ℕ, 2 ≤ n →
      ∃ (p : Fin n → EuclideanSpace ℝ (Fin 2))
        (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) ∧
        (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
        (∀ i, p i ∈ ℓ i) ∧
        (∀ i j, i ≠ j →
          Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥
            c₀ * (n : ℝ) ^ (γ₀ - 1))) :
    ∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (maxConfigCard δ : ℝ) ≥ c * δ ^ (-1 - γ) := by
  let γ₁ : ℝ := min γ₀ (1 / 2)
  have hγ₁_pos : 0 < γ₁ := lt_min hγ₀ (by norm_num)
  have hγ₁_le_half : γ₁ ≤ 1 / 2 := min_le_right γ₀ (1 / 2)
  have hγ₁_le_γ₀ : γ₁ ≤ γ₀ := min_le_left γ₀ (1 / 2)
  let β : ℝ := 1 - γ₁
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  let γ : ℝ := γ₁ / β
  have hγ_pos : 0 < γ := by positivity
  let c : ℝ := (1 / 4 : ℝ) * c₀ ^ (1 / β)
  have hc_pos : 0 < c := mul_pos (by norm_num) (Real.rpow_pos_of_pos hc₀ (1 / β))
  refine ⟨γ, hγ_pos, c, hc_pos, fun δ ⟨hδ0, _⟩ ↦ ?_⟩
  let x : ℝ := (c₀ / δ) ^ (1 / β)
  have hrhs_eq : c * δ ^ (-1 - γ) = x / 4 := by
    have hexp : -1 - γ = -(1 / β) := by
      dsimp only [γ, β]
      have hne : 1 - γ₁ ≠ 0 := by linarith
      field_simp
      ring
    dsimp only [c, x]
    rw [hexp, Real.div_rpow hc₀.le hδ0.le (1 / β), Real.rpow_neg hδ0.le (1 / β)]
    ring
  rw [hrhs_eq]
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hone : (1 : ℝ) ≤ (maxConfigCard δ : ℝ) := by
      exact_mod_cast one_le_maxConfigCard hδ0
    linarith
  · let n : ℕ := ⌊x⌋₊
    have hn_ge_two : 2 ≤ n := Nat.le_floor (by norm_num [hx2] : ((2 : ℕ) : ℝ) ≤ x)
    have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_n1 : x - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    obtain ⟨p, ℓ, hp, hdim, hinc, hdist⟩ := h n hn_ge_two
    let δₙ : ℝ := c₀ * (n : ℝ) ^ (-β)
    have hδₙ_pos : 0 < δₙ := mul_pos hc₀ (Real.rpow_pos_of_pos hn_pos (-β))
    have hdist' : ∀ i j, i ≠ j →
        Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥ δₙ := by
      intro i j hij
      have hexp_le : -β ≤ γ₀ - 1 := by dsimp only [β]; linarith
      have hrpow_le : (n : ℝ) ^ (-β) ≤ (n : ℝ) ^ (γ₀ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge_one hexp_le
      exact (mul_le_mul_of_nonneg_left hrpow_le hc₀.le).trans (hdist i j hij)
    have hn_card : n ≤ 2 * maxConfigCard δₙ :=
      le_two_mul_maxConfigCard_of_unitSquare_point_line hδₙ_pos p ℓ hp hdim hinc hdist'
    have hδ_le_δₙ : δ ≤ δₙ := by
      have hx_rpow : x ^ (-β) = δ / c₀ := by
        dsimp only [x]
        rw [← Real.rpow_mul (div_nonneg hc₀.le hδ0.le)]
        have hmul : 1 / β * -β = -1 := by field_simp
        rw [hmul, Real.rpow_neg_one, inv_div]
      have hrpow_ge : x ^ (-β) ≤ (n : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hn_pos hn_le_x (by linarith)
      calc δ = c₀ * (δ / c₀) := by field_simp
        _ = c₀ * x ^ (-β) := by rw [hx_rpow]
        _ ≤ c₀ * (n : ℝ) ^ (-β) := mul_le_mul_of_nonneg_left hrpow_ge hc₀.le
    have hcard_anti : maxConfigCard δₙ ≤ maxConfigCard δ :=
      maxConfigCard_anti hδ0 hδ_le_δₙ
    have hn_le_two_card : (n : ℝ) ≤ 2 * (maxConfigCard δ : ℝ) := by
      exact_mod_cast hn_card.trans (Nat.mul_le_mul_left 2 hcard_anti)
    linarith

/-- Equivalence between polynomial-gain Euclidean point-line separation in $[0, 1]^2$ and
superlinear growth $n(\delta) \ge c \delta^{-1 - \gamma}$ of vertically separated configurations
in $\Omega$. -/
theorem exists_point_line_pairs_unitSquare_iff_maxConfigCard_rpow :
    (∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ (p : Fin n → EuclideanSpace ℝ (Fin 2))
        (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) ∧
        (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
        (∀ i, p i ∈ ℓ i) ∧
        (∀ i j, i ≠ j →
          Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥
            c * (n : ℝ) ^ (γ - 1))) ↔
    (∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (maxConfigCard δ : ℝ) ≥ c * δ ^ (-1 - γ)) :=
  ⟨fun ⟨_, hc, _, hγ, h⟩ ↦ exists_constants_maxConfigCard_rpow_of_unitSquare_point_line hc hγ h,
   fun ⟨_, hγ, _, hc, h⟩ ↦ exists_point_line_pairs_unitSquare_of_maxConfigCard_rpow hγ hc h⟩

/-! ### Unit-square and higher-dimensional unit-cube main theorems -/

/-- There exist universal constants $c > 0$ and $\gamma > 0$ such that for every integer
$n \ge 2$, there exist $n$ points $p_1, \dots, p_n \in [0, 1]^2$ and $n$ lines
$\ell_1, \dots, \ell_n$ in the Euclidean plane with $p_i \in \ell_i$ and pairwise point-to-line
distance $\mathrm{dist}(p_i, \ell_j) \ge c n^{\gamma - 1}$ for all $i \neq j$. -/
theorem exists_point_line_pairs_unitSquare_infDist_ge :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ (p : Fin n → EuclideanSpace ℝ (Fin 2))
        (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) ∧
        (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
        (∀ i, p i ∈ ℓ i) ∧
        (∀ i j, i ≠ j →
          Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥
            c * (n : ℝ) ^ (γ - 1)) :=
  exists_point_line_pairs_unitSquare_iff_maxConfigCard_rpow.mpr
    exists_constants_maxConfigCard_rpow_lower

/-- Extension of the unit-square point-line lower bound to every $n \in \mathbb{N}$: there exist
universal constants $c > 0$ and $\gamma > 0$ such that for every $n \in \mathbb{N}$, there exist
$n$ points $p_1, \dots, p_n \in [0, 1]^2$ and $n$ lines $\ell_1, \dots, \ell_n$ in the Euclidean
plane with $p_i \in \ell_i$ and pairwise point-to-line distance
$\mathrm{dist}(p_i, \ell_j) \ge c n^{\gamma - 1}$ for all $i \neq j$. -/
theorem exists_point_line_pairs_unitSquare_infDist_ge_all :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ n : ℕ,
      ∃ (p : Fin n → EuclideanSpace ℝ (Fin 2))
        (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) ∧
        (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
        (∀ i, p i ∈ ℓ i) ∧
        (∀ i j, i ≠ j →
          Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥
            c * (n : ℝ) ^ (γ - 1)) := by
  obtain ⟨c, hc_pos, γ, hγ_pos, hmain⟩ := exists_point_line_pairs_unitSquare_infDist_ge
  refine ⟨c, hc_pos, γ, hγ_pos, fun n ↦ ?_⟩
  match n with
  | 0 =>
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | 1 =>
    refine ⟨fun _ ↦ planarPoint 0 0, fun _ ↦ slopeLine (planarPoint 0 0) 0, ?_, ?_, ?_, ?_⟩
    · intro _
      rw [EuclideanGeometry.mem_unitCoordSquare_iff]
      simp [planarPoint_apply_zero, planarPoint_apply_one]
    · intro _
      exact finrank_direction_slopeLine _ _
    · intro _
      exact self_mem_slopeLine _ _
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
  | n + 2 =>
    exact hmain (n + 2) (by omega)

private noncomputable def embedPlane {d : ℕ} (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    if k.val = 0 then q 0 else if k.val = 1 then q 1 else 0

private lemma dist_embedPlane {d : ℕ} (hd : 2 ≤ d) (q₁ q₂ : EuclideanSpace ℝ (Fin 2)) :
    dist (embedPlane (d := d) q₁) (embedPlane (d := d) q₂) = dist q₁ q₂ := by
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by simpa [k₀, k₁] using congrArg Fin.val h
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  have hsum : (∑ k : Fin d, dist (embedPlane (d := d) q₁ k) (embedPlane (d := d) q₂ k) ^ 2) =
      ∑ k ∈ ({k₀, k₁} : Finset (Fin d)),
        dist (embedPlane (d := d) q₁ k) (embedPlane (d := d) q₂ k) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
    have hk0 : k.val ≠ 0 := fun h ↦ hk_not.1 (Fin.ext h)
    have hk1 : k.val ≠ 1 := fun h ↦ hk_not.2 (Fin.ext h)
    simp [embedPlane, hk0, hk1]
  rw [hsum, Finset.sum_pair hk_ne, Fin.sum_univ_two]
  simp [embedPlane, k₀, k₁]

private lemma embedPlane_smul_vadd {d : ℕ} (t : ℝ) (v q : EuclideanSpace ℝ (Fin 2)) :
    t • embedPlane (d := d) v +ᵥ embedPlane (d := d) q = embedPlane (d := d) (t • v +ᵥ q) := by
  ext k
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embedPlane]
  split_ifs <;> ring

/-- Higher-dimensional point-line lower bound: there exist universal constants $c > 0$ and
$\gamma > 0$ such that for every dimension $d \ge 2$ and every integer $n \ge 2$, there exist
$n$ points $p_1, \dots, p_n \in [0, 1]^d$ and $n$ lines $\ell_1, \dots, \ell_n$ in
$\mathbb{R}^d$ with $p_i \in \ell_i$ and pairwise Euclidean point-to-line distance
$\mathrm{dist}(p_i, \ell_j) \ge c n^{\gamma - 1}$ for all $i \neq j$. -/
theorem exists_point_line_pairs_unitCube_infDist_ge :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, 2 ≤ n →
      ∃ (p : Fin n → EuclideanSpace ℝ (Fin d))
        (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        (∀ i, ∀ k, p i k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
        (∀ i, p i ∈ ℓ i) ∧
        (∀ i j, i ≠ j →
          Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin d))) ≥
            c * (n : ℝ) ^ (γ - 1)) := by
  obtain ⟨c, hc_pos, γ, hγ_pos, hplane⟩ := exists_point_line_pairs_unitSquare_infDist_ge
  refine ⟨c, hc_pos, γ, hγ_pos, fun d hd n hn ↦ ?_⟩
  obtain ⟨p₂, ℓ₂, hp₂, hdim₂, hinc₂, hdist₂⟩ := hplane n hn
  let v₂ : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (exists_mem_direction_ne_zero (hdim₂ i)).choose
  have hv₂_mem : ∀ i, v₂ i ∈ (ℓ₂ i).direction :=
    fun i ↦ (exists_mem_direction_ne_zero (hdim₂ i)).choose_spec.1
  have hv₂_ne : ∀ i, v₂ i ≠ 0 :=
    fun i ↦ (exists_mem_direction_ne_zero (hdim₂ i)).choose_spec.2
  let p : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ embedPlane (p₂ i)
  let ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ AffineSubspace.mk' (p i) (ℝ ∙ embedPlane (v₂ i))
  refine ⟨p, ℓ, ?_, ?_, ?_, ?_⟩
  · intro i k
    have hp₂_i := EuclideanGeometry.mem_unitCoordSquare_iff.mp (hp₂ i)
    simp only [p, embedPlane]
    by_cases hk0 : k.val = 0
    · simpa [hk0] using hp₂_i.1
    · by_cases hk1 : k.val = 1
      · simpa [hk0, hk1] using hp₂_i.2
      · simp [hk0, hk1]
  · intro i
    rw [AffineSubspace.direction_mk']
    apply finrank_span_singleton
    intro hz
    have hzero : embedPlane (d := d) 0 = 0 := by
      ext k; simp [embedPlane]
    have hd0 : dist (embedPlane (d := d) (v₂ i)) (embedPlane (d := d) 0) = 0 := by
      rw [hz, hzero, dist_self]
    rw [dist_embedPlane hd] at hd0
    exact hv₂_ne i (dist_eq_zero.mp hd0)
  · intro i
    exact AffineSubspace.self_mem_mk' (p i) _
  · intro i j hij
    refine (Metric.le_infDist ⟨p j, AffineSubspace.self_mem_mk' (p j) _⟩).mpr fun z hz ↦ ?_
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hz
    obtain ⟨t, ht⟩ := hz
    have hz_eq : z = embedPlane (d := d) (t • v₂ j +ᵥ p₂ j) := by
      have hvsub : t • embedPlane (d := d) (v₂ j) +ᵥ p j = z := by
        rw [ht, vsub_vadd]
      rw [← hvsub]
      exact embedPlane_smul_vadd t (v₂ j) (p₂ j)
    let r : EuclideanSpace ℝ (Fin 2) := t • v₂ j +ᵥ p₂ j
    have hr_mem : r ∈ (ℓ₂ j : Set (EuclideanSpace ℝ (Fin 2))) :=
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t (hv₂_mem j)) (hinc₂ j)
    calc c * (n : ℝ) ^ (γ - 1)
        ≤ Metric.infDist (p₂ i) (ℓ₂ j : Set (EuclideanSpace ℝ (Fin 2))) := hdist₂ i j hij
      _ ≤ dist (p₂ i) r := Metric.infDist_le_dist_of_mem hr_mem
      _ = dist (embedPlane (d := d) (p₂ i)) (embedPlane (d := d) r) := (dist_embedPlane hd _ _).symm
      _ = dist (p i) z := by rw [hz_eq]

end Papers.arxiv_2511_10509

end
