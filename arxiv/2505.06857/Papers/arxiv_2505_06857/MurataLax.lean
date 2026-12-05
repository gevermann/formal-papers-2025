module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Sato, Kouichi Takemura,
   "Degenerations of $q$-Heun equation", arXiv:2505.06857v1, https://arxiv.org/abs/2505.06857.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06857.Defs

/-!
# Degenerations of $q$-Heun Equations from Murata's $q$-Painlevé Lax List (`arXiv:2505.06857v1`)

Formalization of Sections 3.1–3.5 (`\label{sec:Mrt}`, lines 326–659) of Chihiro Sato and Kouichi
Takemura, *Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, 2025-05-11); Sections 3.6–3.8
($q\text{-P}(A_7)$, $q\text{-P}(A_7')$, Newton polygons, and classification) are formalized in
`Papers/arxiv-2505.06857/MurataLaxA7List.lean`:

1. **$q\text{-P}(A_4)$** (`murataA4Matrix`): determinant $\kappa_1 \kappa_2 (x - a_1 t)(x - a_2 t)
   (x - a_3)$, eigenvalues $\theta_1 t, \theta_2 t$ at $x = 0$, scalar elimination,
   specialization $\lambda = a_3$, and shifted-multiplier gauge reduction to confluent $q$-Heun.
2. **$q\text{-P}(A_5)$** (`murataA5Matrix`): determinant
   $\kappa_1 \kappa_2 x(x - a_1 t)(x - a_2 t)$, eigenvalues $\theta_1 t, 0$ at $x = 0$,
   elimination, specialization $\lambda = a_1 t$ and gauge reduction to doubly confluent $q$-Heun
   type, plus secondary $\lambda \to 0$ limit.
3. **$q\text{-P}(A_5)^\#$** (`murataA5SharpMatrix`): determinant $\kappa_1 \kappa_2 x(x - a_1 t)
   (x - a_3)$, eigenvalues $\theta_1 t, 0$ at $x = 0$, specialization $\lambda = a_3$, and gauge
   reduction to doubly confluent $q$-Heun type.
4. **$q\text{-P}(A_6)$** (`murataA6Matrix`): determinant $\kappa_1 \kappa_2 x^2(x - a_1 t)$,
   eigenvalues $\theta_1 t, 0$ at $x = 0$, specialization $\lambda = a_1 t$ and gauge reduction,
   plus secondary $\lambda \to 0$ limit.
5. **$q\text{-P}(A_6)^\#$** (`murataA6SharpMatrix`): determinant $\kappa_1 \kappa_2 x^2(x - a_3)$,
   eigenvalues $\theta_1 t, 0$ at $x = 0$, specialization $\lambda = a_3$, and gauge reduction.
-/

@[expose] public section

namespace Papers.arxiv_2505_06857

open QCalculus Filter
open scoped Topology

section CommonHelpers

private def murataBaseMatrix {K : Type*} [Field K]
    (κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x : K) : Matrix (Fin 2) (Fin 2) K :=
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), κ₂_x * (x - lam) + μ₂]

private lemma trace_det_murataBaseMatrix_zero {K : Type*} [Field K]
    {κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ Θ : K}
    (htr : κ₁ * (lam * α + μ₁) + (-κ₂_x * lam + μ₂) = Θ)
    (hdet : (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ 0).det = 0) :
    Matrix.trace (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ 0) = Θ ∧
      (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ 0).det = 0 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ 0) * ev +
          (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ 0).det =
          (ev - Θ) * ev := by
  have htr' : Matrix.trace (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ 0) = Θ := by
    simp only [murataBaseMatrix, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination htr
  refine ⟨htr', hdet, fun ev ↦ ?_⟩
  rw [htr', hdet]
  ring

private lemma fst_qShift_of_murataBaseMatrix {K : Type*} [Field K]
    {κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ q : K} (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    Y (q * (q * x)) 0 -
      (((x - lam) * (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ (q * x) 0 0) +
          (q * x - lam) * (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x 1 1)) /
        (x - lam)) * Y (q * x) 0 +
      (((q * x - lam) * (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x).det) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have h01 : murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x 0 1 ≠ 0 := mul_ne_zero hω hxlam'
  have helim := fst_qShift_div_eq_zero_of_isQMatrixShiftEqOn hY hx hqx h01
  have hc1 :
      (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x 0 1 *
          murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ (q * x) 0 0 +
        murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ (q * x) 0 1 *
          murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x 1 1) /
        murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x 0 1 =
      ((x - lam) * (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ (q * x) 0 0) +
        (q * x - lam) * (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x 1 1)) / (x - lam) := by
    simp only [murataBaseMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hω, hxlam']
  have hc0 :
      (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ (q * x) 0 1 *
          (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x).det) /
        murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x 0 1 =
      ((q * x - lam) * (murataBaseMatrix κ₁ κ₂_x α μ₁ μ₂ lam ω γ δ x).det) / (x - lam) := by
    simp only [murataBaseMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hω, hxlam']
  rw [← hc1, ← hc0]
  exact helim

private lemma sub_mul_add_mul_eq {K : Type*} [Ring K] {a b c b' c' y1 y0 : K}
    (hb : b = b') (hc : c = c') (h : a - b' * y1 + c' * y0 = 0) :
    a - b * y1 + c * y0 = 0 := by
  rw [hb, hc]; exact h

private lemma quadQShift_of_multiplier_gauge {K : Type*} [Field K]
    {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K} {p b c y u : K → K} {S : Set K}
    (hq : q ≠ 0)
    (hy : ∀ x ∈ S, y (q * (q * x)) + b x * y (q * x) + c x * p x * y x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = p x * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = p (q * x) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, p (q * x) ≠ 0)
    (hid : ∀ x ∈ S,
      (0 * x ^ 2 + α₁ * x + α₀) * (y (q * (q * x)) / u (q * (q * x))) -
        (β₂ * x ^ 2 + β₁ * x + β₀) * (y (q * x) / u (q * x)) +
        (γ₂ * x ^ 2 + γ₁ * x + γ₀) * (y (q * (x / q)) / u (q * (x / q))) =
      p (q * x) * (y (q * (q * x)) / u (q * (q * x))) +
        b x * (y (q * x) / u (q * x)) + c x * (y (q * (x / q)) / u (q * (x / q)))) :
    IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q (fun x ↦ y (q * x) / u (q * x)) S := by
  have hg := (isQShiftEqOn_multiplier_gauge (b := b) (c := c) (p := p) (u := u)
    hq (y := y) hu_eq hu_qeq hu_ne hpq_ne).mpr hy
  rw [isQuadQShiftEqOn_iff]
  intro x hx
  have hgx := hg x hx
  dsimp only at hgx
  rw [hid x hx]
  linear_combination hgx

private lemma subst_linear_factor_qShift {K : Type*} [Field K] {q a c₀ : K} (hq : q ≠ 0)
    {b y₁ y : K → K} (hy_rel : ∀ x, y₁ x = (x / q - a) * y x)
    {x : K} (hx : x - a ≠ 0) (hqx : q * x - a ≠ 0)
    (hy₁ : y₁ (q * (q * x)) + ((q * x - a) * b x / (x - a)) * y₁ (q * x) +
      c₀ * (q * x - a) * y₁ x = 0) :
    y (q * (q * x)) + b x * y (q * x) + c₀ * (x / q - a) * y x = 0 := by
  rw [hy_rel (q * (q * x)), hy_rel (q * x), hy_rel x] at hy₁
  have hqq : q * (q * x) / q - a = q * x - a := by field_simp [hq]
  have hq1 : q * x / q - a = x - a := by field_simp [hq]
  rw [hqq, hq1] at hy₁
  have hdiv : ((q * x - a) * b x / (x - a)) * ((x - a) * y (q * x)) =
      (q * x - a) * (b x * y (q * x)) := by field_simp [hx]
  have hmul : (q * x - a) * (y (q * (q * x)) + b x * y (q * x) + c₀ * (x / q - a) * y x) = 0 := by
    linear_combination hy₁ - hdiv
  exact (mul_eq_zero.mp hmul).resolve_left hqx

private lemma eventually_const_sub_ne_zero {𝕜 : Type*} [NormedField 𝕜] {c : 𝕜} (hc : c ≠ 0) :
    ∀ᶠ lam in 𝓝[≠] (0 : 𝕜), c - lam ≠ 0 :=
  ((continuous_const.sub continuous_id).continuousAt.eventually_ne
    (sub_ne_zero.mpr hc)).filter_mono nhdsWithin_le_nhds

private lemma eventually_add_mul_ne_zero {𝕜 : Type*} [NormedField 𝕜] {a b : 𝕜} (ha : a ≠ 0) :
    ∀ᶠ lam in 𝓝[≠] (0 : 𝕜), a + b * lam ≠ 0 :=
  ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
    (by simp [ha])).filter_mono nhdsWithin_le_nhds

private lemma tendsto_num_div_den_nhdsWithin {𝕜 : Type*} [NormedField 𝕜]
    {f num den : 𝕜 → 𝕜} {L : 𝕜}
    (hf : f =ᶠ[𝓝[≠] (0 : 𝕜)] fun lam ↦ num lam / den lam)
    (hnum : Continuous num) (hden : Continuous den) (hden0 : den 0 ≠ 0)
    (hval : num 0 / den 0 = L) :
    Tendsto f (𝓝[≠] (0 : 𝕜)) (𝓝 L) := by
  refine Tendsto.congr' hf.symm ?_
  rw [← hval]
  exact ((hnum.tendsto 0).div (hden.tendsto 0) hden0).mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_q_sub_div_sub_zero {𝕜 : Type*} [NormedField 𝕜]
    (c q x : 𝕜) (hx : x ≠ 0) :
    Tendsto (fun lam : 𝕜 ↦ c * (q * x - lam) / (x - lam)) (𝓝[≠] (0 : 𝕜)) (𝓝 (q * c)) := by
  have hval : c * (q * x - 0) / (x - 0) = q * c := by field_simp [hx]; ring
  rw [← hval]
  exact (((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).div
    ((continuous_const.sub continuous_id).tendsto 0) (sub_ne_zero.mpr hx)).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_qShift_eq_of_coeff_tendsto {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {c₁fn c₀fn : 𝕜 → 𝕜} {c₁Lim c₀Lim q x : 𝕜}
    (ht1 : Tendsto c₁fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₁Lim))
    (ht0 : Tendsto c₀fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₀Lim))
    (y₁ : 𝕜 → 𝕜)
    (hy₁ : ∀ᶠ lam in 𝓝[≠] (0 : 𝕜),
      y₁ (q * (q * x)) - c₁fn lam * y₁ (q * x) + c₀fn lam * y₁ x = 0) :
    y₁ (q * (q * x)) - c₁Lim * y₁ (q * x) + c₀Lim * y₁ x = 0 := by
  have ht_lhs : Tendsto
      (fun lam ↦ y₁ (q * (q * x)) - c₁fn lam * y₁ (q * x) + c₀fn lam * y₁ x)
      (𝓝[≠] (0 : 𝕜))
      (𝓝 (y₁ (q * (q * x)) - c₁Lim * y₁ (q * x) + c₀Lim * y₁ x)) :=
    (tendsto_const_nhds.sub (ht1.mul tendsto_const_nhds)).add (ht0.mul tendsto_const_nhds)
  exact tendsto_nhds_unique ht_lhs (tendsto_const_nhds.congr' (hy₁.mono fun _ h ↦ h.symm))

end CommonHelpers

/-! ### Section 3.1: $q\text{-P}(A_4)$ Lax Matrix and Confluent $q$-Heun Reduction -/

section MurataA4

variable {K : Type*} [Field K]

/-- Murata's $2 \times 2$ Lax matrix $A(x, t)$ for $q\text{-P}(A_4)$ (Eqs. (3.1)–(3.2)). -/
def murataA4Matrix (θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω x : K) : Matrix (Fin 2) (Fin 2) K :=
  let μ₁ := (lam - a₁ * t) * (lam - a₂ * t) / (q * κ₁ * μ)
  let μ₂ := q * κ₁ * κ₂ * μ * (lam - a₃)
  let α := (lam⁻¹ * ((θ₁ + θ₂) * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
  let γ := μ₂ - κ₂ * ((2 * lam + α) - (a₁ + a₂) * t - a₃)
  let δ := -lam⁻¹ * (κ₂ * a₁ * a₂ * a₃ * t ^ 2 - (α * lam + μ₁) * (κ₂ * lam - μ₂))
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂]

theorem murataA4Matrix_def (θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω x : K) :
    murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω x =
      let μ₁ := (lam - a₁ * t) * (lam - a₂ * t) / (q * κ₁ * μ)
      let μ₂ := q * κ₁ * κ₂ * μ * (lam - a₃)
      let α := (lam⁻¹ * ((θ₁ + θ₂) * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
      let γ := μ₂ - κ₂ * ((2 * lam + α) - (a₁ + a₂) * t - a₃)
      let δ := -lam⁻¹ * (κ₂ * a₁ * a₂ * a₃ * t ^ 2 - (α * lam + μ₁) * (κ₂ * lam - μ₂))
      !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
         κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂] := rfl

@[simp, grind =]
theorem murataA4Matrix_apply_zero_one (θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω x : K) :
    murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω x 0 1 = ω * (x - lam) := rfl

/-- Determinant $\det A(x, t) = \kappa_1 \kappa_2 (x - a_1 t)(x - a_2 t)(x - a_3)$ for
$q\text{-P}(A_4)$. -/
theorem det_murataA4Matrix {θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (x : K) :
    (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω x).det =
      κ₁ * κ₂ * (x - a₁ * t) * (x - a₂ * t) * (x - a₃) := by
  rw [murataA4Matrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hκ₁, hq, hlam, hμ, hω]; ring

/-- Trace, determinant, and characteristic polynomial at $x = 0$ for $q\text{-P}(A_4)$:
$\mathrm{tr}\,A(0, t) = (\theta_1 + \theta_2) t$ and $\det A(0, t) = \theta_1 \theta_2 t^2$,
showing that the eigenvalues of $A(0, t)$ are $\theta_1 t$ and $\theta_2 t$. -/
theorem trace_det_murataA4Matrix_zero {θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω : K}
    (hcon : θ₁ * θ₂ = -(κ₁ * κ₂ * a₁ * a₂ * a₃))
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    Matrix.trace (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω 0) = (θ₁ + θ₂) * t ∧
      (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω 0).det = θ₁ * θ₂ * t ^ 2 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω 0) * ev +
          (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω 0).det =
          (ev - θ₁ * t) * (ev - θ₂ * t) := by
  have htr : Matrix.trace (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω 0) = (θ₁ + θ₂) * t := by
    rw [murataA4Matrix_def, Matrix.trace_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hκ₁, hq, hlam, hμ]; ring
  have hdet : (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω 0).det = θ₁ * θ₂ * t ^ 2 := by
    rw [det_murataA4Matrix hκ₁ hq hlam hμ hω 0]; linear_combination -t ^ 2 * hcon
  refine ⟨htr, hdet, fun ev ↦ ?_⟩
  rw [htr, hdet]; ring

/-- Repaired scalar elimination Eqs. (3.2)–(3.3) from $Y(q x) = A(x, t) Y(x)$ for
$q\text{-P}(A_4)$ (omitting the spurious $+2q\kappa_2$ in $b_2$ and $-2q\kappa_2\lambda$ in $b_1$
which cancel from $(x-\lambda)A_{00}(qx) + (qx-\lambda)A_{11}(x)$). -/
theorem fst_qShift_eq_zero_of_murataA4 {θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    let b₂ := q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μ * (lam - a₃) / lam +
      q * (θ₁ + θ₂) * t / lam - (lam - a₁ * t) * (lam - a₂ * t) / (μ * lam)
    let b₁ := q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μ * (lam - a₃) +
      (q + 1) * (θ₁ + θ₂) * t - (lam - a₁ * t) * (lam - a₂ * t) / μ
    Y (q * (q * x)) 0 -
      ((q ^ 2 * κ₁ * x ^ 3 - b₂ * x ^ 2 + b₁ * x - lam * (θ₁ + θ₂) * t) / (x - lam)) *
        Y (q * x) 0 +
      ((κ₁ * κ₂ * (q * x - lam) * (x - a₁ * t) * (x - a₂ * t) * (x - a₃)) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have helim := fst_qShift_of_murataBaseMatrix hω hY hx hqx hxlam
  have hdet := det_murataA4Matrix (θ₁ := θ₁) (θ₂ := θ₂) (κ₂ := κ₂) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
    (t := t) hκ₁ hq hlam hμ hω x
  dsimp only
  dsimp only [murataBaseMatrix] at helim
  refine sub_mul_add_mul_eq ?_ ?_ helim
  · dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hxlam', hκ₁, hq, hlam, hμ]; ring
  · change κ₁ * κ₂ * (q * x - lam) * (x - a₁ * t) * (x - a₂ * t) * (x - a₃) / (x - lam) =
      (q * x - lam) * (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t lam μ ω x).det / (x - lam)
    rw [hdet]; ring

/-- Specialization $\lambda = a_3$ of $q\text{-P}(A_4)$ (Eq. (3.4)), where $\mu$ enters solely
through $d = q\kappa_1 a_3 + \frac{q(\theta_1 + \theta_2)t}{a_3} -
\frac{(a_3 - a_1 t)(a_3 - a_2 t)}{\mu a_3}$. -/
theorem fst_qShift_eq_zero_of_murataA4_lam_eq_a3 {θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (ha₃ : a₃ ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t a₃ μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxa₃ : x ≠ a₃) :
    let d := q * κ₁ * a₃ + q * (θ₁ + θ₂) * t / a₃ -
      (a₃ - a₁ * t) * (a₃ - a₂ * t) / (μ * a₃)
    Y (q * (q * x)) 0 -
      (q ^ 2 * κ₁ * x ^ 2 - d * x + (θ₁ + θ₂) * t) * Y (q * x) 0 +
      κ₁ * κ₂ * (q * x - a₃) * (x - a₁ * t) * (x - a₂ * t) * Y x 0 = 0 := by
  have heq := fst_qShift_eq_zero_of_murataA4 hκ₁ hq ha₃ hμ hω hY hx hqx hxa₃
  have hxa₃' : x - a₃ ≠ 0 := sub_ne_zero.mpr hxa₃
  dsimp only at heq ⊢
  refine sub_mul_add_mul_eq ?_ ?_ heq
  · field_simp [hxa₃', ha₃, hμ]; ring
  · field_simp [hxa₃']

/-- Shifted-multiplier gauge reduction of Eq. (3.4) for $q\text{-P}(A_4)$: if $u(q x) =
(x - a_1 t) u(x)$, then $f(x) = y_1(q x) / u(q x)$ solves the quadratic $q$-difference
equation $(q x - a_1 t) f(q x) - (q^2 \kappa_1 x^2 - d x + (\theta_1 + \theta_2) t) f(x) +
\kappa_1 \kappa_2 (q x - a_3)(x - a_2 t) f(x / q) = 0$. -/
theorem isQuadQShiftEqOn_murataA4_gauge {θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t d : K} (hq : q ≠ 0)
    {y₁ u : K → K} {S : Set K}
    (hy₁ : ∀ x ∈ S,
      y₁ (q * (q * x)) - (q ^ 2 * κ₁ * x ^ 2 - d * x + (θ₁ + θ₂) * t) * y₁ (q * x) +
        κ₁ * κ₂ * (q * x - a₃) * (x - a₁ * t) * (x - a₂ * t) * y₁ x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = (x - a₁ * t) * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * x - a₁ * t) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, q * x - a₁ * t ≠ 0) :
    IsQuadQShiftEqOn 0 q (-a₁ * t) (q ^ 2 * κ₁) (-d) ((θ₁ + θ₂) * t)
      (q * κ₁ * κ₂) (-(κ₁ * κ₂ * (q * a₂ * t + a₃))) (κ₁ * κ₂ * a₂ * a₃ * t)
      q (fun x ↦ y₁ (q * x) / u (q * x)) S :=
  quadQShift_of_multiplier_gauge
    (p := fun x ↦ x - a₁ * t)
    (b := fun x ↦ -(q ^ 2 * κ₁ * x ^ 2 - d * x + (θ₁ + θ₂) * t))
    (c := fun x ↦ κ₁ * κ₂ * (q * x - a₃) * (x - a₂ * t))
    hq (fun x hx ↦ by linear_combination hy₁ x hx)
    hu_eq hu_qeq hu_ne hpq_ne (fun _ _ ↦ by ring)

/-- Under the parameter sign change $d' = -d$, the $q\text{-P}(A_4)$ gauge-reduced equation takes
the $+d' x$ sign convention of Eq. (3.5) and the Section 3.8 summary table. -/
theorem isQuadQShiftEqOn_murataA4_gauge_neg_d {θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t d d' : K}
    (hq : q ≠ 0) (hd' : d' = -d) {y₁ u : K → K} {S : Set K}
    (hy₁ : ∀ x ∈ S,
      y₁ (q * (q * x)) - (q ^ 2 * κ₁ * x ^ 2 - d * x + (θ₁ + θ₂) * t) * y₁ (q * x) +
        κ₁ * κ₂ * (q * x - a₃) * (x - a₁ * t) * (x - a₂ * t) * y₁ x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = (x - a₁ * t) * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * x - a₁ * t) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, q * x - a₁ * t ≠ 0) :
    IsQuadQShiftEqOn 0 q (-a₁ * t) (q ^ 2 * κ₁) d' ((θ₁ + θ₂) * t)
      (q * κ₁ * κ₂) (-(κ₁ * κ₂ * (q * a₂ * t + a₃))) (κ₁ * κ₂ * a₂ * a₃ * t)
      q (fun x ↦ y₁ (q * x) / u (q * x)) S := by
  subst hd'; exact isQuadQShiftEqOn_murataA4_gauge hq hy₁ hu_eq hu_qeq hu_ne hpq_ne

end MurataA4

/-! ### Section 3.2: $q\text{-P}(A_5)$ Lax Matrix, Reductions, and $\lambda \to 0$ Limit -/

section MurataA5

section AlgebraicA5

variable {K : Type*} [Field K]

/-- Murata's $2 \times 2$ Lax matrix $A(x, t)$ for $q\text{-P}(A_5)$ (Eq. (3.6)). -/
def murataA5Matrix (θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω x : K) : Matrix (Fin 2) (Fin 2) K :=
  let μ₁ := (lam - a₁ * t) * (lam - a₂ * t) / (q * κ₁ * μ)
  let μ₂ := q * κ₁ * κ₂ * μ * lam
  let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
  let γ := μ₂ - κ₂ * ((2 * lam + α) - (a₁ + a₂) * t)
  let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂]

theorem murataA5Matrix_def (θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω x : K) :
    murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω x =
      let μ₁ := (lam - a₁ * t) * (lam - a₂ * t) / (q * κ₁ * μ)
      let μ₂ := q * κ₁ * κ₂ * μ * lam
      let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
      let γ := μ₂ - κ₂ * ((2 * lam + α) - (a₁ + a₂) * t)
      let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
      !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
         κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂] := rfl

@[simp, grind =]
theorem murataA5Matrix_apply_zero_one (θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω x : K) :
    murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω x 0 1 = ω * (x - lam) := rfl

/-- Determinant $\det A(x, t) = \kappa_1 \kappa_2 x (x - a_1 t)(x - a_2 t)$ for
$q\text{-P}(A_5)$. -/
theorem det_murataA5Matrix {θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (x : K) :
    (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω x).det =
      κ₁ * κ₂ * x * (x - a₁ * t) * (x - a₂ * t) := by
  rw [murataA5Matrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hκ₁, hq, hlam, hμ, hω]; ring

/-- Trace, determinant, and characteristic polynomial at $x = 0$ for $q\text{-P}(A_5)$:
$\mathrm{tr}\,A(0, t) = \theta_1 t$ and $\det A(0, t) = 0$ (eigenvalues $\theta_1 t, 0$). -/
theorem trace_det_murataA5Matrix_zero {θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    Matrix.trace (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω 0) = θ₁ * t ∧
      (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω 0).det = 0 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω 0) * ev +
          (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω 0).det =
          (ev - θ₁ * t) * ev :=
  trace_det_murataBaseMatrix_zero (by field_simp [hκ₁, hq, hlam, hμ]; ring)
    (by
      have h0 := det_murataA5Matrix (θ₁ := θ₁) (κ₂ := κ₂) (a₁ := a₁) (a₂ := a₂) (t := t)
        hκ₁ hq hlam hμ hω 0
      change (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω 0).det = 0
      rw [h0]; ring)

/-- Repaired scalar elimination Eqs. (3.7)–(3.8) for $q\text{-P}(A_5)$ (including the
$\lambda^{-1}$ factor in the last term of $b_2$). -/
theorem fst_qShift_eq_zero_of_murataA5 {θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    let b₂ := q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μ +
      q * θ₁ * t / lam - (lam - a₁ * t) * (lam - a₂ * t) / (μ * lam)
    let b₁ := q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μ * lam +
      (q + 1) * θ₁ * t - (lam - a₁ * t) * (lam - a₂ * t) / μ
    Y (q * (q * x)) 0 -
      ((q ^ 2 * κ₁ * x ^ 3 - b₂ * x ^ 2 + b₁ * x - lam * θ₁ * t) / (x - lam)) *
        Y (q * x) 0 +
      ((κ₁ * κ₂ * x * (q * x - lam) * (x - a₁ * t) * (x - a₂ * t)) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have helim := fst_qShift_of_murataBaseMatrix hω hY hx hqx hxlam
  have hdet := det_murataA5Matrix (θ₁ := θ₁) (κ₂ := κ₂) (a₁ := a₁) (a₂ := a₂) (t := t)
    hκ₁ hq hlam hμ hω x
  dsimp only
  dsimp only [murataBaseMatrix] at helim
  refine sub_mul_add_mul_eq ?_ ?_ helim
  · dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hxlam', hκ₁, hq, hlam, hμ]; ring
  · change κ₁ * κ₂ * x * (q * x - lam) * (x - a₁ * t) * (x - a₂ * t) / (x - lam) =
      (q * x - lam) * (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t lam μ ω x).det / (x - lam)
    rw [hdet]; ring

/-- Specialization $\lambda = a_1 t$ of $q\text{-P}(A_5)$ (Eq. (3.9)) with
$d = q \kappa_1 a_1 t + \theta_1 / a_1 - q \kappa_1 \kappa_2 \mu$. -/
theorem fst_qShift_eq_zero_of_murataA5_lam_eq_a1t {θ₁ κ₁ κ₂ a₁ a₂ q t μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (ha₁ : a₁ ≠ 0) (ht : t ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t (a₁ * t) μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxa₁t : x ≠ a₁ * t) :
    let d := q * κ₁ * a₁ * t + θ₁ / a₁ - q * κ₁ * κ₂ * μ
    Y (q * (q * x)) 0 -
      ((q * x - a₁ * t) * (q * κ₁ * x ^ 2 - d * x + θ₁ * t) / (x - a₁ * t)) * Y (q * x) 0 +
      κ₁ * κ₂ * x * (q * x - a₁ * t) * (x - a₂ * t) * Y x 0 = 0 := by
  have heq := fst_qShift_eq_zero_of_murataA5 hκ₁ hq (mul_ne_zero ha₁ ht) hμ hω hY hx hqx hxa₁t
  have hxa₁t' : x - a₁ * t ≠ 0 := sub_ne_zero.mpr hxa₁t
  dsimp only at heq ⊢
  refine sub_mul_add_mul_eq ?_ ?_ heq
  · field_simp [hxa₁t', ha₁, ht, hμ]; ring
  · field_simp [hxa₁t']

/-- Substitution $y_1(x) = (x / q - a_1 t) y(x)$ reducing Eq. (3.9) to Eq. (3.10). -/
theorem murataA5_subst_eq_zero {θ₁ κ₁ κ₂ a₁ a₂ q t d : K} (hq : q ≠ 0)
    {y₁ y : K → K} (hy_rel : ∀ x, y₁ x = (x / q - a₁ * t) * y x)
    {x : K} (hx : x - a₁ * t ≠ 0) (hqx : q * x - a₁ * t ≠ 0)
    (hy₁ : y₁ (q * (q * x)) -
      ((q * x - a₁ * t) * (q * κ₁ * x ^ 2 - d * x + θ₁ * t) / (x - a₁ * t)) * y₁ (q * x) +
      κ₁ * κ₂ * x * (q * x - a₁ * t) * (x - a₂ * t) * y₁ x = 0) :
    y (q * (q * x)) - (q * κ₁ * x ^ 2 - d * x + θ₁ * t) * y (q * x) +
      κ₁ * κ₂ * x * (x / q - a₁ * t) * (x - a₂ * t) * y x = 0 := by
  have h := subst_linear_factor_qShift (b := fun x ↦ -(q * κ₁ * x ^ 2 - d * x + θ₁ * t))
    (c₀ := κ₁ * κ₂ * x * (x - a₂ * t)) hq hy_rel hx hqx
    (by convert hy₁ using 1; ring)
  linear_combination h

/-- Shifted-multiplier gauge reduction of Eq. (3.10) for $q\text{-P}(A_5)$: if $u(q x) =
(x / q - a_1 t) u(x)$, then $f(x) = y(q x) / u(q x)$ solves the doubly confluent $q$-Heun
equation $(x - a_1 t) f(q x) - (q \kappa_1 x^2 - d x + \theta_1 t) f(x) +
\kappa_1 \kappa_2 x (x - a_2 t) f(x / q) = 0$ (Eq. (3.11)). -/
theorem isQuadQShiftEqOn_murataA5_gauge {θ₁ κ₁ κ₂ a₁ a₂ q t d : K} (hq : q ≠ 0)
    {y u : K → K} {S : Set K}
    (hy : ∀ x ∈ S,
      y (q * (q * x)) - (q * κ₁ * x ^ 2 - d * x + θ₁ * t) * y (q * x) +
        κ₁ * κ₂ * x * (x / q - a₁ * t) * (x - a₂ * t) * y x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = (x / q - a₁ * t) * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * x / q - a₁ * t) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, x - a₁ * t ≠ 0) :
    IsQuadQShiftEqOn 0 1 (-a₁ * t) (q * κ₁) (-d) (θ₁ * t)
      (κ₁ * κ₂) (-(κ₁ * κ₂ * a₂ * t)) 0
      q (fun x ↦ y (q * x) / u (q * x)) S := by
  have h1 : ∀ x, q * x / q - a₁ * t = x - a₁ * t := fun x ↦ by field_simp [hq]
  exact quadQShift_of_multiplier_gauge
    (p := fun x ↦ x / q - a₁ * t)
    (b := fun x ↦ -(q * κ₁ * x ^ 2 - d * x + θ₁ * t))
    (c := fun x ↦ κ₁ * κ₂ * x * (x - a₂ * t))
    hq (fun x hx ↦ by linear_combination hy x hx)
    hu_eq hu_qeq hu_ne (fun x hx ↦ by rw [h1]; exact hpq_ne x hx)
    (fun x _ ↦ by rw [h1]; ring)

end AlgebraicA5

section LimitA5

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Secondary $\lambda \to 0$ limit for $q\text{-P}(A_5)$ (Eq. (3.13)) under
$\mu(\lambda) = \frac{a_1 a_2 t}{q \theta_1}(1 + d \lambda)$. -/
theorem tendsto_murataA5_coeffs_and_eq_zero {θ₁ κ₁ κ₂ a₁ a₂ q t d x : 𝕜}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) :
    let μfn : 𝕜 → 𝕜 := fun lam ↦ a₁ * a₂ * t / (q * θ₁) * (1 + d * lam)
    let b₂fn : 𝕜 → 𝕜 := fun lam ↦ q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam +
      q * θ₁ * t / lam - (lam - a₁ * t) * (lam - a₂ * t) / (μfn lam * lam)
    let b₁fn : 𝕜 → 𝕜 := fun lam ↦ q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam * lam +
      (q + 1) * θ₁ * t - (lam - a₁ * t) * (lam - a₂ * t) / μfn lam
    let c₁fn : 𝕜 → 𝕜 := fun lam ↦
      (q ^ 2 * κ₁ * x ^ 3 - b₂fn lam * x ^ 2 + b₁fn lam * x - lam * θ₁ * t) / (x - lam)
    let c₀fn : 𝕜 → 𝕜 := fun lam ↦
      (κ₁ * κ₂ * x * (q * x - lam) * (x - a₁ * t) * (x - a₂ * t)) / (x - lam)
    let c₁Lim : 𝕜 := q ^ 2 * κ₁ * x ^ 2 -
      q * (θ₁ * t * d + θ₁ * (1 / a₁ + 1 / a₂) - a₁ * a₂ * κ₁ * κ₂ * t / θ₁) * x + θ₁ * t
    let c₀Lim : 𝕜 := q * κ₁ * κ₂ * x * (x - a₁ * t) * (x - a₂ * t)
    TendstoQShiftCoeffsAtZero c₁fn c₀fn c₁Lim c₀Lim q x := by
  intro μfn b₂fn b₁fn c₁fn c₀fn c₁Lim c₀Lim
  let den : 𝕜 → 𝕜 := fun lam ↦ (x - lam) * (1 + d * lam)
  let num : 𝕜 → 𝕜 := fun lam ↦
    (1 + d * lam) * (q ^ 2 * κ₁ * x ^ 3 -
        (q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam) * x ^ 2 +
        (q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam * lam + (q + 1) * θ₁ * t) * x -
        lam * θ₁ * t) -
      (q * θ₁ * t * d + ((a₁ + a₂) * t - lam) * (q * θ₁ / (a₁ * a₂ * t))) * x ^ 2 -
      (a₁ * a₂ * t ^ 2 - (a₁ + a₂) * t * lam + lam ^ 2) * (q * θ₁ / (a₁ * a₂ * t)) * x
  have hc₁_eq : c₁fn =ᶠ[𝓝[≠] (0 : 𝕜)] fun lam ↦ num lam / den lam := by
    refine Filter.Eventually.mono (Filter.inter_mem self_mem_nhdsWithin
      (Filter.inter_mem (eventually_const_sub_ne_zero hx)
        (eventually_add_mul_ne_zero (b := d) one_ne_zero))) fun lam ⟨hlam, hxlam, hd1⟩ ↦ ?_
    have hlam0 : lam ≠ 0 := hlam
    have hd10 : 1 + d * lam ≠ 0 := hd1
    have hd1' : 1 + lam * d ≠ 0 := fun h ↦ hd10 (by linear_combination h)
    dsimp only [c₁fn, b₂fn, b₁fn, μfn, num, den]
    field_simp [hxlam, hd1', hlam0, hq, hθ₁, ha₁, ha₂, ht]; ring
  have ht1 : Tendsto c₁fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₁Lim) :=
    tendsto_num_div_den_nhdsWithin hc₁_eq (by dsimp [num, μfn]; continuity)
      (by dsimp [den]; continuity) (mul_ne_zero (sub_ne_zero.mpr hx) (by simp))
      (by
        dsimp [num, den, μfn, c₁Lim]
        simp only [mul_zero, add_zero, sub_zero]
        field_simp [hx, hq, hθ₁, ha₁, ha₂, ht]; ring)
  have ht0 : Tendsto c₀fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₀Lim) := by
    convert tendsto_mul_q_sub_div_sub_zero
      (κ₁ * κ₂ * x * (x - a₁ * t) * (x - a₂ * t)) q x hx using 2 <;> ring
  exact ⟨ht1, ht0, tendsto_qShift_eq_of_coeff_tendsto ht1 ht0⟩

/-- Unrescaled $\lambda \to 0$ limit for $q\text{-P}(A_5)$ under
$\mu(\lambda) = \frac{a_1 a_2 t}{q \theta_1} + d \lambda$. -/
theorem tendsto_murataA5_unrescaled_coeff {θ₁ κ₁ κ₂ a₁ a₂ q t d x : 𝕜}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) :
    let μfn : 𝕜 → 𝕜 := fun lam ↦ a₁ * a₂ * t / (q * θ₁) + d * lam
    let b₂fn : 𝕜 → 𝕜 := fun lam ↦ q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam +
      q * θ₁ * t / lam - (lam - a₁ * t) * (lam - a₂ * t) / (μfn lam * lam)
    let b₁fn : 𝕜 → 𝕜 := fun lam ↦ q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam * lam +
      (q + 1) * θ₁ * t - (lam - a₁ * t) * (lam - a₂ * t) / μfn lam
    let c₁fn : 𝕜 → 𝕜 := fun lam ↦
      (q ^ 2 * κ₁ * x ^ 3 - b₂fn lam * x ^ 2 + b₁fn lam * x - lam * θ₁ * t) / (x - lam)
    Tendsto c₁fn (𝓝[≠] (0 : 𝕜))
      (𝓝 (q ^ 2 * κ₁ * x ^ 2 -
        q * (q * θ₁ ^ 2 / (a₁ * a₂) * d + θ₁ * (1 / a₁ + 1 / a₂) -
          a₁ * a₂ * κ₁ * κ₂ * t / θ₁) * x + θ₁ * t)) := by
  intro μfn b₂fn b₁fn c₁fn
  have h_resc := (@tendsto_murataA5_coeffs_and_eq_zero 𝕜 _ θ₁ κ₁ κ₂ a₁ a₂ q t
    (q * θ₁ / (a₁ * a₂ * t) * d) x hq hθ₁ ha₁ ha₂ ht hx).1
  have hμ_eq : ∀ lam : 𝕜,
      a₁ * a₂ * t / (q * θ₁) * (1 + (q * θ₁ / (a₁ * a₂ * t) * d) * lam) = μfn lam := fun lam ↦ by
    dsimp [μfn]; field_simp [hq, hθ₁, ha₁, ha₂, ht]
  have hlim_eq :
      q ^ 2 * κ₁ * x ^ 2 -
        q * (θ₁ * t * (q * θ₁ / (a₁ * a₂ * t) * d) + θ₁ * (1 / a₁ + 1 / a₂) -
          a₁ * a₂ * κ₁ * κ₂ * t / θ₁) * x + θ₁ * t =
      q ^ 2 * κ₁ * x ^ 2 -
        q * (q * θ₁ ^ 2 / (a₁ * a₂) * d + θ₁ * (1 / a₁ + 1 / a₂) -
          a₁ * a₂ * κ₁ * κ₂ * t / θ₁) * x + θ₁ * t := by
    field_simp [ha₁, ha₂, ht]
  rw [← hlim_eq]
  refine h_resc.congr fun lam ↦ ?_
  dsimp only [c₁fn, b₂fn, b₁fn]
  simp only [hμ_eq]

end LimitA5

end MurataA5

/-! ### Section 3.3: $q\text{-P}(A_5)^\#$ Lax Matrix and Reduction -/

section MurataA5Sharp

variable {K : Type*} [Field K]

/-- Murata's $2 \times 2$ Lax matrix $A(x, t)$ for $q\text{-P}(A_5)^\#$ (Eq. (3.14)). -/
def murataA5SharpMatrix (θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω x : K) : Matrix (Fin 2) (Fin 2) K :=
  let μ₁ := lam * (lam - a₁ * t) / (q * κ₁ * μ)
  let μ₂ := q * κ₁ * κ₂ * μ * (lam - a₃)
  let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
  let γ := μ₂ - κ₂ * (2 * lam + α - a₁ * t - a₃)
  let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂]

theorem murataA5SharpMatrix_def (θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω x : K) :
    murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω x =
      let μ₁ := lam * (lam - a₁ * t) / (q * κ₁ * μ)
      let μ₂ := q * κ₁ * κ₂ * μ * (lam - a₃)
      let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
      let γ := μ₂ - κ₂ * (2 * lam + α - a₁ * t - a₃)
      let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
      !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
         κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂] := rfl

@[simp, grind =]
theorem murataA5SharpMatrix_apply_zero_one (θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω x : K) :
    murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω x 0 1 = ω * (x - lam) := rfl

/-- Determinant $\det A(x, t) = \kappa_1 \kappa_2 x (x - a_1 t)(x - a_3)$ for
$q\text{-P}(A_5)^\#$. -/
theorem det_murataA5SharpMatrix {θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (x : K) :
    (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω x).det =
      κ₁ * κ₂ * x * (x - a₁ * t) * (x - a₃) := by
  rw [murataA5SharpMatrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hκ₁, hq, hlam, hμ, hω]; ring

/-- Trace, determinant, and characteristic polynomial at $x = 0$ for $q\text{-P}(A_5)^\#$:
$\mathrm{tr}\,A(0, t) = \theta_1 t$ and $\det A(0, t) = 0$ (eigenvalues $\theta_1 t, 0$). -/
theorem trace_det_murataA5SharpMatrix_zero {θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    Matrix.trace (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω 0) = θ₁ * t ∧
      (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω 0).det = 0 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω 0) * ev +
          (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω 0).det =
          (ev - θ₁ * t) * ev :=
  trace_det_murataBaseMatrix_zero (by field_simp [hκ₁, hq, hlam, hμ]; ring)
    (by
      have h0 := det_murataA5SharpMatrix (θ₁ := θ₁) (κ₂ := κ₂) (a₁ := a₁) (a₃ := a₃) (t := t)
        hκ₁ hq hlam hμ hω 0
      change (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω 0).det = 0
      rw [h0]; ring)

/-- Scalar elimination Eqs. (3.15)–(3.16) from $Y(q x) = A(x, t) Y(x)$ for
$q\text{-P}(A_5)^\#$. -/
theorem fst_qShift_eq_zero_of_murataA5Sharp {θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    let b₂ := q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μ * (lam - a₃) / lam +
      q * θ₁ * t / lam - (lam - a₁ * t) / μ
    let b₁ := q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μ * (lam - a₃) +
      (q + 1) * θ₁ * t - lam * (lam - a₁ * t) / μ
    Y (q * (q * x)) 0 -
      ((q ^ 2 * κ₁ * x ^ 3 - b₂ * x ^ 2 + b₁ * x - lam * θ₁ * t) / (x - lam)) *
        Y (q * x) 0 +
      ((κ₁ * κ₂ * x * (q * x - lam) * (x - a₁ * t) * (x - a₃)) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have helim := fst_qShift_of_murataBaseMatrix hω hY hx hqx hxlam
  have hdet := det_murataA5SharpMatrix (θ₁ := θ₁) (κ₂ := κ₂) (a₁ := a₁) (a₃ := a₃) (t := t)
    hκ₁ hq hlam hμ hω x
  dsimp only
  dsimp only [murataBaseMatrix] at helim
  refine sub_mul_add_mul_eq ?_ ?_ helim
  · dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hxlam', hκ₁, hq, hlam, hμ]; ring
  · change κ₁ * κ₂ * x * (q * x - lam) * (x - a₁ * t) * (x - a₃) / (x - lam) =
      (q * x - lam) * (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t lam μ ω x).det / (x - lam)
    rw [hdet]; ring

/-- Specialization $\lambda = a_3$ of $q\text{-P}(A_5)^\#$ (Eq. (3.17)) with
$d = q \kappa_1 a_3 + q \theta_1 t / a_3 - (a_3 - a_1 t) / \mu$. -/
theorem fst_qShift_eq_zero_of_murataA5Sharp_lam_eq_a3 {θ₁ κ₁ κ₂ a₁ a₃ q t μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (ha₃ : a₃ ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t a₃ μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxa₃ : x ≠ a₃) :
    let d := q * κ₁ * a₃ + q * θ₁ * t / a₃ - (a₃ - a₁ * t) / μ
    Y (q * (q * x)) 0 -
      (q ^ 2 * κ₁ * x ^ 2 - d * x + θ₁ * t) * Y (q * x) 0 +
      κ₁ * κ₂ * x * (q * x - a₃) * (x - a₁ * t) * Y x 0 = 0 := by
  have heq := fst_qShift_eq_zero_of_murataA5Sharp hκ₁ hq ha₃ hμ hω hY hx hqx hxa₃
  have hxa₃' : x - a₃ ≠ 0 := sub_ne_zero.mpr hxa₃
  dsimp only at heq ⊢
  refine sub_mul_add_mul_eq ?_ ?_ heq
  · field_simp [hxa₃', ha₃, hμ]; ring
  · field_simp [hxa₃']

/-- Shifted-multiplier gauge reduction of Eq. (3.17) for $q\text{-P}(A_5)^\#$: if $u(q x) =
(x - a_1 t) u(x)$, then $f(x) = y_1(q x) / u(q x)$ solves the doubly confluent $q$-Heun
equation $(q x - a_1 t) f(q x) - (q^2 \kappa_1 x^2 - d x + \theta_1 t) f(x) +
\kappa_1 \kappa_2 x (q x - a_3) f(x / q) = 0$ (Eq. (3.18) up to $d' = -d$). -/
theorem isQuadQShiftEqOn_murataA5Sharp_gauge {θ₁ κ₁ κ₂ a₁ a₃ q t d : K} (hq : q ≠ 0)
    {y₁ u : K → K} {S : Set K}
    (hy₁ : ∀ x ∈ S,
      y₁ (q * (q * x)) - (q ^ 2 * κ₁ * x ^ 2 - d * x + θ₁ * t) * y₁ (q * x) +
        κ₁ * κ₂ * x * (q * x - a₃) * (x - a₁ * t) * y₁ x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = (x - a₁ * t) * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * x - a₁ * t) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, q * x - a₁ * t ≠ 0) :
    IsQuadQShiftEqOn 0 q (-a₁ * t) (q ^ 2 * κ₁) (-d) (θ₁ * t)
      (q * κ₁ * κ₂) (-(κ₁ * κ₂ * a₃)) 0
      q (fun x ↦ y₁ (q * x) / u (q * x)) S :=
  quadQShift_of_multiplier_gauge
    (p := fun x ↦ x - a₁ * t)
    (b := fun x ↦ -(q ^ 2 * κ₁ * x ^ 2 - d * x + θ₁ * t))
    (c := fun x ↦ κ₁ * κ₂ * x * (q * x - a₃))
    hq (fun x hx ↦ by linear_combination hy₁ x hx)
    hu_eq hu_qeq hu_ne hpq_ne (fun _ _ ↦ by ring)

/-- Under $d' = -d$, the $q\text{-P}(A_5)^\#$ gauge-reduced equation has $+d' x$ matching
Eq. (3.18) and the Section 3.8 summary table. -/
theorem isQuadQShiftEqOn_murataA5Sharp_gauge_neg_d {θ₁ κ₁ κ₂ a₁ a₃ q t d d' : K}
    (hq : q ≠ 0) (hd' : d' = -d) {y₁ u : K → K} {S : Set K}
    (hy₁ : ∀ x ∈ S,
      y₁ (q * (q * x)) - (q ^ 2 * κ₁ * x ^ 2 - d * x + θ₁ * t) * y₁ (q * x) +
        κ₁ * κ₂ * x * (q * x - a₃) * (x - a₁ * t) * y₁ x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = (x - a₁ * t) * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * x - a₁ * t) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, q * x - a₁ * t ≠ 0) :
    IsQuadQShiftEqOn 0 q (-a₁ * t) (q ^ 2 * κ₁) d' (θ₁ * t)
      (q * κ₁ * κ₂) (-(κ₁ * κ₂ * a₃)) 0
      q (fun x ↦ y₁ (q * x) / u (q * x)) S := by
  subst hd'; exact isQuadQShiftEqOn_murataA5Sharp_gauge hq hy₁ hu_eq hu_qeq hu_ne hpq_ne

end MurataA5Sharp

/-! ### Section 3.4: $q\text{-P}(A_6)$ Lax Matrix, Reductions, and $\lambda \to 0$ Limit -/

section MurataA6

section AlgebraicA6

variable {K : Type*} [Field K]

/-- Murata's $2 \times 2$ Lax matrix $A(x, t)$ for $q\text{-P}(A_6)$ (Eq. (3.19)). -/
def murataA6Matrix (θ₁ κ₁ κ₂ a₁ q t lam μ ω x : K) : Matrix (Fin 2) (Fin 2) K :=
  let μ₁ := lam * (lam - a₁ * t) / (q * κ₁ * μ)
  let μ₂ := q * κ₁ * κ₂ * μ * lam
  let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
  let γ := μ₂ - κ₂ * (2 * lam + α - a₁ * t)
  let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂]

theorem murataA6Matrix_def (θ₁ κ₁ κ₂ a₁ q t lam μ ω x : K) :
    murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω x =
      let μ₁ := lam * (lam - a₁ * t) / (q * κ₁ * μ)
      let μ₂ := q * κ₁ * κ₂ * μ * lam
      let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
      let γ := μ₂ - κ₂ * (2 * lam + α - a₁ * t)
      let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
      !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
         κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂] := rfl

@[simp, grind =]
theorem murataA6Matrix_apply_zero_one (θ₁ κ₁ κ₂ a₁ q t lam μ ω x : K) :
    murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω x 0 1 = ω * (x - lam) := rfl

/-- Determinant $\det A(x, t) = \kappa_1 \kappa_2 x^2 (x - a_1 t)$ for $q\text{-P}(A_6)$. -/
theorem det_murataA6Matrix {θ₁ κ₁ κ₂ a₁ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (x : K) :
    (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω x).det =
      κ₁ * κ₂ * x ^ 2 * (x - a₁ * t) := by
  rw [murataA6Matrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hκ₁, hq, hlam, hμ, hω]; ring

/-- Trace, determinant, and characteristic polynomial at $x = 0$ for $q\text{-P}(A_6)$:
$\mathrm{tr}\,A(0, t) = \theta_1 t$ and $\det A(0, t) = 0$ (eigenvalues $\theta_1 t, 0$). -/
theorem trace_det_murataA6Matrix_zero {θ₁ κ₁ κ₂ a₁ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    Matrix.trace (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω 0) = θ₁ * t ∧
      (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω 0).det = 0 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω 0) * ev +
          (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω 0).det =
          (ev - θ₁ * t) * ev :=
  trace_det_murataBaseMatrix_zero (by field_simp [hκ₁, hq, hlam, hμ]; ring)
    (by
      have h0 := det_murataA6Matrix (θ₁ := θ₁) (κ₂ := κ₂) (a₁ := a₁) (t := t) hκ₁ hq hlam hμ hω 0
      change (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω 0).det = 0
      rw [h0]; ring)

/-- Scalar elimination Eqs. (3.20)–(3.21) from $Y(q x) = A(x, t) Y(x)$ for $q\text{-P}(A_6)$. -/
theorem fst_qShift_eq_zero_of_murataA6 {θ₁ κ₁ κ₂ a₁ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    let b₂ := q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μ +
      q * θ₁ * t / lam - (lam - a₁ * t) / μ
    let b₁ := q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μ * lam +
      (q + 1) * θ₁ * t - lam * (lam - a₁ * t) / μ
    Y (q * (q * x)) 0 -
      ((q ^ 2 * κ₁ * x ^ 3 - b₂ * x ^ 2 + b₁ * x - lam * θ₁ * t) / (x - lam)) *
        Y (q * x) 0 +
      ((κ₁ * κ₂ * x ^ 2 * (q * x - lam) * (x - a₁ * t)) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have helim := fst_qShift_of_murataBaseMatrix hω hY hx hqx hxlam
  have hdet := det_murataA6Matrix (θ₁ := θ₁) (κ₂ := κ₂) (a₁ := a₁) (t := t) hκ₁ hq hlam hμ hω x
  dsimp only
  dsimp only [murataBaseMatrix] at helim
  refine sub_mul_add_mul_eq ?_ ?_ helim
  · dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hxlam', hκ₁, hq, hlam, hμ]; ring
  · change κ₁ * κ₂ * x ^ 2 * (q * x - lam) * (x - a₁ * t) / (x - lam) =
      (q * x - lam) * (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t lam μ ω x).det / (x - lam)
    rw [hdet]; ring

/-- Specialization $\lambda = a_1 t$ of $q\text{-P}(A_6)$ (Eq. (3.22)) with
$d = q \kappa_1 a_1 t + \theta_1 / a_1 - q \kappa_1 \kappa_2 \mu$. -/
theorem fst_qShift_eq_zero_of_murataA6_lam_eq_a1t {θ₁ κ₁ κ₂ a₁ q t μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (ha₁ : a₁ ≠ 0) (ht : t ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA6Matrix θ₁ κ₁ κ₂ a₁ q t (a₁ * t) μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxa₁t : x ≠ a₁ * t) :
    let d := q * κ₁ * a₁ * t + θ₁ / a₁ - q * κ₁ * κ₂ * μ
    Y (q * (q * x)) 0 -
      ((q * x - a₁ * t) * (q * κ₁ * x ^ 2 - d * x + θ₁ * t) / (x - a₁ * t)) * Y (q * x) 0 +
      κ₁ * κ₂ * x ^ 2 * (q * x - a₁ * t) * Y x 0 = 0 := by
  have heq := fst_qShift_eq_zero_of_murataA6 hκ₁ hq (mul_ne_zero ha₁ ht) hμ hω hY hx hqx hxa₁t
  have hxa₁t' : x - a₁ * t ≠ 0 := sub_ne_zero.mpr hxa₁t
  dsimp only at heq ⊢
  refine sub_mul_add_mul_eq ?_ ?_ heq
  · field_simp [hxa₁t', ha₁, ht, hμ]; ring
  · field_simp [hxa₁t']

/-- Substitution $y_1(x) = (x / q - a_1 t) y(x)$ reducing Eq. (3.22) to Eq. (3.23). -/
theorem murataA6_subst_eq_zero {θ₁ κ₁ κ₂ a₁ q t d : K} (hq : q ≠ 0)
    {y₁ y : K → K} (hy_rel : ∀ x, y₁ x = (x / q - a₁ * t) * y x)
    {x : K} (hx : x - a₁ * t ≠ 0) (hqx : q * x - a₁ * t ≠ 0)
    (hy₁ : y₁ (q * (q * x)) -
      ((q * x - a₁ * t) * (q * κ₁ * x ^ 2 - d * x + θ₁ * t) / (x - a₁ * t)) * y₁ (q * x) +
      κ₁ * κ₂ * x ^ 2 * (q * x - a₁ * t) * y₁ x = 0) :
    y (q * (q * x)) - (q * κ₁ * x ^ 2 - d * x + θ₁ * t) * y (q * x) +
      κ₁ * κ₂ * x ^ 2 * (x / q - a₁ * t) * y x = 0 := by
  have h := subst_linear_factor_qShift (b := fun x ↦ -(q * κ₁ * x ^ 2 - d * x + θ₁ * t))
    (c₀ := κ₁ * κ₂ * x ^ 2) hq hy_rel hx hqx (by convert hy₁ using 1; ring)
  linear_combination h

/-- Shifted-multiplier gauge reduction of Eq. (3.23) for $q\text{-P}(A_6)$: if $u(q x) =
(x / q - a_1 t) u(x)$, then $f(x) = y(q x) / u(q x)$ solves
$(x - a_1 t) f(q x) - (q \kappa_1 x^2 - d x + \theta_1 t) f(x) + \kappa_1 \kappa_2 x^2 f(x / q) = 0$
(Eq. (3.24)). -/
theorem isQuadQShiftEqOn_murataA6_gauge {θ₁ κ₁ κ₂ a₁ q t d : K} (hq : q ≠ 0)
    {y u : K → K} {S : Set K}
    (hy : ∀ x ∈ S,
      y (q * (q * x)) - (q * κ₁ * x ^ 2 - d * x + θ₁ * t) * y (q * x) +
        κ₁ * κ₂ * x ^ 2 * (x / q - a₁ * t) * y x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = (x / q - a₁ * t) * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * x / q - a₁ * t) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, x - a₁ * t ≠ 0) :
    IsQuadQShiftEqOn 0 1 (-a₁ * t) (q * κ₁) (-d) (θ₁ * t) (κ₁ * κ₂) 0 0
      q (fun x ↦ y (q * x) / u (q * x)) S := by
  have h1 : ∀ x, q * x / q - a₁ * t = x - a₁ * t := fun x ↦ by field_simp [hq]
  exact quadQShift_of_multiplier_gauge
    (p := fun x ↦ x / q - a₁ * t)
    (b := fun x ↦ -(q * κ₁ * x ^ 2 - d * x + θ₁ * t))
    (c := fun x ↦ κ₁ * κ₂ * x ^ 2)
    hq (fun x hx ↦ by linear_combination hy x hx)
    hu_eq hu_qeq hu_ne (fun x hx ↦ by rw [h1]; exact hpq_ne x hx)
    (fun x _ ↦ by rw [h1]; ring)

end AlgebraicA6

section LimitA6

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Secondary $\lambda \to 0$ limit for $q\text{-P}(A_6)$ (Eq. (3.26)) under
$\mu(\lambda) = \frac{\lambda(\lambda - a_1 t)}{q \theta_1 t}(1 + d \lambda)$: yields
$y_1(q^2 x) - (q^2 \kappa_1 x^2 - q \theta_1 t d x + \theta_1 t) y_1(q x) +
q \kappa_1 \kappa_2 x^2 (x - a_1 t) y_1(x) = 0$. -/
theorem tendsto_murataA6_coeffs_and_eq_zero {θ₁ κ₁ κ₂ a₁ q t d x : 𝕜}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (ha₁ : a₁ ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) :
    let μfn : 𝕜 → 𝕜 := fun lam ↦ lam * (lam - a₁ * t) / (q * θ₁ * t) * (1 + d * lam)
    let b₂fn : 𝕜 → 𝕜 := fun lam ↦ q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam +
      q * θ₁ * t / lam - (lam - a₁ * t) / μfn lam
    let b₁fn : 𝕜 → 𝕜 := fun lam ↦ q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam * lam +
      (q + 1) * θ₁ * t - lam * (lam - a₁ * t) / μfn lam
    let c₁fn : 𝕜 → 𝕜 := fun lam ↦
      (q ^ 2 * κ₁ * x ^ 3 - b₂fn lam * x ^ 2 + b₁fn lam * x - lam * θ₁ * t) / (x - lam)
    let c₀fn : 𝕜 → 𝕜 := fun lam ↦
      (κ₁ * κ₂ * x ^ 2 * (q * x - lam) * (x - a₁ * t)) / (x - lam)
    let c₁Lim : 𝕜 := q ^ 2 * κ₁ * x ^ 2 - q * θ₁ * t * d * x + θ₁ * t
    let c₀Lim : 𝕜 := q * κ₁ * κ₂ * x ^ 2 * (x - a₁ * t)
    TendstoQShiftCoeffsAtZero c₁fn c₀fn c₁Lim c₀Lim q x := by
  intro μfn b₂fn b₁fn c₁fn c₀fn c₁Lim c₀Lim
  let den : 𝕜 → 𝕜 := fun lam ↦ (x - lam) * (1 + d * lam)
  let num : 𝕜 → 𝕜 := fun lam ↦
    (1 + d * lam) * (q ^ 2 * κ₁ * x ^ 3 -
        (q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam) * x ^ 2 +
        (q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam * lam + (q + 1) * θ₁ * t) * x -
        lam * θ₁ * t) -
      q * θ₁ * t * d * x ^ 2 - q * θ₁ * t * x
  have hev_ne_a₁ : ∀ᶠ lam in 𝓝[≠] (0 : 𝕜), lam - a₁ * t ≠ 0 :=
    ((continuous_id.sub continuous_const).continuousAt.eventually_ne
      (sub_ne_zero.mpr (mul_ne_zero ha₁ ht).symm)).filter_mono nhdsWithin_le_nhds
  have hc₁_eq : c₁fn =ᶠ[𝓝[≠] (0 : 𝕜)] fun lam ↦ num lam / den lam := by
    refine Filter.Eventually.mono (Filter.inter_mem self_mem_nhdsWithin
      (Filter.inter_mem (eventually_const_sub_ne_zero hx)
        (Filter.inter_mem (eventually_add_mul_ne_zero (b := d) one_ne_zero) hev_ne_a₁)))
      fun lam ⟨hlam, hxlam, hd1, ha₁lam⟩ ↦ ?_
    have hlam0 : lam ≠ 0 := hlam
    have hd10 : 1 + d * lam ≠ 0 := hd1
    have hd1' : 1 + lam * d ≠ 0 := fun h ↦ hd10 (by linear_combination h)
    have ha₁lam0 : lam - a₁ * t ≠ 0 := ha₁lam
    have ha₁lam' : lam - t * a₁ ≠ 0 := fun h ↦ ha₁lam0 (by linear_combination h)
    dsimp only [c₁fn, b₂fn, b₁fn, μfn, num, den]
    field_simp [hxlam, hd1', ha₁lam, ha₁lam', hlam0, hq, hθ₁, ht]; ring
  have ht1 : Tendsto c₁fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₁Lim) :=
    tendsto_num_div_den_nhdsWithin hc₁_eq (by dsimp [num, μfn]; continuity)
      (by dsimp [den]; continuity) (mul_ne_zero (sub_ne_zero.mpr hx) (by simp))
      (by
        dsimp [num, den, μfn, c₁Lim]
        simp only [mul_zero, add_zero, sub_zero]
        field_simp [hx, hq, hθ₁, ht]; ring)
  have ht0 : Tendsto c₀fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₀Lim) := by
    convert tendsto_mul_q_sub_div_sub_zero (κ₁ * κ₂ * x ^ 2 * (x - a₁ * t)) q x hx using 2 <;> ring
  exact ⟨ht1, ht0, tendsto_qShift_eq_of_coeff_tendsto ht1 ht0⟩

end LimitA6

end MurataA6

/-! ### Section 3.5: $q\text{-P}(A_6)^\#$ Lax Matrix and Reduction -/

section MurataA6Sharp

variable {K : Type*} [Field K]

/-- Murata's $2 \times 2$ Lax matrix $A(x, t)$ for $q\text{-P}(A_6)^\#$ (Eqs. (3.27)–(3.28)). -/
def murataA6SharpMatrix (θ₁ κ₁ κ₂ a₃ q t lam μ ω x : K) : Matrix (Fin 2) (Fin 2) K :=
  let μ₁ := lam ^ 2 / (q * κ₁ * μ)
  let μ₂ := q * κ₁ * κ₂ * μ * (lam - a₃)
  let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
  let γ := μ₂ - κ₂ * (2 * lam + α - a₃)
  let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂]

theorem murataA6SharpMatrix_def (θ₁ κ₁ κ₂ a₃ q t lam μ ω x : K) :
    murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω x =
      let μ₁ := lam ^ 2 / (q * κ₁ * μ)
      let μ₂ := q * κ₁ * κ₂ * μ * (lam - a₃)
      let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
      let γ := μ₂ - κ₂ * (2 * lam + α - a₃)
      let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
      !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
         κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂] := rfl

@[simp, grind =]
theorem murataA6SharpMatrix_apply_zero_one (θ₁ κ₁ κ₂ a₃ q t lam μ ω x : K) :
    murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω x 0 1 = ω * (x - lam) := rfl

/-- Determinant $\det A(x, t) = \kappa_1 \kappa_2 x^2 (x - a_3)$ for $q\text{-P}(A_6)^\#$. -/
theorem det_murataA6SharpMatrix {θ₁ κ₁ κ₂ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (x : K) :
    (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω x).det =
      κ₁ * κ₂ * x ^ 2 * (x - a₃) := by
  rw [murataA6SharpMatrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hκ₁, hq, hlam, hμ, hω]; ring

/-- Trace, determinant, and characteristic polynomial at $x = 0$ for $q\text{-P}(A_6)^\#$:
$\mathrm{tr}\,A(0, t) = \theta_1 t$ and $\det A(0, t) = 0$ (eigenvalues $\theta_1 t, 0$). -/
theorem trace_det_murataA6SharpMatrix_zero {θ₁ κ₁ κ₂ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    Matrix.trace (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω 0) = θ₁ * t ∧
      (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω 0).det = 0 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω 0) * ev +
          (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω 0).det =
          (ev - θ₁ * t) * ev :=
  trace_det_murataBaseMatrix_zero (by field_simp [hκ₁, hq, hlam, hμ]; ring)
    (by
      have h0 := det_murataA6SharpMatrix (θ₁ := θ₁) (κ₂ := κ₂) (a₃ := a₃) (t := t)
        hκ₁ hq hlam hμ hω 0
      change (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω 0).det = 0
      rw [h0]; ring)

/-- Scalar elimination Eqs. (3.28)–(3.29) from $Y(q x) = A(x, t) Y(x)$ for
$q\text{-P}(A_6)^\#$. -/
theorem fst_qShift_eq_zero_of_murataA6Sharp {θ₁ κ₁ κ₂ a₃ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    let b₂ := q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μ * (lam - a₃) / lam +
      q * θ₁ * t / lam - lam / μ
    let b₁ := q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μ * (lam - a₃) +
      (q + 1) * θ₁ * t - lam ^ 2 / μ
    Y (q * (q * x)) 0 -
      ((q ^ 2 * κ₁ * x ^ 3 - b₂ * x ^ 2 + b₁ * x - lam * θ₁ * t) / (x - lam)) *
        Y (q * x) 0 +
      ((κ₁ * κ₂ * x ^ 2 * (q * x - lam) * (x - a₃)) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have helim := fst_qShift_of_murataBaseMatrix hω hY hx hqx hxlam
  have hdet := det_murataA6SharpMatrix (θ₁ := θ₁) (κ₂ := κ₂) (a₃ := a₃) (t := t) hκ₁ hq hlam hμ hω x
  dsimp only
  dsimp only [murataBaseMatrix] at helim
  refine sub_mul_add_mul_eq ?_ ?_ helim
  · dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hxlam', hκ₁, hq, hlam, hμ]; ring
  · change κ₁ * κ₂ * x ^ 2 * (q * x - lam) * (x - a₃) / (x - lam) =
      (q * x - lam) * (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t lam μ ω x).det / (x - lam)
    rw [hdet]; ring

/-- Specialization $\lambda = a_3$ of $q\text{-P}(A_6)^\#$ (Eq. (3.30)) with
$d = q \kappa_1 a_3 + q \theta_1 t / a_3 - a_3 / \mu$. -/
theorem fst_qShift_eq_zero_of_murataA6Sharp_lam_eq_a3 {θ₁ κ₁ κ₂ a₃ q t μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (ha₃ : a₃ ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA6SharpMatrix θ₁ κ₁ κ₂ a₃ q t a₃ μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxa₃ : x ≠ a₃) :
    let d := q * κ₁ * a₃ + q * θ₁ * t / a₃ - a₃ / μ
    Y (q * (q * x)) 0 -
      (q ^ 2 * κ₁ * x ^ 2 - d * x + θ₁ * t) * Y (q * x) 0 +
      κ₁ * κ₂ * x ^ 2 * (q * x - a₃) * Y x 0 = 0 := by
  have heq := fst_qShift_eq_zero_of_murataA6Sharp hκ₁ hq ha₃ hμ hω hY hx hqx hxa₃
  have hxa₃' : x - a₃ ≠ 0 := sub_ne_zero.mpr hxa₃
  dsimp only at heq ⊢
  refine sub_mul_add_mul_eq ?_ ?_ heq
  · field_simp [hxa₃', ha₃, hμ]; ring
  · field_simp [hxa₃']

/-- Shifted-multiplier gauge reduction of Eq. (3.30) for $q\text{-P}(A_6)^\#$: if $u(q x) =
(q x - a_3) u(x)$, then $f(x) = y_1(q x) / u(q x)$ solves
$(q^2 x - a_3) f(q x) - (q^2 \kappa_1 x^2 - d x + \theta_1 t) f(x) +
\kappa_1 \kappa_2 x^2 f(x / q) = 0$ (Eq. (3.31)). -/
theorem isQuadQShiftEqOn_murataA6Sharp_gauge {θ₁ κ₁ κ₂ a₃ q t d : K} (hq : q ≠ 0)
    {y₁ u : K → K} {S : Set K}
    (hy₁ : ∀ x ∈ S,
      y₁ (q * (q * x)) - (q ^ 2 * κ₁ * x ^ 2 - d * x + θ₁ * t) * y₁ (q * x) +
        κ₁ * κ₂ * x ^ 2 * (q * x - a₃) * y₁ x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = (q * x - a₃) * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * (q * x) - a₃) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, q ^ 2 * x - a₃ ≠ 0) :
    IsQuadQShiftEqOn 0 (q ^ 2) (-a₃) (q ^ 2 * κ₁) (-d) (θ₁ * t) (κ₁ * κ₂) 0 0
      q (fun x ↦ y₁ (q * x) / u (q * x)) S :=
  quadQShift_of_multiplier_gauge
    (p := fun x ↦ q * x - a₃)
    (b := fun x ↦ -(q ^ 2 * κ₁ * x ^ 2 - d * x + θ₁ * t))
    (c := fun x ↦ κ₁ * κ₂ * x ^ 2)
    hq (fun x hx ↦ by linear_combination hy₁ x hx)
    hu_eq hu_qeq hu_ne (fun x hx h ↦ hpq_ne x hx (by linear_combination h))
    (fun _ _ ↦ by ring)

end MurataA6Sharp


end Papers.arxiv_2505_06857
