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
public import Papers.arxiv_2505_06857.MurataLax

/-!
# Murata's $q\text{-P}(A_7)$ and $q\text{-P}(A_7')$ Systems, Newton Polygons, and Classification

Formalization of Sections 3.6–3.8 of Chihiro Sato and Kouichi Takemura,
*Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, 2025-05-11;
`main.tex`, lines 660–823):

1. **$q\text{-P}(A_7)$** (`murataA7Matrix`): determinant $\kappa_1 \kappa_2 x^3$, eigenvalues
   $\theta_1 t, 0$ at $x = 0$, limit $\lambda \to 0$ with $\mu = \frac{\lambda^2}{q\theta_1 t}
   (1 + d\lambda)$, and shifted-multiplier gauge reduction.
2. **$q\text{-P}(A_7')$** (`murataA7PrimeMatrix`): determinant $\kappa_1 \kappa_2 x^2$,
   eigenvalues $\theta_1 t, 0$ at $x = 0$, limit $\lambda \to 0$ with $\mu = \frac{\theta_1 t}
   {q\kappa_1\kappa_2} + d\lambda$, and shift reduction.
3. **Newton polygons & classification**: exact vertex convex hulls for all seven table equations
   and membership in `IsConfluentQHeun1` ($q\text{-P}(A_4)$) and `IsDoublyConfluentQHeun3`
   ($q\text{-P}(A_5)$, $q\text{-P}(A_5)^\#$), together with a joint non-vacuity witness.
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

/-! ### Section 3.6: $q\text{-P}(A_7)$ Lax Matrix, $\lambda \to 0$ Limit, and Gauge Reduction -/

section MurataA7

section AlgebraicA7

variable {K : Type*} [Field K]

/-- Murata's $2 \times 2$ Lax matrix $A(x, t)$ for $q\text{-P}(A_7)$ (Eq. (3.32)). -/
def murataA7Matrix (θ₁ κ₁ κ₂ q t lam μ ω x : K) : Matrix (Fin 2) (Fin 2) K :=
  let μ₁ := lam ^ 2 / (q * κ₁ * μ)
  let μ₂ := q * κ₁ * κ₂ * μ * lam
  let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
  let γ := μ₂ - κ₂ * (2 * lam + α)
  let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂]

theorem murataA7Matrix_def (θ₁ κ₁ κ₂ q t lam μ ω x : K) :
    murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω x =
      let μ₁ := lam ^ 2 / (q * κ₁ * μ)
      let μ₂ := q * κ₁ * κ₂ * μ * lam
      let α := (lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) + κ₂) / κ₁
      let γ := μ₂ - κ₂ * (2 * lam + α)
      let δ := lam⁻¹ * (α * lam + μ₁) * (κ₂ * lam - μ₂)
      !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
         κ₁ * ω⁻¹ * (γ * x + δ), κ₂ * (x - lam) + μ₂] := rfl

@[simp, grind =]
theorem murataA7Matrix_apply_zero_one (θ₁ κ₁ κ₂ q t lam μ ω x : K) :
    murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω x 0 1 = ω * (x - lam) := rfl

/-- Determinant $\det A(x, t) = \kappa_1 \kappa_2 x^3$ for $q\text{-P}(A_7)$. -/
theorem det_murataA7Matrix {θ₁ κ₁ κ₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (x : K) :
    (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω x).det = κ₁ * κ₂ * x ^ 3 := by
  rw [murataA7Matrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hκ₁, hq, hlam, hμ, hω]; ring

/-- Trace, determinant, and characteristic polynomial at $x = 0$ for $q\text{-P}(A_7)$:
$\mathrm{tr}\,A(0, t) = \theta_1 t$ and $\det A(0, t) = 0$ (eigenvalues $\theta_1 t, 0$). -/
theorem trace_det_murataA7Matrix_zero {θ₁ κ₁ κ₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    Matrix.trace (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω 0) = θ₁ * t ∧
      (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω 0).det = 0 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω 0) * ev +
          (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω 0).det =
          (ev - θ₁ * t) * ev :=
  trace_det_murataBaseMatrix_zero (by field_simp [hκ₁, hq, hlam, hμ]; ring)
    (by
      have h0 := det_murataA7Matrix (θ₁ := θ₁) (κ₂ := κ₂) (t := t) hκ₁ hq hlam hμ hω 0
      change (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω 0).det = 0
      rw [h0]; ring)

/-- Scalar elimination Eqs. (3.33)–(3.34) from $Y(q x) = A(x, t) Y(x)$ for $q\text{-P}(A_7)$. -/
theorem fst_qShift_eq_zero_of_murataA7 {θ₁ κ₁ κ₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    let b₂ := q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μ +
      q * θ₁ * t / lam - lam / μ
    let b₁ := q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μ * lam +
      (q + 1) * θ₁ * t - lam ^ 2 / μ
    Y (q * (q * x)) 0 -
      ((q ^ 2 * κ₁ * x ^ 3 - b₂ * x ^ 2 + b₁ * x - lam * θ₁ * t) / (x - lam)) *
        Y (q * x) 0 +
      ((κ₁ * κ₂ * x ^ 3 * (q * x - lam)) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have helim := fst_qShift_of_murataBaseMatrix hω hY hx hqx hxlam
  have hdet := det_murataA7Matrix (θ₁ := θ₁) (κ₂ := κ₂) (t := t) hκ₁ hq hlam hμ hω x
  dsimp only
  dsimp only [murataBaseMatrix] at helim
  refine sub_mul_add_mul_eq ?_ ?_ helim
  · dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hxlam', hκ₁, hq, hlam, hμ]; ring
  · change κ₁ * κ₂ * x ^ 3 * (q * x - lam) / (x - lam) =
      (q * x - lam) * (murataA7Matrix θ₁ κ₁ κ₂ q t lam μ ω x).det / (x - lam)
    rw [hdet]; ring

/-- Shifted-multiplier gauge reduction of Eq. (3.36) for $q\text{-P}(A_7)$: if $u(q x) =
x u(x)$, then $f(x) = y_1(q x) / u(q x)$ solves
$q x f(q x) - (q^2 \kappa_1 x^2 - q \theta_1 t d x + \theta_1 t) f(x) +
q \kappa_1 \kappa_2 x^2 f(x / q) = 0$ (Eq. (3.37)). -/
theorem isQuadQShiftEqOn_murataA7_gauge {θ₁ κ₁ κ₂ q t d : K} (hq : q ≠ 0)
    {y₁ u : K → K} {S : Set K}
    (hy₁ : ∀ x ∈ S,
      y₁ (q * (q * x)) - (q ^ 2 * κ₁ * x ^ 2 - q * θ₁ * t * d * x + θ₁ * t) * y₁ (q * x) +
        q * κ₁ * κ₂ * x ^ 3 * y₁ x = 0)
    (hu_eq : ∀ x ∈ S, u (q * x) = x * u x)
    (hu_qeq : ∀ x ∈ S, u (q * (q * x)) = (q * x) * u (q * x))
    (hu_ne : ∀ x ∈ S, u (q * x) ≠ 0)
    (hpq_ne : ∀ x ∈ S, q * x ≠ 0) :
    IsQuadQShiftEqOn 0 q 0 (q ^ 2 * κ₁) (-(q * θ₁ * t * d)) (θ₁ * t)
      (q * κ₁ * κ₂) 0 0 q (fun x ↦ y₁ (q * x) / u (q * x)) S :=
  quadQShift_of_multiplier_gauge
    (p := fun x ↦ x)
    (b := fun x ↦ -(q ^ 2 * κ₁ * x ^ 2 - q * θ₁ * t * d * x + θ₁ * t))
    (c := fun x ↦ q * κ₁ * κ₂ * x ^ 2)
    hq (fun x hx ↦ by linear_combination hy₁ x hx)
    hu_eq hu_qeq hu_ne hpq_ne (fun _ _ ↦ by ring)

end AlgebraicA7

section LimitA7

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Limit $\lambda \to 0$ for $q\text{-P}(A_7)$ (Eq. (3.36)) under
$\mu(\lambda) = \frac{\lambda^2}{q \theta_1 t}(1 + d \lambda)$: yields
$y_1(q^2 x) - (q^2 \kappa_1 x^2 - q \theta_1 t d x + \theta_1 t) y_1(q x) +
q \kappa_1 \kappa_2 x^3 y_1(x) = 0$. -/
theorem tendsto_murataA7_coeffs_and_eq_zero {θ₁ κ₁ κ₂ q t d x : 𝕜}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) :
    let μfn : 𝕜 → 𝕜 := fun lam ↦ lam ^ 2 / (q * θ₁ * t) * (1 + d * lam)
    let b₂fn : 𝕜 → 𝕜 := fun lam ↦ q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam +
      q * θ₁ * t / lam - lam / μfn lam
    let b₁fn : 𝕜 → 𝕜 := fun lam ↦ q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam * lam +
      (q + 1) * θ₁ * t - lam ^ 2 / μfn lam
    let c₁fn : 𝕜 → 𝕜 := fun lam ↦
      (q ^ 2 * κ₁ * x ^ 3 - b₂fn lam * x ^ 2 + b₁fn lam * x - lam * θ₁ * t) / (x - lam)
    let c₀fn : 𝕜 → 𝕜 := fun lam ↦ (κ₁ * κ₂ * x ^ 3 * (q * x - lam)) / (x - lam)
    let c₁Lim : 𝕜 := q ^ 2 * κ₁ * x ^ 2 - q * θ₁ * t * d * x + θ₁ * t
    let c₀Lim : 𝕜 := q * κ₁ * κ₂ * x ^ 3
    TendstoQShiftCoeffsAtZero c₁fn c₀fn c₁Lim c₀Lim q x := by
  intro μfn b₂fn b₁fn c₁fn c₀fn c₁Lim c₀Lim
  let den : 𝕜 → 𝕜 := fun lam ↦ (x - lam) * (1 + d * lam)
  let num : 𝕜 → 𝕜 := fun lam ↦
    (1 + d * lam) * (q ^ 2 * κ₁ * x ^ 3 -
        (q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam) * x ^ 2 +
        (q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam * lam + (q + 1) * θ₁ * t) * x -
        lam * θ₁ * t) -
      q * θ₁ * t * d * x ^ 2 - q * θ₁ * t * x
  have hc₁_eq : c₁fn =ᶠ[𝓝[≠] (0 : 𝕜)] fun lam ↦ num lam / den lam := by
    refine Filter.Eventually.mono (Filter.inter_mem self_mem_nhdsWithin
      (Filter.inter_mem (eventually_const_sub_ne_zero hx)
        (eventually_add_mul_ne_zero (a := 1) (b := d) one_ne_zero))) fun lam ⟨hlam, hxlam, hd1⟩ ↦ ?_
    have hlam0 : lam ≠ 0 := hlam
    have hd10 : 1 + d * lam ≠ 0 := hd1
    have hd1' : 1 + lam * d ≠ 0 := fun h ↦ hd10 (by linear_combination h)
    dsimp only [c₁fn, b₂fn, b₁fn, μfn, num, den]
    field_simp [hxlam, hd1', hlam0, hq, hθ₁, ht]; ring
  have ht1 : Tendsto c₁fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₁Lim) :=
    tendsto_num_div_den_nhdsWithin hc₁_eq (by dsimp [num, μfn]; continuity)
      (by dsimp [den]; continuity)
      (mul_ne_zero (sub_ne_zero.mpr hx) (by rw [mul_zero, add_zero]; exact one_ne_zero))
      (by dsimp [num, den, μfn, c₁Lim]; field_simp [hx, hq, hθ₁, ht]; ring)
  have ht0 : Tendsto c₀fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₀Lim) := by
    convert tendsto_mul_q_sub_div_sub_zero (κ₁ * κ₂ * x ^ 3) q x hx using 2; ring
  exact ⟨ht1, ht0, tendsto_qShift_eq_of_coeff_tendsto ht1 ht0⟩

end LimitA7

end MurataA7

/-! ### Section 3.7: $q\text{-P}(A_7')$ Lax Matrix, $\lambda \to 0$ Limit, and Shift Reduction -/

section MurataA7Prime

section AlgebraicA7Prime

variable {K : Type*} [Field K]

/-- Murata's $2 \times 2$ Lax matrix $A(x, t)$ for $q\text{-P}(A_7')$ (Eq. (3.38)). -/
def murataA7PrimeMatrix (θ₁ κ₁ κ₂ q t lam μ ω x : K) : Matrix (Fin 2) (Fin 2) K :=
  let μ₁ := lam ^ 2 / (q * κ₁ * μ)
  let μ₂ := q * κ₁ * κ₂ * μ
  let α := lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) / κ₁
  let γ := μ₂ - κ₂
  let δ := -lam⁻¹ * μ₂ * (α * lam + μ₁)
  !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
     κ₁ * ω⁻¹ * (γ * x + δ), μ₂]

theorem murataA7PrimeMatrix_def (θ₁ κ₁ κ₂ q t lam μ ω x : K) :
    murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω x =
      let μ₁ := lam ^ 2 / (q * κ₁ * μ)
      let μ₂ := q * κ₁ * κ₂ * μ
      let α := lam⁻¹ * (θ₁ * t - κ₁ * μ₁ - μ₂) / κ₁
      let γ := μ₂ - κ₂
      let δ := -lam⁻¹ * μ₂ * (α * lam + μ₁)
      !![κ₁ * ((x - lam) * (x - α) + μ₁), ω * (x - lam);
         κ₁ * ω⁻¹ * (γ * x + δ), μ₂] := rfl

@[simp, grind =]
theorem murataA7PrimeMatrix_apply_zero_one (θ₁ κ₁ κ₂ q t lam μ ω x : K) :
    murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω x 0 1 = ω * (x - lam) := rfl

/-- Determinant $\det A(x, t) = \kappa_1 \kappa_2 x^2$ for $q\text{-P}(A_7')$. -/
theorem det_murataA7PrimeMatrix {θ₁ κ₁ κ₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (x : K) :
    (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω x).det = κ₁ * κ₂ * x ^ 2 := by
  rw [murataA7PrimeMatrix_def, Matrix.det_fin_two]
  dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hκ₁, hq, hlam, hμ, hω]; ring

/-- Trace, determinant, and characteristic polynomial at $x = 0$ for $q\text{-P}(A_7')$:
$\mathrm{tr}\,A(0, t) = \theta_1 t$ and $\det A(0, t) = 0$ (eigenvalues $\theta_1 t, 0$). -/
theorem trace_det_murataA7PrimeMatrix_zero {θ₁ κ₁ κ₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    Matrix.trace (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω 0) = θ₁ * t ∧
      (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω 0).det = 0 ∧
      ∀ ev : K,
        ev ^ 2 - Matrix.trace (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω 0) * ev +
          (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω 0).det =
          (ev - θ₁ * t) * ev := by
  have htr : Matrix.trace (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω 0) = θ₁ * t := by
    rw [murataA7PrimeMatrix_def, Matrix.trace_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hκ₁, hq, hlam, hμ]; ring
  have hdet : (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω 0).det = 0 := by
    rw [det_murataA7PrimeMatrix hκ₁ hq hlam hμ hω 0]; ring
  refine ⟨htr, hdet, fun ev ↦ ?_⟩
  rw [htr, hdet]; ring

private lemma murataA7PrimeMatrix_eq_murataBaseMatrix (θ₁ κ₁ κ₂ q t lam μ ω x : K) :
    murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω x =
      murataBaseMatrix κ₁ 0
        (lam⁻¹ * (θ₁ * t - κ₁ * (lam ^ 2 / (q * κ₁ * μ)) - q * κ₁ * κ₂ * μ) / κ₁)
        (lam ^ 2 / (q * κ₁ * μ)) (q * κ₁ * κ₂ * μ) lam ω
        (q * κ₁ * κ₂ * μ - κ₂)
        (-lam⁻¹ * (q * κ₁ * κ₂ * μ) *
          (lam⁻¹ * (θ₁ * t - κ₁ * (lam ^ 2 / (q * κ₁ * μ)) - q * κ₁ * κ₂ * μ) / κ₁ * lam +
            lam ^ 2 / (q * κ₁ * μ))) x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [murataA7PrimeMatrix, murataBaseMatrix]

/-- Scalar elimination Eqs. (3.39)–(3.40) from $Y(q x) = A(x, t) Y(x)$ for $q\text{-P}(A_7')$. -/
theorem fst_qShift_eq_zero_of_murataA7Prime {θ₁ κ₁ κ₂ q t lam μ ω : K}
    (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    {Y : K → Fin 2 → K} {S : Set K}
    (hY : IsQMatrixShiftEqOn (murataA7PrimeMatrix θ₁ κ₁ κ₂ q t lam μ ω) q Y S)
    {x : K} (hx : x ∈ S) (hqx : q * x ∈ S) (hxlam : x ≠ lam) :
    let b₂ := q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μ / lam +
      q * θ₁ * t / lam - lam / μ
    let b₁ := q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μ +
      (q + 1) * θ₁ * t - lam ^ 2 / μ
    Y (q * (q * x)) 0 -
      ((q ^ 2 * κ₁ * x ^ 3 - b₂ * x ^ 2 + b₁ * x - lam * θ₁ * t) / (x - lam)) *
        Y (q * x) 0 +
      ((κ₁ * κ₂ * x ^ 2 * (q * x - lam)) / (x - lam)) *
        Y x 0 = 0 := by
  have hxlam' : x - lam ≠ 0 := sub_ne_zero.mpr hxlam
  have hY' : IsQMatrixShiftEqOn (murataBaseMatrix κ₁ 0
      (lam⁻¹ * (θ₁ * t - κ₁ * (lam ^ 2 / (q * κ₁ * μ)) - q * κ₁ * κ₂ * μ) / κ₁)
      (lam ^ 2 / (q * κ₁ * μ)) (q * κ₁ * κ₂ * μ) lam ω
      (q * κ₁ * κ₂ * μ - κ₂)
      (-lam⁻¹ * (q * κ₁ * κ₂ * μ) *
        (lam⁻¹ * (θ₁ * t - κ₁ * (lam ^ 2 / (q * κ₁ * μ)) - q * κ₁ * κ₂ * μ) / κ₁ * lam +
          lam ^ 2 / (q * κ₁ * μ)))) q Y S := by
    simpa only [funext (murataA7PrimeMatrix_eq_murataBaseMatrix θ₁ κ₁ κ₂ q t lam μ ω)] using hY
  have helim := fst_qShift_of_murataBaseMatrix hω hY' hx hqx hxlam
  have hdet' : (murataBaseMatrix κ₁ 0
      (lam⁻¹ * (θ₁ * t - κ₁ * (lam ^ 2 / (q * κ₁ * μ)) - q * κ₁ * κ₂ * μ) / κ₁)
      (lam ^ 2 / (q * κ₁ * μ)) (q * κ₁ * κ₂ * μ) lam ω
      (q * κ₁ * κ₂ * μ - κ₂)
      (-lam⁻¹ * (q * κ₁ * κ₂ * μ) *
        (lam⁻¹ * (θ₁ * t - κ₁ * (lam ^ 2 / (q * κ₁ * μ)) - q * κ₁ * κ₂ * μ) / κ₁ * lam +
          lam ^ 2 / (q * κ₁ * μ))) x).det = κ₁ * κ₂ * x ^ 2 := by
    rw [← murataA7PrimeMatrix_eq_murataBaseMatrix]
    exact det_murataA7PrimeMatrix hκ₁ hq hlam hμ hω x
  rw [hdet'] at helim
  dsimp only
  dsimp only [murataBaseMatrix] at helim
  refine sub_mul_add_mul_eq ?_ ?_ helim
  · dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hxlam', hκ₁, hq, hlam, hμ]; ring
  · ring

/-- Shift substitution $f(x) = y_1(q x)$ converting Eq. (3.42) into Eq. (3.43):
$f(q x) - q(q \kappa_1 x^2 + q \kappa_1 \kappa_2 d x + \theta_1 t) f(x) +
q \kappa_1 \kappa_2 x^2 f(x / q) = 0$. -/
theorem isQuadQShiftEqOn_murataA7Prime_shift {θ₁ κ₁ κ₂ q t d : K} (hq : q ≠ 0)
    {y₁ : K → K} {S : Set K}
    (hy₁ : ∀ x ∈ S,
      y₁ (q * (q * x)) -
        q * (q * κ₁ * x ^ 2 + q * κ₁ * κ₂ * d * x + θ₁ * t) * y₁ (q * x) +
        q * κ₁ * κ₂ * x ^ 2 * y₁ x = 0) :
    IsQuadQShiftEqOn 0 0 1 (q ^ 2 * κ₁) (q ^ 2 * κ₁ * κ₂ * d) (q * θ₁ * t)
      (q * κ₁ * κ₂) 0 0 q (fun x ↦ y₁ (q * x)) S := by
  rw [isQuadQShiftEqOn_iff]
  intro x hx
  have hdiv : q * (x / q) = x := mul_div_cancel₀ x hq
  rw [hdiv]
  linear_combination hy₁ x hx

end AlgebraicA7Prime

section LimitA7Prime

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Limit $\lambda \to 0$ for $q\text{-P}(A_7')$ (Eq. (3.42)) under
$\mu(\lambda) = \frac{\theta_1 t}{q \kappa_1 \kappa_2} + d \lambda$: yields
$y_1(q^2 x) - q(q \kappa_1 x^2 + q \kappa_1 \kappa_2 d x + \theta_1 t) y_1(q x) +
q \kappa_1 \kappa_2 x^2 y_1(x) = 0$. -/
theorem tendsto_murataA7Prime_coeffs_and_eq_zero {θ₁ κ₁ κ₂ q t d x : 𝕜}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hθ₁ : θ₁ ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) :
    let μfn : 𝕜 → 𝕜 := fun lam ↦ θ₁ * t / (q * κ₁ * κ₂) + d * lam
    let b₂fn : 𝕜 → 𝕜 := fun lam ↦ q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * μfn lam / lam +
      q * θ₁ * t / lam - lam / μfn lam
    let b₁fn : 𝕜 → 𝕜 := fun lam ↦ q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * μfn lam +
      (q + 1) * θ₁ * t - lam ^ 2 / μfn lam
    let c₁fn : 𝕜 → 𝕜 := fun lam ↦
      (q ^ 2 * κ₁ * x ^ 3 - b₂fn lam * x ^ 2 + b₁fn lam * x - lam * θ₁ * t) / (x - lam)
    let c₀fn : 𝕜 → 𝕜 := fun lam ↦ (κ₁ * κ₂ * x ^ 2 * (q * x - lam)) / (x - lam)
    let c₁Lim : 𝕜 := q * (q * κ₁ * x ^ 2 + q * κ₁ * κ₂ * d * x + θ₁ * t)
    let c₀Lim : 𝕜 := q * κ₁ * κ₂ * x ^ 2
    TendstoQShiftCoeffsAtZero c₁fn c₀fn c₁Lim c₀Lim q x := by
  intro μfn b₂fn b₁fn c₁fn c₀fn c₁Lim c₀Lim
  let den : 𝕜 → 𝕜 := fun lam ↦ (x - lam) * (θ₁ * t + q * κ₁ * κ₂ * d * lam)
  let num : 𝕜 → 𝕜 := fun lam ↦
    (θ₁ * t + q * κ₁ * κ₂ * d * lam) * (q ^ 2 * κ₁ * x ^ 3 -
        (q * (q + 1) * κ₁ * lam - q ^ 2 * κ₁ * κ₂ * d) * x ^ 2 +
        (q * κ₁ * lam ^ 2 - q * κ₁ * κ₂ * d * lam + q * θ₁ * t) * x -
        lam * θ₁ * t) +
      q * κ₁ * κ₂ * (lam * x ^ 2 - lam ^ 2 * x)
  have hD0 : θ₁ * t + q * κ₁ * κ₂ * d * 0 ≠ 0 := by
    rw [mul_zero, add_zero]; exact mul_ne_zero hθ₁ ht
  have hμ0 : μfn 0 ≠ 0 := by
    dsimp [μfn]; rw [mul_zero, add_zero]
    exact div_ne_zero (mul_ne_zero hθ₁ ht) (mul_ne_zero (mul_ne_zero hq hκ₁) hκ₂)
  have hden0 : den 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hx) hD0
  have hev_ne_μ : ∀ᶠ lam in 𝓝[≠] (0 : 𝕜), μfn lam ≠ 0 :=
    ((by dsimp [μfn]; continuity : Continuous μfn).continuousAt.eventually_ne hμ0).filter_mono
      nhdsWithin_le_nhds
  have hc₁_eq : c₁fn =ᶠ[𝓝[≠] (0 : 𝕜)] fun lam ↦ num lam / den lam := by
    refine Filter.Eventually.mono (Filter.inter_mem self_mem_nhdsWithin
      (Filter.inter_mem (eventually_const_sub_ne_zero hx)
        (Filter.inter_mem hev_ne_μ
          (eventually_add_mul_ne_zero (a := θ₁ * t) (b := q * κ₁ * κ₂ * d)
            (mul_ne_zero hθ₁ ht)))))
      fun lam ⟨hlam, hxlam, hμlam, hDlam⟩ ↦ ?_
    have hlam0 : lam ≠ 0 := hlam
    have hxlam0 : x - lam ≠ 0 := hxlam
    have hμlam0 : θ₁ * t / (q * κ₁ * κ₂) + d * lam ≠ 0 := hμlam
    have hDlam0 : θ₁ * t + q * κ₁ * κ₂ * d * lam ≠ 0 := hDlam
    have hDlam' : θ₁ * t + q * κ₁ * lam * κ₂ * d ≠ 0 := by convert hDlam0 using 1; ring
    have hden_ne : den lam ≠ 0 := mul_ne_zero hxlam0 hDlam0
    dsimp only
    refine (eq_div_iff hden_ne).mpr ?_
    dsimp only [c₁fn, b₂fn, b₁fn, μfn, num, den]
    field_simp [hxlam0, hμlam0, hDlam0, hDlam', hlam0, hq, hκ₁, hκ₂]; ring
  have ht1 : Tendsto c₁fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₁Lim) :=
    tendsto_num_div_den_nhdsWithin hc₁_eq (by dsimp [num]; continuity)
      (by dsimp [den]; continuity) hden0
      (by dsimp [num, den, c₁Lim]; field_simp [hx, hq, hκ₁, hκ₂, hθ₁, ht]; ring)
  have ht0 : Tendsto c₀fn (𝓝[≠] (0 : 𝕜)) (𝓝 c₀Lim) := by
    convert tendsto_mul_q_sub_div_sub_zero (κ₁ * κ₂ * x ^ 2) q x hx using 2; ring
  exact ⟨ht1, ht0, tendsto_qShift_eq_of_coeff_tendsto ht1 ht0⟩

end LimitA7Prime

end MurataA7Prime

/-! ### Section 3.8: Newton Polygons, Confluent Classification, and Non-Vacuity Witness -/

section MurataNewtonAndClassification

section NewtonPolygons

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma midpoint_mem_convexHull {V : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (ha : a ∈ convexHull ℝ V) (hb : b ∈ convexHull ℝ V) :
    ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ convexHull ℝ V := by
  have hm := convex_convexHull ℝ V ha hb (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  convert hm using 1
  ext <;> dsimp <;> ring

omit [IsDomain R] in
private lemma quadNewtonPolygon_of_hull {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    {V : Set (ℝ × ℝ)}
    (hV : V ⊆ (fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
      (quadNewtonSupport (0 : R) α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : Set (ℤ × ℤ)))
    (h10 : α₀ ≠ 0 → ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    (h11 : α₁ ≠ 0 → ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h00 : β₀ ≠ 0 → ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    (h01 : β₁ ≠ 0 → ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h02 : β₂ ≠ 0 → ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (hn10 : γ₀ ≠ 0 → ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    (hn11 : γ₁ ≠ 0 → ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (hn12 : γ₂ ≠ 0 → ((-1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V) :
    quadNewtonPolygon (0 : R) α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ = convexHull ℝ V := by
  refine quadNewtonPolygon_eq_convexHull_of_subset hV fun ⟨i, j⟩ hp ↦ ?_
  obtain ⟨hi, hj, hne⟩ := (mem_quadNewtonSupport_iff ..).mp hp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [quadCoeffAt_one_two, quadCoeffAt_one_one, quadCoeffAt_one_zero,
      quadCoeffAt_zero_two, quadCoeffAt_zero_one, quadCoeffAt_zero_zero,
      quadCoeffAt_neg_one_two, quadCoeffAt_neg_one_one, quadCoeffAt_neg_one_zero,
      ne_eq, not_true_eq_false] at hne
  · push_cast; exact hn10 hne
  · push_cast; exact hn11 hne
  · push_cast; exact hn12 hne
  · push_cast; exact h00 hne
  · push_cast; exact h01 hne
  · push_cast; exact h02 hne
  · push_cast; exact h10 hne
  · push_cast; exact h11 hne

omit [IsDomain R] in
private lemma quadNewtonPolygon_pentagon_A4 {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (hα₁ : α₁ ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₂ : β₂ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon (0 : R) α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ({(-1, 0), (-1, 2), (0, 2), (1, 1), (1, 0)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (-1, 2), (0, 2), (1, 1), (1, 0)}
  have hv : ∀ p ∈ V, p ∈ convexHull ℝ V := fun p hp ↦ subset_convexHull ℝ V hp
  have h10 := hv (-1, 0) (by simp [V])
  have h12 := hv (-1, 2) (by simp [V])
  have h31 := hv (1, 1) (by simp [V])
  have h30 := hv (1, 0) (by simp [V])
  have h11 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := by
    convert midpoint_mem_convexHull h10 h12 using 1; ext <;> norm_num
  refine quadNewtonPolygon_of_hull ?_ (fun _ ↦ h30) (fun _ ↦ h31)
    (fun _ ↦ by convert midpoint_mem_convexHull h10 h30 using 1; ext <;> norm_num)
    (fun _ ↦ by convert midpoint_mem_convexHull h11 h31 using 1; ext <;> norm_num)
    (fun _ ↦ hv (0, 2) (by simp [V])) (fun _ ↦ h10) (fun _ ↦ h11) (fun _ ↦ h12)
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(-1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inl rfl, Or.inr (Or.inr rfl), hγ₂⟩, by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inl rfl, hα₀⟩, by simp⟩

omit [IsDomain R] in
private lemma quadNewtonPolygon_hexagon_A5 {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ : R}
    (hα₁ : α₁ ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₂ : β₂ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₁ : γ₁ ≠ 0) :
    quadNewtonPolygon (0 : R) α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ 0 =
      convexHull ℝ ({(-1, 1), (-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 1), (-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)}
  have hv : ∀ p ∈ V, p ∈ convexHull ℝ V := fun p hp ↦ subset_convexHull ℝ V hp
  have h11 := hv (-1, 1) (by simp [V])
  have h31 := hv (1, 1) (by simp [V])
  refine quadNewtonPolygon_of_hull ?_ (fun _ ↦ hv (1, 0) (by simp [V])) (fun _ ↦ h31)
    (fun _ ↦ hv (0, 0) (by simp [V]))
    (fun _ ↦ by convert midpoint_mem_convexHull h11 h31 using 1; ext <;> norm_num)
    (fun _ ↦ hv (0, 2) (by simp [V])) (fun h ↦ absurd rfl h)
    (fun _ ↦ h11) (fun _ ↦ hv (-1, 2) (by simp [V]))
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inl rfl, Or.inr (Or.inl rfl), hγ₁⟩, by simp⟩
  · exact ⟨(-1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inl rfl, Or.inr (Or.inr rfl), hγ₂⟩, by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inl rfl, hα₀⟩, by simp⟩
  · exact ⟨(0, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inl rfl, hβ₀⟩, by simp⟩

omit [IsDomain R] in
private lemma quadNewtonPolygon_pentagon_A6 {α₁ α₀ β₂ β₁ β₀ γ₂ : R}
    (hα₁ : α₁ ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₂ : β₂ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    quadNewtonPolygon (0 : R) α₁ α₀ β₂ β₁ β₀ γ₂ 0 0 =
      convexHull ℝ ({(-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)}
  have hv : ∀ p ∈ V, p ∈ convexHull ℝ V := fun p hp ↦ subset_convexHull ℝ V hp
  have h12 := hv (-1, 2) (by simp [V])
  have h30 := hv (1, 0) (by simp [V])
  refine quadNewtonPolygon_of_hull ?_ (fun _ ↦ h30) (fun _ ↦ hv (1, 1) (by simp [V]))
    (fun _ ↦ hv (0, 0) (by simp [V]))
    (fun _ ↦ by convert midpoint_mem_convexHull h12 h30 using 1; ext <;> norm_num)
    (fun _ ↦ hv (0, 2) (by simp [V])) (fun h ↦ absurd rfl h)
    (fun h ↦ absurd rfl h) (fun _ ↦ h12)
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inl rfl, Or.inr (Or.inr rfl), hγ₂⟩, by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inl rfl, hα₀⟩, by simp⟩
  · exact ⟨(0, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inl rfl, hβ₀⟩, by simp⟩

/-- Newton polygon of the $q\text{-P}(A_4)$ equation in the Section 3.8 summary table: equals
the pentagon
$\mathrm{conv}\{(-1, 0), (-1, 2), (0, 2), (1, 1), (1, 0)\}$. -/
theorem quadNewtonPolygon_murataA4 {θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t d : R}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ht : t ≠ 0) :
    quadNewtonPolygon (0 : R) q (-a₁ * t) (q ^ 2 * κ₁) d ((θ₁ + θ₂) * t)
        (q * κ₁ * κ₂) (-(κ₁ * κ₂ * (q * a₂ * t + a₃))) (κ₁ * κ₂ * a₂ * a₃ * t) =
      convexHull ℝ ({(-1, 0), (-1, 2), (0, 2), (1, 1), (1, 0)} : Set (ℝ × ℝ)) :=
  quadNewtonPolygon_pentagon_A4 hq (mul_ne_zero (neg_ne_zero.mpr ha₁) ht)
    (mul_ne_zero (pow_ne_zero 2 hq) hκ₁) (mul_ne_zero (mul_ne_zero hq hκ₁) hκ₂)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ₁ hκ₂) ha₂) ha₃) ht)

/-- Newton polygon of the $q\text{-P}(A_5)$ equation in the Section 3.8 summary table: equals
the hexagon
$\mathrm{conv}\{(-1, 1), (-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)\}$. -/
theorem quadNewtonPolygon_murataA5 {θ₁ κ₁ κ₂ a₁ a₂ q t d : R}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ht : t ≠ 0) :
    quadNewtonPolygon (0 : R) 1 (-a₁ * t) (q * κ₁) (-d) (θ₁ * t)
        (κ₁ * κ₂) (-(κ₁ * κ₂ * a₂ * t)) 0 =
      convexHull ℝ ({(-1, 1), (-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)} : Set (ℝ × ℝ)) :=
  quadNewtonPolygon_hexagon_A5 one_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha₁) ht)
    (mul_ne_zero hq hκ₁) (mul_ne_zero hθ₁ ht) (mul_ne_zero hκ₁ hκ₂)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ₁ hκ₂) ha₂) ht))

/-- Newton polygon of the $q\text{-P}(A_5)^\#$ equation in the Section 3.8 summary table: equals
the hexagon
$\mathrm{conv}\{(-1, 1), (-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)\}$. -/
theorem quadNewtonPolygon_murataA5Sharp {θ₁ κ₁ κ₂ a₁ a₃ q t d : R}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0) (ht : t ≠ 0) :
    quadNewtonPolygon (0 : R) q (-a₁ * t) (q ^ 2 * κ₁) d (θ₁ * t)
        (q * κ₁ * κ₂) (-(κ₁ * κ₂ * a₃)) 0 =
      convexHull ℝ ({(-1, 1), (-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)} : Set (ℝ × ℝ)) :=
  quadNewtonPolygon_hexagon_A5 hq (mul_ne_zero (neg_ne_zero.mpr ha₁) ht)
    (mul_ne_zero (pow_ne_zero 2 hq) hκ₁) (mul_ne_zero hθ₁ ht)
    (mul_ne_zero (mul_ne_zero hq hκ₁) hκ₂)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hκ₁ hκ₂) ha₃))

/-- Newton polygon of the $q\text{-P}(A_6)$ equation in the Section 3.8 summary table: equals
the pentagon
$\mathrm{conv}\{(-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)\}$. -/
theorem quadNewtonPolygon_murataA6 {θ₁ κ₁ κ₂ a₁ q t d : R}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (ha₁ : a₁ ≠ 0) (ht : t ≠ 0) :
    quadNewtonPolygon (0 : R) 1 (-a₁ * t) (q * κ₁) (-d) (θ₁ * t) (κ₁ * κ₂) 0 0 =
      convexHull ℝ ({(-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)} : Set (ℝ × ℝ)) :=
  quadNewtonPolygon_pentagon_A6 one_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha₁) ht)
    (mul_ne_zero hq hκ₁) (mul_ne_zero hθ₁ ht) (mul_ne_zero hκ₁ hκ₂)

/-- Newton polygon of the $q\text{-P}(A_6)^\#$ equation in the Section 3.8 summary table: equals
the pentagon
$\mathrm{conv}\{(-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)\}$. -/
theorem quadNewtonPolygon_murataA6Sharp {θ₁ κ₁ κ₂ a₃ q t d : R}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ht : t ≠ 0) :
    quadNewtonPolygon (0 : R) (q ^ 2) (-a₃) (q ^ 2 * κ₁) (-d) (θ₁ * t) (κ₁ * κ₂) 0 0 =
      convexHull ℝ ({(-1, 2), (0, 2), (1, 1), (1, 0), (0, 0)} : Set (ℝ × ℝ)) :=
  quadNewtonPolygon_pentagon_A6 (pow_ne_zero 2 hq) (neg_ne_zero.mpr ha₃)
    (mul_ne_zero (pow_ne_zero 2 hq) hκ₁) (mul_ne_zero hθ₁ ht) (mul_ne_zero hκ₁ hκ₂)

/-- Newton polygon of the $q\text{-P}(A_7)$ equation in the Section 3.8 summary table: equals
the quadrilateral
$\mathrm{conv}\{(-1, 2), (0, 2), (1, 1), (0, 0)\}$. -/
theorem quadNewtonPolygon_murataA7 {θ₁ κ₁ κ₂ q t d : R}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (ht : t ≠ 0) :
    quadNewtonPolygon (0 : R) q 0 (q ^ 2 * κ₁) (-(q * θ₁ * t * d)) (θ₁ * t)
        (q * κ₁ * κ₂) 0 0 =
      convexHull ℝ ({(-1, 2), (0, 2), (1, 1), (0, 0)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 2), (0, 2), (1, 1), (0, 0)}
  have hv : ∀ p ∈ V, p ∈ convexHull ℝ V := fun p hp ↦ subset_convexHull ℝ V hp
  have h22 := hv (0, 2) (by simp [V])
  have h20 := hv (0, 0) (by simp [V])
  refine quadNewtonPolygon_of_hull ?_ (fun h ↦ absurd rfl h) (fun _ ↦ hv (1, 1) (by simp [V]))
    (fun _ ↦ h20) (fun _ ↦ by convert midpoint_mem_convexHull h22 h20 using 1; ext <;> norm_num)
    (fun _ ↦ h22) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ hv (-1, 2) (by simp [V]))
  rintro p (rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inl rfl, Or.inr (Or.inr rfl), mul_ne_zero (mul_ne_zero hq hκ₁) hκ₂⟩, by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), mul_ne_zero (pow_ne_zero 2 hq) hκ₁⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hq⟩, by simp⟩
  · exact ⟨(0, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inl rfl, mul_ne_zero hθ₁ ht⟩, by simp⟩

/-- Newton polygon of the $q\text{-P}(A_7')$ equation in the Section 3.8 summary table: equals
the quadrilateral
$\mathrm{conv}\{(-1, 2), (0, 2), (0, 0), (1, 0)\}$. -/
theorem quadNewtonPolygon_murataA7Prime {θ₁ κ₁ κ₂ q t d : R}
    (hq : q ≠ 0) (hθ₁ : θ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (ht : t ≠ 0) :
    quadNewtonPolygon (0 : R) 0 1 (q ^ 2 * κ₁) (q ^ 2 * κ₁ * κ₂ * d) (q * θ₁ * t)
        (q * κ₁ * κ₂) 0 0 =
      convexHull ℝ ({(-1, 2), (0, 2), (0, 0), (1, 0)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 2), (0, 2), (0, 0), (1, 0)}
  have hv : ∀ p ∈ V, p ∈ convexHull ℝ V := fun p hp ↦ subset_convexHull ℝ V hp
  have h22 := hv (0, 2) (by simp [V])
  have h20 := hv (0, 0) (by simp [V])
  refine quadNewtonPolygon_of_hull ?_ (fun _ ↦ hv (1, 0) (by simp [V])) (fun h ↦ absurd rfl h)
    (fun _ ↦ h20) (fun _ ↦ by convert midpoint_mem_convexHull h22 h20 using 1; ext <;> norm_num)
    (fun _ ↦ h22) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ hv (-1, 2) (by simp [V]))
  rintro p (rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inl rfl, Or.inr (Or.inr rfl), mul_ne_zero (mul_ne_zero hq hκ₁) hκ₂⟩, by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), mul_ne_zero (pow_ne_zero 2 hq) hκ₁⟩, by simp⟩
  · exact ⟨(0, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inl rfl, mul_ne_zero (mul_ne_zero hq hθ₁) ht⟩, by simp⟩
  · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inl rfl, one_ne_zero⟩, by simp⟩

end NewtonPolygons

section Classification

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The $q\text{-P}(A_4)$ equation in the Section 3.8 summary table belongs to the confluent
$q$-Heun class
`IsConfluentQHeun1` ($\alpha_2 = 0$, $\alpha_1 \alpha_0 \gamma_2 \gamma_0 \neq 0$). -/
theorem isConfluentQHeun1_murataA4 {κ₁ κ₂ a₁ a₂ a₃ q t : R}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ht : t ≠ 0) :
    IsConfluentQHeun1 (0 : R) q (-a₁ * t) (q * κ₁ * κ₂) (κ₁ * κ₂ * a₂ * a₃ * t) :=
  ⟨rfl, by simp [hq, hκ₁, hκ₂, ha₁, ha₂, ha₃, ht]⟩

/-- The $q\text{-P}(A_5)$ equation in the Section 3.8 summary table belongs to the doubly
confluent $q$-Heun
class `IsDoublyConfluentQHeun3` ($\alpha_2 = \gamma_0 = 0$,
$\alpha_1 \alpha_0 \gamma_2 \gamma_1 \neq 0$). -/
theorem isDoublyConfluentQHeun3_murataA5 {κ₁ κ₂ a₁ a₂ t : R}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ht : t ≠ 0) :
    IsDoublyConfluentQHeun3 (0 : R) 1 (-a₁ * t) (κ₁ * κ₂) (-(κ₁ * κ₂ * a₂ * t)) 0 :=
  ⟨rfl, rfl, by simp [hκ₁, hκ₂, ha₁, ha₂, ht]⟩

/-- The $q\text{-P}(A_5)^\#$ equation in the Section 3.8 summary table belongs to the doubly
confluent $q$-Heun
class `IsDoublyConfluentQHeun3`. -/
theorem isDoublyConfluentQHeun3_murataA5Sharp {κ₁ κ₂ a₁ a₃ q t : R}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0) (ht : t ≠ 0) :
    IsDoublyConfluentQHeun3 (0 : R) q (-a₁ * t) (q * κ₁ * κ₂) (-(κ₁ * κ₂ * a₃)) 0 :=
  ⟨rfl, rfl, by simp [hq, hκ₁, hκ₂, ha₁, ha₃, ht]⟩

end Classification

section NonVacuityWitness

/-- Joint non-vacuity witness for Section 3: concrete rational parameters satisfying
$\theta_1 \theta_2 = -\kappa_1 \kappa_2 a_1 a_2 a_3$ with nonvanishing Lax determinants,
exact confluent $q$-Heun classification (`IsConfluentQHeun1`) for $q\text{-P}(A_4)$, and exact
doubly confluent $q$-Heun classification (`IsDoublyConfluentQHeun3`) for $q\text{-P}(A_5)$ and
$q\text{-P}(A_5)^\#$. -/
theorem exists_murata_section3_nonvacuity_witness :
    ∃ (θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t d : ℚ),
      θ₁ * θ₂ = -(κ₁ * κ₂ * a₁ * a₂ * a₃) ∧
      (murataA4Matrix θ₁ θ₂ κ₁ κ₂ a₁ a₂ a₃ q t a₃ 1 1 5).det ≠ 0 ∧
      (murataA5Matrix θ₁ κ₁ κ₂ a₁ a₂ q t (a₁ * t) 1 1 5).det ≠ 0 ∧
      (murataA5SharpMatrix θ₁ κ₁ κ₂ a₁ a₃ q t a₃ 1 1 5).det ≠ 0 ∧
      IsConfluentQHeun1 (0 : ℚ) q (-a₁ * t) (q * κ₁ * κ₂) (κ₁ * κ₂ * a₂ * a₃ * t) ∧
      IsDoublyConfluentQHeun3 (0 : ℚ) 1 (-a₁ * t) (κ₁ * κ₂) (-(κ₁ * κ₂ * a₂ * t)) 0 ∧
      IsDoublyConfluentQHeun3 (0 : ℚ) q (-a₁ * t) (q * κ₁ * κ₂) (-(κ₁ * κ₂ * a₃)) 0 ∧
      quadNewtonPolygon (0 : ℚ) q (-a₁ * t) (q ^ 2 * κ₁) d ((θ₁ + θ₂) * t)
          (q * κ₁ * κ₂) (-(κ₁ * κ₂ * (q * a₂ * t + a₃))) (κ₁ * κ₂ * a₂ * a₃ * t) =
        convexHull ℝ ({(-1, 0), (-1, 2), (0, 2), (1, 1), (1, 0)} : Set (ℝ × ℝ)) := by
  refine ⟨2, -3, 1, 1, 1, 2, 3, 1 / 2, 1, 1, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_murataA4Matrix (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  · rw [det_murataA5Matrix (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  · rw [det_murataA5SharpMatrix (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  · exact isConfluentQHeun1_murataA4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact isDoublyConfluentQHeun3_murataA5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact isDoublyConfluentQHeun3_murataA5Sharp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact quadNewtonPolygon_murataA4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end NonVacuityWitness

end MurataNewtonAndClassification

end Papers.arxiv_2505_06857
