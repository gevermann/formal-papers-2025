module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Generalized Kullback–Leibler Fidelity, Nonnegative Orthant Projection, and KL Proximal Operator

This module formalizes the Poisson image restoration data-fidelity functional, the nonnegative
orthant indicator and projection, and the closed-form proximal operator of the Kullback–Leibler
divergence from Alessandro Benfenati, *Plug and Play Splitting Techniques for Poisson Image
Restoration* (`arXiv:2507.19378v2`):

- **Generalized Kullback–Leibler functional (`klPoisson`, `klScalarEReal`, `klPoissonEReal`)**:
  component-wise sum $\sum_i (g_i \log(g_i / u_i) + u_i - g_i)$ bridged to
  `Optimization.klDivergenceScalar`, with nonnegativity, definiteness, tangent inequality,
  convexity on the positive orthant, Fréchet differentiability, and extended-real epigraphical
  convexity.
- **Nonnegative orthant projection (`nonnegOrthant`, `projNonneg`)**: coordinate-wise positive
  part $\max(0, v_i)$ and its variational characterization as the unique minimizer of the
  indicator-regularized Euclidean proximal subproblem.
- **Closed-form KL proximal operator (`proxKLScalar`, `proxKLVec`)**: exact quadratic-root formula
  $\frac{1}{2}(c - \gamma + \sqrt{(c - \gamma)^2 + 4\gamma g})$ and proof that it uniquely
  minimizes $\mathrm{KL}(\cdot, g) + \frac{1}{2\gamma}\|c - \cdot\|_2^2$ on $\mathbb{R}^m$.

## Main declarations

- `Papers.arxiv_2507_19378.klPoisson`, `Papers.arxiv_2507_19378.klPoisson_nonneg`,
  `Papers.arxiv_2507_19378.klPoisson_eq_zero_iff`,
  `Papers.arxiv_2507_19378.convexOn_klPoisson`,
  `Papers.arxiv_2507_19378.hasFDerivAt_klPoisson`.
- `Papers.arxiv_2507_19378.klScalarEReal`, `Papers.arxiv_2507_19378.klPoissonEReal`,
  `Papers.arxiv_2507_19378.klPoissonEReal_ne_bot`,
  `Papers.arxiv_2507_19378.convex_epigraph_klScalarEReal`.
- `Papers.arxiv_2507_19378.nonnegOrthant`, `Papers.arxiv_2507_19378.projNonneg`,
  `Papers.arxiv_2507_19378.isMin_projNonneg_iff`.
- `Papers.arxiv_2507_19378.proxKLScalar`, `Papers.arxiv_2507_19378.proxKLScalar_quad_eq`,
  `Papers.arxiv_2507_19378.proxKLVec`, `Papers.arxiv_2507_19378.isMin_proxKLVec_iff`.

## Source correspondence

- `\label{eq:varprob}` (`PoissPnP.tex`, lines 109–117): `klPoisson`, `klPoissonEReal`,
  `nonnegOrthant`.
- Section 3 (`PoissPnP.tex`, lines 274–295): `proxKLScalar`, `proxKLVec`, `isMin_proxKLVec_iff`,
  `projNonneg`, `isMin_projNonneg_iff`.
-/

public section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2507_19378

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr
        ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_top
        (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Generalized Kullback–Leibler functional -/

section KLFunctional

/-- Component-wise generalized Kullback–Leibler functional
$\mathrm{KL}(u, g) = \sum_i (g_i \log(g_i / u_i) + u_i - g_i)$ on `Fin m → ℝ`,
defined via `Optimization.klDivergenceScalar (g i) (u i)`. -/
noncomputable def klPoisson {m : ℕ} (u g : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, Optimization.klDivergenceScalar (g i) (u i)

/-- Definitional unfolding of `klPoisson`. -/
theorem klPoisson_def {m : ℕ} (u g : Fin m → ℝ) :
    klPoisson u g = ∑ i : Fin m, Optimization.klDivergenceScalar (g i) (u i) := by
  rfl

/-- At `u = g`, the generalized Kullback–Leibler functional vanishes. -/
@[simp, grind =]
theorem klPoisson_self {m : ℕ} (g : Fin m → ℝ) : klPoisson g g = 0 := by
  simp [klPoisson_def]

/-- Nonnegativity of `klPoisson u g` when `0 ≤ g i` and `0 < u i` for all `i`. -/
theorem klPoisson_nonneg {m : ℕ} {u g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, 0 < u i) :
    0 ≤ klPoisson u g :=
  Finset.sum_nonneg fun i _ ↦ Optimization.klDivergenceScalar_nonneg (hg i) (hu i)

/-- Definiteness of `klPoisson`: for `0 ≤ g i` and `0 < u i`, `klPoisson u g = 0 ↔ u = g`. -/
theorem klPoisson_eq_zero_iff {m : ℕ} {u g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, 0 < u i) :
    klPoisson u g = 0 ↔ u = g := by
  rw [klPoisson_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Optimization.klDivergenceScalar_nonneg (hg i) (hu i)]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]
  exact forall_congr' fun i ↦ Optimization.klDivergenceScalar_eq_zero_iff (hg i) (hu i)

/-- Tangent inequality for `w ↦ Optimization.klDivergenceScalar a w` on `(0, ∞)` when `0 ≤ a`:
`(1 - a / w₀) * (w - w₀) ≤ klDivergenceScalar a w - klDivergenceScalar a w₀`. -/
theorem klDivergenceScalar_tangent_le {a w₀ w : ℝ} (ha : 0 ≤ a) (hw₀ : 0 < w₀) (hw : 0 < w) :
    (1 - a / w₀) * (w - w₀) ≤
      Optimization.klDivergenceScalar a w - Optimization.klDivergenceScalar a w₀ := by
  rcases lt_trichotomy w₀ w with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (Optimization.klDivergenceScalar a)
      (fun x ↦ 1 - a / x) hlt
      ((Optimization.continuousOn_klDivergenceScalar_right ha).mono fun _ h ↦ hw₀.trans_le h.1)
      fun x hx ↦ Optimization.hasDerivAt_klDivergenceScalar_right ha (hw₀.trans hx.1)
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hsl
    have hdiv : a / ξ ≤ a / w₀ := div_le_div_of_nonneg_left ha hw₀ hξ.1.le
    nlinarith [sub_pos.mpr hlt]
  · simp
  · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (Optimization.klDivergenceScalar a)
      (fun x ↦ 1 - a / x) hgt
      ((Optimization.continuousOn_klDivergenceScalar_right ha).mono fun _ h ↦ hw.trans_le h.1)
      fun x hx ↦ Optimization.hasDerivAt_klDivergenceScalar_right ha (hw.trans hx.1)
    rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hsl
    have hdiv : a / w₀ ≤ a / ξ := div_le_div_of_nonneg_left ha (hw.trans hξ.1) hξ.2.le
    nlinarith [sub_pos.mpr hgt]

/-- Scalar convexity of `w ↦ Optimization.klDivergenceScalar a w` on `(0, ∞)` for `0 ≤ a`. -/
theorem convexOn_klDivergenceScalar_right {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (Optimization.klDivergenceScalar a) := by
  refine ⟨convex_Ioi 0, fun x hx y hy t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  set z : ℝ := t₁ * x + t₂ * y
  have hz : 0 < z := by
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
    · have : t₂ = 1 := by linarith
      simpa [z, this] using hy
    · linarith [mul_pos ht₁' hx, mul_nonneg ht₂ hy.le]
  have htx := klDivergenceScalar_tangent_le ha hz hx
  have hty := klDivergenceScalar_tangent_le ha hz hy
  have hcomb : t₁ * (x - z) + t₂ * (y - z) = 0 := by
    dsimp only [z]; linear_combination -z * hsum
  clear_value z
  have hnonneg :
      0 ≤ t₁ * (Optimization.klDivergenceScalar a x -
        Optimization.klDivergenceScalar a z - (1 - a / z) * (x - z)) +
      t₂ * (Optimization.klDivergenceScalar a y -
        Optimization.klDivergenceScalar a z - (1 - a / z) * (y - z)) :=
    add_nonneg (mul_nonneg ht₁ (sub_nonneg.mpr htx)) (mul_nonneg ht₂ (sub_nonneg.mpr hty))
  have hcomb_s : (1 - a / z) * (t₁ * (x - z) + t₂ * (y - z)) = 0 := by rw [hcomb, mul_zero]
  have hf_sum : (t₁ + t₂) * Optimization.klDivergenceScalar a z =
      Optimization.klDivergenceScalar a z := by rw [hsum, one_mul]
  ring_nf at hnonneg hcomb_s hf_sum ⊢
  linarith

/-- Convexity of `u ↦ klPoisson u g` on the positive orthant `{u : Fin m → ℝ | ∀ i, 0 < u i}`
whenever `∀ i, 0 ≤ g i`. -/
theorem convexOn_klPoisson {m : ℕ} {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ConvexOn ℝ {u : Fin m → ℝ | ∀ i, 0 < u i} (fun u ↦ klPoisson u g) := by
  have hconv_set : Convex ℝ {u : Fin m → ℝ | ∀ i, 0 < u i} := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      simpa [this] using hy i
    · linarith [mul_pos ha' (hx i), mul_nonneg hb (hy i).le]
  refine ⟨hconv_set, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [klPoisson_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (convexOn_klDivergenceScalar_right (hg i)).2 (hx i) (hy i) ha hb hab

/-- Fréchet derivative of `u ↦ klPoisson u g` at any `u` with `∀ i, 0 < u i`
when `∀ i, 0 ≤ g i`. -/
theorem hasFDerivAt_klPoisson {m : ℕ} {u g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, 0 < u i) :
    HasFDerivAt (fun v : Fin m → ℝ ↦ klPoisson v g)
      (∑ i : Fin m, (1 - g i / u i) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i) u := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun v : Fin m → ℝ ↦ Optimization.klDivergenceScalar (g i) (v i))
        ((1 - g i / u i) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i) u := by
    intro i _
    have hc := (Optimization.hasDerivAt_klDivergenceScalar_right (hg i) (hu i)).hasFDerivAt.comp u
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).hasFDerivAt
    exact hc.congr_fderiv (by ext v; simp [mul_comm])
  simpa [klPoisson_def] using HasFDerivAt.fun_sum hterm

/-- Extended-real scalar Kullback–Leibler potential `w ↦ g log(g / w) + w - g` with convention
`0 log 0 = 0` at `(g, w) = (0, 0)` and `+∞` barrier outside its domain (`w < 0`, or `w ≤ 0` when
`g ≠ 0`). -/
noncomputable def klScalarEReal (g w : ℝ) : EReal :=
  if g = 0 then (if 0 ≤ w then (w : EReal) else ⊤)
  else (if 0 < w then (Optimization.klDivergenceScalar g w : EReal) else ⊤)

/-- Definitional unfolding of `klScalarEReal`. -/
theorem klScalarEReal_def (g w : ℝ) :
    klScalarEReal g w =
      if g = 0 then (if 0 ≤ w then (w : EReal) else ⊤)
      else (if 0 < w then (Optimization.klDivergenceScalar g w : EReal) else ⊤) := by
  rfl

/-- `klScalarEReal` never takes the value `⊥`. -/
theorem klScalarEReal_ne_bot (g w : ℝ) : klScalarEReal g w ≠ ⊥ := by
  rw [klScalarEReal_def]
  split_ifs <;> simp

/-- When `0 < w`, `klScalarEReal g w` equals
`(Optimization.klDivergenceScalar g w : EReal)`. -/
theorem klScalarEReal_of_pos {g w : ℝ} (hw : 0 < w) :
    klScalarEReal g w = (Optimization.klDivergenceScalar g w : EReal) := by
  rw [klScalarEReal_def]
  split_ifs with hg hw0
  · subst hg; simp
  · exact absurd hw.le hw0
  · rfl

/-- When `g = 0` and `0 ≤ w`, `klScalarEReal 0 w = (w : EReal)`. -/
@[simp, grind =]
theorem klScalarEReal_zero_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    klScalarEReal 0 w = (w : EReal) := by
  simp [klScalarEReal_def, hw]

/-- Extended-real component-wise generalized Kullback–Leibler functional
$\mathrm{KL}(u, g) = \sum_i \mathrm{klScalarEReal}(g_i, u_i)$ on `Fin m → ℝ`. -/
noncomputable def klPoissonEReal {m : ℕ} (g u : Fin m → ℝ) : EReal :=
  ∑ i : Fin m, klScalarEReal (g i) (u i)

/-- Definitional unfolding of `klPoissonEReal`. -/
theorem klPoissonEReal_def {m : ℕ} (g u : Fin m → ℝ) :
    klPoissonEReal g u = ∑ i : Fin m, klScalarEReal (g i) (u i) := by
  rfl

/-- `klPoissonEReal` never takes the value `⊥`. -/
theorem klPoissonEReal_ne_bot {m : ℕ} (g u : Fin m → ℝ) : klPoissonEReal g u ≠ ⊥ := by
  rw [klPoissonEReal_def]
  exact ereal_sum_ne_bot _ _ fun i _ ↦ klScalarEReal_ne_bot (g i) (u i)

/-- On strictly positive vectors `u`, `klPoissonEReal g u` coincides with
`(klPoisson u g : EReal)`. -/
theorem klPoissonEReal_of_pos {m : ℕ} {g u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    klPoissonEReal g u = (klPoisson u g : EReal) := by
  rw [klPoissonEReal_def, klPoisson_def, ereal_coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ klScalarEReal_of_pos (hu i)

/-- Epigraphical convexity of `klScalarEReal g` for `0 ≤ g`. -/
theorem convex_epigraph_klScalarEReal {g : ℝ} (hg : 0 ≤ g) :
    Convex ℝ {p : ℝ × ℝ | klScalarEReal g p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · have hp0 : 0 ≤ p.1 := by
      by_contra hlt; push Not at hlt
      simp [klScalarEReal_def, not_le.mpr hlt, EReal.coe_ne_top] at hp
    have hq0 : 0 ≤ q.1 := by
      by_contra hlt; push Not at hlt
      simp [klScalarEReal_def, not_le.mpr hlt, EReal.coe_ne_top] at hq
    rw [klScalarEReal_zero_of_nonneg hp0, EReal.coe_le_coe_iff] at hp
    rw [klScalarEReal_zero_of_nonneg hq0, EReal.coe_le_coe_iff] at hq
    have hab0 : 0 ≤ a * p.1 + b * q.1 := by positivity
    rw [klScalarEReal_zero_of_nonneg hab0, EReal.coe_le_coe_iff]
    nlinarith
  · have hp0 : 0 < p.1 := by
      by_contra hle; push Not at hle
      simp [klScalarEReal_def, hg_pos.ne', not_lt.mpr hle, EReal.coe_ne_top] at hp
    have hq0 : 0 < q.1 := by
      by_contra hle; push Not at hle
      simp [klScalarEReal_def, hg_pos.ne', not_lt.mpr hle, EReal.coe_ne_top] at hq
    rw [klScalarEReal_of_pos hp0, EReal.coe_le_coe_iff] at hp
    rw [klScalarEReal_of_pos hq0, EReal.coe_le_coe_iff] at hq
    have hab0 : 0 < a * p.1 + b * q.1 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have : b = 1 := by linarith
        simpa [this] using hq0
      · linarith [mul_pos ha' hp0, mul_nonneg hb hq0.le]
    rw [klScalarEReal_of_pos hab0, EReal.coe_le_coe_iff]
    have hconv := (convexOn_klDivergenceScalar_right hg).2 hp0 hq0 ha hb hab
    simp only [smul_eq_mul] at hconv
    linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

end KLFunctional

/-! ### Nonnegative orthant indicator and Euclidean projection -/

section NonnegOrthant

/-- The nonnegative orthant `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}`. -/
@[expose] def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {x : Fin n → ℝ | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Convexity of `nonnegOrthant n`. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) := by
  intro x hx y hy a b ha hb _ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Closedness of `nonnegOrthant n`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by
    ext; simp [mem_nonnegOrthant_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- Coordinate-wise Euclidean projection onto `nonnegOrthant n`: `projNonneg v i = max 0 (v i)`. -/
def projNonneg {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max 0 (v i)

/-- Definitional unfolding of `projNonneg`. -/
theorem projNonneg_def {n : ℕ} (v : Fin n → ℝ) : projNonneg v = fun i ↦ max 0 (v i) := by
  rfl

/-- Coordinate evaluation of `projNonneg`. -/
@[simp, grind =]
theorem projNonneg_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    projNonneg v i = max 0 (v i) := by
  rfl

/-- `projNonneg v` always lies in `nonnegOrthant n`. -/
theorem projNonneg_mem {n : ℕ} (v : Fin n → ℝ) : projNonneg v ∈ nonnegOrthant n :=
  fun _ ↦ le_max_left 0 _

/-- `projNonneg` fixes every element of `nonnegOrthant n`. -/
theorem projNonneg_eq_self {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ nonnegOrthant n) :
    projNonneg v = v := by
  ext i; exact max_eq_right (hv i)

/-- Idempotency of `projNonneg`. -/
@[simp, grind =]
theorem projNonneg_idem {n : ℕ} (v : Fin n → ℝ) : projNonneg (projNonneg v) = projNonneg v :=
  projNonneg_eq_self (projNonneg_mem v)

/-- Variational optimality characterization of `projNonneg`: for `0 < γ`, `wStar` globally
minimizes `w ↦ VariationalAnalysis.charIndicator (nonnegOrthant n) w +
(((1 / (2 * γ)) * ∑ i, (v i - w i) ^ 2 : ℝ) : EReal)` over `Fin n → ℝ`
if and only if `wStar = projNonneg v`. -/
theorem isMin_projNonneg_iff {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (v wStar : Fin n → ℝ) :
    (∀ w : Fin n → ℝ,
      VariationalAnalysis.charIndicator (nonnegOrthant n) wStar +
        (((1 / (2 * γ)) * ∑ i : Fin n, (v i - wStar i) ^ 2 : ℝ) : EReal) ≤
      VariationalAnalysis.charIndicator (nonnegOrthant n) w +
        (((1 / (2 * γ)) * ∑ i : Fin n, (v i - w i) ^ 2 : ℝ) : EReal)) ↔
      wStar = projNonneg v := by
  have h2γ : 0 < 2 * γ := by positivity
  refine ⟨fun hmin ↦ ?_, fun heq w ↦ ?_⟩
  · have hwStar_mem : wStar ∈ nonnegOrthant n := by
      by_contra hnot
      have h0 := hmin (projNonneg v)
      rw [VariationalAnalysis.charIndicator_of_notMem hnot,
        VariationalAnalysis.charIndicator_of_mem (projNonneg_mem v),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), zero_add, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    have h0 := hmin (projNonneg v)
    rw [VariationalAnalysis.charIndicator_of_mem hwStar_mem,
      VariationalAnalysis.charIndicator_of_mem (projNonneg_mem v),
      zero_add, zero_add, EReal.coe_le_coe_iff] at h0
    have hle_sum : ∑ i : Fin n, (v i - wStar i) ^ 2 ≤
        ∑ i : Fin n, (v i - projNonneg v i) ^ 2 :=
      le_of_mul_le_mul_left h0 (one_div_pos.mpr h2γ)
    have hterm : ∀ i : Fin n, (v i - projNonneg v i) ^ 2 ≤ (v i - wStar i) ^ 2 := by
      intro i
      rw [projNonneg_apply]
      rcases le_total 0 (v i) with hvi | hvi
      · rw [max_eq_right hvi, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hvi, sub_zero]
        have hwi := hwStar_mem i
        nlinarith
    ext i
    have hsum_diff : ∑ j : Fin n, ((v j - wStar j) ^ 2 - (v j - projNonneg v j) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j]
    have hdiff_i := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hterm j)).mp
      hsum_diff i (Finset.mem_univ i)
    have hsq_eq : (v i - wStar i) ^ 2 = (v i - projNonneg v i) ^ 2 := sub_eq_zero.mp hdiff_i
    rw [projNonneg_apply] at hsq_eq ⊢
    rcases le_total 0 (v i) with hvi | hvi
    · rw [max_eq_right hvi] at hsq_eq ⊢
      rw [sub_self, zero_pow two_ne_zero, sq_eq_zero_iff, sub_eq_zero] at hsq_eq
      exact hsq_eq.symm
    · rw [max_eq_left hvi] at hsq_eq ⊢
      rw [sub_zero] at hsq_eq
      have hwi := hwStar_mem i
      nlinarith
  · subst heq
    by_cases hw_mem : w ∈ nonnegOrthant n
    · rw [VariationalAnalysis.charIndicator_of_mem (projNonneg_mem v),
        VariationalAnalysis.charIndicator_of_mem hw_mem, zero_add, zero_add, EReal.coe_le_coe_iff]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      rw [projNonneg_apply]
      rcases le_total 0 (v i) with hvi | hvi
      · rw [max_eq_right hvi, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hvi, sub_zero]
        have hwi := hw_mem i
        nlinarith
    · rw [VariationalAnalysis.charIndicator_of_notMem hw_mem,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

end NonnegOrthant

/-! ### Closed-form proximal operator of the Kullback–Leibler functional -/

section KLProx

/-- Scalar closed-form proximal operator of $\gamma \, \mathrm{KL}(\cdot, g)$ at $c$:
$\mathrm{prox}_{\gamma\,\mathrm{KL}(\cdot, g)}(c) =
\frac{1}{2}\left(c - \gamma + \sqrt{(c - \gamma)^2 + 4\gamma g}\right)$
(`PoissPnP.tex`, line 279). -/
noncomputable def proxKLScalar (γ g c : ℝ) : ℝ :=
  (1 / 2) * (c - γ + Real.sqrt ((c - γ) ^ 2 + 4 * γ * g))

/-- Definitional unfolding of `proxKLScalar`. -/
theorem proxKLScalar_def (γ g c : ℝ) :
    proxKLScalar γ g c = (1 / 2) * (c - γ + Real.sqrt ((c - γ) ^ 2 + 4 * γ * g)) := by
  rfl

/-- Nonnegativity of `proxKLScalar γ g c` for `0 ≤ γ` and `0 ≤ g`. -/
theorem proxKLScalar_nonneg {γ g : ℝ} (hγ : 0 ≤ γ) (hg : 0 ≤ g) (c : ℝ) :
    0 ≤ proxKLScalar γ g c := by
  rw [proxKLScalar_def]
  have hdisc : (c - γ) ^ 2 ≤ (c - γ) ^ 2 + 4 * γ * g := by nlinarith
  have hsqrt : |c - γ| ≤ Real.sqrt ((c - γ) ^ 2 + 4 * γ * g) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc
  linarith [neg_abs_le (c - γ)]

/-- Strict positivity of `proxKLScalar γ g c` when `0 < γ` and `0 < g`. -/
theorem proxKLScalar_pos {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g) (c : ℝ) :
    0 < proxKLScalar γ g c := by
  rw [proxKLScalar_def]
  have hdisc : (c - γ) ^ 2 < (c - γ) ^ 2 + 4 * γ * g := by nlinarith
  have hsqrt : |c - γ| < Real.sqrt ((c - γ) ^ 2 + 4 * γ * g) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  linarith [neg_abs_le (c - γ)]

/-- At `g = 0`, `proxKLScalar γ 0 c` simplifies to `max 0 (c - γ)`. -/
theorem proxKLScalar_zero_data (γ c : ℝ) :
    proxKLScalar γ 0 c = max 0 (c - γ) := by
  rw [proxKLScalar_def]
  have hsq : Real.sqrt ((c - γ) ^ 2 + 4 * γ * 0) = |c - γ| := by
    simp [Real.sqrt_sq_eq_abs]
  rw [hsq]
  rcases le_total 0 (c - γ) with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_nonpos h, max_eq_left h]; ring

/-- Quadratic optimality equation satisfied by `wStar = proxKLScalar γ g c`:
`wStar ^ 2 - (c - γ) * wStar - γ * g = 0` whenever `0 ≤ γ` and `0 ≤ g`. -/
theorem proxKLScalar_quad_eq {γ g : ℝ} (hγ : 0 ≤ γ) (hg : 0 ≤ g) (c : ℝ) :
    proxKLScalar γ g c ^ 2 - (c - γ) * proxKLScalar γ g c - γ * g = 0 := by
  rw [proxKLScalar_def]
  have hnonneg : 0 ≤ (c - γ) ^ 2 + 4 * γ * g := by positivity
  have hsq : Real.sqrt ((c - γ) ^ 2 + 4 * γ * g) ^ 2 = (c - γ) ^ 2 + 4 * γ * g :=
    Real.sq_sqrt hnonneg
  linear_combination (1 / 4 : ℝ) * hsq

/-- Scalar proximal optimality characterization: for `0 < γ` and `0 ≤ g`, `wStar` minimizes
`w ↦ klScalarEReal g w + (((1 / (2 * γ)) * (c - w) ^ 2 : ℝ) : EReal)` over `ℝ` if and only if
`wStar = proxKLScalar γ g c`. -/
theorem isMin_proxKLScalar_iff {γ g : ℝ} (hγ : 0 < γ) (hg : 0 ≤ g) (c wStar : ℝ) :
    (∀ w : ℝ,
      klScalarEReal g wStar + (((1 / (2 * γ)) * (c - wStar) ^ 2 : ℝ) : EReal) ≤
      klScalarEReal g w + (((1 / (2 * γ)) * (c - w) ^ 2 : ℝ) : EReal)) ↔
      wStar = proxKLScalar γ g c := by
  have h2γ : 0 < 2 * γ := by positivity
  have hobj_ge : ∀ w : ℝ,
      klScalarEReal g (proxKLScalar γ g c) +
        (((1 / (2 * γ)) * (c - proxKLScalar γ g c) ^ 2 : ℝ) : EReal) ≤
      klScalarEReal g w + (((1 / (2 * γ)) * (c - w) ^ 2 : ℝ) : EReal) ∧
      (w ≠ proxKLScalar γ g c →
        klScalarEReal g (proxKLScalar γ g c) +
          (((1 / (2 * γ)) * (c - proxKLScalar γ g c) ^ 2 : ℝ) : EReal) <
        klScalarEReal g w + (((1 / (2 * γ)) * (c - w) ^ 2 : ℝ) : EReal)) := by
    intro w
    rcases eq_or_lt_of_le hg with rfl | hg_pos
    · rw [proxKLScalar_zero_data γ c]
      have hmax0 : 0 ≤ max 0 (c - γ) := le_max_left 0 _
      rw [klScalarEReal_zero_of_nonneg hmax0]
      by_cases hw0 : 0 ≤ w
      · rw [klScalarEReal_zero_of_nonneg hw0, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff]
        rcases le_total (c - γ) 0 with hcγ | hcγ
        · rw [max_eq_left hcγ]
          have hdiff : (w + (1 / (2 * γ)) * (c - w) ^ 2) -
              (0 + (1 / (2 * γ)) * (c - 0) ^ 2) =
              ((γ - c) * w + (1 / 2) * w ^ 2) / γ := by
            field_simp [hγ.ne']; ring
          have hnonneg : 0 ≤ ((γ - c) * w + (1 / 2) * w ^ 2) / γ := by
            refine div_nonneg ?_ hγ.le
            nlinarith [sq_nonneg w]
          refine ⟨by linarith, fun hne ↦ ?_⟩
          have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hne)
          have hpos : 0 < ((γ - c) * w + (1 / 2) * w ^ 2) / γ := by
            refine div_pos ?_ hγ
            nlinarith [sq_pos_of_pos hw_pos]
          linarith
        · rw [max_eq_right hcγ]
          have hdiff : (w + (1 / (2 * γ)) * (c - w) ^ 2) -
              ((c - γ) + (1 / (2 * γ)) * (c - (c - γ)) ^ 2) =
              (w - (c - γ)) ^ 2 / (2 * γ) := by
            field_simp [hγ.ne']; ring
          refine ⟨by linarith [div_nonneg (sq_nonneg (w - (c - γ))) h2γ.le], fun hne ↦ ?_⟩
          have hpos : 0 < (w - (c - γ)) ^ 2 / (2 * γ) :=
            div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) h2γ
          linarith
      · push Not at hw0
        have htop : klScalarEReal 0 w + (((1 / (2 * γ)) * (c - w) ^ 2 : ℝ) : EReal) = ⊤ := by
          simp only [klScalarEReal_def, not_le.mpr hw0, ↓reduceIte,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [htop]
        exact ⟨le_top, fun _ ↦ EReal.coe_lt_top _⟩
    · set w₀ := proxKLScalar γ g c
      have hw₀_pos : 0 < w₀ := proxKLScalar_pos hγ hg_pos c
      rw [klScalarEReal_of_pos hw₀_pos]
      by_cases hw_pos : 0 < w
      · rw [klScalarEReal_of_pos hw_pos, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff]
        have htan := klDivergenceScalar_tangent_le hg hw₀_pos hw_pos
        have hquad := proxKLScalar_quad_eq hγ.le hg c
        have hstat : (1 - g / w₀) + (w₀ - c) / γ = 0 := by
          field_simp [hw₀_pos.ne', hγ.ne']
          linarith [show w₀ ^ 2 - (c - γ) * w₀ - γ * g = 0 from hquad]
        have hquad_diff : (1 / (2 * γ)) * (c - w) ^ 2 - (1 / (2 * γ)) * (c - w₀) ^ 2 =
            ((w₀ - c) / γ) * (w - w₀) + (w - w₀) ^ 2 / (2 * γ) := by
          field_simp [hγ.ne']; ring
        have hlower : (w - w₀) ^ 2 / (2 * γ) ≤
            (Optimization.klDivergenceScalar g w + (1 / (2 * γ)) * (c - w) ^ 2) -
            (Optimization.klDivergenceScalar g w₀ + (1 / (2 * γ)) * (c - w₀) ^ 2) := by
          linear_combination htan + hquad_diff - (w - w₀) * hstat
        refine ⟨by linarith [div_nonneg (sq_nonneg (w - w₀)) h2γ.le], fun hne ↦ ?_⟩
        have hpos : 0 < (w - w₀) ^ 2 / (2 * γ) :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) h2γ
        linarith
      · push Not at hw_pos
        have htop : klScalarEReal g w + (((1 / (2 * γ)) * (c - w) ^ 2 : ℝ) : EReal) = ⊤ := by
          simp only [klScalarEReal_def, hg_pos.ne', not_lt.mpr hw_pos, ↓reduceIte,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [htop]
        exact ⟨le_top, fun _ ↦ EReal.coe_lt_top _⟩
  refine ⟨fun hmin ↦ ?_, fun heq w ↦ heq ▸ (hobj_ge w).1⟩
  by_contra hne
  exact not_lt_of_ge (hmin (proxKLScalar γ g c)) ((hobj_ge wStar).2 hne)

/-- Component-wise closed-form proximal operator of $\gamma \, \mathrm{KL}(\cdot, g)$ on
`Fin m → ℝ` (`PoissPnP.tex`, line 279). -/
@[expose] noncomputable def proxKLVec {m : ℕ} (γ : ℝ) (g c : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ proxKLScalar γ (g i) (c i)

/-- Definitional unfolding of `proxKLVec`. -/
theorem proxKLVec_def {m : ℕ} (γ : ℝ) (g c : Fin m → ℝ) :
    proxKLVec γ g c = fun i ↦ proxKLScalar γ (g i) (c i) :=
  rfl

/-- Coordinate evaluation of `proxKLVec`. -/
@[simp, grind =]
theorem proxKLVec_apply {m : ℕ} (γ : ℝ) (g c : Fin m → ℝ) (i : Fin m) :
    proxKLVec γ g c i = proxKLScalar γ (g i) (c i) :=
  rfl

/-- Nonnegativity of `proxKLVec γ g c` when `0 ≤ γ` and `∀ i, 0 ≤ g i`. -/
theorem proxKLVec_nonneg {m : ℕ} {γ : ℝ} {g : Fin m → ℝ} (hγ : 0 ≤ γ) (hg : ∀ i, 0 ≤ g i)
    (c : Fin m → ℝ) (i : Fin m) : 0 ≤ proxKLVec γ g c i :=
  proxKLScalar_nonneg hγ (hg i) (c i)

/-- Strict positivity of `proxKLVec γ g c` when `0 < γ` and `∀ i, 0 < g i`. -/
theorem proxKLVec_pos {m : ℕ} {γ : ℝ} {g : Fin m → ℝ} (hγ : 0 < γ) (hg : ∀ i, 0 < g i)
    (c : Fin m → ℝ) (i : Fin m) : 0 < proxKLVec γ g c i :=
  proxKLScalar_pos hγ (hg i) (c i)

/-- Vector proximal optimality characterization: for `0 < γ` and `∀ i, 0 ≤ g i`, `wStar`
globally minimizes
`w ↦ klPoissonEReal g w + (((1 / (2 * γ)) * ∑ i, (c i - w i) ^ 2 : ℝ) : EReal)`
over `Fin m → ℝ` if and only if `wStar = proxKLVec γ g c`. -/
theorem isMin_proxKLVec_iff {m : ℕ} {γ : ℝ} {g : Fin m → ℝ} (hγ : 0 < γ) (hg : ∀ i, 0 ≤ g i)
    (c wStar : Fin m → ℝ) :
    (∀ w : Fin m → ℝ,
      klPoissonEReal g wStar + (((1 / (2 * γ)) * ∑ i : Fin m, (c i - wStar i) ^ 2 : ℝ) : EReal) ≤
      klPoissonEReal g w + (((1 / (2 * γ)) * ∑ i : Fin m, (c i - w i) ^ 2 : ℝ) : EReal)) ↔
      wStar = proxKLVec γ g c := by
  have hsplit : ∀ w : Fin m → ℝ,
      klPoissonEReal g w + (((1 / (2 * γ)) * ∑ i : Fin m, (c i - w i) ^ 2 : ℝ) : EReal) =
      ∑ i : Fin m,
        (klScalarEReal (g i) (w i) + (((1 / (2 * γ)) * (c i - w i) ^ 2 : ℝ) : EReal)) := by
    intro w
    rw [klPoissonEReal_def, Finset.mul_sum, ereal_coe_sum, ← Finset.sum_add_distrib]
  refine ⟨fun hmin ↦ ?_, fun heq w ↦ ?_⟩
  · ext i
    rw [proxKLVec_apply, ← isMin_proxKLScalar_iff hγ (hg i) (c i) (wStar i)]
    intro wi
    classical
    let w : Fin m → ℝ := Function.update wStar i wi
    have h0 := hmin w
    rw [hsplit wStar, hsplit w] at h0
    have hsum_eq : ∑ j ∈ Finset.univ.erase i,
        (klScalarEReal (g j) (wStar j) + (((1 / (2 * γ)) * (c j - wStar j) ^ 2 : ℝ) : EReal)) =
        ∑ j ∈ Finset.univ.erase i,
        (klScalarEReal (g j) (w j) + (((1 / (2 * γ)) * (c j - w j) ^ 2 : ℝ) : EReal)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [w, Function.update_of_ne hji]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hsum_eq] at h0
    have hfin :
        ∑ j ∈ Finset.univ.erase i,
          (klScalarEReal (g j) (wStar j) + (((1 / (2 * γ)) * (c j - wStar j) ^ 2 : ℝ) : EReal)) ≠
          ⊥ ∧
        ∑ j ∈ Finset.univ.erase i,
          (klScalarEReal (g j) (wStar j) + (((1 / (2 * γ)) * (c j - wStar j) ^ 2 : ℝ) : EReal)) ≠
          ⊤ := by
      refine ⟨ereal_sum_ne_bot _ _ fun j _ ↦ EReal.add_ne_bot_iff.mpr
        ⟨klScalarEReal_ne_bot _ _, EReal.coe_ne_bot _⟩, ?_⟩
      by_contra htop
      rw [htop, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
        ⟨klScalarEReal_ne_bot _ _, EReal.coe_ne_bot _⟩), top_le_iff] at h0
      have h0' := hmin (proxKLVec γ g c)
      rw [hsplit wStar, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), htop,
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
          ⟨klScalarEReal_ne_bot _ _, EReal.coe_ne_bot _⟩), top_le_iff, hsplit] at h0'
      have hfinite : ∑ j : Fin m, (klScalarEReal (g j) (proxKLVec γ g c j) +
          (((1 / (2 * γ)) * (c j - proxKLVec γ g c j) ^ 2 : ℝ) : EReal)) ≠ ⊤ := by
        refine ereal_sum_ne_top _ _ fun j _ ↦ ?_
        have hle := ((isMin_proxKLScalar_iff hγ (hg j) (c j) (proxKLVec γ g c j)).mpr rfl)
          (g j + 1)
        have hpos_j : 0 < g j + 1 := by linarith [hg j]
        rw [klScalarEReal_of_pos hpos_j, ← EReal.coe_add] at hle
        exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
      exact hfinite h0'
    have h0'' : (klScalarEReal (g i) (wStar i) +
        (((1 / (2 * γ)) * (c i - wStar i) ^ 2 : ℝ) : EReal)) +
        (((∑ j ∈ Finset.univ.erase i, (klScalarEReal (g j) (wStar j) +
          (((1 / (2 * γ)) * (c j - wStar j) ^ 2 : ℝ) : EReal))).toReal : ℝ) : EReal) ≤
        (klScalarEReal (g i) wi + (((1 / (2 * γ)) * (c i - wi) ^ 2 : ℝ) : EReal)) +
        (((∑ j ∈ Finset.univ.erase i, (klScalarEReal (g j) (wStar j) +
          (((1 / (2 * γ)) * (c j - wStar j) ^ 2 : ℝ) : EReal))).toReal : ℝ) : EReal) := by
      simp only [w, Function.update_self] at h0
      rwa [EReal.coe_toReal hfin.2 hfin.1]
    have hsub := add_le_add h0'' (le_refl ((-((∑ j ∈ Finset.univ.erase i,
      (klScalarEReal (g j) (wStar j) +
        (((1 / (2 * γ)) * (c j - wStar j) ^ 2 : ℝ) : EReal))).toReal) : ℝ) : EReal))
    have hcancel : ∀ z : EReal, ∀ r : ℝ, z + (r : EReal) + ((-r : ℝ) : EReal) = z := by
      intro z r
      induction z using EReal.rec with
      | bot | top => simp
      | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    rw [hcancel, hcancel] at hsub
    exact hsub
  · subst heq
    rw [hsplit (proxKLVec γ g c), hsplit w]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact ((isMin_proxKLScalar_iff hγ (hg i) (c i) (proxKLVec γ g c i)).mpr rfl) (w i)

end KLProx

end Papers.arxiv_2507_19378
