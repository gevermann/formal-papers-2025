module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, "Relationship between
   Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization",
   arXiv:2504.17008 (v1), https://arxiv.org/abs/2504.17008. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17008.FDPDNonnegativity

import Mathlib.Topology.Compactness.Compact

/-!
# Functional Equations (Aczél) and the JHHB Generator

This module formalizes the Cauchy and Jensen functional equations cited in Appendix B of Masahiro
Kobayashi, *Relationship between Hölder Divergence and Functional Density Power Divergence:
Intersection and Generalization* (`arXiv:2504.17008v1`) — Aczél & Dhombres (1989), pp. 25–30 —
together with the JHHB generator $\varphi_\zeta$ and the core difference-scaling classification
used in Theorem 1 (`\label{thm:fdpd_affine}`).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17008

/-! ### Cauchy and Jensen functional equations (Aczél [1], pp. 25–30) -/

section FunctionalEquations

/-- **Maximum-principle fixed-weight convexity for continuous functions**:
If $\psi : \mathbb{R} \to \mathbb{R}$ is continuous and satisfies
$\psi(t x + (1 - t) y) \le t \psi(x) + (1 - t) \psi(y)$ for all $x, y \in \mathbb{R}$ at a fixed
weight $t \in (0, 1)$, then $\psi$ is convex on $\mathbb{R}$. -/
theorem convexOn_univ_of_fixed_weight_le {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hmid : ∀ x y : ℝ, ψ (t * x + (1 - t) * y) ≤ t * ψ x + (1 - t) * ψ y) :
    ConvexOn ℝ Set.univ ψ := by
  have h1mt : 0 < 1 - t := sub_pos.2 ht1
  have hsec_le : ∀ x y : ℝ, x < y → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ψ (u * x + v * y) ≤ u * ψ x + v * ψ y := by
    intro x y hxy u v hu hv huv
    have hxy_ne : y - x ≠ 0 := (sub_pos.2 hxy).ne'
    let m : ℝ := (ψ y - ψ x) / (y - x)
    let g : ℝ → ℝ := fun w ↦ ψ w - (ψ x + m * (w - x))
    have hg_cont : Continuous g :=
      hcont.sub (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have hgx : g x = 0 := by simp [g]
    have hgy : g y = 0 := by dsimp [g, m]; rw [div_mul_cancel₀ _ hxy_ne]; ring
    have hg_mid : ∀ w₁ w₂ : ℝ, g (t * w₁ + (1 - t) * w₂) ≤ t * g w₁ + (1 - t) * g w₂ := by
      intro w₁ w₂; have hm := hmid w₁ w₂; dsimp [g]; linarith
    obtain ⟨w_max, hw_max_mem, hw_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxy.le) hg_cont.continuousOn
    set M := g w_max
    have hM : M ≤ 0 := by
      by_contra hM_pos; push Not at hM_pos
      let S : Set ℝ := Icc x y ∩ {w | g w = M}
      have hS_comp : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hg_cont continuous_const)
      have hx₀_mem : sInf S ∈ S := hS_comp.sInf_mem ⟨w_max, hw_max_mem, rfl⟩
      set x₀ := sInf S; have hgx₀ : g x₀ = M := hx₀_mem.2
      have hx_lt_x₀ : x < x₀ := lt_of_le_of_ne hx₀_mem.1.1 fun hEq ↦ by
        rw [← hEq, hgx] at hgx₀; linarith
      have hx₀_lt_y : x₀ < y := lt_of_le_of_ne hx₀_mem.1.2 fun hEq ↦ by
        rw [hEq, hgy] at hgx₀; linarith
      set δ := min ((x₀ - x) / (1 - t)) ((y - x₀) / t)
      have hδ_pos : 0 < δ :=
        lt_min (div_pos (sub_pos.2 hx_lt_x₀) h1mt) (div_pos (sub_pos.2 hx₀_lt_y) ht0)
      set w₁ := x₀ - (1 - t) * δ; set w₂ := x₀ + t * δ
      have hw₁_ge : x ≤ w₁ := by
        have hle : δ ≤ (x₀ - x) / (1 - t) := min_le_left _ _; rw [le_div_iff₀ h1mt] at hle; linarith
      have hw₂_le : w₂ ≤ y := by
        have hle : δ ≤ (y - x₀) / t := min_le_right _ _; rw [le_div_iff₀ ht0] at hle; linarith
      have hw₁_Icc : w₁ ∈ Icc x y := ⟨hw₁_ge, by linarith [mul_pos h1mt hδ_pos, hx₀_lt_y]⟩
      have hw₂_Icc : w₂ ∈ Icc x y := ⟨by linarith [mul_pos ht0 hδ_pos, hx_lt_x₀], hw₂_le⟩
      have hcomb : t * w₁ + (1 - t) * w₂ = x₀ := by dsimp [w₁, w₂]; ring
      have hgw₁_le : g w₁ ≤ M := hw_max hw₁_Icc
      have hgw₂_le : g w₂ ≤ M := hw_max hw₂_Icc
      have hmid_x₀ := hg_mid w₁ w₂; rw [hcomb, hgx₀] at hmid_x₀
      have hgw₁_eq : g w₁ = M := by nlinarith
      have hx₀_le_w₁ : x₀ ≤ w₁ := csInf_le hS_comp.bddBelow ⟨hw₁_Icc, hgw₁_eq⟩
      linarith [mul_pos h1mt hδ_pos]
    have hu_eq : u = 1 - v := by linarith
    have hz_mem : u * x + v * y ∈ Icc x y := by
      rw [hu_eq]; refine ⟨by nlinarith [sub_pos.2 hxy], by nlinarith [sub_pos.2 hxy]⟩
    have hgz0 : g (u * x + v * y) ≤ 0 := (hw_max hz_mem).trans hM
    have hlin : ψ x + m * ((u * x + v * y) - x) = u * ψ x + v * ψ y := by
      dsimp [m]; rw [hu_eq]; field_simp [hxy_ne]; ring
    dsimp [g] at hgz0; linarith
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hsec_le a b hab u v hu hv huv
  · have h1 : u * a + v * a = a := by
      calc u * a + v * a = (u + v) * a := by ring
        _ = a := by rw [huv, one_mul]
    have h2 : u * ψ a + v * ψ a = ψ a := by
      calc u * ψ a + v * ψ a = (u + v) * ψ a := by ring
        _ = ψ a := by rw [huv, one_mul]
    rw [h1, h2]
  · have h := hsec_le b a hba v u hv hu (by linarith)
    rwa [add_comm (v * b) (u * a), add_comm (v * ψ b) (u * ψ a)] at h

/-- **Jensen's midpoint functional equation on $\mathbb{R}$**:
If $w : \mathbb{R} \to \mathbb{R}$ is continuous and satisfies
$w(\frac{1}{2} x + \frac{1}{2} y) = \frac{1}{2} w(x) + \frac{1}{2} w(y)$ for all
$x, y \in \mathbb{R}$, then $w$ is affine: $w(z) = (w(1) - w(0)) z + w(0)$ for all
$z \in \mathbb{R}$. -/
theorem continuous_midpoint_affine_eq {w : ℝ → ℝ} (hw : Continuous w)
    (hmid : ∀ x y : ℝ, w ((1 / 2 : ℝ) * x + (1 - 1 / 2) * y) =
      (1 / 2 : ℝ) * w x + (1 - 1 / 2) * w y) :
    ∀ z : ℝ, w z = (w 1 - w 0) * z + w 0 := by
  have ht0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hconv₁ : ConvexOn ℝ Set.univ w :=
    convexOn_univ_of_fixed_weight_le hw ht0 ht1 fun x y ↦ (hmid x y).le
  have hconv₂ : ConvexOn ℝ Set.univ (fun x ↦ -w x) :=
    convexOn_univ_of_fixed_weight_le hw.neg ht0 ht1 fun x y ↦ by have h := hmid x y; linarith
  have haff : ∀ x y u : ℝ, 0 ≤ u → u ≤ 1 →
      w (u * x + (1 - u) * y) = u * w x + (1 - u) * w y := by
    intro x y u hu0 hu1
    have h1 := hconv₁.2 (mem_univ x) (mem_univ y) hu0 (sub_nonneg.2 hu1) (add_sub_cancel u 1)
    have h2 := hconv₂.2 (mem_univ x) (mem_univ y) hu0 (sub_nonneg.2 hu1) (add_sub_cancel u 1)
    simp only [smul_eq_mul] at h1 h2; linarith
  intro z; rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have h1z : 1 < 1 - z := by linarith
    have h1z_pos : 0 < 1 - z := by linarith
    have h := haff z 1 (1 / (1 - z)) (div_nonneg zero_le_one h1z_pos.le)
      ((div_le_one h1z_pos).2 h1z.le)
    have harg : (1 / (1 - z)) * z + (1 - 1 / (1 - z)) * 1 = 0 := by field_simp [h1z_pos.ne']; ring
    rw [harg] at h; have hmul := congrArg ((1 - z) * ·) h
    have hrhs : (1 - z) * (1 / (1 - z) * w z + (1 - 1 / (1 - z)) * w 1) =
        w z - z * w 1 := by field_simp [h1z_pos.ne']; ring
    change (1 - z) * w 0 = (1 - z) * (1 / (1 - z) * w z + (1 - 1 / (1 - z)) * w 1) at hmul
    rw [hrhs] at hmul; linarith
  · ring
  · rcases le_or_gt z 1 with hz1 | hz1
    · have h := haff 1 0 z hz_pos.le hz1; rw [mul_one, mul_zero, add_zero] at h; linarith
    · have h := haff z 0 (1 / z) (div_nonneg zero_le_one hz_pos.le) ((div_le_one hz_pos).2 hz1.le)
      have harg : (1 / z) * z + (1 - 1 / z) * 0 = 1 := by
        rw [mul_zero, add_zero, one_div_mul_cancel hz_pos.ne']
      rw [harg] at h; have hmul := congrArg (z * ·) h
      have hrhs : z * (1 / z * w z + (1 - 1 / z) * w 0) = w z + (z - 1) * w 0 := by
        field_simp [hz_pos.ne']
      change z * w 1 = z * (1 / z * w z + (1 - 1 / z) * w 0) at hmul; rw [hrhs] at hmul; linarith

/-- **Cauchy's additive functional equation on $\mathbb{R}$**:
If $f : \mathbb{R} \to \mathbb{R}$ is continuous and $f(x + y) = f(x) + f(y)$ for all
$x, y \in \mathbb{R}$, then $f(z) = f(1) z$ for all $z \in \mathbb{R}$. -/
theorem cauchy_additive_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hadd : ∀ x y : ℝ, f (x + y) = f x + f y) :
    ∀ z : ℝ, f z = f 1 * z := by
  have hf0 : f 0 = 0 := by have h := hadd 0 0; rw [add_zero] at h; linarith
  have hhalf : ∀ u : ℝ, f ((1 / 2 : ℝ) * u) = (1 / 2 : ℝ) * f u := by
    intro u; have h := hadd ((1 / 2 : ℝ) * u) ((1 / 2 : ℝ) * u)
    have hsum : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * u = u := by ring
    rw [hsum] at h; linarith
  have hmid : ∀ x y : ℝ, f ((1 / 2 : ℝ) * x + (1 - 1 / 2) * y) =
      (1 / 2 : ℝ) * f x + (1 - 1 / 2) * f y := by
    intro x y; have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h1m, hadd, hhalf, hhalf]
  intro z; have h := continuous_midpoint_affine_eq hf hmid z
  rw [hf0, sub_zero, add_zero] at h; exact h

/-- **Cauchy's logarithmic functional equation on $(0, \infty)$ (Aczél [1], pp. 25–26)**:
If $g : \mathbb{R} \to \mathbb{R}$ is continuous on $(0, \infty)$ and
$g(A X) = g(A) + g(X)$ for all $A, X > 0$, then $g(X) = g(e) \log X$ for all $X > 0$. -/
theorem cauchy_logarithmic_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (hmul : ∀ A X : ℝ, 0 < A → 0 < X → g (A * X) = g A + g X) :
    ∀ X : ℝ, 0 < X → g X = g (Real.exp 1) * Real.log X := by
  let f : ℝ → ℝ := fun t ↦ g (Real.exp t)
  have hf_cont : Continuous f := hg.comp_continuous continuous_exp fun t ↦ Real.exp_pos t
  have hf_add : ∀ s t : ℝ, f (s + t) = f s + f t := fun s t ↦ by
    dsimp [f]; rw [Real.exp_add, hmul _ _ (Real.exp_pos s) (Real.exp_pos t)]
  have hlin := cauchy_additive_continuous hf_cont hf_add
  intro X hX; have h := hlin (Real.log X); dsimp [f] at h; rwa [Real.exp_log hX] at h

/-- **Cauchy's multiplicative power functional equation on $(0, \infty)$ (Aczél [1], pp. 28–30)**:
If $\Phi : \mathbb{R} \to \mathbb{R}$ is continuous on $(0, \infty)$ with $\Phi(1) \neq 0$ and
$\Phi(A X) = \Phi(A) \Phi(X)$ for all $A, X > 0$, then $\Phi(e) > 0$ and
$\Phi(X) = X^{\log \Phi(e)}$ for all $X > 0$. -/
theorem cauchy_power_continuousOn {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Ioi 0))
    (hΦ1 : Φ 1 ≠ 0) (hmul : ∀ A X : ℝ, 0 < A → 0 < X → Φ (A * X) = Φ A * Φ X) :
    0 < Φ (Real.exp 1) ∧ ∀ X : ℝ, 0 < X → Φ X = X ^ Real.log (Φ (Real.exp 1)) := by
  have hpos : ∀ X : ℝ, 0 < X → 0 < Φ X := by
    intro X hX
    have hsq : Φ X = Φ (X ^ (1 / 2 : ℝ)) * Φ (X ^ (1 / 2 : ℝ)) := by
      have hprod : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by rw [← Real.rpow_add hX]; norm_num
      conv_lhs => rw [← hprod]
      exact hmul _ _ (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hX _)
    have hnn : 0 ≤ Φ X := by rw [hsq]; exact mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ hΦ1 ?_
    have h1 : Φ 1 = Φ X * Φ (1 / X) := by
      conv_lhs => rw [← mul_one_div_cancel hX.ne']
      exact hmul X (1 / X) hX (div_pos one_pos hX)
    rw [h1, ← h0, zero_mul]
  let g : ℝ → ℝ := fun X ↦ Real.log (Φ X)
  have hg_cont : ContinuousOn g (Ioi 0) := ContinuousOn.log hΦ fun X hX ↦ (hpos X hX).ne'
  have hg_mul : ∀ A X : ℝ, 0 < A → 0 < X → g (A * X) = g A + g X := fun A X hA hX ↦ by
    dsimp [g]; rw [hmul A X hA hX, Real.log_mul (hpos A hA).ne' (hpos X hX).ne']
  have hlog := cauchy_logarithmic_continuousOn hg_cont hg_mul
  refine ⟨hpos (Real.exp 1) (Real.exp_pos 1), fun X hX ↦ ?_⟩
  have hX_log := hlog X hX; dsimp [g] at hX_log
  have hexp := congrArg Real.exp hX_log
  rw [Real.exp_log (hpos X hX), mul_comm, Real.exp_mul, Real.exp_log hX] at hexp; exact hexp

end FunctionalEquations

/-! ### JHHB Generator and Difference-Scaling Classification (Appendix B Core) -/

section JHHBGeneratorAndClassification

/-- The JHHB FDPD generator $\varphi_\zeta$:
$\varphi_\zeta(z) = \frac{z^\zeta - 1}{\zeta}$ for $\zeta > 0$ (eq. (20)
`\label{eq:zeta_power_func}` / eq. (25a) `\label{eq:FDPD_func_zeta}`), and
$\varphi_0(z) = \log z$ for $\zeta \le 0$ (eq. (15) `\label{eq:varphi_log}` / eq. (25b)
`\label{eq:FDPD_func_zeta0}`). -/
noncomputable def jhhbGenerator (ζ z : ℝ) : ℝ :=
  if 0 < ζ then (z ^ ζ - 1) / ζ else Real.log z

theorem jhhbGenerator_def (ζ z : ℝ) :
    jhhbGenerator ζ z = if 0 < ζ then (z ^ ζ - 1) / ζ else Real.log z :=
  rfl

@[simp]
theorem jhhbGenerator_of_pos {ζ : ℝ} (hζ : 0 < ζ) (z : ℝ) :
    jhhbGenerator ζ z = (z ^ ζ - 1) / ζ := by simp [jhhbGenerator, hζ]

@[simp]
theorem jhhbGenerator_zero (z : ℝ) :
    jhhbGenerator 0 z = Real.log z := by simp [jhhbGenerator]

@[simp]
theorem jhhbGenerator_one (ζ : ℝ) :
    jhhbGenerator ζ 1 = 0 := by by_cases hζ : 0 < ζ <;> simp [jhhbGenerator, hζ]

/-- For every $\zeta \ge 0$, `jhhbGenerator ζ` is a valid FDPD generator
(`IsFDPDGenerator (jhhbGenerator ζ)`). -/
theorem isFDPDGenerator_jhhbGenerator {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsFDPDGenerator (jhhbGenerator ζ) := by
  rcases eq_or_lt_of_le hζ with rfl | hζ_pos
  · have hEq : jhhbGenerator 0 = Real.log := by ext z; exact jhhbGenerator_zero z
    rw [hEq]; exact isFDPDGenerator_log
  · have hEq : jhhbGenerator ζ = fun z ↦ (z ^ ζ - 1) / ζ := by
      ext z; exact jhhbGenerator_of_pos hζ_pos z
    rw [hEq]; exact isFDPDGenerator_jhhb hζ_pos

/-- For $\zeta \ge 0$ and $z > 0$, `jhhbGenerator ζ` has derivative $z^{\zeta - 1}$ at $z$. -/
theorem hasDerivAt_jhhbGenerator {ζ z : ℝ} (hζ : 0 ≤ ζ) (hz : 0 < z) :
    HasDerivAt (jhhbGenerator ζ) (z ^ (ζ - 1)) z := by
  rcases eq_or_lt_of_le hζ with rfl | hζ_pos
  · have hEq : jhhbGenerator 0 = Real.log := by ext w; exact jhhbGenerator_zero w
    rw [hEq, zero_sub, Real.rpow_neg_one]; exact Real.hasDerivAt_log hz.ne'
  · have hEq : jhhbGenerator ζ = fun w ↦ (w ^ ζ - 1) / ζ := by
      ext w; exact jhhbGenerator_of_pos hζ_pos w
    rw [hEq]
    have hd := ((Real.hasDerivAt_rpow_const (p := ζ) (Or.inl hz.ne')).sub
      (hasDerivAt_const z 1)).div_const ζ
    have hval : (ζ * z ^ (ζ - 1) - 0) / ζ = z ^ (ζ - 1) := by
      rw [sub_zero, mul_div_cancel_left₀ _ hζ_pos.ne']
    rwa [hval] at hd

theorem deriv_jhhbGenerator {ζ z : ℝ} (hζ : 0 ≤ ζ) (hz : 0 < z) :
    deriv (jhhbGenerator ζ) z = z ^ (ζ - 1) :=
  (hasDerivAt_jhhbGenerator hζ hz).deriv

/-- **Core difference-scaling functional equation (Appendix B.1 eqs. (15)–(20) and Appendix B.2
eq. (23))**:
If `IsFDPDGenerator φ` and $\bar{h} : \mathbb{R} \to \mathbb{R}$ is positive on $(0, \infty)$ and
satisfies $\bar{h}(A)(\varphi(A X) - \varphi(A Y)) = \varphi(X) - \varphi(Y)$ for all
$A, X, Y > 0$, then there exist $\zeta \ge 0$ and $a > 0$ such that $\bar{h}(A) = A^{-\zeta}$ and
$\varphi(X) = a \cdot \mathrm{jhhbGenerator}\ \zeta\ X + \varphi(1)$ for all $A, X > 0$. -/
theorem fdpd_difference_scale_feq_classification {φ hbar : ℝ → ℝ} (hφ : IsFDPDGenerator φ)
    (hhbar_pos : ∀ A : ℝ, 0 < A → 0 < hbar A)
    (hdiff_feq : ∀ A X Y : ℝ, 0 < A → 0 < X → 0 < Y →
      hbar A * (φ (A * X) - φ (A * Y)) = φ X - φ Y) :
    ∃ ζ ≥ 0, ∃ a > 0,
      (∀ A : ℝ, 0 < A → hbar A = A ^ (-ζ)) ∧
      (∀ X : ℝ, 0 < X → φ X = a * jhhbGenerator ζ X + φ 1) := by
  have hφ_cont : ContinuousOn φ (Ioi 0) := hφ.continuousOn_Ioi
  have hφ_mono : StrictMonoOn φ (Ioi 0) := hφ.strictMonoOn_Ioi
  let φbar : ℝ → ℝ := fun X ↦ φ X - φ 1
  have hφbar_cont : ContinuousOn φbar (Ioi 0) := hφ_cont.sub continuousOn_const
  have hφbar_1 : φbar 1 = 0 := sub_self (φ 1)
  have hφbar_e_pos : 0 < φbar (Real.exp 1) :=
    sub_pos.2 (hφ_mono zero_lt_one (Real.exp_pos 1)
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]))
  have huax1 : ∀ A X : ℝ, 0 < A → 0 < X →
      φbar (A * X) = φbar A + (hbar A)⁻¹ * φbar X := by
    intro A X hA hX; have h4 := hdiff_feq A X 1 hA hX zero_lt_one; rw [mul_one] at h4
    have hA_ne : hbar A ≠ 0 := (hhbar_pos A hA).ne'; dsimp [φbar]
    have h5 : φ (A * X) - φ A = (hbar A)⁻¹ * (φ X - φ 1) := by
      rw [← h4, inv_mul_cancel_left₀ hA_ne]
    linarith
  have hident : ∀ A X : ℝ, 0 < A → 0 < X →
      φbar X * (1 - (hbar A)⁻¹) = φbar A * (1 - (hbar X)⁻¹) := by
    intro A X hA hX
    have h1 := huax1 A X hA hX; have h2 := huax1 X A hX hA; rw [mul_comm X A] at h2; linarith
  set b := (1 - (hbar (Real.exp 1))⁻¹) / φbar (Real.exp 1)
  have hΦ_eq : ∀ A : ℝ, 0 < A → (hbar A)⁻¹ = 1 - b * φbar A := by
    intro A hA; have h := hident A (Real.exp 1) hA (Real.exp_pos 1); dsimp [b]
    have hdiv := congrArg (· / φbar (Real.exp 1)) h
    change (φbar (Real.exp 1) * (1 - (hbar A)⁻¹)) / φbar (Real.exp 1) =
      (φbar A * (1 - (hbar (Real.exp 1))⁻¹)) / φbar (Real.exp 1) at hdiv
    rw [mul_div_cancel_left₀ _ hφbar_e_pos.ne', mul_comm (φbar A), ← div_mul_eq_mul_div] at hdiv
    linarith
  rcases eq_or_ne b 0 with hb0 | hb_ne
  · refine ⟨0, le_rfl, φbar (Real.exp 1), hφbar_e_pos, fun A hA ↦ ?_, ?_⟩
    · have h := hΦ_eq A hA; rw [hb0, zero_mul, sub_zero, inv_eq_one] at h
      rw [h, neg_zero, Real.rpow_zero]
    · have hlog := cauchy_logarithmic_continuousOn hφbar_cont fun A X hA hX ↦ by
        have h1 := huax1 A X hA hX; have h2 := hΦ_eq A hA
        rw [hb0, zero_mul, sub_zero] at h2; rw [h2, one_mul] at h1; exact h1
      intro X hX; have h := hlog X hX; dsimp [φbar] at h ⊢; rw [jhhbGenerator_zero]; linarith
  · let Φ : ℝ → ℝ := fun X ↦ 1 - b * φbar X
    have hΦ_cont : ContinuousOn Φ (Ioi 0) :=
      continuousOn_const.sub (continuousOn_const.mul hφbar_cont)
    have hΦ1 : Φ 1 ≠ 0 := by dsimp [Φ]; rw [hφbar_1, mul_zero, sub_zero]; exact one_ne_zero
    have hΦ_mul : ∀ A X : ℝ, 0 < A → 0 < X → Φ (A * X) = Φ A * Φ X := by
      intro A X hA hX; dsimp [Φ]; rw [huax1 A X hA hX, hΦ_eq A hA]; ring
    obtain ⟨_hΦe_pos, hΦ_pow⟩ := cauchy_power_continuousOn hΦ_cont hΦ1 hΦ_mul
    set ζ := Real.log (Φ (Real.exp 1))
    have hφ_form : ∀ X : ℝ, 0 < X → φ X = (-1 / b) * (X ^ ζ - 1) + φ 1 := by
      intro X hX; have h := hΦ_pow X hX; dsimp [Φ, φbar] at h
      have h2 : b * (φ X - φ 1) = 1 - X ^ ζ := by linarith
      have h3 := congrArg (fun w ↦ (-1 / b) * w) h2
      have h4 : (-1 / b) * (b * (φ X - φ 1)) = -(φ X - φ 1) := by field_simp [hb_ne]
      change (-1 / b) * (b * (φ X - φ 1)) = (-1 / b) * (1 - X ^ ζ) at h3; rw [h4] at h3; linarith
    have hψ_form : ∀ z : ℝ, φ (Real.exp z) = (-1 / b) * (Real.exp (ζ * z) - 1) + φ 1 := by
      intro z; rw [hφ_form (Real.exp z) (Real.exp_pos z), ← Real.exp_mul, mul_comm z ζ]
    have hlt1 : φ (Real.exp 0) < φ (Real.exp 1) := hφ.2.1 zero_lt_one
    have hζ_ne : ζ ≠ 0 := by
      intro hζ0; have h0 := hψ_form 0; have h1 := hψ_form 1
      rw [hζ0, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_add] at h0 h1; linarith
    have hζ_pos : 0 < ζ := by
      by_contra hle; push Not at hle; have hζ_neg : ζ < 0 := lt_of_le_of_ne hle hζ_ne
      have h0 := hψ_form 0; have h1 := hψ_form 1; have h2 := hψ_form 2
      have hinv_b_neg : -1 / b < 0 := by
        have hexp_lt : Real.exp (ζ * 1) - 1 < 0 := by
          rw [mul_one]; linarith [Real.exp_lt_one_iff.2 hζ_neg]
        rw [mul_zero, Real.exp_zero, sub_self, mul_zero, zero_add] at h0; nlinarith
      have hconv := hφ.2.2.2 (mem_univ 0) (mem_univ 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hmid_arg : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 := by ring
      rw [hmid_arg, h0, h1, h2] at hconv
      have hsq : Real.exp (ζ * 2) = (Real.exp ζ) ^ 2 := by
        rw [show ζ * 2 = ζ + ζ by ring, Real.exp_add, sq]
      have hpos_sq : 0 < (Real.exp ζ - 1) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.2 (Real.exp_lt_one_iff.2 hζ_neg).ne)
      rw [mul_zero, Real.exp_zero, mul_one, hsq] at hconv; nlinarith
    have ha_pos : 0 < -ζ / b := by
      have h0 := hψ_form 0; have h1 := hψ_form 1
      rw [h0, h1, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_add, mul_one] at hlt1
      have hexp_gt : 0 < Real.exp ζ - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hζ_pos)
      have hinv_b_pos : 0 < -1 / b := by nlinarith
      have : -ζ / b = ζ * (-1 / b) := by ring
      rw [this]; exact mul_pos hζ_pos hinv_b_pos
    refine ⟨ζ, hζ_pos.le, -ζ / b, ha_pos, fun A hA ↦ ?_, fun X hX ↦ ?_⟩
    · have h1 := hΦ_eq A hA; have h2 := hΦ_pow A hA; dsimp [Φ] at h2
      have h3 : (hbar A)⁻¹ = A ^ ζ := h1.trans h2
      rw [← inv_inv (hbar A), h3, ← Real.rpow_neg hA.le]
    · rw [hφ_form X hX, jhhbGenerator_of_pos hζ_pos]; field_simp [hb_ne, hζ_pos.ne']

end JHHBGeneratorAndClassification

end Papers.arxiv_2504_17008
