module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.ApproxCompression
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterative Refinement and Exact Finite-Dimensional Continuous Compressions

Iterative error-refinement and exact continuous finite-dimensional isometric compressions with
uniform modulus-of-continuity control for Vladimir Müller and Yuri Tomilov, *On regularity of
compressions and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), under standard Lean axioms.

## Main declarations
- `closedBall_subset_essentialNumericalRange_imp`, `p4TildeModulus`, `p4LipBound`, `p4CompModulus`,
  `approx_finiteDim_compression_refine_of_modulus`, `approx_finiteDim_compression_refine`
- `t5BoundsPair`, `t5LipSeq`, `t5CompModSeq`, `t5Modulus`, `isModulusOfContinuity_t5Modulus`,
  `finiteDim_continuous_compression_of_modulus`, `finiteDim_continuous_compression`,
  `finiteDim_continuous_compression_quadCycleL2_witness`

## Source correspondence
- `continuous_parameter22.tex`: Section 4 (`\label{P4}`,
  `lines 754–895`; `\label{T5}`, `lines 903–973`).
-/

@[expose] public section
open scoped InnerProductSpace ComplexConjugate Topology
namespace Papers.arxiv_2512_15467

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le (a + b) c).trans (by linarith [norm_add_le a b])
private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (by linarith [norm_add3_le a b c])
private lemma norm_ofReal_mul_le {r B : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖(r : ℂ) * z‖ ≤ r * B := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]; exact mul_le_mul_of_nonneg_left hz hr
private lemma norm_inner_op_unit_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) {B : ℝ} (hT : ‖T‖ ≤ B)
    {x : E} {y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖⟪y, T x⟫_ℂ‖ ≤ B := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) y (T x); have h2 := T.le_opNorm x
  rw [hy, one_mul] at h1; rw [hx, mul_one] at h2; exact h1.trans (h2.trans hT)

/-- Closed-disk inclusion in `B.essentialNumericalRange` implies `0` lies in the interior with
distance at least `r` to the frontier. -/
theorem closedBall_subset_essentialNumericalRange_imp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : ℂ) r ⊆ B.essentialNumericalRange) :
    (0 : ℂ) ∈ interior B.essentialNumericalRange ∧
      r ≤ Metric.infDist (0 : ℂ) (frontier B.essentialNumericalRange) := by
  have h0_int : (0 : ℂ) ∈ interior B.essentialNumericalRange := interior_maximal
    (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball (Metric.mem_ball_self hr)
  refine ⟨h0_int, ?_⟩
  rw [← Convex.infDist_compl_eq_infDist_frontier B.isCompact_essentialNumericalRange h0_int]
  obtain ⟨R, hR⟩ := B.isCompact_essentialNumericalRange.isBounded.subset_closedBall (0 : ℂ)
  have hcompl_ne : B.essentialNumericalRangeᶜ.Nonempty := ⟨((max R 0 + 1 : ℝ) : ℂ), fun hm ↦ by
    have hle := Metric.mem_closedBall.mp (hR hm)
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left R 0]⟩
  refine (Metric.le_infDist hcompl_ne).mpr fun w hw ↦ ?_
  by_contra hlt; push Not at hlt; exact hw (hsub (Metric.mem_closedBall'.mpr hlt.le))

private lemma IsModulusOfContinuity.add {δ₁ δ₂ : ℝ → ℝ} (h₁ : IsModulusOfContinuity δ₁)
    (h₂ : IsModulusOfContinuity δ₂) : IsModulusOfContinuity (fun s ↦ δ₁ s + δ₂ s) :=
  ⟨fun _ hs ↦ add_nonneg (h₁.nonneg hs) (h₂.nonneg hs), fun _ hs₁ _ _ hle ↦
    add_le_add (h₁.mono hs₁ hle) (h₂.mono hs₁ hle), by simp [h₁.map_zero, h₂.map_zero],
    by simpa using h₁.tendsto_zero.add h₂.tendsto_zero⟩
private lemma IsModulusOfContinuity.const_mul {c : ℝ} (hc : 0 ≤ c) {δ : ℝ → ℝ}
    (h : IsModulusOfContinuity δ) : IsModulusOfContinuity (fun s ↦ c * δ s) :=
  ⟨fun _ hs ↦ mul_nonneg hc (h.nonneg hs), fun _ hs₁ _ _ hle ↦
    mul_le_mul_of_nonneg_left (h.mono hs₁ hle) hc, by simp [h.map_zero],
    by simpa using h.tendsto_zero.const_mul c⟩
private lemma norm_sub_le_of_hasLipBoundOn_projIcc {E : Type*} [SeminormedAddCommGroup E]
    {G : C(Set.Icc (0 : ℝ) 1, E)} {l : ℝ}
    (hlip : HasLipBoundOn (fun s ↦ G (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1) l)
    (t s : Set.Icc (0 : ℝ) 1) : ‖G t - G s‖ ≤ l * dist t s := by
  have hb := hlip.norm_sub_le s.2 t.2
  rwa [Set.projIcc_of_mem zero_le_one t.2, Set.projIcc_of_mem zero_le_one s.2, ← Real.dist_eq,
    ← Subtype.dist_eq] at hb

/-- Operator-norm-free modulus of continuity for the rescaled target operator family. -/
noncomputable def p4TildeModulus (θ ε : ℝ) (δ_comp δ_D : ℝ → ℝ) (s : ℝ) : ℝ :=
  |1 / (ε / θ)| * δ_D s + |(ε / θ - 1) / (ε / θ)| * δ_comp s
@[simp, grind =] theorem p4TildeModulus_apply (θ ε : ℝ) (δ_comp δ_D : ℝ → ℝ) (s : ℝ) :
    p4TildeModulus θ ε δ_comp δ_D s = |1 / (ε / θ)| * δ_D s + |(ε / θ - 1) / (ε / θ)| * δ_comp s :=
  rfl

/-- `p4TildeModulus θ ε δ_comp δ_D` is a modulus of continuity whenever `δ_comp` and `δ_D` are. -/
theorem isModulusOfContinuity_p4TildeModulus (θ ε : ℝ) {δ_comp δ_D : ℝ → ℝ}
    (hδcomp : IsModulusOfContinuity δ_comp) (hδD : IsModulusOfContinuity δ_D) :
    IsModulusOfContinuity (p4TildeModulus θ ε δ_comp δ_D) :=
  (hδD.const_mul (abs_nonneg _)).add (hδcomp.const_mul (abs_nonneg _))

/-- Explicit Lipschitz constant bound for the refined compression isometry `V_tilde`. -/
noncomputable def p4LipBound (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) : ℝ :=
  max l 0 + l2LipBound (ε' / 2) δ_A (p4TildeModulus θ ε δ_comp δ_D)
theorem p4LipBound_def (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) :
    p4LipBound θ ε ε' l δ_comp δ_A δ_D =
      max l 0 + l2LipBound (ε' / 2) δ_A (p4TildeModulus θ ε δ_comp δ_D) := rfl

/-- `p4LipBound` is strictly positive for all real parameters. -/
theorem p4LipBound_pos (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) :
    0 < p4LipBound θ ε ε' l δ_comp δ_A δ_D :=
  add_pos_of_nonneg_of_pos (le_max_right l 0) (l2LipBound_pos (ε' / 2) δ_A _)

/-- Operator-norm-free modulus of continuity for `t ↦ (A t).compression (V_tilde t)`. -/
noncomputable def p4CompModulus (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) (s : ℝ) : ℝ :=
  δ_comp s + l2CompModulus (ε' / 2) δ_A (p4TildeModulus θ ε δ_comp δ_D) s +
    max (ε' / 2) 0 * p4LipBound θ ε ε' l δ_comp δ_A δ_D * s + δ_A s
@[simp, grind =] theorem p4CompModulus_apply (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) (s : ℝ) :
    p4CompModulus θ ε ε' l δ_comp δ_A δ_D s = δ_comp s +
      l2CompModulus (ε' / 2) δ_A (p4TildeModulus θ ε δ_comp δ_D) s +
      max (ε' / 2) 0 * p4LipBound θ ε ε' l δ_comp δ_A δ_D * s + δ_A s := rfl

/-- `p4CompModulus` is a modulus of continuity whenever `δ_comp`, `δ_A`, and `δ_D` are. -/
theorem isModulusOfContinuity_p4CompModulus (θ ε ε' l : ℝ) {δ_comp δ_A δ_D : ℝ → ℝ}
    (hδcomp : IsModulusOfContinuity δ_comp) (hδA : IsModulusOfContinuity δ_A)
    (hδD : IsModulusOfContinuity δ_D) :
    IsModulusOfContinuity (p4CompModulus θ ε ε' l δ_comp δ_A δ_D) :=
  ((hδcomp.add (isModulusOfContinuity_l2CompModulus (ε' / 2) hδA
    (isModulusOfContinuity_p4TildeModulus θ ε hδcomp hδD))).add (isModulusOfContinuity_mul_left
      (by have := p4LipBound_pos θ ε ε' l δ_comp δ_A δ_D; positivity))).add hδA

section CrossTermHelpers
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]

private lemma norm_inner_le_of_unit_closedBall {Z M : Submodule ℂ H} {K : Set H} {C : ℝ}
    (B : H →L[ℂ] H) (hB : ∀ u : Z, u ∈ Metric.closedBall (0 : Z) 1 → B (u : H) ∈ K)
    (hM : ∀ m ∈ M, ‖m‖ = 1 → ∀ w ∈ K, ‖⟪w, m⟫_ℂ‖ ≤ C) {z : H} (hz : z ∈ Z) {m : H} (hm : m ∈ M) :
    ‖⟪B z, m⟫_ℂ‖ ≤ C * ‖z‖ * ‖m‖ := by
  rcases eq_or_ne z 0 with rfl | hz0; · simp
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0; have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  let z₀ : Z := ⟨((‖z‖⁻¹ : ℝ) : ℂ) • z, Z.smul_mem _ hz⟩; let m₀ : H := ((‖m‖⁻¹ : ℝ) : ℂ) • m
  have hz₀_ball : z₀ ∈ Metric.closedBall (0 : Z) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(((‖z‖⁻¹ : ℝ) : ℂ) • z : H)‖ ≤ 1; simp [norm_smul, inv_mul_cancel₀ hz_pos.ne']
  have hunit := hM m₀ (M.smul_mem _ hm) (by simp [m₀, norm_smul, inv_mul_cancel₀ hm_pos.ne'])
    (B (z₀ : H)) (hB z₀ hz₀_ball)
  have hBz : B z = (‖z‖ : ℂ) • B (z₀ : H) := by
    change B z = (‖z‖ : ℂ) • B (((‖z‖⁻¹ : ℝ) : ℂ) • z)
    rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne',
      Complex.ofReal_one, one_smul]
  conv_lhs => rw [hBz, show m = (‖m‖ : ℂ) • m₀ by simp [m₀, smul_smul, mul_inv_cancel₀ hm_pos.ne']]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hz_pos.le, Real.norm_of_nonneg hm_pos.le,
    show ‖z‖ * (‖m‖ * ‖⟪B z₀, m₀⟫_ℂ‖) = ‖⟪B z₀, m₀⟫_ℂ‖ * ‖z‖ * ‖m‖ by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hunit hz_pos.le) hm_pos.le

private lemma norm_single_cross_diff_le (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    {U W : Submodule ℂ H} {η l₁ l₂ : ℝ} (hη : 0 ≤ η) {δ_A : ℝ → ℝ}
    (hδA : HasModulusOfContinuity A δ_A) {F₁ F₂ : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)}
    (hF₁_iso : ∀ u, Isometry (F₁ u)) (hF₂_iso : ∀ u, Isometry (F₂ u))
    (hF₁U : ∀ u x, F₁ u x ∈ U) (hF₂W : ∀ u x, F₂ u x ∈ W)
    (hF₁_lip : ∀ u v, ‖F₁ u - F₁ v‖ ≤ l₁ * dist u v)
    (hF₂_lip : ∀ u v, ‖F₂ u - F₂ v‖ ≤ l₂ * dist u v)
    (hUW : ∀ u, ∀ z ∈ U, ∀ w ∈ W, ‖⟪w, A u z⟫_ℂ‖ ≤ η * ‖z‖ * ‖w‖) (t s : Set.Icc (0 : ℝ) 1)
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪F₂ t y, A t (F₁ t x)⟫_ℂ - ⟪F₂ s y, A s (F₁ s x)⟫_ℂ‖ ≤
      η * (l₁ + l₂) * dist t s + δ_A (dist t s) := by
  have hF₁x : ‖F₁ t x‖ = 1 := by rw [(hF₁_iso t).norm_map_of_map_zero (map_zero _), hx]
  have hF₂y : ‖F₂ s y‖ = 1 := by rw [(hF₂_iso s).norm_map_of_map_zero (map_zero _), hy]
  have hF₁_dx : ‖(F₁ t - F₁ s) x‖ ≤ l₁ * dist t s := by
    have h := (F₁ t - F₁ s).le_opNorm x; rw [hx, mul_one] at h; exact h.trans (hF₁_lip t s)
  have hF₂_dy : ‖(F₂ t - F₂ s) y‖ ≤ l₂ * dist t s := by
    have h := (F₂ t - F₂ s).le_opNorm y; rw [hy, mul_one] at h; exact h.trans (hF₂_lip t s)
  rw [show ⟪F₂ t y, A t (F₁ t x)⟫_ℂ - ⟪F₂ s y, A s (F₁ s x)⟫_ℂ =
      ⟪(F₂ t - F₂ s) y, A t (F₁ t x)⟫_ℂ + ⟪F₂ s y, (A t - A s) (F₁ t x)⟫_ℂ +
        ⟪F₂ s y, A s ((F₁ t - F₁ s) x)⟫_ℂ by
    simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]; ring]
  have hb1 : ‖⟪(F₂ t - F₂ s) y, A t (F₁ t x)⟫_ℂ‖ ≤ η * l₂ * dist t s := by
    have h := hUW t (F₁ t x) (hF₁U t x) ((F₂ t - F₂ s) y) (W.sub_mem (hF₂W t y) (hF₂W s y))
    rw [hF₁x, mul_one] at h; exact h.trans (by nlinarith)
  have hb2 := norm_inner_op_unit_le (A t - A s) (dist_eq_norm (A t) (A s) ▸ hδA.dist_le t s)
    hF₁x hF₂y
  have hb3 : ‖⟪F₂ s y, A s ((F₁ t - F₁ s) x)⟫_ℂ‖ ≤ η * l₁ * dist t s := by
    have h := hUW s ((F₁ t - F₁ s) x) (U.sub_mem (hF₁U t x) (hF₁U s x)) (F₂ s y) (hF₂W s y)
    rw [hF₂y, mul_one] at h; exact h.trans (by nlinarith)
  linarith [norm_add3_le ⟪(F₂ t - F₂ s) y, A t (F₁ t x)⟫_ℂ ⟪F₂ s y, (A t - A s) (F₁ t x)⟫_ℂ
    ⟪F₂ s y, A s ((F₁ t - F₁ s) x)⟫_ℂ,
    show η * l₂ * dist t s + η * l₁ * dist t s = η * (l₁ + l₂) * dist t s by ring]

private lemma isometry_and_dist_orth_comb {W₁ W₂ : X →L[ℂ] H} (hW₁ : Isometry W₁)
    (hW₂ : Isometry W₂) (horth : ∀ x, ⟪W₁ x, W₂ x⟫_ℂ = 0) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let W := ((Real.sqrt (1 - a) : ℝ) : ℂ) • W₁ + ((Real.sqrt a : ℝ) : ℂ) • W₂
    Isometry W ∧ ‖W - W₁‖ ≤ Real.sqrt (2 * a) := by
  set c₁ := Real.sqrt (1 - a); set c₂ := Real.sqrt a
  have hc₁_sq : c₁ ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha1)
  have hc₂_sq : c₂ ^ 2 = a := Real.sq_sqrt ha0
  have hpyth (α β : ℝ) (x : X) :
      ‖((α : ℝ) : ℂ) • W₁ x + ((β : ℝ) : ℂ) • W₂ x‖ ^ 2 = (α ^ 2 + β ^ 2) * ‖x‖ ^ 2 := by
    have ho : ⟪((α : ℝ) : ℂ) • W₁ x, ((β : ℝ) : ℂ) • W₂ x⟫_ℂ = 0 := by simp [horth x]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq, norm_smul,
      norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      hW₁.norm_map_of_map_zero (map_zero _), hW₂.norm_map_of_map_zero (map_zero _),
      mul_pow, mul_pow, sq_abs, sq_abs, add_mul]
  refine ⟨AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_,
    (_ - W₁).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_⟩
  · have hsq : ‖(((c₁ : ℝ) : ℂ) • W₁ + ((c₂ : ℝ) : ℂ) • W₂) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [add_apply, smul_apply, smul_apply, hpyth, hc₁_sq, hc₂_sq]; ring
    nlinarith [norm_nonneg ((((c₁ : ℝ) : ℂ) • W₁ + ((c₂ : ℝ) : ℂ) • W₂) x), norm_nonneg x]
  · have hsub : (((c₁ : ℝ) : ℂ) • W₁ + ((c₂ : ℝ) : ℂ) • W₂ - W₁) x =
        ((c₁ - 1 : ℝ) : ℂ) • W₁ x + ((c₂ : ℝ) : ℂ) • W₂ x := by
      rw [sub_apply, add_apply, smul_apply, smul_apply, Complex.ofReal_sub, sub_smul,
        Complex.ofReal_one, one_smul]; abel
    have hc₁_le : c₁ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hcoeff : (c₁ - 1) ^ 2 + c₂ ^ 2 ≤ 2 * a := by
      nlinarith [hc₁_sq, hc₂_sq, mul_nonneg (Real.sqrt_nonneg (1 - a)) (sub_nonneg.mpr hc₁_le)]
    have hsq : ‖(((c₁ : ℝ) : ℂ) • W₁ + ((c₂ : ℝ) : ℂ) • W₂ - W₁) x‖ ^ 2 ≤
        (Real.sqrt (2 * a) * ‖x‖) ^ 2 := by
      rw [hsub, hpyth, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two ha0)]
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖x‖)
    nlinarith [norm_nonneg ((((c₁ : ℝ) : ℂ) • W₁ + ((c₂ : ℝ) : ℂ) • W₂ - W₁) x),
      mul_nonneg (Real.sqrt_nonneg (2 * a)) (norm_nonneg x)]
private lemma hasLipBoundOn_smul_add {F₁ F₂ : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)} {c₁ c₂ l₁ l₂ : ℝ}
    (hc₁0 : 0 ≤ c₁) (hc₁1 : c₁ ≤ 1) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    (h₁ : HasLipBoundOn (fun s ↦ F₁ (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1) l₁)
    (h₂ : HasLipBoundOn (fun s ↦ F₂ (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1) l₂) :
    HasLipBoundOn (fun s ↦ (((c₁ : ℝ) : ℂ) • F₁ + ((c₂ : ℝ) : ℂ) • F₂)
      (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1) (max l₁ 0 + l₂) := by
  refine ⟨add_nonneg (le_max_right l₁ 0) h₂.nonneg, fun s hs t ht ↦ ?_⟩
  let u₁ := F₁ (Set.projIcc 0 1 zero_le_one t) - F₁ (Set.projIcc 0 1 zero_le_one s)
  let u₂ := F₂ (Set.projIcc 0 1 zero_le_one t) - F₂ (Set.projIcc 0 1 zero_le_one s)
  have heq : (((c₁ : ℝ) : ℂ) • F₁ + ((c₂ : ℝ) : ℂ) • F₂) (Set.projIcc 0 1 zero_le_one t) -
      (((c₁ : ℝ) : ℂ) • F₁ + ((c₂ : ℝ) : ℂ) • F₂) (Set.projIcc 0 1 zero_le_one s) =
      ((c₁ : ℝ) : ℂ) • u₁ + ((c₂ : ℝ) : ℂ) • u₂ := by
    change (((c₁ : ℝ) : ℂ) • F₁ _ + ((c₂ : ℝ) : ℂ) • F₂ _) -
      (((c₁ : ℝ) : ℂ) • F₁ _ + ((c₂ : ℝ) : ℂ) • F₂ _) = _; dsimp [u₁, u₂]; module
  rw [heq]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc₁0,
    Real.norm_of_nonneg hc₂0]
  have hv := (mul_le_mul_of_nonneg_left (h₁.norm_sub_le hs ht) hc₁0).trans
    (mul_le_mul_of_nonneg_right hc₁1 (mul_nonneg h₁.nonneg (abs_nonneg _)))
  have hr := (mul_le_mul_of_nonneg_left (h₂.norm_sub_le hs ht) hc₂0).trans
    (mul_le_mul_of_nonneg_right hc₂1 (mul_nonneg h₂.nonneg (abs_nonneg _)))
  linarith [mul_le_mul_of_nonneg_right (le_max_left l₁ 0) (abs_nonneg (t - s))]
end CrossTermHelpers

section RefinementProofs
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

private lemma exists_near_orthogonal_subspace_for_opRange
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (L Z : Submodule ℂ H) (hL : IsClosed (L : Set H))
    [FiniteDimensional ℂ (H ⧸ L)] [FiniteDimensional ℂ Z] {η : ℝ} (hη : 0 < η) :
    ∃ M : Submodule ℂ H, M ≤ L ∧ M ≤ Zᗮ ∧ IsClosed (M : Set H) ∧ FiniteDimensional ℂ (H ⧸ M) ∧
      (∀ t, ∀ z ∈ Z, ∀ m ∈ M, ‖⟪m, A t z⟫_ℂ‖ ≤ η * ‖z‖ * ‖m‖) ∧
      (∀ t, ∀ z ∈ Z, ∀ m ∈ M, ‖⟪z, A t m⟫_ℂ‖ ≤ η * ‖z‖ * ‖m‖) := by
  have : ProperSpace Z := FiniteDimensional.proper_rclike ℂ Z
  have : FiniteDimensional ℂ (H ⧸ Zᗮ) := finiteDimensional_quotient_orthogonal_subspace Z
  have : FiniteDimensional ℂ (H ⧸ (L ⊓ Zᗮ)) := finiteDimensional_quotient_inf
  have hS : IsCompact (Set.univ ×ˢ Metric.closedBall (0 : Z) 1 : Set (Set.Icc (0 : ℝ) 1 × Z)) :=
    isCompact_univ.prod (isCompact_closedBall (0 : Z) 1)
  let f₁ : Set.Icc (0 : ℝ) 1 × Z → H := fun p ↦ A p.1 (p.2 : H)
  let f₂ : Set.Icc (0 : ℝ) 1 × Z → H := fun p ↦ ContinuousLinearMap.adjoint (A p.1) (p.2 : H)
  have hf₁ : Continuous f₁ :=
    (A.continuous.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  have hf₂ : Continuous f₂ :=
    ((ContinuousLinearMap.adjoint.continuous.comp A.continuous).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨M, hM_le, hM_cl, hM_codim, hM_near⟩ := comp_near_orthogonal
    ((hS.image hf₁).union (hS.image hf₂)) (M := L ⊓ Zᗮ) (hL.inter Z.isClosed_orthogonal) hη
  refine ⟨M, hM_le.trans inf_le_left, hM_le.trans inf_le_right, hM_cl, hM_codim,
    fun t z hz m hm ↦ ?_, fun t z hz m hm ↦ ?_⟩
  · rw [← inner_conj_symm, RCLike.norm_conj]; exact norm_inner_le_of_unit_closedBall (A t)
      (fun u hu ↦ Or.inl ⟨(t, u), ⟨trivial, hu⟩, rfl⟩) hM_near hz hm
  · rw [← ContinuousLinearMap.adjoint_inner_left]; exact norm_inner_le_of_unit_closedBall _
      (fun u hu ↦ Or.inr ⟨(t, u), ⟨trivial, hu⟩, rfl⟩) hM_near hz hm
private lemma compression_orth_comb_inner (B : H →L[ℂ] H) (W₁ W₂ : X →L[ℂ] H) (c₁ c₂ : ℝ)
    (x y : X) : ⟪y, (B.compression (((c₁ : ℝ) : ℂ) • W₁ + ((c₂ : ℝ) : ℂ) • W₂)) x⟫_ℂ =
      ((c₁ ^ 2 : ℝ) : ℂ) * ⟪y, B.compression W₁ x⟫_ℂ +
        ((c₂ ^ 2 : ℝ) : ℂ) * ⟪y, B.compression W₂ x⟫_ℂ +
        ((c₁ * c₂ : ℝ) : ℂ) * ⟪W₂ y, B (W₁ x)⟫_ℂ + ((c₁ * c₂ : ℝ) : ℂ) * ⟪W₁ y, B (W₂ x)⟫_ℂ := by
  rw [B.inner_compression_apply, B.inner_compression_apply, B.inner_compression_apply]
  simp only [add_apply, smul_apply, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
private noncomputable def p4TildeTarget (θ ε : ℝ) (D compV : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) :
    C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) :=
  ((1 / (ε / θ) : ℝ) : ℂ) • D + (((ε / θ - 1) / (ε / θ) : ℝ) : ℂ) • compV
private lemma p4TildeTarget_apply (θ ε : ℝ) (D compV : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (t) :
    p4TildeTarget θ ε D compV t =
      ((1 / (ε / θ) : ℝ) : ℂ) • D t + (((ε / θ - 1) / (ε / θ) : ℝ) : ℂ) • compV t := rfl
private lemma p4_tilde_target_spec (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (D compV : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) {θ ε : ℝ} (hε : 0 < ε) (hεθ : ε < θ)
    (hW : ∀ t, Metric.closedBall (0 : ℂ) (‖D t‖ + θ) ⊆ (A t).essentialNumericalRange)
    (V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)) (hcompV : ∀ t, compV t = (A t).compression (V t))
    (hV_err : ∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) {δ_comp δ_D : ℝ → ℝ}
    (hδcomp : HasModulusOfContinuity (fun t ↦ (A t).compression (V t)) δ_comp)
    (hδD : HasModulusOfContinuity D δ_D) :
    (∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange) ∧
      (∀ t, ‖p4TildeTarget θ ε D compV t‖ <
        Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)) ∧
      HasModulusOfContinuity (p4TildeTarget θ ε D compV) (p4TildeModulus θ ε δ_comp δ_D) ∧
      (∀ t, ((1 - ε / θ : ℝ) : ℂ) • (A t).compression (V t) +
        ((ε / θ : ℝ) : ℂ) • p4TildeTarget θ ε D compV t = D t) := by
  have hθ : 0 < θ := hε.trans hεθ
  have hA_we := fun t ↦ closedBall_subset_essentialNumericalRange_imp
    (show 0 < ‖D t‖ + θ by positivity) (hW t)
  refine ⟨fun t ↦ (hA_we t).1, fun t ↦ ?_, ⟨isModulusOfContinuity_p4TildeModulus θ ε hδcomp.1
    hδD.1, fun t s ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [p4TildeTarget_apply, hcompV t]; set a : ℝ := ε / θ
    have ha_pos : 0 < a := div_pos hε hθ; have ha_lt : a < 1 := (div_lt_one hθ).mpr hεθ
    have hc1 : ((1 / a : ℝ) : ℂ) = 1 + (((1 - a) / a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]; congr 1; field_simp [ha_pos.ne']; ring
    have hc2 : (((a - 1) / a : ℝ) : ℂ) = -(((1 - a) / a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg]; congr 1; ring
    have hcp : 0 < (1 - a) / a := div_pos (sub_pos.mpr ha_lt) ha_pos
    have hbd : ‖((1 / a : ℝ) : ℂ) • D t + (((a - 1) / a : ℝ) : ℂ) • (A t).compression (V t)‖ ≤
        ‖D t‖ + ((1 - a) / a) * ε := by
      rw [show ((1 / a : ℝ) : ℂ) • D t + (((a - 1) / a : ℝ) : ℂ) • (A t).compression (V t) =
        D t + (((1 - a) / a : ℝ) : ℂ) • (D t - (A t).compression (V t)) by rw [hc1, hc2]; module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcp.le, norm_sub_rev]
      linarith [mul_le_mul_of_nonneg_left (hV_err t) hcp.le]
    have hmul : ((1 - a) / a) * ε = (1 - a) * θ := by dsimp [a]; field_simp [hθ.ne', hε.ne']
    linarith [hbd, hmul, (hA_we t).2, mul_pos ha_pos hθ]
  · rw [dist_eq_norm, p4TildeTarget_apply, p4TildeTarget_apply, hcompV t, hcompV s,
      p4TildeModulus_apply]; set a : ℝ := ε / θ
    have hsub : ∀ x₁ x₂ y₁ y₂ : X →L[ℂ] X,
        (((1 / a : ℝ) : ℂ) • x₁ + (((a - 1) / a : ℝ) : ℂ) • y₁) -
          (((1 / a : ℝ) : ℂ) • x₂ + (((a - 1) / a : ℝ) : ℂ) • y₂) =
        ((1 / a : ℝ) : ℂ) • (x₁ - x₂) + (((a - 1) / a : ℝ) : ℂ) • (y₁ - y₂) :=
      fun _ _ _ _ ↦ by module
    rw [hsub]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ← dist_eq_norm (D t), ← dist_eq_norm ((A t).compression (V t))]
    linarith [mul_le_mul_of_nonneg_left (hδD.dist_le t s) (abs_nonneg (1 / a)),
      mul_le_mul_of_nonneg_left (hδcomp.dist_le t s) (abs_nonneg ((a - 1) / a))]
  · rw [p4TildeTarget_apply, hcompV t]; set a : ℝ := ε / θ; have ha_pos : 0 < a := div_pos hε hθ
    have hs1 : (a : ℂ) * ((1 / a : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel ha_pos.ne', Complex.ofReal_one]
    have hs2 : (a : ℂ) * (((a - 1) / a : ℝ) : ℂ) = -((1 - a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ha_pos.ne', ← Complex.ofReal_neg]; congr 1; ring
    rw [smul_add, smul_smul, smul_smul, hs1, hs2]; module

/-- Iterative finite-dimensional compression refinement tracking arbitrary moduli of continuity
`δ_comp`, `δ_A`, and `δ_D`, with Lipschitz bound `p4LipBound` and modulus `p4CompModulus`. -/
theorem approx_finiteDim_compression_refine_of_modulus
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) {θ : ℝ}
    (hW : ∀ t, Metric.closedBall (0 : ℂ) (‖D t‖ + θ) ⊆ (A t).essentialNumericalRange) {ε : ℝ}
    (hε : 0 < ε) (hεθ : ε < θ) (L : Submodule ℂ H) (hL : IsClosed (L : Set H))
    [FiniteDimensional ℂ (H ⧸ L)] {l : ℝ} (V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H))
    (hV_iso : ∀ t, Isometry (V t))
    (hV_span : closedSpanOpRange V ≤ L ∧ FiniteDimensional ℂ (closedSpanOpRange V))
    (hV_lip : HasLipBoundOn (fun s ↦ V (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1) l)
    (hV_err : ∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) {δ_comp δ_A δ_D : ℝ → ℝ}
    (hδcomp : HasModulusOfContinuity (fun t ↦ (A t).compression (V t)) δ_comp)
    (hδA : HasModulusOfContinuity A δ_A) (hδD : HasModulusOfContinuity D δ_D) {ε' : ℝ}
    (hε' : 0 < ε') : ∃ V_tilde : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H), (∀ t, Isometry (V_tilde t)) ∧
      HasLipBoundOn (fun s ↦ V_tilde (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1)
        (p4LipBound θ ε ε' l δ_comp δ_A δ_D) ∧
      (closedSpanOpRange V_tilde ≤ L ∧ FiniteDimensional ℂ (closedSpanOpRange V_tilde)) ∧
      (∀ t, ‖(A t).compression (V_tilde t) - D t‖ ≤ ε') ∧
      (∀ t, ‖V_tilde t - V t‖ ≤ Real.sqrt (2 * ε / θ)) ∧
      HasModulusOfContinuity (fun t ↦ (A t).compression (V_tilde t))
        (p4CompModulus θ ε ε' l δ_comp δ_A δ_D) := by
  have hθ : 0 < θ := hε.trans hεθ; set a : ℝ := ε / θ
  have ha_pos : 0 < a := div_pos hε hθ; have ha_lt : a < 1 := (div_lt_one hθ).mpr hεθ
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  let Z : Submodule ℂ H := closedSpanOpRange V; have : FiniteDimensional ℂ Z := hV_span.2
  obtain ⟨M, hML, hMZ, hM_cl, hM_codim, hZM1, hZM2⟩ :=
    exists_near_orthogonal_subspace_for_opRange A L Z hL (half_pos hε')
  let compV : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) := ⟨_, hδcomp.continuous⟩
  let D_tilde := p4TildeTarget θ ε D compV
  obtain ⟨hA_int, hD_tilde_norm, hδD_tilde, halg⟩ :=
    p4_tilde_target_spec A D compV hε hεθ hW V (fun _ ↦ rfl) hV_err hδcomp hδD
  obtain ⟨R, hR_iso, hR_lip, ⟨hRM, hR_fin⟩, hR_err, hδR_comp⟩ :=
    approx_finiteDim_compression_lip_of_modulus A hA_int D_tilde hD_tilde_norm (half_pos hε') M
      hM_cl hδA hδD_tilde
  set c₁ : ℝ := Real.sqrt (1 - a); set c₂ : ℝ := Real.sqrt a
  have hc₁_nn : 0 ≤ c₁ := Real.sqrt_nonneg _; have hc₂_nn : 0 ≤ c₂ := Real.sqrt_nonneg _
  have hc₁_sq : c₁ ^ 2 = 1 - a := Real.sq_sqrt h1a_pos.le
  have hc₂_sq : c₂ ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hc₁_le : c₁ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hc₂_le : c₂ ≤ 1 := Real.sqrt_le_one.mpr ha_lt.le
  have hc₁₂_le : 2 * (c₁ * c₂) ≤ 1 := by nlinarith [sq_nonneg (c₁ - c₂), hc₁_sq, hc₂_sq]
  let V_tilde : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) := ((c₁ : ℝ) : ℂ) • V + ((c₂ : ℝ) : ℂ) • R
  have hVt_apply : ∀ t, V_tilde t = ((c₁ : ℝ) : ℂ) • V t + ((c₂ : ℝ) : ℂ) • R t := fun _ ↦ rfl
  have hVR_orth : ∀ t x y, ⟪V t x, R t y⟫_ℂ = 0 := fun t x y ↦
    (Submodule.mem_orthogonal Z (R t y)).mp (hMZ (hRM (apply_mem_closedSpanOpRange R t y)))
      (V t x) (apply_mem_closedSpanOpRange V t x)
  have hVt_iso_dist : ∀ t, Isometry (V_tilde t) ∧ ‖V_tilde t - V t‖ ≤ Real.sqrt (2 * ε / θ) :=
    fun t ↦ by rw [show 2 * ε / θ = 2 * a by simp only [a]; ring]; exact
      isometry_and_dist_orth_comb (hV_iso t) (hR_iso t) (fun x ↦ hVR_orth t x x) ha_pos.le ha_lt.le
  have hVt_span : closedSpanOpRange V_tilde ≤ L ∧
      FiniteDimensional ℂ (closedSpanOpRange V_tilde) := by
    let F : Submodule ℂ H := Z ⊔ closedSpanOpRange R
    have : FiniteDimensional ℂ (closedSpanOpRange R) := hR_fin
    have : FiniteDimensional ℂ F := Submodule.finiteDimensional_sup Z (closedSpanOpRange R)
    refine ⟨(closedSpanOpRange_le_iff V_tilde hL).mpr fun t x ↦ ?_,
      finiteDimensional_closedSpanOpRange_of_le V_tilde
        ((closedSpanOpRange_le_iff V_tilde F.isClosed_of_finiteDimensional).mpr fun t x ↦ ?_)⟩ <;>
      rw [hVt_apply, add_apply, smul_apply, smul_apply]
    · exact L.add_mem (L.smul_mem _ (hV_span.1 (apply_mem_closedSpanOpRange V t x)))
        (L.smul_mem _ (hML (hRM (apply_mem_closedSpanOpRange R t x))))
    · exact F.add_mem (F.smul_mem _ (Submodule.mem_sup_left (apply_mem_closedSpanOpRange V t x)))
        (F.smul_mem _ (Submodule.mem_sup_right (apply_mem_closedSpanOpRange R t x)))
  have hVt_err : ∀ t, ‖(A t).compression (V_tilde t) - D t‖ ≤ ε' := fun t ↦ by
    refine opNorm_le_of_unit_inner_le _ hε'.le fun x y hx hy ↦ ?_
    rw [sub_apply, inner_sub_right, hVt_apply,
      compression_orth_comb_inner (A t) (V t) (R t) c₁ c₂ x y, hc₁_sq, hc₂_sq]
    have hrearr : ∀ p q r s d : ℂ, (p + q + r + s) - d = (p + q - d) + r + s :=
      fun _ _ _ _ _ ↦ by ring
    have hmain_eq : (((1 - a : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ +
          (a : ℂ) * ⟪y, (A t).compression (R t) x⟫_ℂ) - ⟪y, D t x⟫_ℂ =
        (a : ℂ) * ⟪y, ((A t).compression (R t) - D_tilde t) x⟫_ℂ := by
      rw [← halg t]; simp only [add_apply, sub_apply, smul_apply, inner_add_right, inner_sub_right,
        inner_smul_right]; ring
    rw [hrearr, hmain_eq]
    have hb0 : ‖(a : ℂ) * ⟪y, ((A t).compression (R t) - D_tilde t) x⟫_ℂ‖ ≤ ε' / 2 :=
      (norm_ofReal_mul_le ha_pos.le (norm_inner_op_unit_le _ (hR_err t) hx hy)).trans (by nlinarith)
    have hcr1 := hZM1 t (V t x) (apply_mem_closedSpanOpRange V t x) (R t y)
      (hRM (apply_mem_closedSpanOpRange R t y))
    have hcr2 := hZM2 t (V t y) (apply_mem_closedSpanOpRange V t y) (R t x)
      (hRM (apply_mem_closedSpanOpRange R t x))
    rw [(hV_iso t).norm_map_of_map_zero (map_zero _), hx,
      (hR_iso t).norm_map_of_map_zero (map_zero _), hy, mul_one, mul_one] at hcr1
    rw [(hV_iso t).norm_map_of_map_zero (map_zero _), hy,
      (hR_iso t).norm_map_of_map_zero (map_zero _), hx, mul_one, mul_one] at hcr2
    nlinarith [norm_add3_le ((a : ℂ) * ⟪y, ((A t).compression (R t) - D_tilde t) x⟫_ℂ)
      (((c₁ * c₂ : ℝ) : ℂ) * ⟪R t y, A t (V t x)⟫_ℂ) (((c₁ * c₂ : ℝ) : ℂ) * ⟪V t y, A t (R t x)⟫_ℂ),
      norm_ofReal_mul_le (mul_nonneg hc₁_nn hc₂_nn) hcr1,
      norm_ofReal_mul_le (mul_nonneg hc₁_nn hc₂_nn) hcr2]
  refine ⟨V_tilde, fun t ↦ (hVt_iso_dist t).1,
    hasLipBoundOn_smul_add hc₁_nn hc₁_le hc₂_nn hc₂_le hV_lip hR_lip, hVt_span, hVt_err,
    fun t ↦ (hVt_iso_dist t).2,
    isModulusOfContinuity_p4CompModulus θ ε ε' l hδcomp.1 hδA.1 hδD.1, fun t s ↦ ?_⟩
  rw [dist_eq_norm]; dsimp only
  refine opNorm_le_of_unit_inner_le _
    ((isModulusOfContinuity_p4CompModulus θ ε ε' l hδcomp.1 hδA.1 hδD.1).nonneg dist_nonneg)
    fun x y hx hy ↦ ?_
  rw [sub_apply, inner_sub_right, hVt_apply t, hVt_apply s,
    compression_orth_comb_inner (A t) (V t) (R t) c₁ c₂ x y,
    compression_orth_comb_inner (A s) (V s) (R s) c₁ c₂ x y, hc₁_sq, hc₂_sq]
  let term₁ := ((1 - a : ℝ) : ℂ) * ⟪y, ((A t).compression (V t) - (A s).compression (V s)) x⟫_ℂ
  let term₂ := (a : ℂ) * ⟪y, ((A t).compression (R t) - (A s).compression (R s)) x⟫_ℂ
  let term₃ := ((c₁ * c₂ : ℝ) : ℂ) * (⟪R t y, A t (V t x)⟫_ℂ - ⟪R s y, A s (V s x)⟫_ℂ)
  let term₄ := ((c₁ * c₂ : ℝ) : ℂ) * (⟪V t y, A t (R t x)⟫_ℂ - ⟪V s y, A s (R s x)⟫_ℂ)
  have hdiff4 : ∀ u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℂ,
      (u₁ + u₂ + u₃ + u₄) - (v₁ + v₂ + v₃ + v₄) = (u₁ - v₁) + (u₂ - v₂) + (u₃ - v₃) + (u₄ - v₄) :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hdiff4]; simp only [← mul_sub, ← inner_sub_right, ← sub_apply]
  change ‖term₁ + term₂ + term₃ + term₄‖ ≤ _
  have hb1 : ‖term₁‖ ≤ δ_comp (dist t s) := (norm_ofReal_mul_le h1a_pos.le
    (norm_inner_op_unit_le _ (dist_eq_norm ((A t).compression (V t)) ((A s).compression (V s)) ▸
      hδcomp.dist_le t s) hx hy)).trans
        (by nlinarith [hδcomp.1.nonneg (dist_nonneg (x := t) (y := s))])
  have hb2 : ‖term₂‖ ≤ l2CompModulus (ε' / 2) δ_A (p4TildeModulus θ ε δ_comp δ_D) (dist t s) :=
    (norm_ofReal_mul_le ha_pos.le (norm_inner_op_unit_le _ (dist_eq_norm ((A t).compression (R t))
      ((A s).compression (R s)) ▸ hδR_comp.dist_le t s) hx hy)).trans
      (by nlinarith [hδR_comp.1.nonneg (dist_nonneg (x := t) (y := s))])
  have hV_lip' : ∀ u v, ‖V u - V v‖ ≤ max l 0 * dist u v := fun u v ↦
    (norm_sub_le_of_hasLipBoundOn_projIcc hV_lip u v).trans
      (mul_le_mul_of_nonneg_right (le_max_left l 0) dist_nonneg)
  have hcr1 := norm_single_cross_diff_le A (half_pos hε').le hδA hV_iso hR_iso
    (apply_mem_closedSpanOpRange V) (fun u w ↦ hRM (apply_mem_closedSpanOpRange R u w))
    hV_lip' (norm_sub_le_of_hasLipBoundOn_projIcc hR_lip) hZM1 t s hx hy
  have hcr2 := norm_single_cross_diff_le A (half_pos hε').le hδA hR_iso hV_iso
    (fun u w ↦ hRM (apply_mem_closedSpanOpRange R u w)) (apply_mem_closedSpanOpRange V)
    (norm_sub_le_of_hasLipBoundOn_projIcc hR_lip) hV_lip'
    (fun u m hm z hz ↦ by rw [mul_right_comm]; exact hZM2 u z hz m hm) t s hx hy
  rw [add_comm (l2LipBound _ _ _) (max l 0)] at hcr2
  have hb3 := norm_ofReal_mul_le (mul_nonneg hc₁_nn hc₂_nn) hcr1
  have hb4 := norm_ofReal_mul_le (mul_nonneg hc₁_nn hc₂_nn) hcr2
  rw [← p4LipBound_def] at hb3 hb4; rw [p4CompModulus_apply, max_eq_left (half_pos hε').le]
  have hcr_nn : 0 ≤ (ε' / 2) * p4LipBound θ ε ε' l δ_comp δ_A δ_D * dist t s + δ_A (dist t s) := by
    have := p4LipBound_pos θ ε ε' l δ_comp δ_A δ_D
    have := hδA.1.nonneg (dist_nonneg (x := t) (y := s)); positivity
  nlinarith [norm_add4_le term₁ term₂ term₃ term₄]

/-- Iterative refinement of an approximate finite-dimensional isometric compression within
`√(2 ε / θ)` achieving arbitrary compression tolerance `ε' > 0`. -/
theorem approx_finiteDim_compression_refine
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) {θ : ℝ}
    (hW : ∀ t, Metric.closedBall (0 : ℂ) (‖D t‖ + θ) ⊆ (A t).essentialNumericalRange)
    {ε : ℝ} (hε : 0 < ε) (hεθ : ε < θ) (L : Submodule ℂ H) (hL : IsClosed (L : Set H))
    [FiniteDimensional ℂ (H ⧸ L)] {l : ℝ} (V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H))
    (hV_iso : ∀ t, Isometry (V t))
    (hV_span : closedSpanOpRange V ≤ L ∧ FiniteDimensional ℂ (closedSpanOpRange V))
    (hV_lip : HasLipBoundOn (fun s ↦ V (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1) l)
    (hV_err : ∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ l_tilde > 0, ∃ V_tilde : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H), (∀ t, Isometry (V_tilde t)) ∧
      (closedSpanOpRange V_tilde ≤ L ∧ FiniteDimensional ℂ (closedSpanOpRange V_tilde)) ∧
      HasLipBoundOn (fun s ↦ V_tilde (Set.projIcc 0 1 zero_le_one s)) (Set.Icc 0 1) l_tilde ∧
      (∀ t, ‖(A t).compression (V_tilde t) - D t‖ ≤ ε') ∧
      (∀ t, ‖V_tilde t - V t‖ ≤ Real.sqrt (2 * ε / θ)) := by
  have hcomp_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (A t).compression (V t)) := by
    simp_rw [ContinuousLinearMap.compression_def]
    exact (ContinuousLinearMap.adjoint.continuous.comp V.continuous).clm_comp
      (A.continuous.clm_comp V.continuous)
  let compMap : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) := ⟨fun t ↦ (A t).compression (V t), hcomp_cont⟩
  obtain ⟨V_tilde, h1, h2, h3, h4, h5, -⟩ := approx_finiteDim_compression_refine_of_modulus A D hW
    hε hεθ L hL V hV_iso hV_span hV_lip hV_err (hasModulusOfContinuity_modulusOfContinuity compMap)
    (hasModulusOfContinuity_modulusOfContinuity A)
    (hasModulusOfContinuity_modulusOfContinuity D) hε'
  exact ⟨_, p4LipBound_pos θ ε ε' l compMap.modulusOfContinuity A.modulusOfContinuity
    D.modulusOfContinuity, V_tilde, h1, h3, h2, h4, h5⟩
end RefinementProofs

/-- Coupled stagewise Lipschitz bound and operator-norm-free compression modulus pair in the dyadic
finite-dimensional compression iteration, depending only on `(θ, δ_A, δ_D, n)`. -/
noncomputable def t5BoundsPair (θ : ℝ) (δ_A δ_D : ℝ → ℝ) : ℕ → ℝ × (ℝ → ℝ)
  | 0 => (l2LipBound (θ / 2) δ_A δ_D, l2CompModulus (θ / 2) δ_A δ_D)
  | n + 1 => let prev := t5BoundsPair θ δ_A δ_D n
    (p4LipBound θ (θ / 2 ^ (n + 1)) (θ / 2 ^ (n + 2)) prev.1 prev.2 δ_A δ_D,
      p4CompModulus θ (θ / 2 ^ (n + 1)) (θ / 2 ^ (n + 2)) prev.1 prev.2 δ_A δ_D)

/-- Sequence of stagewise Lipschitz bounds in the dyadic compression iteration. -/
noncomputable def t5LipSeq (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) : ℝ := (t5BoundsPair θ δ_A δ_D n).1
/-- Sequence of stagewise operator-norm-free compression moduli in the dyadic iteration. -/
noncomputable def t5CompModSeq (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (t5BoundsPair θ δ_A δ_D n).2
@[simp] theorem t5LipSeq_zero (θ : ℝ) (δ_A δ_D : ℝ → ℝ) :
    t5LipSeq θ δ_A δ_D 0 = l2LipBound (θ / 2) δ_A δ_D := rfl
@[simp] theorem t5LipSeq_succ (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) :
    t5LipSeq θ δ_A δ_D (n + 1) = p4LipBound θ (θ / 2 ^ (n + 1)) (θ / 2 ^ (n + 2))
      (t5LipSeq θ δ_A δ_D n) (t5CompModSeq θ δ_A δ_D n) δ_A δ_D := rfl
@[simp] theorem t5CompModSeq_zero (θ : ℝ) (δ_A δ_D : ℝ → ℝ) :
    t5CompModSeq θ δ_A δ_D 0 = l2CompModulus (θ / 2) δ_A δ_D := rfl
@[simp] theorem t5CompModSeq_succ (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) :
    t5CompModSeq θ δ_A δ_D (n + 1) = p4CompModulus θ (θ / 2 ^ (n + 1)) (θ / 2 ^ (n + 2))
      (t5LipSeq θ δ_A δ_D n) (t5CompModSeq θ δ_A δ_D n) δ_A δ_D := rfl

/-- Every term `t5LipSeq θ δ_A δ_D n` is strictly positive. -/
theorem t5LipSeq_pos (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) : 0 < t5LipSeq θ δ_A δ_D n :=
  Nat.casesOn n (l2LipBound_pos (θ / 2) δ_A δ_D) fun _ ↦ p4LipBound_pos _ _ _ _ _ _ _

/-- Every term `t5CompModSeq θ δ_A δ_D n` is a modulus of continuity when `δ_A` and `δ_D` are. -/
theorem isModulusOfContinuity_t5CompModSeq (θ : ℝ) {δ_A δ_D : ℝ → ℝ}
    (hδA : IsModulusOfContinuity δ_A) (hδD : IsModulusOfContinuity δ_D) (n : ℕ) :
    IsModulusOfContinuity (t5CompModSeq θ δ_A δ_D n) :=
  Nat.rec (isModulusOfContinuity_l2CompModulus (θ / 2) hδA hδD)
    (fun _ ih ↦ isModulusOfContinuity_p4CompModulus _ _ _ _ ih hδA hδD) n

/-- Uniform modulus of continuity for the exact finite-dimensional isometric compression `V`. -/
noncomputable def t5Modulus (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (s : ℝ) : ℝ := if s ≤ 0 then 0
  else ⨅ n : ℕ, (2 * ((1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2)) + t5LipSeq θ δ_A δ_D n * s)
theorem t5Modulus_of_nonpos (θ : ℝ) (δ_A δ_D : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    t5Modulus θ δ_A δ_D s = 0 := by simp [t5Modulus, hs]
theorem t5Modulus_of_pos (θ : ℝ) (δ_A δ_D : ℝ → ℝ) {s : ℝ} (hs : 0 < s) : t5Modulus θ δ_A δ_D s =
    ⨅ n : ℕ, (2 * ((1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2)) + t5LipSeq θ δ_A δ_D n * s) := by
  simp [t5Modulus, not_le.mpr hs]
private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr
  (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)

/-- `t5Modulus θ δ_A δ_D` is a modulus of continuity for all `(θ, δ_A, δ_D)`. -/
theorem isModulusOfContinuity_t5Modulus (θ : ℝ) (δ_A δ_D : ℝ → ℝ) :
    IsModulusOfContinuity (t5Modulus θ δ_A δ_D) := by
  let q : ℝ := 1 / Real.sqrt 2; have hq_nn : 0 ≤ q := (by positivity)
  have hq_lt : q < 1 := inv_sqrt_two_lt_one; have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let branch (n : ℕ) (s : ℝ) : ℝ := 2 * (q ^ n / (1 - q)) + t5LipSeq θ δ_A δ_D n * s
  have hbranch_nn : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → 0 ≤ branch n s := fun n {s} hs ↦ by
    dsimp only [branch]; have := t5LipSeq_pos θ δ_A δ_D n; positivity
  have hbdd : ∀ {s : ℝ}, 0 ≤ s → BddBelow (Set.range fun n : ℕ ↦ branch n s) := fun {s} hs ↦
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hbranch_nn n hs⟩
  have hnonneg : ∀ s ≥ 0, 0 ≤ t5Modulus θ δ_A δ_D s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [t5Modulus_of_nonpos _ _ _ le_rfl]
    · rw [t5Modulus_of_pos _ _ _ hs_pos]; exact Real.iInf_nonneg fun n ↦ hbranch_nn n hs
  refine ⟨hnonneg, fun s₁ hs₁ s₂ hs₂ hle ↦ ?_, t5Modulus_of_nonpos _ _ _ le_rfl, ?_⟩
  · rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
    · rw [t5Modulus_of_nonpos _ _ _ le_rfl]; exact hnonneg s₂ hs₂
    · rw [t5Modulus_of_pos _ _ _ hs₁_pos, t5Modulus_of_pos _ _ _ (hs₁_pos.trans_le hle)]
      refine le_ciInf fun n ↦ (ciInf_le (hbdd hs₁) n).trans ?_
      dsimp only [branch]; linarith [mul_le_mul_of_nonneg_left hle (t5LipSeq_pos θ δ_A δ_D n).le]
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ 2 * (q ^ n / (1 - q))) Filter.atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
      simpa using (hp.div_const (1 - q)).const_mul 2
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hgeom (η / 2) (half_pos hη)
    have htail_lt : 2 * (q ^ n₀ / (1 - q)) < η / 2 := by
      have hd := hn₀ n₀ le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hl_pos : 0 < t5LipSeq θ δ_A δ_D n₀ := t5LipSeq_pos θ δ_A δ_D n₀
    refine ⟨(η / 2) / t5LipSeq θ δ_A δ_D n₀, div_pos (half_pos hη) hl_pos, fun s hs_m hs_d ↦ ?_⟩
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs_m
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_d
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg s hs_pos.le), t5Modulus_of_pos _ _ _ hs_pos]
    have hle_branch : (⨅ n : ℕ, branch n s) ≤ branch n₀ s := ciInf_le (hbdd hs_pos.le) n₀
    have hmul_lt : t5LipSeq θ δ_A δ_D n₀ * s < η / 2 := by
      have hm := mul_lt_mul_of_pos_left hs_d hl_pos; rwa [mul_div_cancel₀ _ hl_pos.ne'] at hm
    change (⨅ n : ℕ, branch n s) < η; dsimp only [branch] at hle_branch; linarith
section ExactCompressionProofs
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
private def IsT5Stage (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X))
    (θ : ℝ) (L : Submodule ℂ H) (δ_A δ_D : ℝ → ℝ) (n : ℕ) (V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)) :
    Prop := (∀ t, Isometry (V t)) ∧ HasLipBoundOn (fun s ↦ V (Set.projIcc 0 1 zero_le_one s))
      (Set.Icc 0 1) (t5LipSeq θ δ_A δ_D n) ∧
    (closedSpanOpRange V ≤ L ∧ FiniteDimensional ℂ (closedSpanOpRange V)) ∧
    (∀ t, ‖(A t).compression (V t) - D t‖ ≤ θ / 2 ^ (n + 1)) ∧
    HasModulusOfContinuity (fun t ↦ (A t).compression (V t)) (t5CompModSeq θ δ_A δ_D n)
private lemma sqrt_half_pow (n : ℕ) : Real.sqrt ((1 / 2 : ℝ) ^ n) = (1 / Real.sqrt 2) ^ n := by
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
  conv_rhs => rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, one_pow, Real.sq_sqrt zero_le_two]
/-- Exact finite-dimensional continuous isometric compression theorem tracking arbitrary moduli of
continuity `δ_A` and `δ_D`, with modulus `t5Modulus θ δ_A δ_D`. -/
theorem finiteDim_continuous_compression_of_modulus
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) {θ : ℝ}
    (hθ : 0 < θ) (hW : ∀ t, Metric.closedBall (0 : ℂ) (‖D t‖ + θ) ⊆ (A t).essentialNumericalRange)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    {δ_A δ_D : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A) (hδD : HasModulusOfContinuity D δ_D) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H), (∀ t, Isometry (V t)) ∧ closedSpanOpRange V ≤ L ∧
      HasModulusOfContinuity V (t5Modulus θ δ_A δ_D) ∧ (∀ t, (A t).compression (V t) = D t) := by
  have : ProperSpace X := FiniteDimensional.proper_rclike ℂ X
  have hA_we := fun t ↦ closedBall_subset_essentialNumericalRange_imp
    (show 0 < ‖D t‖ + θ by positivity) (hW t)
  have hbase_ex : ∃ V₀, IsT5Stage A D θ L δ_A δ_D 0 V₀ := by
    obtain ⟨V₀, h1, h2, h3, h4, h5⟩ := approx_finiteDim_compression_lip_of_modulus A
      (fun t ↦ (hA_we t).1) D (fun t ↦ by linarith [(hA_we t).2]) (half_pos hθ) L hL hδA hδD
    exact ⟨V₀, h1, h2, h3, fun t ↦ by simpa using h4 t, h5⟩
  let baseStage : { V // IsT5Stage A D θ L δ_A δ_D 0 V } := ⟨_, Classical.choose_spec hbase_ex⟩
  have hstep_ex : ∀ (n : ℕ) (prev : { V // IsT5Stage A D θ L δ_A δ_D n V }),
      ∃ V', IsT5Stage A D θ L δ_A δ_D (n + 1) V' ∧
        ∀ t, ‖V' t - prev.1 t‖ ≤ (1 / Real.sqrt 2) ^ n := fun n prev ↦ by
    have hεn_lt := div_lt_self hθ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero n))
    obtain ⟨V', h1, h2, h3, h4, h5, h6⟩ := approx_finiteDim_compression_refine_of_modulus A D hW
      (by positivity) hεn_lt L hL prev.1 prev.2.1 prev.2.2.2.1 prev.2.2.1 prev.2.2.2.2.1
      prev.2.2.2.2.2 hδA hδD (by positivity : 0 < θ / 2 ^ (n + 2))
    have hrad_eq : Real.sqrt (2 * (θ / 2 ^ (n + 1)) / θ) = (1 / Real.sqrt 2) ^ n := by
      rw [show 2 * (θ / 2 ^ (n + 1)) / θ = (1 / 2 : ℝ) ^ n by
        rw [pow_succ', one_div_pow]; field_simp [hθ.ne'], sqrt_half_pow]
    exact ⟨V', ⟨h1, h2, h3, h4, h6⟩, fun t ↦ hrad_eq ▸ h5 t⟩
  let nextStage (n : ℕ) (prev : { V // IsT5Stage A D θ L δ_A δ_D n V }) :
      { nxt : { V // IsT5Stage A D θ L δ_A δ_D (n + 1) V } //
        ∀ t, ‖nxt.1 t - prev.1 t‖ ≤ (1 / Real.sqrt 2) ^ n } :=
    ⟨⟨_, (Classical.choose_spec (hstep_ex n prev)).1⟩, (Classical.choose_spec (hstep_ex n prev)).2⟩
  let stage : (n : ℕ) → { V // IsT5Stage A D θ L δ_A δ_D n V } := fun n ↦
    Nat.rec baseStage (fun k prev ↦ (nextStage k prev).1) n
  let V_seq : ℕ → C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) := fun n ↦ (stage n).1
  let q : ℝ := 1 / Real.sqrt 2; have hq_nn : 0 ≤ q := (by positivity)
  have hq_lt : q < 1 := inv_sqrt_two_lt_one
  have hdist_step : ∀ n : ℕ, dist (V_seq n) (V_seq (n + 1)) ≤ 1 * q ^ n := fun n ↦ by
    rw [one_mul, dist_comm, dist_eq_norm]
    exact (ContinuousMap.norm_le _ (pow_nonneg hq_nn n)).mpr fun t ↦ (nextStage n (stage n)).2 t
  obtain ⟨V, hV_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q 1 hq_lt hdist_step)
  have hV_tail : ∀ n : ℕ, dist (V_seq n) V ≤ q ^ n / (1 - q) := fun n ↦ by
    simpa only [one_mul] using dist_le_of_le_geometric_of_tendsto q 1 hq_lt hdist_step hV_lim n
  have hV_pt_lim : ∀ t, Filter.Tendsto (fun n ↦ V_seq n t) Filter.atTop (nhds (V t)) := fun t ↦
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ ContinuousMap.dist_apply_le_dist t) (tendsto_iff_dist_tendsto_zero.mp hV_lim))
  have hV_vec_lim : ∀ t x, Filter.Tendsto (fun n ↦ V_seq n t x) Filter.atTop (nhds (V t x)) :=
    fun t x ↦ (((ContinuousLinearMap.apply ℂ H x).continuous).tendsto (V t)).comp (hV_pt_lim t)
  have hV_iso : ∀ t, Isometry (V t) := fun t ↦ AddMonoidHomClass.isometry_of_norm (V t) fun x ↦ by
    have hnorm_lim : Filter.Tendsto (fun n ↦ ‖V_seq n t x‖) Filter.atTop (nhds ‖V t x‖) :=
      (continuous_norm.tendsto _).comp (hV_vec_lim t x)
    have hconst : (fun n ↦ ‖V_seq n t x‖) = fun _ ↦ ‖x‖ := funext fun n ↦
      ((stage n).2.1 t).norm_map_of_map_zero (map_zero _) x
    rw [hconst] at hnorm_lim; exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  have hV_span : closedSpanOpRange V ≤ L := (closedSpanOpRange_le_iff V hL).mpr fun t x ↦
    hL.mem_of_tendsto (hV_vec_lim t x) (Filter.Eventually.of_forall fun n ↦
      (stage n).2.2.2.1.1 (apply_mem_closedSpanOpRange (V_seq n) t x))
  have hV_comp : ∀ t, (A t).compression (V t) = D t := fun t ↦ by
    have hcont_comp : Continuous (fun W : X →L[ℂ] H ↦ (A t).compression W) := by
      simp_rw [ContinuousLinearMap.compression_def]
      exact ContinuousLinearMap.adjoint.continuous.clm_comp
        (continuous_const.clm_comp continuous_id)
    have hlim2 : Filter.Tendsto (fun n ↦ (A t).compression (V_seq n t)) Filter.atTop
        (nhds (D t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (stage n).2.2.2.2.1 t) ?_
      have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (θ / 2)
      rw [mul_zero] at hmul; exact hmul.congr fun n ↦ by rw [pow_succ', one_div_pow]; ring
    exact tendsto_nhds_unique ((hcont_comp.tendsto (V t)).comp (hV_pt_lim t)) hlim2
  refine ⟨V, hV_iso, hV_span, ⟨isModulusOfContinuity_t5Modulus θ δ_A δ_D, fun t₁ t₂ ↦ ?_⟩, hV_comp⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := t₁) (y := t₂)) with hd0 | hd_pos
  · rcases dist_eq_zero.mp hd0.symm with rfl; simp [t5Modulus_of_nonpos _ _ _ le_rfl]
  · rw [t5Modulus_of_pos _ _ _ hd_pos]; refine le_ciInf fun n ↦ ?_
    have hd1 : dist (V t₁) (V_seq n t₁) ≤ q ^ n / (1 - q) := by
      rw [dist_comm]; exact (ContinuousMap.dist_apply_le_dist t₁).trans (hV_tail n)
    have hd2 := (ContinuousMap.dist_apply_le_dist t₂).trans (hV_tail n)
    have hd_mid : dist (V_seq n t₁) (V_seq n t₂) ≤ t5LipSeq θ δ_A δ_D n * dist t₁ t₂ :=
      dist_eq_norm (V_seq n t₁) (V_seq n t₂) ▸
        norm_sub_le_of_hasLipBoundOn_projIcc (stage n).2.2.1 t₁ t₂
    linarith [dist_triangle4 (V t₁) (V_seq n t₁) (V_seq n t₂) (V t₂)]
/-- Exact continuous finite-dimensional isometric compression theorem on `[0, 1]` with uniform
modulus of continuity `t5Modulus θ A.modulusOfContinuity D.modulusOfContinuity`. -/
theorem finiteDim_continuous_compression
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) {θ : ℝ}
    (hθ : 0 < θ) (hW : ∀ t, Metric.closedBall (0 : ℂ) (‖D t‖ + θ) ⊆ (A t).essentialNumericalRange)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H), (∀ t, Isometry (V t)) ∧ closedSpanOpRange V ≤ L ∧
      HasModulusOfContinuity V (t5Modulus θ A.modulusOfContinuity D.modulusOfContinuity) ∧
      (∀ t, (A t).compression (V t) = D t) :=
  finiteDim_continuous_compression_of_modulus A D hθ hW L hL
    (hasModulusOfContinuity_modulusOfContinuity A) (hasModulusOfContinuity_modulusOfContinuity D)
end ExactCompressionProofs
private lemma closedBall_half_subset_quadCycleL2_essentialNumericalRange :
    Metric.closedBall (0 : ℂ) (1 / 2) ⊆
      ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
  have horth : Orthonormal ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left]
    simp only [lp.single_apply, Pi.single_apply]; split_ifs with h
    · subst h; simp
    · simp
  have hmem : ∀ r : ℕ, ContinuousLinearMap.quadWeight r ∈
      ContinuousLinearMap.quadCycleL2.essentialNumericalRange := fun r ↦ by
    let u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 (4 * k + r) (1 : ℂ)
    refine ⟨u, horth.comp (fun k ↦ 4 * k + r) fun a b (hab : 4 * a + r = 4 * b + r) ↦ by omega, ?_⟩
    have hval : ∀ k, ⟪u k, ContinuousLinearMap.quadCycleL2 (u k)⟫_ℂ =
        ContinuousLinearMap.quadWeight r := fun k ↦ by
      simp only [u, lp.inner_single_left, ContinuousLinearMap.quadCycleL2_apply_coord,
        lp.single_apply_self, mul_one]; rw [RCLike.inner_apply, map_one, mul_one,
          ContinuousLinearMap.quadWeight_def, ContinuousLinearMap.quadWeight_def,
          show (4 * k + r) % 4 = r % 4 by omega]
    simp_rw [hval]; exact tendsto_const_nhds
  have hconv := ContinuousLinearMap.convex_essentialNumericalRange ContinuousLinearMap.quadCycleL2
  have hseg : ∀ (w : ℂ), w ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange →
      -w ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange → ∀ r : ℝ, |r| ≤ 1 / 2 →
      ((2 * r : ℝ) : ℂ) * w ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange :=
    fun w hw1 hw2 r hr ↦ by
      convert hconv hw1 hw2 (show 0 ≤ (1 + 2 * r) / 2 by linarith [(abs_le.mp hr).1])
        (show 0 ≤ (1 - 2 * r) / 2 by linarith [(abs_le.mp hr).2]) (by ring) using 1
      simp only [Complex.real_smul]; push_cast; ring
  intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hpt1 := hseg 1 (by simpa [ContinuousLinearMap.quadWeight_def] using hmem 0)
    (by simpa [ContinuousLinearMap.quadWeight_def] using hmem 1) z.re
    ((Complex.abs_re_le_norm z).trans hz)
  have hpt2 := hseg Complex.I (by simpa [ContinuousLinearMap.quadWeight_def] using hmem 2)
    (by simpa [ContinuousLinearMap.quadWeight_def] using hmem 3) z.im
    ((Complex.abs_im_le_norm z).trans hz)
  convert hconv hpt1 hpt2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) using 1; apply Complex.ext <;> simp [Complex.real_smul]
/-- Intended-domain non-vacuity witness for `finiteDim_continuous_compression` on
`lp (fun _ : ℕ ↦ ℂ) 2` and `EuclideanSpace ℂ (Fin 2)`: `(4 : ℂ) • ContinuousLinearMap.quadCycleL2`
admits a non-constant continuous isometric compression realizing `t ↦ (t : ℂ) • 1`. -/
theorem finiteDim_continuous_compression_quadCycleL2_witness :
    let A : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
      ContinuousMap.const _ ((4 : ℂ) • ContinuousLinearMap.quadCycleL2)
    let D : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      ⟨fun t ↦ ((t : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        (Complex.ofRealCLM.continuous.comp continuous_subtype_val).smul continuous_const⟩
    (∀ t, Metric.closedBall (0 : ℂ) (‖D t‖ + 1) ⊆ (A t).essentialNumericalRange) ∧
      ∃ V : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ t, Isometry (V t)) ∧
        HasModulusOfContinuity V (t5Modulus 1 A.modulusOfContinuity D.modulusOfContinuity) ∧
        (∀ t, (A t).compression (V t) = D t) ∧
        V ⟨1, zero_le_one, le_rfl⟩ ≠ V ⟨0, le_rfl, zero_le_one⟩ := by
  let X := EuclideanSpace ℂ (Fin 2)
  let A : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    ContinuousMap.const _ ((4 : ℂ) • ContinuousLinearMap.quadCycleL2)
  let D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) := ⟨fun t ↦ ((t : ℝ) : ℂ) • (1 : X →L[ℂ] X),
    (Complex.ofRealCLM.continuous.comp continuous_subtype_val).smul continuous_const⟩
  have h1_norm : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := (1 : X →L[ℂ] X).opNorm_le_bound zero_le_one (by simp)
  have hW : ∀ t, Metric.closedBall (0 : ℂ) (‖D t‖ + 1) ⊆ (A t).essentialNumericalRange := fun t ↦ by
    have hDt : ‖D t‖ ≤ 1 := by
      change ‖((t : ℝ) : ℂ) • (1 : X →L[ℂ] X)‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact (mul_le_mul_of_nonneg_left h1_norm t.2.1).trans (by linarith [t.2.2])
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    change z ∈ ((4 : ℂ) • ContinuousLinearMap.quadCycleL2).essentialNumericalRange
    rw [ContinuousLinearMap.essentialNumericalRange_smul]
    refine ⟨z / 4, closedBall_half_subset_quadCycleL2_essentialNumericalRange ?_, by ring⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_ofNat]; linarith
  obtain ⟨V, hV_iso, -, hV_mod, hV_comp⟩ :=
    finiteDim_continuous_compression A D zero_lt_one hW ⊤ isClosed_univ
  refine ⟨hW, V, hV_iso, hV_mod, hV_comp, fun h_eq ↦ ?_⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h1 := hV_comp t₁; have h0 := hV_comp t₀
  have hDt₁ : D t₁ = (1 : X →L[ℂ] X) := by change (((1 : ℝ) : ℂ) • (1 : X →L[ℂ] X)) = 1; simp
  have hDt₀ : D t₀ = 0 := by change (((0 : ℝ) : ℂ) • (1 : X →L[ℂ] X)) = 0; simp
  have hAt : A t₁ = A t₀ := rfl; rw [hDt₁] at h1; rw [hDt₀, ← hAt, ← h_eq] at h0
  have heval := DFunLike.congr_fun (h1.symm.trans h0) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  simp only [one_apply_eq_self, zero_apply] at heval
  have := congr_arg (fun v : X ↦ v 0) heval; simp at this

end Papers.arxiv_2512_15467
