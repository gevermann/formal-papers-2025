module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2510_00544.Hyperbolic.Stationary

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Stationary Examples and Constant-Curvature Classification

Formalizes the Section 2.2 examples and constant-curvature classification of `α`-stationary curves
in `HypPlane`: radial geodesic rays and centered circles, level sets `hypConstCurvSet a τ` with
canonical normal `hypConstCurvNormal a τ`, the four-type constant-curvature characterization for
regular curves, the classification of stationary constant-curvature curves for `α ≠ 0`, and the
Section 2.2 remark on constant-curvature curves through `hypNorthPole`. North-pole symmetry
rigidity converses and the `α = 0` boundary counterexamples live in `Hyperbolic.Rigidity`.

## Main declarations

- `hypGeodesic_through_northPole_stationary`, `hypCircle_centered_northPole_stationary_iff`
- `hypConstCurvSet`, `hypConstCurvSet_def`, `mem_hypConstCurvSet`, `hypConstCurvNormal`,
  `hypConstCurvNormal_def`
- `isSpacelikeUnit_hypConstCurvNormal`, `hypConstCurvNormal_orth_vel`,
  `hypCurvature_of_mem_hypConstCurvSet`, `exists_hypConstCurvSet_of_const_curvature`
- `hyperbolic_constCurvature_stationary_classification`,
  `exists_geodesic_or_circle_of_const_curvature_stationary`,
  `hypConstCurvSet_through_northPole_classification`

## Source correspondence

Read against `stationary-curves-s2h2-submission.tex`
(`arXiv:2510.00544v1`):
- Section 2.2, Examples 1–2: `hypGeodesic_through_northPole_stationary`,
  `hypCircle_centered_northPole_stationary_iff`.
- Section 2.2, Proposition `p-tau-h` (`\eqref{n4}`): `hypConstCurvSet`, `hypConstCurvNormal`,
  `isSpacelikeUnit_hypConstCurvNormal`, `hypConstCurvNormal_orth_vel`,
  `hypCurvature_of_mem_hypConstCurvSet`, `exists_hypConstCurvSet_of_const_curvature`.
- Section 2.2, Theorem `h-ccurv` (`\eqref{tau-ah0}`–`\eqref{tau-ah1}`):
  `hyperbolic_constCurvature_stationary_classification`,
  `exists_geodesic_or_circle_of_const_curvature_stationary`.
- Section 2.2, Remark following Theorem `h-ccurv` (line 286):
  `hypConstCurvSet_through_northPole_classification`.
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Local ambient Lorentz and interval helpers -/

private lemma lorentzSpace_ext {p q : LorentzSpace}
    (h1 : p.1 = q.1) (h20 : p.2 0 = q.2 0) (h21 : p.2 1 = q.2 1) : p = q :=
  Prod.ext h1 (by ext i; fin_cases i <;> assumption)

private lemma lorentzForm_plane (p q : LorentzSpace) :
    TauCeti.lorentzForm p q = p.2 0 * q.2 0 + p.2 1 * q.2 1 - p.1 * q.1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma hasDerivAt_lorentzForm {f g : ℝ → LorentzSpace} {f' g' : LorentzSpace} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ TauCeti.lorentzForm (f s) (g s))
      (TauCeti.lorentzForm f' (g t) + TauCeti.lorentzForm (f t) g') t :=
  ((TauCeti.lorentzForm (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
    hf).clm_apply hg

private lemma differentiableAt_lorentzCross {f g : ℝ → LorentzSpace} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (fun s ↦ TauCeti.Hyperboloid.lorentzCross (f s) (g s)) t := by
  have hf0 := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.comp t hf.snd
  have hf1 := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt.comp t hf.snd
  have hg0 := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.comp t hg.snd
  have hg1 := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt.comp t hg.snd
  rw [show (fun s ↦ TauCeti.Hyperboloid.lorentzCross (f s) (g s)) = fun s ↦
      (-(f s).2 0 * (g s).2 1 + (f s).2 1 * (g s).2 0) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
      ((f s).2 1 * (g s).1 - (f s).1 * (g s).2 1) • (0, !₂[1, 0]) +
      ((f s).1 * (g s).2 0 - (f s).2 0 * (g s).1) • (0, !₂[0, 1]) from funext fun s ↦
    lorentzSpace_ext (by simp; ring) (by simp) (by simp)]
  exact (((((hf0.neg.mul hg1).add (hf1.mul hg0)).smul_const _).add
    (((hf1.mul hg.fst).sub (hf.fst.mul hg1)).smul_const _)).add
    (((hf.fst.mul hg0).sub (hf0.mul hg.fst)).smul_const _))

private lemma deriv_data_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨f', ⟨s, hs, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact ⟨Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).differentiableAt,
    ((hf'.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).hasDerivAt.deriv)⟩

private lemma continuousOn_Icc_eq_of_Ioo {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hfg : ∀ t ∈ Set.Ioo a b, f t = g t) :
    ∀ t ∈ Set.Icc a b, f t = g t := fun t ht ↦
  have : (𝓝[Set.Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
  tendsto_nhds_unique ((hf t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (((hg t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hfg s hs).symm))

private lemma const_on_Icc_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hz : ∀ x ∈ Set.Ioo a b, deriv f x = 0) : ∀ x ∈ Set.Icc a b, f x = f ((a + b) / 2) := by
  refine continuousOn_Icc_eq_of_Ioo hab hf continuousOn_const fun x hx ↦ ?_
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le (C := 0) hd
    (fun y hy ↦ by simp [hz y hy]) (convex_Ioo a b) hmid hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle

private lemma eq_zero_of_lorentzForm_orthonormal_eq_zero {e₀ e₁ e₂ u : LorentzSpace}
    (h00 : TauCeti.lorentzForm e₀ e₀ = -1) (h11 : TauCeti.lorentzForm e₁ e₁ = 1)
    (h22 : TauCeti.lorentzForm e₂ e₂ = 1) (h01 : TauCeti.lorentzForm e₀ e₁ = 0)
    (h02 : TauCeti.lorentzForm e₀ e₂ = 0) (h12 : TauCeti.lorentzForm e₁ e₂ = 0)
    (hu0 : TauCeti.lorentzForm u e₀ = 0) (hu1 : TauCeti.lorentzForm u e₁ = 0)
    (hu2 : TauCeti.lorentzForm u e₂ = 0) : u = 0 := by
  have h10 : TauCeti.lorentzForm e₁ e₀ = 0 := by rw [TauCeti.lorentzForm_comm, h01]
  have h20 : TauCeti.lorentzForm e₂ e₀ = 0 := by rw [TauCeti.lorentzForm_comm, h02]
  have h21 : TauCeti.lorentzForm e₂ e₁ = 0 := by rw [TauCeti.lorentzForm_comm, h12]
  let b : Fin 3 → LorentzSpace := ![e₀, e₁, e₂]
  have hb0 : b 0 = e₀ := rfl
  have hb1 : b 1 = e₁ := rfl
  have hb2 : b 2 = e₂ := rfl
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have step : ∀ j : Fin 3, c 0 * TauCeti.lorentzForm e₀ (b j) +
        c 1 * TauCeti.lorentzForm e₁ (b j) + c 2 * TauCeti.lorentzForm e₂ (b j) = 0 := fun j ↦ by
      have h := congrArg (fun x ↦ TauCeti.lorentzForm x (b j)) hc
      simp only [Fin.sum_univ_three, hb0, hb1, hb2, map_add, map_smul, map_zero, add_apply,
        smul_apply, zero_apply, smul_eq_mul] at h; exact h
    fin_cases i
    · have h := step 0; simp only [hb0, h00, h10, h20] at h; exact show c 0 = 0 by linarith
    · have h := step 1; simp only [hb1, h01, h11, h21] at h; exact show c 1 = 0 by linarith
    · have h := step 2; simp only [hb2, h02, h12, h22] at h; exact show c 2 = 0 by linarith
  have hfin : Module.finrank ℝ LorentzSpace = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    ((hli.span_eq_top_of_card_eq_finrank (by simp [hfin])) ▸ Submodule.mem_top :
      u ∈ Submodule.span ℝ (Set.range b))
  rw [Finsupp.sum_fintype c (fun i a ↦ a • b i) (fun _ ↦ zero_smul ℝ _),
    Fin.sum_univ_three] at hu0 hu1 hu2 ⊢
  simp only [hb0, hb1, hb2, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    h00, h10, h20, h01, h11, h21, h02, h12, h22] at hu0 hu1 hu2
  simp [show c 0 = 0 by linarith, show c 1 = 0 by linarith, show c 2 = 0 by linarith]

private lemma ortho_second_col {c s x y : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (horth : c * x + s * y = 0) : (x = -s ∧ y = c) ∨ (x = s ∧ y = -c) := by
  have hsq : (c * y - s * x) ^ 2 = 1 := by
    calc (c * y - s * x) ^ 2 = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) - (c * x + s * y) ^ 2 := by ring
      _ = 1 := by rw [hcs, hxy, horth]; ring
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; have hsum : (x + s) ^ 2 + (y - c) ^ 2 = 0 := by
      calc (x + s) ^ 2 + (y - c) ^ 2 = (x ^ 2 + y ^ 2) + (c ^ 2 + s ^ 2) - 2 * (c * y - s * x) :=
            by ring
        _ = 0 := by rw [hxy, hcs, h1]; ring
    exact ⟨by nlinarith [sq_nonneg (y - c)], by nlinarith [sq_nonneg (x + s)]⟩
  · right; have hsum : (x - s) ^ 2 + (y + c) ^ 2 = 0 := by
      calc (x - s) ^ 2 + (y + c) ^ 2 = (x ^ 2 + y ^ 2) + (c ^ 2 + s ^ 2) + 2 * (c * y - s * x) :=
            by ring
        _ = 0 := by rw [hxy, hcs, h1]; ring
    exact ⟨by nlinarith [sq_nonneg (y + c)], by nlinarith [sq_nonneg (x - s)]⟩

/-! ### Examples: radial geodesics, centered circles, and ray-family converse -/

/-- Every radial geodesic ray `γ(t) = hypPsi t v₀` (`t > 0`) through `hypNorthPole` has
`hypCurvature γ t = 0`, `⟨hypInwardNormal γ t, hypRayTangent (γ t)⟩_{-1} = 0`, and is
`α`-stationary on `(0, ∞)` for every `α : ℝ`. -/
theorem hypGeodesic_through_northPole_stationary (α v₀ : ℝ) :
    (∀ t : ℝ, hypCurvature (fun s ↦ hypPsi s v₀) t = 0) ∧
      (∀ t > 0, TauCeti.lorentzForm (hypInwardNormal (fun s ↦ hypPsi s v₀) t)
        (hypRayTangent (hypPsi t v₀)) = 0) ∧
      IsHyperbolicStationary α (fun s ↦ hypPsi s v₀) (Set.Ioi 0) := by
  let γ : ℝ → HypPlane := fun s ↦ hypPsi s v₀
  have hu : ContDiff ℝ 2 (fun s : ℝ ↦ s) := contDiff_id
  have hv : ContDiff ℝ 2 (fun _ : ℝ ↦ v₀) := contDiff_const
  have hcurv : ∀ t : ℝ, hypCurvature γ t = 0 := fun t ↦ by
    obtain ⟨hu₁, hu₂⟩ := deriv_data_of_contDiffAt (hu.contDiffAt (x := t))
    obtain ⟨hv₁, hv₂⟩ := deriv_data_of_contDiffAt (hv.contDiffAt (x := t))
    rw [hypCurvature_eq_coord hu₁ hu₂ hv₁ hv₂]; simp
  have hinner : ∀ t > 0, TauCeti.lorentzForm (hypInwardNormal γ t)
      (hypRayTangent (hypPsi t v₀)) = 0 := fun t ht ↦ by
    rw [lorentzForm_hypInwardNormal_hypRayTangent (u := fun s ↦ s) (v := fun _ ↦ v₀)
      ht differentiableAt_id (differentiableAt_const v₀)]; simp
  refine ⟨hcurv, hinner, ?_⟩
  rw [isHyperbolicStationary_iff_curvature (convex_Ioi 0) (a₀ := 1) (b₀ := 2) (by norm_num)
    (fun s hs ↦ lt_of_lt_of_le zero_lt_one hs.1)
    (fun t ht ↦ hypPsi_eq_northPole_iff.not.mpr (ne_of_gt ht))
    (fun t _ ↦ (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
      (hu.contDiffAt.prodMk hv.contDiffAt))
    (fun t _ ↦ by
      rw [hypSpeed_hypPsi (u := fun s ↦ s) (v := fun _ ↦ v₀) differentiableAt_id
        (differentiableAt_const v₀)]; simp)]
  intro t ht; rw [hcurv t, hinner t ht, mul_zero, zero_div]

/-- For every `r > 0`, the circle `γ(t) = hypPsi r t` centered at `hypNorthPole` has
`hypCurvature γ t = Real.coth r`, `⟨hypInwardNormal γ t, hypRayTangent (γ t)⟩_{-1} = -1`, and is
`α`-stationary on `ℝ` iff `α = -r * Real.coth r`. -/
theorem hypCircle_centered_northPole_stationary_iff (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (∀ t : ℝ, hypCurvature (fun s ↦ hypPsi r s) t = Real.coth r) ∧
      (∀ t : ℝ, TauCeti.lorentzForm (hypInwardNormal (fun s ↦ hypPsi r s) t)
        (hypRayTangent (hypPsi r t)) = -1) ∧
      (IsHyperbolicStationary α (fun s ↦ hypPsi r s) Set.univ ↔ α = -r * Real.coth r) := by
  let γ : ℝ → HypPlane := fun s ↦ hypPsi r s
  have hu : ContDiff ℝ 2 (fun _ : ℝ ↦ r) := contDiff_const
  have hv : ContDiff ℝ 2 (fun s : ℝ ↦ s) := contDiff_id
  have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hsp : ∀ t : ℝ, hypSpeed γ t = Real.sinh r := fun t ↦ by
    rw [hypSpeed_hypPsi (u := fun _ ↦ r) (v := fun s ↦ s)
      (differentiableAt_const r) differentiableAt_id]
    simp [Real.sqrt_sq hsh.le]
  have hcurv : ∀ t : ℝ, hypCurvature γ t = Real.coth r := fun t ↦ by
    obtain ⟨hu₁, hu₂⟩ := deriv_data_of_contDiffAt (hu.contDiffAt (x := t))
    obtain ⟨hv₁, hv₂⟩ := deriv_data_of_contDiffAt (hv.contDiffAt (x := t))
    rw [hypCurvature_eq_coord hu₁ hu₂ hv₁ hv₂, hsp t]
    simp only [deriv_const', deriv_const, deriv_id'', ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, one_pow, mul_one, sub_zero, add_zero]
    rw [Real.coth_def]; field_simp [hsh.ne']
  have hinner : ∀ t : ℝ, TauCeti.lorentzForm (hypInwardNormal γ t)
      (hypRayTangent (hypPsi r t)) = -1 := fun t ↦ by
    rw [lorentzForm_hypInwardNormal_hypRayTangent (u := fun _ ↦ r) (v := fun s ↦ s)
      hr (differentiableAt_const r) differentiableAt_id, hsp t]; simp [hsh.ne']
  refine ⟨hcurv, hinner, ?_⟩
  rw [isHyperbolicStationary_iff_curvature convex_univ (a₀ := 0) (b₀ := 1) zero_lt_one
    (subset_univ _) (fun t _ ↦ hypPsi_eq_northPole_iff.not.mpr hr.ne')
    (fun t _ ↦ (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
      (hu.contDiffAt.prodMk hv.contDiffAt))
    (fun t _ ↦ by rw [hsp t]; exact hsh)]
  simp only [mem_univ, forall_true_left, dist_hypPsi_northPole hr.le]
  constructor
  · intro h; have h0 := h 0; rw [hcurv 0, hinner 0] at h0; field_simp [hr.ne'] at h0 ⊢; linarith
  · rintro rfl t; rw [hcurv t, hinner t]; field_simp [hr.ne']

/-! ### Constant-curvature curves `C_{a,τ}` and stationary classification -/

/-- The level set `C_{a,τ} = {p ∈ HypPlane | ⟨p, a⟩_{-1} = τ}` of constant-curvature curves in
`HypPlane`. -/
def hypConstCurvSet (a : LorentzSpace) (τ : ℝ) : Set HypPlane :=
  {p : HypPlane | TauCeti.lorentzForm (p.toHyperboloid : LorentzSpace) a = τ}

/-- Definitional unfolding of `hypConstCurvSet`. -/
theorem hypConstCurvSet_def (a : LorentzSpace) (τ : ℝ) :
    hypConstCurvSet a τ =
      {p : HypPlane | TauCeti.lorentzForm (p.toHyperboloid : LorentzSpace) a = τ} := rfl

/-- Membership characterization for `hypConstCurvSet`. -/
@[simp, grind =] theorem mem_hypConstCurvSet {a : LorentzSpace} {τ : ℝ} {p : HypPlane} :
    p ∈ hypConstCurvSet a τ ↔ TauCeti.lorentzForm (p.toHyperboloid : LorentzSpace) a = τ :=
  Iff.rfl

/-- Canonical unit spacelike normal vector field `n(p) = -(τ^2 + ⟨a, a⟩_{-1})^{-1/2} (τ p + a)`
along `hypConstCurvSet a τ`. -/
noncomputable def hypConstCurvNormal (a : LorentzSpace) (τ : ℝ) (p : HypPlane) : LorentzSpace :=
  -(1 / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a)) •
    (τ • (p.toHyperboloid : LorentzSpace) + a)

/-- Definitional unfolding of `hypConstCurvNormal`. -/
theorem hypConstCurvNormal_def (a : LorentzSpace) (τ : ℝ) (p : HypPlane) :
    hypConstCurvNormal a τ p =
      -(1 / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a)) •
        (τ • (p.toHyperboloid : LorentzSpace) + a) := rfl

/-- For `p ∈ hypConstCurvSet a τ` with `τ^2 + ⟨a, a⟩_{-1} > 0`, `hypConstCurvNormal a τ p` is unit
spacelike and Lorentz-orthogonal to `p`. -/
theorem isSpacelikeUnit_hypConstCurvNormal {a : LorentzSpace} {τ : ℝ} {p : HypPlane}
    (hp : p ∈ hypConstCurvSet a τ) (hpos : 0 < τ ^ 2 + TauCeti.lorentzForm a a) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (hypConstCurvNormal a τ p) ∧
      TauCeti.lorentzForm (hypConstCurvNormal a τ p) p.toHyperboloid.1 = 0 := by
  have hpa : TauCeti.lorentzForm p.toHyperboloid.1 a = τ := mem_hypConstCurvSet.mp hp
  have hap : TauCeti.lorentzForm a p.toHyperboloid.1 = τ := by rw [TauCeti.lorentzForm_comm, hpa]
  have hpp := p.lorentzForm_self_eq_neg_one
  have hsq : Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a) ^ 2 = τ ^ 2 + TauCeti.lorentzForm a a :=
    Real.sq_sqrt hpos.le
  have hne : Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff, hypConstCurvNormal_def]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpp, hpa, hap]
    field_simp [hne]; rw [hsq]; ring
  · rw [hypConstCurvNormal_def]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpp, hap]; ring

private lemma lorentzForm_pos_deriv_nhds_eq_zero {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) :
    ∀ᶠ s in 𝓝 t, TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) s)
      (γ s).toHyperboloid.1 = 0 := by
  obtain ⟨hd1, -⟩ := deriv_data_of_contDiffAt hγ
  refine hd1.mono fun s hs ↦ ?_
  have hconst : (fun r ↦ TauCeti.minkowskiNormSq (γ r).toHyperboloid.1) = fun _ ↦ (1 : ℝ) :=
    funext fun r ↦ (γ r).minkowskiNormSq_eq_one
  have hderiv := (TauCeti.hasFDerivAt_minkowskiNormSq (γ s).toHyperboloid.1).comp_hasDerivAt s
    hs.hasDerivAt
  change HasDerivAt (fun r ↦ TauCeti.minkowskiNormSq (γ r).toHyperboloid.1) _ s at hderiv
  have hzero : deriv (fun r ↦ TauCeti.minkowskiNormSq (γ r).toHyperboloid.1) s = 0 := by
    rw [congrArg (fun f ↦ deriv f s) hconst]; simp
  rw [hderiv.deriv] at hzero
  have hzero' : (-2 : ℝ) * TauCeti.lorentzForm (γ s).toHyperboloid.1
      (deriv (fun r ↦ (γ r).toHyperboloid.1) s) = 0 := by simpa using hzero
  rw [TauCeti.lorentzForm_comm]; linarith

private lemma lorentzForm_vel_self_eq_speed_sq {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = hypSpeed γ t ^ 2 := by
  rw [hypSpeed_def, Real.sq_sqrt]
  set p := (γ t).toHyperboloid.1
  set v := deriv (fun s ↦ (γ s).toHyperboloid.1) t
  have hp : p.1 ^ 2 = 1 + (p.2 0 ^ 2 + p.2 1 ^ 2) := by
    have h := (γ t).time_sq; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hpv : p.1 * v.1 = p.2 0 * v.2 0 + p.2 1 * v.2 1 := by
    have h := (lorentzForm_pos_deriv_nhds_eq_zero hγ).self_of_nhds
    rw [lorentzForm_plane] at h; linarith
  rw [lorentzForm_plane]
  have hcs : (p.2 0 * v.2 0 + p.2 1 * v.2 1) ^ 2 ≤
      (p.2 0 ^ 2 + p.2 1 ^ 2) * (v.2 0 ^ 2 + v.2 1 ^ 2) := by
    nlinarith [sq_nonneg (p.2 0 * v.2 1 - p.2 1 * v.2 0)]
  have hlt : p.1 ^ 2 * v.1 ^ 2 ≤ p.1 ^ 2 * (v.2 0 ^ 2 + v.2 1 ^ 2) := by
    calc p.1 ^ 2 * v.1 ^ 2 = (p.1 * v.1) ^ 2 := by ring
      _ = (p.2 0 * v.2 0 + p.2 1 * v.2 1) ^ 2 := by rw [hpv]
      _ ≤ (p.2 0 ^ 2 + p.2 1 ^ 2) * (v.2 0 ^ 2 + v.2 1 ^ 2) := hcs
      _ ≤ (1 + (p.2 0 ^ 2 + p.2 1 ^ 2)) * (v.2 0 ^ 2 + v.2 1 ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = p.1 ^ 2 * (v.2 0 ^ 2 + v.2 1 ^ 2) := by rw [hp]
  have hp1_pos : 0 < p.1 ^ 2 := by nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]
  nlinarith

private lemma lorentzForm_secondDeriv_pos {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t)
      (γ t).toHyperboloid.1 = -(hypSpeed γ t ^ 2) := by
  obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt hγ
  have hderiv := hasDerivAt_lorentzForm hd2.hasDerivAt hd1.self_of_nhds.hasDerivAt
  have hzero : deriv (fun s ↦ TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) s)
      (γ s).toHyperboloid.1) t = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (lorentzForm_pos_deriv_nhds_eq_zero hγ)]; simp
  rw [hderiv.deriv, lorentzForm_vel_self_eq_speed_sq hγ] at hzero; linarith

private lemma lorentzForm_constCurvSet_derivs {a : LorentzSpace} {τ : ℝ} {γ : ℝ → HypPlane}
    {t : ℝ} (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hmem : ∀ᶠ s in 𝓝 t, γ s ∈ hypConstCurvSet a τ) :
    TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t) a = 0 ∧
      TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t) a = 0 := by
  obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt hγ
  have hmem_nhds : ∀ᶠ s in 𝓝 t, ∀ᶠ r in 𝓝 s, γ r ∈ hypConstCurvSet a τ :=
    eventually_eventually_nhds.mpr hmem
  have hd_nhds : ∀ᶠ s in 𝓝 t,
      TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) s) a = 0 := by
    refine (hd1.and hmem_nhds).mono fun s ⟨hs1, hs_mem⟩ ↦ ?_
    have hda := hasDerivAt_lorentzForm hs1.hasDerivAt (hasDerivAt_const s a)
    have hzero : deriv (fun r ↦ TauCeti.lorentzForm (γ r).toHyperboloid.1 a) s = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (hs_mem.mono fun r hr ↦ mem_hypConstCurvSet.mp hr)]; simp
    rw [hda.deriv, map_zero, add_zero] at hzero; exact hzero
  refine ⟨hd_nhds.self_of_nhds, ?_⟩
  have hda2 := hasDerivAt_lorentzForm hd2.hasDerivAt (hasDerivAt_const t a)
  have hzero2 : deriv (fun s ↦ TauCeti.lorentzForm (deriv (fun r ↦ (γ r).toHyperboloid.1) s) a)
      t = 0 := by rw [Filter.EventuallyEq.deriv_eq (hd_nhds.mono fun r hr ↦ hr)]; simp
  rw [hda2.deriv, map_zero, add_zero] at hzero2; exact hzero2

/-- For any `C^2` curve `γ` lying locally in `hypConstCurvSet a τ`, `hypConstCurvNormal a τ (γ t)`
is Lorentz-orthogonal to `γ'(t)`. -/
theorem hypConstCurvNormal_orth_vel {a : LorentzSpace} {τ : ℝ} {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hmem : ∀ᶠ s in 𝓝 t, γ s ∈ hypConstCurvSet a τ) :
    TauCeti.lorentzForm (hypConstCurvNormal a τ (γ t))
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = 0 := by
  rw [hypConstCurvNormal_def]
  have h1 := (lorentzForm_pos_deriv_nhds_eq_zero hγ).self_of_nhds
  rw [TauCeti.lorentzForm_comm] at h1
  have h2 := (lorentzForm_constCurvSet_derivs hγ hmem).1; rw [TauCeti.lorentzForm_comm] at h2
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero]

/-- Along any regular `C^2` curve `γ` lying locally in `hypConstCurvSet a τ` with
`τ^2 + ⟨a, a⟩_{-1} > 0`, `hypInwardNormal γ t` agrees with `± hypConstCurvNormal a τ (γ t)`,
`|hypCurvature γ t| = |τ| / √(τ^2 + ⟨a, a⟩_{-1})`, and when orientations agree
(`hypInwardNormal γ t = hypConstCurvNormal a τ (γ t)`),
`hypCurvature γ t = τ / √(τ^2 + ⟨a, a⟩_{-1})`. -/
theorem hypCurvature_of_mem_hypConstCurvSet {a : LorentzSpace} {τ : ℝ} {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) (hsp : 0 < hypSpeed γ t)
    (hmem : ∀ᶠ s in 𝓝 t, γ s ∈ hypConstCurvSet a τ)
    (hpos : 0 < τ ^ 2 + TauCeti.lorentzForm a a) :
    (hypInwardNormal γ t = hypConstCurvNormal a τ (γ t) ∨
      hypInwardNormal γ t = -hypConstCurvNormal a τ (γ t)) ∧
      |hypCurvature γ t| = |τ| / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a) ∧
      (hypInwardNormal γ t = hypConstCurvNormal a τ (γ t) →
        hypCurvature γ t = τ / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a)) := by
  obtain ⟨hd1, -⟩ := deriv_data_of_contDiffAt hγ
  let e₀ := (γ t).toHyperboloid.1
  let e₁ := (hypSpeed γ t)⁻¹ • deriv (fun s ↦ (γ s).toHyperboloid.1) t
  let e₂ := hypInwardNormal γ t
  have h00 : TauCeti.lorentzForm e₀ e₀ = -1 := (γ t).lorentzForm_self_eq_neg_one
  have h11 : TauCeti.lorentzForm e₁ e₁ = 1 := by
    simp only [e₁, map_smul, smul_apply, smul_eq_mul, lorentzForm_vel_self_eq_speed_sq hγ]
    field_simp [hsp.ne']
  have h22 : TauCeti.lorentzForm e₂ e₂ = 1 :=
    TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp
      (isSpacelikeUnit_hypInwardNormal hd1.self_of_nhds hsp.ne')
  have h01 : TauCeti.lorentzForm e₀ e₁ = 0 := by
    have h := (lorentzForm_pos_deriv_nhds_eq_zero hγ).self_of_nhds
    rw [TauCeti.lorentzForm_comm] at h; simp [e₀, e₁, h]
  have h02 : TauCeti.lorentzForm e₀ e₂ = 0 := by
    rw [TauCeti.lorentzForm_comm]; exact lorentzForm_hypInwardNormal_pos γ t
  have h12 : TauCeti.lorentzForm e₁ e₂ = 0 := by
    simp only [e₁, map_smul, smul_apply, smul_eq_mul]
    rw [TauCeti.lorentzForm_comm, lorentzForm_hypInwardNormal_vel γ t, mul_zero]
  let nₐ := hypConstCurvNormal a τ (γ t)
  obtain ⟨hn_unit, hn_pos⟩ := isSpacelikeUnit_hypConstCurvNormal hmem.self_of_nhds hpos
  have hn_vel : TauCeti.lorentzForm nₐ e₁ = 0 := by
    dsimp only [nₐ, e₁]; rw [map_smul, smul_eq_mul, hypConstCurvNormal_orth_vel hγ hmem, mul_zero]
  let c : ℝ := TauCeti.lorentzForm nₐ e₂
  have hu0 : TauCeti.lorentzForm (nₐ - c • e₂) e₀ = 0 := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hn_pos, TauCeti.lorentzForm_comm e₂ e₀, h02, mul_zero, sub_zero]
  have hu1 : TauCeti.lorentzForm (nₐ - c • e₂) e₁ = 0 := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hn_vel, TauCeti.lorentzForm_comm e₂ e₁, h12, mul_zero, sub_zero]
  have hu2 : TauCeti.lorentzForm (nₐ - c • e₂) e₂ = 0 := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h22, mul_one, sub_self, c]
  have hn_eq : nₐ = c • e₂ := sub_eq_zero.mp
    (eq_zero_of_lorentzForm_orthonormal_eq_zero h00 h11 h22 h01 h02 h12 hu0 hu1 hu2)
  have hc_sq : c ^ 2 = 1 := by
    have h1 : TauCeti.lorentzForm nₐ nₐ = 1 := TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp hn_unit
    rw [hn_eq] at h1; simp only [map_smul, smul_apply, smul_eq_mul, h22] at h1; linarith
  have hcurv_n : TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t) nₐ /
      hypSpeed γ t ^ 2 = τ / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a) := by
    dsimp only [nₐ]; rw [hypConstCurvNormal_def]
    simp only [map_add, map_smul, smul_eq_mul, lorentzForm_secondDeriv_pos hγ,
      (lorentzForm_constCurvSet_derivs hγ hmem).2]
    field_simp [hsp.ne']; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hc_sq : c ^ 2 = (1 : ℝ) ^ 2) with hc1 | hc1
  · have h_eq : hypInwardNormal γ t = nₐ := by rw [hc1, one_smul] at hn_eq; exact hn_eq.symm
    refine ⟨Or.inl h_eq, ?_, fun _ ↦ ?_⟩
    · rw [hypCurvature_def, h_eq, hcurv_n, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos)]
    · rw [hypCurvature_def, h_eq, hcurv_n]
  · have h_eq : hypInwardNormal γ t = -nₐ := by rw [hc1, neg_one_smul] at hn_eq; rw [hn_eq, neg_neg]
    refine ⟨Or.inr h_eq, ?_, fun hcontra ↦ ?_⟩
    · rw [hypCurvature_def, h_eq, map_neg, neg_div, hcurv_n, abs_neg, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr hpos)]
    · exfalso
      have h2n : (2 : ℝ) • nₐ = 0 := by
        rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact h_eq.symm.trans hcontra
      have h1' := congrArg (fun x ↦ TauCeti.lorentzForm x nₐ) h2n
      have hnn : TauCeti.lorentzForm nₐ nₐ = 1 :=
        TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp hn_unit
      simp only [map_smul, map_zero, smul_apply, zero_apply, smul_eq_mul, hnn] at h1'; linarith

private lemma deriv_hypInwardNormal_of_regular {γ : ℝ → HypPlane} {I : Set ℝ}
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hreg : ∀ t ∈ I, 0 < hypSpeed γ t) :
    (∀ t ∈ I, DifferentiableAt ℝ (hypInwardNormal γ) t) ∧
      (∀ t, I ∈ 𝓝 t →
        TauCeti.lorentzForm (deriv (hypInwardNormal γ) t) (γ t).toHyperboloid.1 = 0 ∧
        TauCeti.lorentzForm (deriv (hypInwardNormal γ) t)
          (deriv (fun s ↦ (γ s).toHyperboloid.1) t) =
          -(hypCurvature γ t * hypSpeed γ t ^ 2) ∧
        TauCeti.lorentzForm (deriv (hypInwardNormal γ) t) (hypInwardNormal γ t) = 0) := by
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ (hypInwardNormal γ) t := fun t ht ↦ by
    obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt (hγ t ht)
    have hsp_ne : hypSpeed γ t ≠ 0 := (hreg t ht).ne'
    have hsp_ne2 : TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
        (deriv (fun s ↦ (γ s).toHyperboloid.1) t) ≠ 0 := by
      rw [lorentzForm_vel_self_eq_speed_sq (hγ t ht)]; exact pow_ne_zero 2 hsp_ne
    have hsp_diff : DifferentiableAt ℝ (hypSpeed γ) t :=
      (hasDerivAt_lorentzForm hd2.hasDerivAt hd2.hasDerivAt).differentiableAt.sqrt hsp_ne2
    rw [show hypInwardNormal γ = fun s ↦ -((hypSpeed γ s)⁻¹ •
      TauCeti.Hyperboloid.lorentzCross (deriv (fun r ↦ (γ r).toHyperboloid.1) s)
        (γ s).toHyperboloid.1) from funext fun s ↦ (by rw [hypInwardNormal_def, hypNormal_def])]
    exact ((hsp_diff.inv hsp_ne).smul (differentiableAt_lorentzCross hd2 hd1.self_of_nhds)).neg
  refine ⟨hdiff, fun t ht_nhds ↦ ?_⟩
  have htI := mem_of_mem_nhds ht_nhds
  obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt (hγ t htI)
  have hdn := (hdiff t htI).hasDerivAt
  have hfn1 : (fun s ↦ TauCeti.lorentzForm (hypInwardNormal γ s) (γ s).toHyperboloid.1) =
      fun _ : ℝ ↦ (0 : ℝ) := funext fun s ↦ lorentzForm_hypInwardNormal_pos γ s
  have hn_pos_0 : deriv (fun s ↦ TauCeti.lorentzForm (hypInwardNormal γ s)
      (γ s).toHyperboloid.1) t = 0 := by rw [hfn1, (hasDerivAt_const t (0 : ℝ)).deriv]
  rw [(hasDerivAt_lorentzForm hdn hd1.self_of_nhds.hasDerivAt).deriv,
    lorentzForm_hypInwardNormal_vel γ t, add_zero] at hn_pos_0
  have hfn2 : (fun s ↦ TauCeti.lorentzForm (hypInwardNormal γ s)
      (deriv (fun r ↦ (γ r).toHyperboloid.1) s)) = fun _ : ℝ ↦ (0 : ℝ) :=
    funext fun s ↦ lorentzForm_hypInwardNormal_vel γ s
  have hn_vel_0 : deriv (fun s ↦ TauCeti.lorentzForm (hypInwardNormal γ s)
      (deriv (fun r ↦ (γ r).toHyperboloid.1) s)) t = 0 := by
    rw [hfn2, (hasDerivAt_const t (0 : ℝ)).deriv]
  have hcurv_eq : TauCeti.lorentzForm (hypInwardNormal γ t)
      (deriv (deriv (fun r ↦ (γ r).toHyperboloid.1)) t) =
      hypCurvature γ t * hypSpeed γ t ^ 2 := by
    rw [hypCurvature_def, TauCeti.lorentzForm_comm,
      div_mul_cancel₀ _ (pow_ne_zero 2 (hreg t htI).ne')]
  rw [(hasDerivAt_lorentzForm hdn hd2.hasDerivAt).deriv, hcurv_eq] at hn_vel_0
  have hn_self_nhds : (fun s ↦ TauCeti.lorentzForm (hypInwardNormal γ s)
      (hypInwardNormal γ s)) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    (hd1.and ht_nhds).mono fun s ⟨hs1, hsI⟩ ↦ TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp
      (isSpacelikeUnit_hypInwardNormal hs1 (hreg s hsI).ne')
  have hn_self_0 : deriv (fun s ↦ TauCeti.lorentzForm (hypInwardNormal γ s)
      (hypInwardNormal γ s)) t = 0 := by rw [Filter.EventuallyEq.deriv_eq hn_self_nhds]; simp
  rw [(hasDerivAt_lorentzForm hdn hdn).deriv, TauCeti.lorentzForm_comm (hypInwardNormal γ t)]
    at hn_self_0
  exact ⟨hn_pos_0, by linarith, by linarith⟩

/-- Any regular `C^2` curve `γ` on a convex interval `I` (`t₀ ∈ I`) with constant geodesic
curvature `hypCurvature γ t = κ` lies in `hypConstCurvSet a τ` with `⟨a, a⟩_{-1} ∈ {-1, 0, 1}`,
`κ = τ / √(τ^2 + ⟨a, a⟩_{-1})`, and matching inward normal
`hypInwardNormal γ t = hypConstCurvNormal a τ (γ t)` in the four geometric types (geodesic `κ = 0`,
equidistant line `0 < |κ| < 1`, horocycle `|κ| = 1`, circle `|κ| > 1`). -/
theorem exists_hypConstCurvSet_of_const_curvature {γ : ℝ → HypPlane} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {κ : ℝ}
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hreg : ∀ t ∈ I, 0 < hypSpeed γ t) (hκ : ∀ t ∈ I, hypCurvature γ t = κ) :
    ∃ (a : LorentzSpace) (τ : ℝ), TauCeti.lorentzForm a a ∈ ({-1, 0, 1} : Set ℝ) ∧
      0 < τ ^ 2 + TauCeti.lorentzForm a a ∧
      κ = τ / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a) ∧
      (∀ t ∈ I, γ t ∈ hypConstCurvSet a τ) ∧
      (∀ t ∈ I, hypInwardNormal γ t = hypConstCurvNormal a τ (γ t)) ∧
      (κ = 0 → TauCeti.lorentzForm a a = 1 ∧ τ = 0) ∧
      (0 < |κ| ∧ |κ| < 1 → TauCeti.lorentzForm a a = 1 ∧ τ ≠ 0 ∧
        κ ∈ Set.Ioo (-1) 0 ∪ Set.Ioo 0 1) ∧
      (|κ| = 1 → TauCeti.lorentzForm a a = 0 ∧ τ ≠ 0) ∧
      (1 < |κ| → TauCeti.lorentzForm a a = -1 ∧ 1 < |τ|) := by
  obtain ⟨hdn_diff, hdn_prop⟩ := deriv_hypInwardNormal_of_regular hγ hreg
  let w : ℝ → LorentzSpace := fun s ↦ κ • (γ s).toHyperboloid.1 + hypInwardNormal γ s
  have hw_const : ∀ t ∈ I, w t = w t₀ := fun t ht ↦ by
    rcases eq_or_ne t t₀ with rfl | hne
    · rfl
    have hw_on : ∀ a b, a < b → Set.Icc a b ⊆ I → ∀ x ∈ Set.Icc a b, w x = w ((a + b) / 2) :=
      fun a b hab hsub ↦ const_on_Icc_of_deriv_eq_zero hab
        (fun s hs ↦ (((continuousAt_const (y := κ)).smul (hγ s (hsub hs)).continuousAt).add
          (hdn_diff s (hsub hs)).continuousAt).continuousWithinAt)
        (fun s hs ↦ ((deriv_data_of_contDiffAt
          (hγ s (hsub (Ioo_subset_Icc_self hs)))).1.self_of_nhds.const_smul κ).add
          (hdn_diff s (hsub (Ioo_subset_Icc_self hs))))
        fun s hs ↦ by
          have hsI := hsub (Ioo_subset_Icc_self hs)
          obtain ⟨hd1, -⟩ := deriv_data_of_contDiffAt (hγ s hsI)
          obtain ⟨hn0, hn1, hn2⟩ := hdn_prop s
            (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Ioo_subset_Icc_self.trans hsub))
          have hdw : deriv w s = κ • deriv (fun r ↦ (γ r).toHyperboloid.1) s +
              deriv (hypInwardNormal γ) s :=
            ((hd1.self_of_nhds.hasDerivAt.const_smul κ).add (hdn_diff s hsI).hasDerivAt).deriv
          let e₁ := (hypSpeed γ s)⁻¹ • deriv (fun r ↦ (γ r).toHyperboloid.1) s
          have hsp_ne : hypSpeed γ s ≠ 0 := (hreg s hsI).ne'
          have hvel1 : TauCeti.lorentzForm e₁ e₁ = 1 := by
            simp only [e₁, map_smul, smul_apply, smul_eq_mul,
              lorentzForm_vel_self_eq_speed_sq (hγ s hsI)]; field_simp [hsp_ne]
          have hp_d := (lorentzForm_pos_deriv_nhds_eq_zero (hγ s hsI)).self_of_nhds
          have hp_vel : TauCeti.lorentzForm (γ s).toHyperboloid.1 e₁ = 0 := by
            rw [TauCeti.lorentzForm_comm] at hp_d; simp [e₁, hp_d]
          have hn_self : TauCeti.lorentzForm (hypInwardNormal γ s) (hypInwardNormal γ s) = 1 :=
            TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp
              (isSpacelikeUnit_hypInwardNormal hd1.self_of_nhds hsp_ne)
          have hp_n : TauCeti.lorentzForm (γ s).toHyperboloid.1 (hypInwardNormal γ s) = 0 := by
            rw [TauCeti.lorentzForm_comm]; exact lorentzForm_hypInwardNormal_pos γ s
          have hv_n : TauCeti.lorentzForm e₁ (hypInwardNormal γ s) = 0 := by
            simp only [e₁, map_smul, smul_apply, smul_eq_mul]
            rw [TauCeti.lorentzForm_comm, lorentzForm_hypInwardNormal_vel γ s, mul_zero]
          refine eq_zero_of_lorentzForm_orthonormal_eq_zero (γ s).lorentzForm_self_eq_neg_one
            hvel1 hn_self hp_vel hp_n hv_n
            (by rw [hdw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hp_d, hn0]; ring)
            (by simp only [hdw, e₁, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
                  lorentzForm_vel_self_eq_speed_sq (hγ s hsI), hn1, hκ s hsI]; ring)
            (by rw [hdw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
                  TauCeti.lorentzForm_comm _ (hypInwardNormal γ s),
                  lorentzForm_hypInwardNormal_vel γ s, hn2]; ring)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc := hw_on t t₀ hlt (uIcc_of_ge hlt.le ▸ hI.ordConnected.uIcc_subset ht₀ ht)
      exact (hc t (left_mem_Icc.mpr hlt.le)).trans (hc t₀ (right_mem_Icc.mpr hlt.le)).symm
    · have hc := hw_on t₀ t hgt (uIcc_of_le hgt.le ▸ hI.ordConnected.uIcc_subset ht₀ ht)
      exact (hc t (right_mem_Icc.mpr hgt.le)).trans (hc t₀ (left_mem_Icc.mpr hgt.le)).symm
  let w₀ := w t₀
  have hw₀_norm : TauCeti.lorentzForm w₀ w₀ = 1 - κ ^ 2 := by
    have hn_self : TauCeti.lorentzForm (hypInwardNormal γ t₀) (hypInwardNormal γ t₀) = 1 :=
      TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp
        (isSpacelikeUnit_hypInwardNormal (deriv_data_of_contDiffAt (hγ t₀ ht₀)).1.self_of_nhds
          (hreg t₀ ht₀).ne')
    have hp_n : TauCeti.lorentzForm (γ t₀).toHyperboloid.1 (hypInwardNormal γ t₀) = 0 := by
      rw [TauCeti.lorentzForm_comm]; exact lorentzForm_hypInwardNormal_pos γ t₀
    dsimp only [w₀, w]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      (γ t₀).lorentzForm_self_eq_neg_one, hp_n, lorentzForm_hypInwardNormal_pos γ t₀, hn_self]; ring
  have hpw₀ : ∀ t ∈ I, TauCeti.lorentzForm (γ t).toHyperboloid.1 w₀ = -κ := fun t ht ↦ by
    dsimp only [w₀]; rw [← hw_const t ht]
    have hp_n : TauCeti.lorentzForm (γ t).toHyperboloid.1 (hypInwardNormal γ t) = 0 := by
      rw [TauCeti.lorentzForm_comm]; exact lorentzForm_hypInwardNormal_pos γ t
    dsimp only [w]; simp only [map_add, map_smul, smul_eq_mul, (γ t).lorentzForm_self_eq_neg_one,
      hp_n]; ring
  have hmk : ∀ {c : ℝ} (hc : 0 < c) (δ : ℝ) (hδ : δ ∈ ({-1, 0, 1} : Set ℝ))
      (haa : TauCeti.lorentzForm ((-c) • w₀) ((-c) • w₀) = δ)
      (hsq : Real.sqrt ((c * κ) ^ 2 + δ) = c),
      TauCeti.lorentzForm ((-c) • w₀) ((-c) • w₀) ∈ ({-1, 0, 1} : Set ℝ) ∧
        0 < (c * κ) ^ 2 + TauCeti.lorentzForm ((-c) • w₀) ((-c) • w₀) ∧
        κ = (c * κ) / Real.sqrt ((c * κ) ^ 2 + TauCeti.lorentzForm ((-c) • w₀) ((-c) • w₀)) ∧
        (∀ t ∈ I, γ t ∈ hypConstCurvSet ((-c) • w₀) (c * κ)) ∧
        (∀ t ∈ I, hypInwardNormal γ t = hypConstCurvNormal ((-c) • w₀) (c * κ) (γ t)) :=
    fun {c} hc δ hδ haa hsq ↦ by
      have hpos' : 0 < (c * κ) ^ 2 + δ := by
        by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hsq; linarith
      refine ⟨haa ▸ hδ, by rwa [← haa] at hpos', by rw [haa, hsq]; field_simp [hc.ne'],
        fun t ht ↦ by rw [mem_hypConstCurvSet, map_smul, smul_eq_mul, hpw₀ t ht]; ring,
        fun t ht ↦ by
          dsimp only [w₀]; rw [hypConstCurvNormal_def, haa, hsq, ← hw_const t ht]
          dsimp only [w]; ext <;> simp <;> field_simp [hc.ne'] <;> ring⟩
  rcases lt_trichotomy |κ| 1 with hlt1 | heq1 | hgt1
  · by_cases hκ0 : κ = 0
    · subst hκ0
      have haa : TauCeti.lorentzForm ((-1 : ℝ) • w₀) ((-1 : ℝ) • w₀) = 1 := by
        simp only [map_smul, smul_apply, smul_eq_mul, hw₀_norm]; ring
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmk zero_lt_one 1 (by simp) haa (by norm_num)
      rw [one_mul] at h2 h3 h4 h5
      exact ⟨(-1 : ℝ) • w₀, 0, h1, h2, h3, h4, h5, fun _ ↦ ⟨haa, rfl⟩,
        fun ⟨h0, _⟩ ↦ False.elim (by simp at h0), fun h ↦ absurd h (by norm_num),
        fun h ↦ absurd h (by norm_num)⟩
    · have h1κ : 0 < 1 - κ ^ 2 := by nlinarith [sq_abs κ, abs_nonneg κ]
      set c : ℝ := (Real.sqrt (1 - κ ^ 2))⁻¹
      have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr h1κ)
      have hcsq : c ^ 2 * (1 - κ ^ 2) = 1 := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt h1κ.le, inv_mul_cancel₀ h1κ.ne']
      have haa : TauCeti.lorentzForm ((-c) • w₀) ((-c) • w₀) = 1 := by
        simp only [map_smul, smul_apply, smul_eq_mul, hw₀_norm]; linear_combination hcsq
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmk hc 1 (by simp) haa (by
        rw [show (c * κ) ^ 2 + 1 = c ^ 2 by linear_combination -hcsq, Real.sqrt_sq hc.le])
      refine ⟨(-c) • w₀, c * κ, h1, h2, h3, h4, h5, fun h ↦ absurd h hκ0,
        fun _ ↦ ⟨haa, mul_ne_zero hc.ne' hκ0, ?_⟩, fun h ↦ absurd h hlt1.ne,
        fun h ↦ absurd h hlt1.not_gt⟩
      rcases lt_or_gt_of_ne hκ0 with hn | hp
      · exact Or.inl ⟨neg_lt_of_abs_lt hlt1, hn⟩
      · exact Or.inr ⟨hp, lt_of_abs_lt hlt1⟩
  · have hκ_ne : κ ≠ 0 := fun h ↦ by simp [h] at heq1
    have h1κ : 1 - κ ^ 2 = 0 := by nlinarith [sq_abs κ]
    have haa : TauCeti.lorentzForm ((-1 : ℝ) • w₀) ((-1 : ℝ) • w₀) = 0 := by
      simp only [map_smul, smul_apply, smul_eq_mul, hw₀_norm, h1κ]; ring
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmk zero_lt_one 0 (by simp) haa
      (by simp [show κ ^ 2 = 1 by linarith])
    exact ⟨(-1 : ℝ) • w₀, 1 * κ, h1, h2, h3, h4, h5, fun h ↦ absurd h hκ_ne,
      fun ⟨_, hlt⟩ ↦ absurd heq1 hlt.ne, fun _ ↦ ⟨haa, mul_ne_zero one_ne_zero hκ_ne⟩,
      fun hgt ↦ absurd heq1 hgt.ne'⟩
  · have hκ1 : 0 < κ ^ 2 - 1 := by nlinarith [sq_abs κ]
    set c : ℝ := (Real.sqrt (κ ^ 2 - 1))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hκ1)
    have hcsq : c ^ 2 * (κ ^ 2 - 1) = 1 := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt hκ1.le, inv_mul_cancel₀ hκ1.ne']
    have haa : TauCeti.lorentzForm ((-c) • w₀) ((-c) • w₀) = -1 := by
      simp only [map_smul, smul_apply, smul_eq_mul, hw₀_norm]; linear_combination -hcsq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmk hc (-1) (by simp) haa (by
      rw [show (c * κ) ^ 2 + (-1) = c ^ 2 by linear_combination hcsq, Real.sqrt_sq hc.le])
    have hτ_gt : 1 < |c * κ| := by
      have hsq_gt : 1 < (c * κ) ^ 2 := by
        calc 1 < 1 + c ^ 2 := lt_add_of_pos_right 1 (sq_pos_of_pos hc)
          _ = (c * κ) ^ 2 := by linear_combination -hcsq
      rw [← sq_abs] at hsq_gt; nlinarith [abs_nonneg (c * κ)]
    exact ⟨(-c) • w₀, c * κ, h1, h2, h3, h4, h5, fun h ↦ by simp [h] at hgt1; linarith,
      fun ⟨_, hlt⟩ ↦ absurd (hgt1.trans hlt) (lt_irrefl 1),
      fun heq ↦ absurd (heq ▸ hgt1) (lt_irrefl 1), fun _ ↦ ⟨haa, hτ_gt⟩⟩

private lemma mem_closure_interior_of_convex_of_Icc {I : Set ℝ} (hI : Convex ℝ I)
    {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) (hsub₀ : Set.Icc a₀ b₀ ⊆ I) {t : ℝ} (ht : t ∈ I) :
    t ∈ closure (interior I) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  let m : ℝ := (a₀ + b₀) / 2
  let θ : ℝ := min (1 / 2) (ε / (2 * (|t - m| + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let s : ℝ := (1 - θ) * t + θ * m
  refine ⟨s, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨θ * ((b₀ - a₀) / 2), mul_pos hθ_pos (half_pos (sub_pos.mpr hab₀)), fun r hr ↦ ?_⟩), ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hr
    let r' : ℝ := m + (r - s) / θ
    have hr'_mem : r' ∈ Set.Icc a₀ b₀ := by
      have hlo : -((b₀ - a₀) / 2) < (r - s) / θ :=
        (lt_div_iff₀ hθ_pos).mpr (by linarith [hr.2])
      have hhi : (r - s) / θ < (b₀ - a₀) / 2 :=
        (div_lt_iff₀ hθ_pos).mpr (by linarith [hr.1])
      exact ⟨by dsimp only [r', m]; linarith, by dsimp only [r', m]; linarith⟩
    rw [show r = (1 - θ) • t + θ • r' from by
      dsimp only [r', s]; rw [smul_eq_mul, smul_eq_mul]; field_simp [hθ_pos.ne']; ring]
    exact hI ht (hsub₀ hr'_mem) (sub_nonneg.mpr hθ_lt1.le) hθ_pos.le (sub_add_cancel 1 θ)
  · rw [Real.dist_eq, show t - s = θ * (t - m) from by dsimp only [s]; ring, abs_mul,
      abs_of_pos hθ_pos]
    calc θ * |t - m| ≤ (ε / (2 * (|t - m| + 1))) * |t - m| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ < (ε / (2 * (|t - m| + 1))) * (2 * (|t - m| + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [abs_nonneg (t - m)]) (div_pos hε (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma mul_coth_injOn_Ioi : Set.InjOn (fun x : ℝ ↦ x * Real.coth x) (Set.Ioi 0) := by
  intro x hx y hy heq; by_contra hne
  wlog hxy : x < y generalizing x y
  · exact this hy hx heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hxy) (Ne.symm hne))
  let f : ℝ → ℝ := fun s ↦ s * Real.coth s
  have hf_cont : ContinuousOn f (Set.Icc x y) := fun s hs ↦ (continuous_id.continuousAt.mul
    (Real.continuousAt_coth (hx.trans_le hs.1).ne')).continuousWithinAt
  have hf_deriv : ∀ s ∈ Set.Ioo x y,
      HasDerivAt f ((Real.sinh s * Real.cosh s - s) / Real.sinh s ^ 2) s := fun s hs ↦ by
    have hs_pos : 0 < s := hx.trans hs.1
    convert (hasDerivAt_id' s).mul (Real.hasDerivAt_coth hs_pos.ne') using 1
    rw [Real.coth_def]; field_simp [Real.sinh_ne_zero.mpr hs_pos.ne']; ring
  obtain ⟨η, hη, hh'⟩ := exists_hasDerivAt_eq_zero hxy hf_cont heq hf_deriv
  have hη_eq : Real.sinh η * Real.cosh η - η = 0 :=
    (div_eq_zero_iff.mp hh').resolve_right
      (pow_ne_zero 2 (Real.sinh_ne_zero.mpr (hx.trans hη.1).ne'))
  obtain ⟨ζ, hζ, hk'⟩ := exists_hasDerivAt_eq_zero (hx.trans hη.1)
    (by fun_prop : Continuous fun s ↦ Real.sinh s * Real.cosh s - s).continuousOn
    (by simp [hη_eq]) fun s _ ↦
      ((Real.hasDerivAt_sinh s).mul (Real.hasDerivAt_cosh s)).sub (hasDerivAt_id' s)
  have h1 : Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2 = 1 := by linear_combination hk'
  nlinarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr hζ.1), Real.cosh_sq_sub_sinh_sq ζ]

private lemma phi_has_at_most_two_pos_roots {α τ a₃ : ℝ} (hτ : τ ≠ 0) :
    ∀ x₁ x₂ x₃ : ℝ, 0 < x₁ → x₁ < x₂ → x₂ < x₃ →
      α * τ * Real.cosh x₁ + τ * x₁ * Real.sinh x₁ + α * a₃ = 0 →
      α * τ * Real.cosh x₂ + τ * x₂ * Real.sinh x₂ + α * a₃ = 0 →
      α * τ * Real.cosh x₃ + τ * x₃ * Real.sinh x₃ + α * a₃ = 0 → False := by
  intro x₁ x₂ x₃ hx₁ hx12 hx23 h1 h2 h3
  let Φ : ℝ → ℝ := fun x ↦ α * τ * Real.cosh x + τ * x * Real.sinh x + α * a₃
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (τ * ((α + 1) * Real.sinh x + x * Real.cosh x)) x :=
    fun x ↦ by
      convert (((Real.hasDerivAt_cosh x).const_mul (α * τ)).add
        (((hasDerivAt_id' x).const_mul τ).mul (Real.hasDerivAt_sinh x))).add_const
        (α * a₃) using 1; ring
  have hΦ_cont : Continuous Φ := by fun_prop
  obtain ⟨ξ₁, hξ1, hΦ'1⟩ :=
    exists_hasDerivAt_eq_zero hx12 hΦ_cont.continuousOn (h1.trans h2.symm) fun x _ ↦ hΦ_deriv x
  obtain ⟨ξ₂, hξ2, hΦ'2⟩ :=
    exists_hasDerivAt_eq_zero hx23 hΦ_cont.continuousOn (h2.trans h3.symm) fun x _ ↦ hΦ_deriv x
  have hξ1_pos : 0 < ξ₁ := hx₁.trans hξ1.1; have hξ12 : ξ₁ < ξ₂ := hξ1.2.trans hξ2.1
  have hcoth_eq : ξ₁ * Real.coth ξ₁ = ξ₂ * Real.coth ξ₂ := by
    have hs1 : Real.sinh ξ₁ ≠ 0 := Real.sinh_ne_zero.mpr hξ1_pos.ne'
    have hs2 : Real.sinh ξ₂ ≠ 0 := Real.sinh_ne_zero.mpr (hξ1_pos.trans hξ12).ne'
    have e1 := (mul_eq_zero.mp hΦ'1).resolve_left hτ
    have e2 := (mul_eq_zero.mp hΦ'2).resolve_left hτ
    rw [Real.coth_def, Real.coth_def]
    field_simp [hs1, hs2]; linear_combination Real.sinh ξ₂ * e1 - Real.sinh ξ₁ * e2
  exact hξ12.ne (mul_coth_injOn_Ioi hξ1_pos (hξ1_pos.trans hξ12) hcoth_eq)

private lemma continuousOn_dichotomy_const {f : ℝ → ℝ} {a b c₁ c₂ : ℝ} (hc : c₁ ≠ c₂)
    (hf : ContinuousOn f (Set.uIcc a b)) (hpm : ∀ s ∈ Set.uIcc a b, f s = c₁ ∨ f s = c₂) :
    f b = f a := by
  by_contra hne
  have hzero : (c₁ + c₂) / 2 ∈ Set.uIcc (f a) (f b) := by
    rcases hpm a left_mem_uIcc with ha | ha <;> rcases hpm b right_mem_uIcc with hb | hb
    · exact absurd (hb.trans ha.symm) hne
    · rw [ha, hb]; rcases le_total c₁ c₂ with h | h <;>
        [rw [uIcc_of_le h]; rw [uIcc_of_ge h]] <;> exact ⟨by linarith, by linarith⟩
    · rw [ha, hb]; rcases le_total c₂ c₁ with h | h <;>
        [rw [uIcc_of_le h]; rw [uIcc_of_ge h]] <;> exact ⟨by linarith, by linarith⟩
    · exact absurd (hb.trans ha.symm) hne
  obtain ⟨s, hs, hs_eq⟩ := intermediate_value_uIcc hf hzero
  rcases hpm s hs with hs1 | hs2 <;> exact hc (by linarith)

private lemma eq_neg_div_cosh_of_constDist_mem_hypConstCurvSet {a : LorentzSpace} {τ r a₀ b₀ : ℝ}
    {γ : ℝ → HypPlane} {I : Set ℝ} {u v : ℝ → ℝ} (hab₀ : a₀ < b₀) (hsub₀ : Set.Icc a₀ b₀ ⊆ I)
    (hr : 0 < r) (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hlift : ∀ t ∈ I, 0 < u t ∧ γ t = hypPsi (u t) (v t)) (hu_const : ∀ t ∈ I, u t = r)
    (hreg : ∀ t ∈ I, 0 < hypSpeed γ t) (hC : ∀ t ∈ I, γ t ∈ hypConstCurvSet a τ) :
    a.1 = -τ / Real.cosh r ∧ a.2 0 = 0 ∧ a.2 1 = 0 := by
  have hsh : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  have h_trig : ∀ s ∈ Set.Ioo a₀ b₀,
      a.2 0 * Real.cos (v s) + a.2 1 * Real.sin (v s) = (τ + a.1 * Real.cosh r) / Real.sinh r :=
    fun s hs ↦ by
      have hsI := hsub₀ (Ioo_subset_Icc_self hs); have hc := mem_hypConstCurvSet.mp (hC s hsI)
      rw [(hlift s hsI).2, hu_const s hsI, val_hypPsi, lorentzForm_plane, hypPsiVec_fst,
        hypPsiVec_snd_zero, hypPsiVec_snd_one] at hc
      rw [eq_div_iff hsh]; linarith
  have hv_ne : ∀ s ∈ Set.Ioo a₀ b₀, deriv v s ≠ 0 := fun s hs ↦ by
    have hsI := hsub₀ (Ioo_subset_Icc_self hs); have hnhds : Set.Ioo a₀ b₀ ∈ 𝓝 s :=
      Ioo_mem_nhds hs.1 hs.2
    have hdu : deriv u s = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnhds
        fun y hy ↦ hu_const y (hsub₀ (Ioo_subset_Icc_self hy)))]; simp
    have hev_γ : (fun y ↦ (γ y).toHyperboloid.1) =ᶠ[𝓝 s]
        (fun y ↦ (hypPsi (u y) (v y)).toHyperboloid.1) := Filter.eventually_of_mem hnhds
      fun y hy ↦ congrArg (fun p : HypPlane ↦ p.toHyperboloid.1)
        (hlift y (hsub₀ (Ioo_subset_Icc_self hy))).2
    have hsp' : 0 < hypSpeed (fun y ↦ hypPsi (u y) (v y)) s := by
      simpa only [hypSpeed_def, hev_γ.deriv_eq] using hreg s hsI
    rw [hypSpeed_hypPsi ((hu s hsI).differentiableAt (by decide))
      ((hv s hsI).differentiableAt (by decide)), hdu] at hsp'
    intro hdv; simp [hdv] at hsp'
  have h_orth : ∀ s ∈ Set.Ioo a₀ b₀, -a.2 0 * Real.sin (v s) + a.2 1 * Real.cos (v s) = 0 :=
    fun s hs ↦ by
      have hv' := ((hv s (hsub₀ (Ioo_subset_Icc_self hs))).differentiableAt (by decide)).hasDerivAt
      have hd : HasDerivAt (fun y ↦ a.2 0 * Real.cos (v y) + a.2 1 * Real.sin (v y))
          ((-a.2 0 * Real.sin (v s) + a.2 1 * Real.cos (v s)) * deriv v s) s := by
        convert (((Real.hasDerivAt_cos (v s)).comp s hv').const_mul (a.2 0)).add
          (((Real.hasDerivAt_sin (v s)).comp s hv').const_mul (a.2 1)) using 1 <;> [rfl; ring]
      have hz : deriv (fun y ↦ a.2 0 * Real.cos (v y) + a.2 1 * Real.sin (v y)) s = 0 := by
        rw [Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) h_trig)]
        simp
      rw [hd.deriv] at hz; exact (mul_eq_zero.mp hz).resolve_right (hv_ne s hs)
  set m : ℝ := (a₀ + b₀) / 2
  have hm : m ∈ Set.Ioo a₀ b₀ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hv' := ((hv m (hsub₀ (Ioo_subset_Icc_self hm))).differentiableAt (by decide)).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ -a.2 0 * Real.sin (v y) + a.2 1 * Real.cos (v y))
      ((-a.2 0 * Real.cos (v m) - a.2 1 * Real.sin (v m)) * deriv v m) m := by
    convert (((Real.hasDerivAt_sin (v m)).comp m hv').const_mul (-a.2 0)).add
      (((Real.hasDerivAt_cos (v m)).comp m hv').const_mul (a.2 1)) using 1 <;> [rfl; ring]
  have hz2 : deriv (fun y ↦ -a.2 0 * Real.sin (v y) + a.2 1 * Real.cos (v y)) m = 0 := by
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) h_orth)]
    simp
  rw [hd2.deriv] at hz2
  have hA : a.2 0 * Real.cos (v m) + a.2 1 * Real.sin (v m) = 0 := by
    have := (mul_eq_zero.mp hz2).resolve_right (hv_ne m hm); linarith
  have hB : -a.2 0 * Real.sin (v m) + a.2 1 * Real.cos (v m) = 0 := h_orth m hm
  have h_pos := h_trig m hm; rw [hA] at h_pos; have hcs := Real.cos_sq_add_sin_sq (v m)
  refine ⟨by rw [eq_div_iff (Real.cosh_pos r).ne']; have :=
    (div_eq_zero_iff.mp h_pos.symm).resolve_right hsh; linarith,
    by linear_combination Real.cos (v m) * hA - Real.sin (v m) * hB - a.2 0 * hcs,
    by linear_combination Real.sin (v m) * hA + Real.cos (v m) * hB - a.2 1 * hcs⟩

/-- Under the standing assumption `α ≠ 0`, any regular `C^2` `α`-stationary curve `γ` on a
nondegenerate convex interval `I` (`a₀ < b₀`, `[a₀, b₀] ⊆ I`) lying in
`hypConstCurvSet a τ` (`τ^2 + ⟨a, a⟩_{-1} > 0`) is either:
1. a segment of a geodesic passing through `hypNorthPole` (`τ = 0`, `hypNorthPole ∈ C_{a,0}`,
   `γ(t) = hypPsi (u t) v₀` with `u t > 0`), or
2. a circular arc centered at `hypNorthPole` (`τ ≠ 0`, `dist (γ t) hypNorthPole = r > 0`, and
   `α = -r * Real.coth r`). -/
theorem hyperbolic_constCurvature_stationary_classification {α : ℝ} (hα : α ≠ 0)
    {a : LorentzSpace} {τ : ℝ} (hpos : 0 < τ ^ 2 + TauCeti.lorentzForm a a)
    {γ : ℝ → HypPlane} {I : Set ℝ} (hI : Convex ℝ I) {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀)
    (hsub₀ : Set.Icc a₀ b₀ ⊆ I) (hC : ∀ t ∈ I, γ t ∈ hypConstCurvSet a τ)
    (hstat : IsHyperbolicStationary α γ I) :
    (τ = 0 ∧ hypNorthPole ∈ hypConstCurvSet a 0 ∧
      ∃ v₀ : ℝ, ∀ t ∈ I, ∃ u > 0, γ t = hypPsi u v₀) ∨
    (τ ≠ 0 ∧ ∃ r > 0, (∀ t ∈ I, dist (γ t) hypNorthPole = r) ∧ α = -r * Real.coth r) := by
  obtain ⟨hN, hγ, hreg, _⟩ := (isHyperbolicStationary_def α γ I).mp hstat
  have ht₀ : a₀ ∈ I := hsub₀ (left_mem_Icc.mpr hab₀.le)
  obtain ⟨u, v, hu, hv, hlift⟩ := exists_hypPsi_lift hI ht₀ hN hγ
  have hcurv_eq := (isHyperbolicStationary_iff_curvature hI hab₀ hsub₀ hN hγ hreg).mp hstat
  have heq_int : ∀ t ∈ interior I,
      α * τ * Real.cosh (u t) + τ * u t * Real.sinh (u t) + α * a.1 = 0 := fun t ht_int ↦ by
    have htI := interior_subset ht_int
    have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ hypConstCurvSet a τ :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ht_int) hC
    obtain ⟨hn_or, _, hn_dir⟩ :=
      hypCurvature_of_mem_hypConstCurvSet (hγ t htI) (hreg t htI) hmem hpos
    let lam : ℝ := 1 / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a)
    have hlam_ne : lam ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    have hdist_u : dist (γ t) hypNorthPole = u t := by
      rw [(hlift t htI).2, dist_hypPsi_northPole (hlift t htI).1.le (v t)]
    have hxi_p : TauCeti.lorentzForm (γ t).toHyperboloid.1 (hypRayTangent (γ t)) = 0 := by
      rw [(hlift t htI).2, val_hypPsi, hypRayTangent_hypPsi (hlift t htI).1 (v t)]
      exact lorentzForm_hypPsiVec_du (u t) (v t)
    have hxi_a : TauCeti.lorentzForm a (hypRayTangent (γ t)) =
        (τ * Real.cosh (u t) + a.1) / Real.sinh (u t) := by
      have hpa := mem_hypConstCurvSet.mp (hC t htI)
      rw [(hlift t htI).2, val_hypPsi, lorentzForm_plane, hypPsiVec_fst, hypPsiVec_snd_zero,
        hypPsiVec_snd_one] at hpa
      rw [(hlift t htI).2, hypRayTangent_hypPsi (hlift t htI).1 (v t), lorentzForm_plane]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsh : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr (hlift t htI).1).ne'
      rw [eq_div_iff hsh]; linear_combination Real.cosh (u t) * hpa +
        a.1 * Real.cosh_sq_sub_sinh_sq (u t)
    have hna_xi : TauCeti.lorentzForm (hypConstCurvNormal a τ (γ t)) (hypRayTangent (γ t)) =
        -lam * ((τ * Real.cosh (u t) + a.1) / Real.sinh (u t)) := by
      rw [hypConstCurvNormal_def]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hxi_p, hxi_a, mul_zero, zero_add]; dsimp only [lam]
    have hu_ne : u t ≠ 0 := (hlift t htI).1.ne'
    have hsh_ne : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr (hlift t htI).1).ne'
    rcases hn_or with hn_pos | hn_neg
    · have hst := hcurv_eq t htI; rw [hn_dir hn_pos, hn_pos, hna_xi, hdist_u] at hst
      dsimp only [lam] at hst; field_simp [hlam_ne, hu_ne, hsh_ne] at hst; linear_combination hst
    · have hk : hypCurvature γ t = -(τ / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a)) := by
        rw [hypCurvature_def, hn_neg, map_neg, neg_div, hypConstCurvNormal_def]
        simp only [map_add, map_smul, smul_eq_mul, lorentzForm_secondDeriv_pos (hγ t htI),
          (lorentzForm_constCurvSet_derivs (hγ t htI) hmem).2]
        field_simp [(hreg t htI).ne']; ring
      have hst := hcurv_eq t htI; rw [hk, hn_neg, map_neg, neg_apply, hna_xi, hdist_u] at hst
      dsimp only [lam] at hst; field_simp [hlam_ne, hu_ne, hsh_ne] at hst; linear_combination -hst
  have heq_I : ∀ t ∈ I, α * τ * Real.cosh (u t) + τ * u t * Real.sinh (u t) + α * a.1 = 0 := by
    intro t ht
    have : (𝓝[interior I] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_interior_of_convex_of_Icc hI hab₀ hsub₀ ht)
    have hu_c := (hu t ht).continuousAt
    have hcont : ContinuousAt
        (fun s ↦ α * τ * Real.cosh (u s) + τ * u s * Real.sinh (u s) + α * a.1) t :=
      ((continuousAt_const.mul (Real.continuous_cosh.continuousAt.comp hu_c)).add
        ((continuousAt_const.mul hu_c).mul (Real.continuous_sinh.continuousAt.comp hu_c))).add
        continuousAt_const
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (heq_int s hs).symm))
  by_cases hτ0 : τ = 0
  · left
    have ha1 : a.1 = 0 := by
      have h0 := heq_I a₀ ht₀; rw [hτ0] at h0; simp only [mul_zero, zero_mul, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left hα
    have hN_mem : hypNorthPole ∈ hypConstCurvSet a 0 := by
      rw [mem_hypConstCurvSet, val_hypNorthPole, lorentzForm_plane]; simp [ha1]
    have ha_pos : 0 < a.2 0 ^ 2 + a.2 1 ^ 2 := by
      have hp := hpos; rw [hτ0, lorentzForm_plane, ha1] at hp; linarith
    have horth_v : ∀ t ∈ I, a.2 0 * Real.cos (v t) + a.2 1 * Real.sin (v t) = 0 := fun t ht ↦ by
      have hc := mem_hypConstCurvSet.mp (hC t ht)
      rw [(hlift t ht).2, val_hypPsi, lorentzForm_plane, hypPsiVec_fst, hypPsiVec_snd_zero,
        hypPsiVec_snd_one, ha1, hτ0] at hc
      exact (mul_eq_zero.mp (by linear_combination hc : Real.sinh (u t) *
        (a.2 0 * Real.cos (v t) + a.2 1 * Real.sin (v t)) = 0)).resolve_left
        (Real.sinh_pos_iff.mpr (hlift t ht).1).ne'
    let R : ℝ := Real.sqrt (a.2 0 ^ 2 + a.2 1 ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr ha_pos
    have hpm : ∀ t ∈ I,
        (Real.cos (v t) = -a.2 1 / R ∧ Real.sin (v t) = a.2 0 / R) ∨
        (Real.cos (v t) = a.2 1 / R ∧ Real.sin (v t) = -a.2 0 / R) := fun t ht ↦ by
      have hunit_a : (a.2 0 / R) ^ 2 + (a.2 1 / R) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← Real.sq_sqrt ha_pos.le,
          div_self (pow_ne_zero 2 hR_pos.ne')]
      have horth' : (a.2 0 / R) * Real.cos (v t) + (a.2 1 / R) * Real.sin (v t) = 0 := by
        have := horth_v t ht; field_simp [hR_pos.ne']; linarith
      rcases ortho_second_col hunit_a (Real.cos_sq_add_sin_sq (v t)) horth' with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1, neg_div], h2⟩
      · exact Or.inr ⟨h1, by rw [h2, neg_div]⟩
    have htrig_const : ∀ t ∈ I, Real.cos (v t) = Real.cos (v a₀) ∧
        Real.sin (v t) = Real.sin (v a₀) := fun t ht ↦ by
      have hsub := hI.ordConnected.uIcc_subset ht₀ ht; refine ⟨?_, ?_⟩
      · by_cases h21 : -a.2 1 / R = a.2 1 / R
        · rcases hpm t ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hpm a₀ ht₀ with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
            linarith
        · exact continuousOn_dichotomy_const (f := fun s ↦ Real.cos (v s)) h21
            (fun s hs ↦ (Real.continuous_cos.continuousAt.comp
              (hv s (hsub hs)).continuousAt).continuousWithinAt)
            fun s hs ↦ (hpm s (hsub hs)).imp And.left And.left
      · by_cases h20 : a.2 0 / R = -a.2 0 / R
        · rcases hpm t ht with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hpm a₀ ht₀ with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
            linarith
        · exact continuousOn_dichotomy_const (f := fun s ↦ Real.sin (v s)) h20
            (fun s hs ↦ (Real.continuous_sin.continuousAt.comp
              (hv s (hsub hs)).continuousAt).continuousWithinAt)
            fun s hs ↦ (hpm s (hsub hs)).imp And.right And.right
    refine ⟨hτ0, hN_mem, v a₀, fun t ht ↦ ⟨u t, (hlift t ht).1, ?_⟩⟩
    apply TauCeti.HyperboloidSpace.ext; rw [(hlift t ht).2, val_hypPsi, val_hypPsi]
    exact lorentzSpace_ext rfl (by simp only [hypPsiVec_snd_zero, (htrig_const t ht).1])
      (by simp only [hypPsiVec_snd_one, (htrig_const t ht).2])
  · right
    set r : ℝ := u a₀; have hr : 0 < r := (hlift a₀ ht₀).1
    have hu_const : ∀ t ∈ I, u t = r := fun t ht ↦ by
      by_contra hne; have hsub := hI.ordConnected.uIcc_subset ht₀ ht
      have hu_cont : ContinuousOn u (Set.uIcc a₀ t) :=
        fun s hs ↦ (hu s (hsub hs)).continuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_uIcc hu_cont (by
          rw [uIcc_of_ge hlt.le]; exact ⟨by linarith, by linarith⟩ :
          (u t + r) / 2 ∈ Set.uIcc (u a₀) (u t))
        exact phi_has_at_most_two_pos_roots hτ0 (u t) ((u t + r) / 2) r (hlift t ht).1
          (by linarith) (by linarith) (heq_I t ht) (ht₂_eq ▸ heq_I t₂ (hsub ht₂)) (heq_I a₀ ht₀)
      · obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_uIcc hu_cont (by
          rw [uIcc_of_le hgt.le]; exact ⟨by linarith, by linarith⟩ :
          (r + u t) / 2 ∈ Set.uIcc (u a₀) (u t))
        exact phi_has_at_most_two_pos_roots hτ0 r ((r + u t) / 2) (u t) hr
          (by linarith) (by linarith) (heq_I a₀ ht₀) (ht₂_eq ▸ heq_I t₂ (hsub ht₂)) (heq_I t ht)
    have hdist_r : ∀ t ∈ I, dist (γ t) hypNorthPole = r := fun t ht ↦ by
      rw [(hlift t ht).2, hu_const t ht, dist_hypPsi_northPole hr.le (v t)]
    have hα_eq : α = -r * Real.coth r := by
      have ha1 := (eq_neg_div_cosh_of_constDist_mem_hypConstCurvSet hab₀ hsub₀ hr hu hv hlift
        hu_const hreg hC).1
      have hr0 := heq_I a₀ ht₀; rw [ha1] at hr0
      have hsh : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
      have h0 : Real.cosh r * (α * Real.cosh r + r * Real.sinh r) - α = 0 := by
        field_simp [(Real.cosh_pos r).ne'] at hr0
        exact (mul_eq_zero.mp (by linear_combination hr0 :
          τ * (Real.cosh r * (α * Real.cosh r + r * Real.sinh r) - α) = 0)).resolve_left hτ0
      have h2 : α * Real.sinh r + r * Real.cosh r = 0 := (mul_eq_zero.mp (by
        linear_combination h0 - α * Real.cosh_sq_sub_sinh_sq r :
        Real.sinh r * (α * Real.sinh r + r * Real.cosh r) = 0)).resolve_left hsh
      rw [Real.coth_def]; field_simp [hsh]; linarith
    exact ⟨hτ0, r, hr, hdist_r, hα_eq⟩

/-- Intrinsic Theorem `h-ccurv`: under `α ≠ 0`, any `α`-stationary curve `γ` on a nondegenerate
convex interval `I` (`a₀ < b₀`, `[a₀, b₀] ⊆ I`) with constant geodesic curvature
`hypCurvature γ t = κ` is either a radial geodesic ray segment (`κ = 0`, `γ(t) = hypPsi u v₀`) or
a centered circular arc (`1 < |κ|`, `dist (γ t) hypNorthPole = r > 0`, and
`α = -r * Real.coth r`). -/
theorem exists_geodesic_or_circle_of_const_curvature_stationary {α κ : ℝ} (hα : α ≠ 0)
    {γ : ℝ → HypPlane} {I : Set ℝ} (hI : Convex ℝ I) {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀)
    (hsub₀ : Set.Icc a₀ b₀ ⊆ I) (hκ : ∀ t ∈ I, hypCurvature γ t = κ)
    (hstat : IsHyperbolicStationary α γ I) :
    (κ = 0 ∧ ∃ v₀ : ℝ, ∀ t ∈ I, ∃ u > 0, γ t = hypPsi u v₀) ∨
      (1 < |κ| ∧ ∃ r > 0, (∀ t ∈ I, dist (γ t) hypNorthPole = r) ∧ α = -r * Real.coth r) := by
  obtain ⟨hN, hγ, hreg, _⟩ := (isHyperbolicStationary_def α γ I).mp hstat
  have ht₀ : a₀ ∈ I := hsub₀ (left_mem_Icc.mpr hab₀.le)
  obtain ⟨a, τ, hδ, hpos, hκ_eq, hC, _⟩ :=
    exists_hypConstCurvSet_of_const_curvature hI ht₀ hγ hreg hκ
  rcases hyperbolic_constCurvature_stationary_classification hα hpos hI hab₀ hsub₀ hC hstat with
      ⟨rfl, -, hv₀⟩ | ⟨hτ, r, hr, hdist, hα_eq⟩
  · exact Or.inl ⟨by simpa using hκ_eq, hv₀⟩
  · obtain ⟨u, v, hu, hv, hlift⟩ := exists_hypPsi_lift hI ht₀ hN hγ
    have hu_const : ∀ t ∈ I, u t = r := fun t ht ↦ by
      have h := hdist t ht
      rw [(hlift t ht).2, dist_hypPsi_northPole (hlift t ht).1.le (v t)] at h
      exact h
    obtain ⟨ha1, ha20, ha21⟩ := eq_neg_div_cosh_of_constDist_mem_hypConstCurvSet hab₀ hsub₀ hr
      hu hv hlift hu_const hreg hC
    have haa_neg : TauCeti.lorentzForm a a < 0 := by
      rw [lorentzForm_plane, ha20, ha21, ha1]
      have hne : -τ / Real.cosh r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hτ) (Real.cosh_pos r).ne'
      linarith [sq_pos_of_ne_zero hne]
    have haa : TauCeti.lorentzForm a a = -1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
      rcases hδ with h | h | h <;> linarith
    have hτ_sq : 1 < τ ^ 2 := by rw [haa] at hpos; linarith
    have hκ_sq : 1 < κ ^ 2 := by
      rw [hκ_eq, haa, div_pow, Real.sq_sqrt (by linarith), one_lt_div (by linarith)]; linarith
    refine Or.inr ⟨?_, r, hr, hdist, hα_eq⟩
    rw [← sq_abs] at hκ_sq; nlinarith [abs_nonneg κ]

private lemma hypCurve_of_coords (f₀ f₁ f₂ f₀' f₁' f₂' : ℝ → ℝ)
    (hc0 : ContDiff ℝ 2 f₀) (hc1 : ContDiff ℝ 2 f₁) (hc2 : ContDiff ℝ 2 f₂)
    (hd0 : ∀ t, HasDerivAt f₀ (f₀' t) t) (hd1 : ∀ t, HasDerivAt f₁ (f₁' t) t)
    (hd2 : ∀ t, HasDerivAt f₂ (f₂' t) t) (hpos : ∀ t, 0 < f₀ t)
    (hmq : ∀ t, f₀ t ^ 2 - (f₁ t ^ 2 + f₂ t ^ 2) = 1)
    (hsp : ∀ t, 0 < f₁' t ^ 2 + f₂' t ^ 2 - f₀' t ^ 2) :
    ∃ γ : ℝ → HypPlane,
      (∀ t, (γ t).toHyperboloid.1 = (f₀ t, !₂[f₁ t, f₂ t])) ∧
      (∀ t, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
      (∀ t, 0 < hypSpeed γ t) ∧
      (∀ t, deriv (fun s ↦ (γ s).toHyperboloid.1) t = (f₀' t, !₂[f₁' t, f₂' t])) := by
  have hmem : ∀ t, (f₀ t, !₂[f₁ t, f₂ t]) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      refine ⟨hpos t, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; exact hmq t
  let γ : ℝ → HypPlane := fun t ↦ TauCeti.HyperboloidSpace.ofHyperboloid ⟨_, hmem t⟩
  let e₀ : LorentzSpace := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  let e₁ : LorentzSpace := (0, !₂[1, 0]); let e₂ : LorentzSpace := (0, !₂[0, 1])
  have hdecomp : (fun s ↦ (γ s).toHyperboloid.1) =
      fun s ↦ f₀ s • e₀ + f₁ s • e₁ + f₂ s • e₂ :=
    funext fun s ↦ lorentzSpace_ext (by simp [γ, e₀, e₁, e₂]) (by simp [γ, e₀, e₁, e₂])
      (by simp [γ, e₀, e₁, e₂])
  have hc : ∀ t, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t := fun t ↦ by
    rw [hdecomp]; exact ((hc0.contDiffAt.smul contDiffAt_const).add
      (hc1.contDiffAt.smul contDiffAt_const)).add (hc2.contDiffAt.smul contDiffAt_const)
  have hderiv : ∀ t, deriv (fun s ↦ (γ s).toHyperboloid.1) t = (f₀' t, !₂[f₁' t, f₂' t]) :=
    fun t ↦ by
      have hD : HasDerivAt (fun s ↦ f₀ s • e₀ + f₁ s • e₁ + f₂ s • e₂)
          (f₀' t • e₀ + f₁' t • e₁ + f₂' t • e₂) t :=
        (((hd0 t).smul_const e₀).add ((hd1 t).smul_const e₁)).add ((hd2 t).smul_const e₂)
      rw [hdecomp, hD.deriv]
      exact lorentzSpace_ext (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂])
  have hsp_pos : ∀ t, 0 < hypSpeed γ t := fun t ↦ by
    rw [hypSpeed_def, hderiv t, lorentzForm_plane]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [← sq, ← sq, ← sq]
    exact Real.sqrt_pos.mpr (hsp t)
  exact ⟨γ, fun _ ↦ rfl, hc, hsp_pos, hderiv⟩

/-- Section 2.2 Remark (constant-curvature curves through `hypNorthPole`):
1. `hypNorthPole ∈ hypConstCurvSet a τ ↔ a.1 = -τ`.
2. Regular `C^2` curves in `hypConstCurvSet a τ` passing through `hypNorthPole` exist in all four
   curvature regimes (`δ = 1, τ = 0` geodesic; `δ = 1, τ ≠ 0` equidistant line; `δ = 0, τ ≠ 0`
   horocycle; `δ = -1, |τ| > 1` circle).
3. Under `α ≠ 0`, any `α`-stationary curve on a nondegenerate convex interval `I` lying in
   `hypConstCurvSet a τ` with `hypNorthPole ∈ hypConstCurvSet a τ` and `0 < τ^2 + ⟨a, a⟩_{-1}`
   must satisfy `τ = 0` (so only geodesics can be `α`-stationary). -/
theorem hypConstCurvSet_through_northPole_classification :
    (∀ (a : LorentzSpace) (τ : ℝ), hypNorthPole ∈ hypConstCurvSet a τ ↔ a.1 = -τ) ∧
      (∃ (a : LorentzSpace) (τ : ℝ) (γ : ℝ → HypPlane),
        TauCeti.lorentzForm a a = 1 ∧ τ = 0 ∧ γ 0 = hypNorthPole ∧
        (∀ t : ℝ, γ t ∈ hypConstCurvSet a τ) ∧
        (∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
        (∀ t : ℝ, 0 < hypSpeed γ t)) ∧
      (∃ (a : LorentzSpace) (τ : ℝ) (γ : ℝ → HypPlane),
        TauCeti.lorentzForm a a = 1 ∧ τ ≠ 0 ∧ γ 0 = hypNorthPole ∧
        (∀ t : ℝ, γ t ∈ hypConstCurvSet a τ) ∧
        (∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
        (∀ t : ℝ, 0 < hypSpeed γ t)) ∧
      (∃ (a : LorentzSpace) (τ : ℝ) (γ : ℝ → HypPlane),
        TauCeti.lorentzForm a a = 0 ∧ τ ≠ 0 ∧ γ 0 = hypNorthPole ∧
        (∀ t : ℝ, γ t ∈ hypConstCurvSet a τ) ∧
        (∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
        (∀ t : ℝ, 0 < hypSpeed γ t)) ∧
      (∃ (a : LorentzSpace) (τ : ℝ) (γ : ℝ → HypPlane),
        TauCeti.lorentzForm a a = -1 ∧ 1 < |τ| ∧ γ 0 = hypNorthPole ∧
        (∀ t : ℝ, γ t ∈ hypConstCurvSet a τ) ∧
        (∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
        (∀ t : ℝ, 0 < hypSpeed γ t)) ∧
      (∀ {α : ℝ}, α ≠ 0 → ∀ {a : LorentzSpace} {τ : ℝ},
        hypNorthPole ∈ hypConstCurvSet a τ → 0 < τ ^ 2 + TauCeti.lorentzForm a a →
        ∀ {γ : ℝ → HypPlane} {I : Set ℝ}, Convex ℝ I → ∀ {a₀ b₀ : ℝ}, a₀ < b₀ →
          Set.Icc a₀ b₀ ⊆ I → (∀ t ∈ I, γ t ∈ hypConstCurvSet a τ) →
          IsHyperbolicStationary α γ I → τ = 0) := by
  have hmem_iff : ∀ (a : LorentzSpace) (τ : ℝ), hypNorthPole ∈ hypConstCurvSet a τ ↔ a.1 = -τ :=
    fun a τ ↦ by
      rw [mem_hypConstCurvSet, val_hypNorthPole, lorentzForm_plane]; simp [neg_eq_iff_eq_neg]
  refine ⟨hmem_iff, ?_, ?_, ?_, ?_, ?_⟩
  · let a : LorentzSpace := (0, !₂[1, 0])
    refine ⟨a, 0, fun t ↦ hypPsi t (Real.pi / 2), by rw [lorentzForm_plane]; simp [a], rfl,
      hypPsi_zero _, fun t ↦ by rw [mem_hypConstCurvSet, val_hypPsi, lorentzForm_plane]; simp [a],
      fun t ↦ (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
        (contDiffAt_id.prodMk contDiffAt_const),
      fun t ↦ by
        rw [hypSpeed_hypPsi (u := fun s ↦ s) (v := fun _ ↦ Real.pi / 2)
          differentiableAt_fun_id (differentiableAt_const _)]
        simp⟩
  · let a : LorentzSpace := (-1, !₂[Real.sqrt 2, 0])
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    obtain ⟨γ, hval, hc, hsp, _⟩ := hypCurve_of_coords (fun s ↦ 2 * Real.cosh s - 1)
      (fun s ↦ Real.sqrt 2 * (1 - Real.cosh s)) (fun s ↦ Real.sqrt 2 * Real.sinh s)
      (fun s ↦ 2 * Real.sinh s) (fun s ↦ -Real.sqrt 2 * Real.sinh s)
      (fun s ↦ Real.sqrt 2 * Real.cosh s) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t ↦ by simpa using ((Real.hasDerivAt_cosh t).const_mul 2).sub_const 1)
      (fun t ↦ by simpa [neg_mul] using
        ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cosh t)).const_mul (Real.sqrt 2))
      (fun t ↦ (Real.hasDerivAt_sinh t).const_mul (Real.sqrt 2))
      (fun t ↦ by linarith [Real.one_le_cosh t])
      (fun t ↦ by simp only [mul_pow, h2]; linear_combination 2 * Real.cosh_sq_sub_sinh_sq t)
      (fun t ↦ by
        simp only [neg_mul, neg_sq, mul_pow, h2]; have := Real.cosh_sq_sub_sinh_sq t; linarith)
    refine ⟨a, 1, γ, by rw [lorentzForm_plane]; norm_num [a], one_ne_zero,
      TauCeti.HyperboloidSpace.ext (by
        rw [hval 0, val_hypNorthPole]; exact lorentzSpace_ext (by norm_num) (by simp) (by simp)),
      fun t ↦ by
        rw [mem_hypConstCurvSet, hval t, lorentzForm_plane]
        simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (1 - Real.cosh t) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      hc, hsp⟩
  · let a : LorentzSpace := (1, !₂[1, 0])
    obtain ⟨γ, hval, hc, hsp, _⟩ := hypCurve_of_coords (fun s ↦ 1 + s ^ 2 / 2)
      (fun s ↦ s ^ 2 / 2) (fun s ↦ s) (fun s ↦ s) (fun s ↦ s) (fun _ ↦ 1)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t ↦ by
        convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 2) using 1; ring)
      (fun t ↦ by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring)
      (fun t ↦ hasDerivAt_id t) (fun t ↦ by positivity) (fun t ↦ by ring) (fun t ↦ by norm_num)
    refine ⟨a, -1, γ, by rw [lorentzForm_plane]; norm_num [a], by norm_num,
      TauCeti.HyperboloidSpace.ext (by
        rw [hval 0, val_hypNorthPole]; exact lorentzSpace_ext (by simp) (by simp) (by simp)),
      fun t ↦ by rw [mem_hypConstCurvSet, hval t, lorentzForm_plane]; simp [a], hc, hsp⟩
  · let a : LorentzSpace := (2, !₂[Real.sqrt 3, 0])
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    obtain ⟨γ, hval, hc, hsp, _⟩ := hypCurve_of_coords (fun s ↦ 4 - 3 * Real.cos s)
      (fun s ↦ 2 * Real.sqrt 3 * (1 - Real.cos s)) (fun s ↦ Real.sqrt 3 * Real.sin s)
      (fun s ↦ 3 * Real.sin s) (fun s ↦ 2 * Real.sqrt 3 * Real.sin s)
      (fun s ↦ Real.sqrt 3 * Real.cos s) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t ↦ by
        convert (hasDerivAt_const t (4 : ℝ)).sub ((Real.hasDerivAt_cos t).const_mul 3) using 1
        ring)
      (fun t ↦ by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul
          (2 * Real.sqrt 3) using 1; ring)
      (fun t ↦ (Real.hasDerivAt_sin t).const_mul (Real.sqrt 3))
      (fun t ↦ by linarith [Real.cos_le_one t])
      (fun t ↦ by simp only [mul_pow, h3]; linear_combination -3 * Real.cos_sq_add_sin_sq t)
      (fun t ↦ by simp only [mul_pow, h3]; have := Real.cos_sq_add_sin_sq t; linarith)
    refine ⟨a, -2, γ, by rw [lorentzForm_plane]; norm_num [a], by norm_num,
      TauCeti.HyperboloidSpace.ext (by
        rw [hval 0, val_hypNorthPole]; exact lorentzSpace_ext (by norm_num) (by simp) (by simp)),
      fun t ↦ by
        rw [mem_hypConstCurvSet, hval t, lorentzForm_plane]
        simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination 2 * (1 - Real.cos t) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      hc, hsp⟩
  · intro α hα a τ hN_mem hpos γ I hI a₀ b₀ hab₀ hsub₀ hC hstat
    rcases hyperbolic_constCurvature_stationary_classification hα hpos hI hab₀ hsub₀ hC hstat with
        ⟨rfl, -⟩ | ⟨_, r, hr, hdist, _⟩
    · rfl
    · obtain ⟨hN, hγ, hreg, _⟩ := (isHyperbolicStationary_def α γ I).mp hstat
      obtain ⟨u, v, hu, hv, hlift⟩ := exists_hypPsi_lift hI (hsub₀ (left_mem_Icc.mpr hab₀.le)) hN hγ
      have ha1 := (eq_neg_div_cosh_of_constDist_mem_hypConstCurvSet hab₀ hsub₀ hr hu hv hlift
        (fun t ht ↦ by
          have h := hdist t ht
          rwa [(hlift t ht).2, dist_hypPsi_northPole (hlift t ht).1.le (v t)] at h) hreg hC).1
      have hmul : τ * (Real.cosh r - 1) = 0 := by
        have h1 : -τ / Real.cosh r = -τ := ha1.symm.trans ((hmem_iff a τ).mp hN_mem)
        have h2 : -τ = -τ * Real.cosh r := (div_eq_iff (Real.cosh_pos r).ne').mp h1
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right
        (sub_ne_zero.mpr (Real.one_lt_cosh.mpr hr.ne').ne')

end Papers.arxiv_2510_00544
