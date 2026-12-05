module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2501_15342.FacetingEnergy

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases

/-!
# $2N$-Front Spliced Quasi-Equilibria, Exponential Collar Residuals, and Symmetric Closure

$2N$-front spliced heteroclinic curvature profiles, smooth $1$-periodic extensions, unconditional
$C^2$ exponential collar error bounds for the Allen–Cahn heteroclinic cutoff profile, periodic
outside-collar vanishing and exponential $O(e^{-\nu / \alpha})$ variational residual bounds, and
explicit $N$-fold symmetric admissible closed-curve quasi-equilibria for all $N \ge 2$ (and in
particular all $N \ge 3$) in `arXiv:2501.15342v1` (*Quasisteady patterns in interfaces: Folding and
Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized under standard Lean
axioms.

## Main declarations

- `upFrontIdx`, `downFrontIdx`, `splicedFrontCurv`, `periodicSplicedFrontCurv`,
  `frontTransitionCollars`, `periodicFrontTransitionCollars`: $2N$-front spliced curvature,
  $1$-periodic lift, and transition-collar unions.
- `splicedFrontCurv_zero_and_one`, `periodicSplicedFrontCurv_smooth_periodic`,
  `splicedFrontCurv_eq_const_on_upperPlateau`, `splicedFrontCurv_eq_zero_on_lowerPlateau`,
  `splicedFrontCurv_eq_upFront_core`, `splicedFrontCurv_eq_downFront_core`: boundary vanishing,
  $C^\infty$ $1$-periodicity, $N$ upper and interior lower plateaus, and core front agreement.
- `allenCahn_cutoffFrontProfile_collar_exp_bound_ell`,
  `allenCahn_cutoffFrontProfile_collar_exp_bound`: unconditional $C^2$ exponential collar tail
  estimates in $\ell$ ($O(e^{-\kappa_* g_0 \ell})$) and in $\alpha$ ($O(e^{-\nu / \alpha})$).
- `facetingIntrinsicGrad_splicedFrontCurv_eq_zero_outside`,
  `facetingIntrinsicGrad_periodicSplicedFrontCurv_eq_zero_outside`,
  `facetingIntrinsicGrad_periodicSplicedFrontCurv_allenCahn_exp_bound_ell`,
  `facetingIntrinsicGrad_periodicSplicedFrontCurv_allenCahn_exp_bound`: outside-collar residual
  vanishing and unconditional global exponential variational residual bounds on the $1$-periodic
  spliced profile.

## Source correspondence

Section 4.1 (`IA.tex:827-852`: `\eqref{e:psi_h}` and Figure 3):
- `allenCahn_cutoffFrontProfile_collar_exp_bound_ell`,
  `allenCahn_cutoffFrontProfile_collar_exp_bound`: `\eqref{e:psi_h}` and `IA.tex:837`.
- `splicedFrontCurv`, `periodicSplicedFrontCurv`, plateaus, and core agreement: `IA.tex:838-841`.
- `facetingIntrinsicGrad_splicedFrontCurv_eq_zero_outside`,
  `facetingIntrinsicGrad_periodicSplicedFrontCurv_eq_zero_outside`,
  `facetingIntrinsicGrad_periodicSplicedFrontCurv_allenCahn_exp_bound`: `IA.tex:847-852`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Set TauCeti TauCeti.CircleSobolev
open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Internal calculus and circle-Sobolev helpers -/

private lemma surfaceGrad_congr_nhds {g f₁ f₂ : ℝ → ℝ} {s : ℝ} (h : f₁ =ᶠ[𝓝 s] f₂) :
    surfaceGrad g f₁ s = surfaceGrad g f₂ s := by
  rw [surfaceGrad_real_apply, surfaceGrad_real_apply, h.deriv_eq]

private lemma surfaceLaplacian_congr_nhds {g f₁ f₂ : ℝ → ℝ} {s : ℝ} (h : f₁ =ᶠ[𝓝 s] f₂) :
    surfaceLaplacian g f₁ s = surfaceLaplacian g f₂ s := by
  rw [surfaceLaplacian_def, surfaceLaplacian_def]
  exact surfaceGrad_congr_nhds (h.eventually_nhds.mono fun _ hu ↦ surfaceGrad_congr_nhds hu)

private lemma deriv_symm_of_even_reflect {W : ℝ → ℝ} {κs : ℝ} (hW : ContDiff ℝ 1 W)
    (hW_symm : ∀ y, W (κs - y) = W y) (y : ℝ) : deriv W (κs - y) = -deriv W y := by
  have hd : HasDerivAt (fun x ↦ W (κs - x)) (-deriv W (κs - y)) y :=
    ((hW.differentiable one_ne_zero (κs - y)).hasDerivAt.comp y
      ((hasDerivAt_const y κs).sub (hasDerivAt_id' y))).congr_deriv (by ring)
  have hd' : deriv (fun x ↦ W (κs - x)) y = deriv W y := by rw [funext hW_symm]
  linarith [hd.deriv]

private lemma surfaceGrad_shift_const {g₀ c : ℝ} (f : ℝ → ℝ) (s : ℝ) :
    surfaceGrad (fun _ ↦ g₀) (fun u ↦ f (u - c)) s = surfaceGrad (fun _ ↦ g₀) f (s - c) := by
  simp [surfaceGrad_real_apply, deriv_comp_sub_const]

private lemma surfaceLaplacian_shift_const {g₀ c : ℝ} (f : ℝ → ℝ) (s : ℝ) :
    surfaceLaplacian (fun _ ↦ g₀) (fun u ↦ f (u - c)) s =
      surfaceLaplacian (fun _ ↦ g₀) f (s - c) := by
  rw [surfaceLaplacian_def, funext (surfaceGrad_shift_const f), surfaceGrad_shift_const,
    ← surfaceLaplacian_def]

private lemma surfaceGrad_const_sub_shift {g₀ κs c : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (s : ℝ) :
    surfaceGrad (fun _ ↦ g₀) (fun u ↦ κs - f (u - c)) s = -surfaceGrad (fun _ ↦ g₀) f (s - c) := by
  have hd : DifferentiableAt ℝ (fun u ↦ f (u - c)) s :=
    (hf (s - c)).comp s (differentiableAt_id.sub_const c)
  rw [surfaceGrad_sub (differentiableAt_const _) hd _, surfaceGrad_const, zero_sub,
    surfaceGrad_shift_const]

private lemma surfaceLaplacian_const_sub_shift {g₀ κs c : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s : ℝ) :
    surfaceLaplacian (fun _ ↦ g₀) (fun u ↦ κs - f (u - c)) s =
      -surfaceLaplacian (fun _ ↦ g₀) f (s - c) := by
  rw [surfaceLaplacian_def, funext (surfaceGrad_const_sub_shift (hf.differentiable (by norm_num))),
    surfaceGrad_neg, surfaceGrad_shift_const, ← surfaceLaplacian_def]

private lemma surfaceLaplacian_mul_const_speed {g₀ : ℝ} (hg₀ : g₀ ≠ 0) {φ f : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f) (z : ℝ) :
    let g : ℝ → ℝ := fun _ ↦ g₀
    surfaceLaplacian g (fun u ↦ φ u * f u) z =
      surfaceLaplacian g φ z * f z + 2 * surfaceGrad g φ z * surfaceGrad g f z +
        φ z * surfaceLaplacian g f z := by
  intro g
  have h1 : (surfaceGrad g fun u ↦ φ u * f u) =
      fun u ↦ surfaceGrad g φ u * f u + φ u * surfaceGrad g f u :=
    funext fun u ↦ surfaceGrad_mul (hφ.differentiable (by norm_num) u)
      (hf.differentiable (by norm_num) u) g
  have hdφ : DifferentiableAt ℝ (surfaceGrad g φ) z :=
    (contDiff_surfaceGrad_of (n := 1) contDiff_const le_rfl (fun _ ↦ hg₀) hφ
      (by norm_num)).differentiable one_ne_zero z
  have hdf : DifferentiableAt ℝ (surfaceGrad g f) z :=
    (contDiff_surfaceGrad_of (n := 1) contDiff_const le_rfl (fun _ ↦ hg₀) hf
      (by norm_num)).differentiable one_ne_zero z
  have hφd : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
  have hfd : DifferentiableAt ℝ f z := hf.differentiable (by norm_num) z
  rw [surfaceLaplacian_def, h1, surfaceGrad_add (hdφ.fun_mul hfd) (hφd.fun_mul hdf) g,
    surfaceGrad_mul hdφ hfd g, surfaceGrad_mul hφd hdf g, ← surfaceLaplacian_def,
    ← surfaceLaplacian_def]
  ring

/-! ### 1. $2N$-front spliced curvature, plateaus, core agreement, and $1$-periodic lift -/

/-- Even front index $2m \in \mathrm{Fin}(2N)$ (up-front) associated to $m \in \mathrm{Fin}\,N$. -/
def upFrontIdx {N : ℕ} (m : Fin N) : Fin (2 * N) := ⟨2 * m.1, by omega⟩

/-- Odd front index $2m + 1 \in \mathrm{Fin}(2N)$ (down-front) associated to
$m \in \mathrm{Fin}\,N$. -/
def downFrontIdx {N : ℕ} (m : Fin N) : Fin (2 * N) := ⟨2 * m.1 + 1, by omega⟩

@[simp] lemma val_upFrontIdx {N : ℕ} (m : Fin N) : (upFrontIdx m).1 = 2 * m.1 := rfl
@[simp] lemma val_downFrontIdx {N : ℕ} (m : Fin N) : (downFrontIdx m).1 = 2 * m.1 + 1 := rfl

private def frontPairEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun | Sum.inl m => upFrontIdx m | Sum.inr m => downFrontIdx m
  invFun i := if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv x := by
    rcases x with m | m <;> dsimp only <;> split_ifs with h
    · congr 1; ext; simp only [val_upFrontIdx]; omega
    · exfalso; exact h (by simp only [val_upFrontIdx]; omega)
    · exfalso; simp only [val_downFrontIdx] at h; omega
    · congr 1; ext; simp only [val_downFrontIdx]; omega
  right_inv i := by
    dsimp only; split_ifs with h <;> ext <;> simp only [val_upFrontIdx, val_downFrontIdx] <;> omega

/-- $2N$-front spliced curvature $\psi_N(s) = \sum_{i=0}^{2N-1} (-1)^i \tilde\psi_h(s - p_i)$. -/
noncomputable def splicedFrontCurv (N : ℕ) (p : Fin (2 * N) → ℝ) (ψtilde : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin (2 * N), (-1 : ℝ) ^ i.1 * ψtilde (s - p i)

lemma splicedFrontCurv_def (N : ℕ) (p : Fin (2 * N) → ℝ) (ψtilde : ℝ → ℝ) (s : ℝ) :
    splicedFrontCurv N p ψtilde s = ∑ i : Fin (2 * N), (-1 : ℝ) ^ i.1 * ψtilde (s - p i) := rfl

/-- Decomposition of `splicedFrontCurv` into $N$ up-down front pairs
$\sum_{m=0}^{N-1} \bigl(\tilde\psi_h(s - p_{2m}) - \tilde\psi_h(s - p_{2m+1})\bigr)$. -/
theorem splicedFrontCurv_eq_sum_pairs (N : ℕ) (p : Fin (2 * N) → ℝ) (ψtilde : ℝ → ℝ) (s : ℝ) :
    splicedFrontCurv N p ψtilde s =
      ∑ m : Fin N, (ψtilde (s - p (upFrontIdx m)) - ψtilde (s - p (downFrontIdx m))) := by
  rw [splicedFrontCurv_def, ← (frontPairEquiv N).sum_comp, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [frontPairEquiv, Equiv.coe_fn_mk, val_upFrontIdx, val_downFrontIdx, pow_add, pow_mul,
    neg_one_sq, one_pow, pow_one]; ring

private lemma pairTerm_eq_zero_left {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) {u : ℝ}
    (hu : u ≤ p (upFrontIdx m) - 2 * α * ℓ) :
    ψtilde (u - p (upFrontIdx m)) - ψtilde (u - p (downFrontIdx m)) = 0 := by
  have hsep := hp_sep (upFrontIdx m) (downFrontIdx m) (by change 2 * m.1 < 2 * m.1 + 1; omega)
  rw [hprof.eq_zero_left _ (by linarith), hprof.eq_zero_left _ (by linarith), sub_self]

private lemma pairTerm_eq_zero_right {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) {u : ℝ}
    (hu : p (downFrontIdx m) + 2 * α * ℓ ≤ u) :
    ψtilde (u - p (upFrontIdx m)) - ψtilde (u - p (downFrontIdx m)) = 0 := by
  have hsep := hp_sep (upFrontIdx m) (downFrontIdx m) (by change 2 * m.1 < 2 * m.1 + 1; omega)
  rw [hprof.eq_const_right _ (by linarith), hprof.eq_const_right _ (by linarith), sub_self]

/-- Left-margin vanishing: `splicedFrontCurv` vanishes identically to the left of
$\min_i p_i - 2\alpha\ell$ (in particular on $(-\infty, 0]$ when $2\alpha\ell < p_i$). -/
theorem splicedFrontCurv_eq_zero_of_le_left {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) {s : ℝ}
    (hs : ∀ i, s ≤ p i - 2 * α * ℓ) :
    splicedFrontCurv N p ψtilde s = 0 := by
  rw [splicedFrontCurv_eq_sum_pairs]
  exact Finset.sum_eq_zero fun m _ ↦ pairTerm_eq_zero_left hprof hαℓ hp_sep m (hs (upFrontIdx m))

/-- Right-margin vanishing: `splicedFrontCurv` vanishes identically to the right of
$\max_i p_i + 2\alpha\ell$ (in particular on $[1, \infty)$ when $p_i < 1 - 2\alpha\ell$). -/
theorem splicedFrontCurv_eq_zero_of_ge_right {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) {s : ℝ}
    (hs : ∀ i, p i + 2 * α * ℓ ≤ s) :
    splicedFrontCurv N p ψtilde s = 0 := by
  rw [splicedFrontCurv_eq_sum_pairs]
  exact Finset.sum_eq_zero fun m _ ↦ pairTerm_eq_zero_right hprof hαℓ hp_sep m (hs (downFrontIdx m))

/-- Boundary vanishing $\psi_N(0) = \psi_N(1) = 0$. -/
theorem splicedFrontCurv_zero_and_one {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_lo : ∀ i, 2 * α * ℓ < p i) (hp_hi : ∀ i, p i < 1 - 2 * α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) :
    splicedFrontCurv N p ψtilde 0 = 0 ∧ splicedFrontCurv N p ψtilde 1 = 0 :=
  ⟨splicedFrontCurv_eq_zero_of_le_left hprof hαℓ hp_sep fun i ↦ by linarith [hp_lo i],
   splicedFrontCurv_eq_zero_of_ge_right hprof hαℓ hp_sep fun i ↦ by linarith [hp_hi i]⟩

/-- Smooth $1$-periodic lift $\psi_N^{\mathrm{per}}(s) = \psi_N(\mathrm{fract}\,s)$ of
`splicedFrontCurv` to $\mathbb{R}$. -/
noncomputable def periodicSplicedFrontCurv (N : ℕ) (p : Fin (2 * N) → ℝ) (ψtilde : ℝ → ℝ)
    (s : ℝ) : ℝ :=
  splicedFrontCurv N p ψtilde (Int.fract s)

lemma periodicSplicedFrontCurv_def (N : ℕ) (p : Fin (2 * N) → ℝ) (ψtilde : ℝ → ℝ) (s : ℝ) :
    periodicSplicedFrontCurv N p ψtilde s = splicedFrontCurv N p ψtilde (Int.fract s) := rfl

private lemma periodicSplicedFrontCurv_eventuallyEq_shift {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_lo : ∀ i, 2 * α * ℓ < p i) (hp_hi : ∀ i, p i < 1 - 2 * α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (s : ℝ) :
    periodicSplicedFrontCurv N p ψtilde =ᶠ[𝓝 s]
      fun u ↦ splicedFrontCurv N p ψtilde (u - (⌊s⌋ : ℝ)) := by
  obtain ⟨ε, hε, hε_lo, hε_hi⟩ : ∃ ε > 0, (∀ i, ε ≤ p i - 2 * α * ℓ) ∧
      (∀ i, p i + 2 * α * ℓ ≤ 1 - ε) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨1 / 4, by norm_num, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin (2 * N))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image (fun i ↦ p i - 2 * α * ℓ) hne
      obtain ⟨i₁, -, hi₁⟩ := Finset.univ.exists_min_image (fun i ↦ 1 - 2 * α * ℓ - p i) hne
      refine ⟨min (p i₀ - 2 * α * ℓ) (1 - 2 * α * ℓ - p i₁),
        lt_min (by linarith [hp_lo i₀]) (by linarith [hp_hi i₁]),
        fun i ↦ (min_le_left _ _).trans (hi₀ i (Finset.mem_univ i)),
        fun i ↦ by linarith [(min_le_right (p i₀ - 2 * α * ℓ)
          (1 - 2 * α * ℓ - p i₁)).trans (hi₁ i (Finset.mem_univ i))]⟩
  by_cases hs : ∃ k : ℤ, s = k
  · obtain ⟨k, rfl⟩ := hs; rw [Int.floor_intCast]
    let δ := min ε (1 / 2); have hδ : 0 < δ := lt_min hε (by norm_num)
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) - δ < k by linarith)
      (show (k : ℝ) < k + δ by linarith)] with u hu
    have hrhs : splicedFrontCurv N p ψtilde (u - k) = 0 :=
      splicedFrontCurv_eq_zero_of_le_left hprof hαℓ hp_sep fun i ↦
        (by linarith [min_le_left ε (1 / 2), hu.2] : u - k ≤ ε).trans (hε_lo i)
    rw [hrhs]; dsimp [periodicSplicedFrontCurv]
    rcases le_or_gt (k : ℝ) u with hku | huk
    · have hfl : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨hku, by linarith [min_le_right ε (1 / 2), hu.2]⟩
      have hfr : Int.fract u ≤ ε := by rw [Int.fract, hfl]; linarith [min_le_left ε (1 / 2), hu.2]
      exact splicedFrontCurv_eq_zero_of_le_left hprof hαℓ hp_sep fun i ↦ hfr.trans (hε_lo i)
    · have hfl : ⌊u⌋ = k - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [min_le_right ε (1 / 2), hu.1], by push_cast; linarith⟩
      have hfr : 1 - ε ≤ Int.fract u := by
        rw [Int.fract, hfl]; push_cast; linarith [min_le_left ε (1 / 2), hu.1]
      exact splicedFrontCurv_eq_zero_of_ge_right hprof hαℓ hp_sep fun i ↦ (hε_hi i).trans hfr
  · push Not at hs; let k := ⌊s⌋
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le s) (hs k).symm)
      (Int.lt_floor_add_one s)] with u hu
    have hfl : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩
    simp [periodicSplicedFrontCurv_def, Int.fract, hfl, k]

/-- `periodicSplicedFrontCurv` is $1$-periodic, $C^\infty$ on $\mathbb{R}$, and agrees with
`splicedFrontCurv` on $[0, 1]$. -/
theorem periodicSplicedFrontCurv_smooth_periodic {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_lo : ∀ i, 2 * α * ℓ < p i) (hp_hi : ∀ i, p i < 1 - 2 * α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) :
    let ψper := periodicSplicedFrontCurv N p ψtilde
    Periodic ψper 1 ∧ ContDiff ℝ ∞ ψper ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ψper s = splicedFrontCurv N p ψtilde s) := by
  intro ψper
  have hφ_cd : ContDiff ℝ ∞ (splicedFrontCurv N p ψtilde) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hprof.smooth.comp (contDiff_id.sub contDiff_const))
  refine ⟨fun s ↦ by simp only [ψper, periodicSplicedFrontCurv_def, Int.fract_add_one], ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro x
    exact (hφ_cd.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (periodicSplicedFrontCurv_eventuallyEq_shift hprof hαℓ hp_lo hp_hi hp_sep x)
  · intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have h01 := splicedFrontCurv_zero_and_one hprof hαℓ hp_lo hp_hi hp_sep
      simp [ψper, periodicSplicedFrontCurv_def, h01.1, h01.2]
    · simp [ψper, periodicSplicedFrontCurv_def, Int.fract_eq_self.mpr ⟨hs.1, hs1⟩]

/-- $N$ upper plateaus at $\kappa_*$: for each $m \in \mathrm{Fin}\,N$, `splicedFrontCurv` equals
$\kappa_*$ on the nonempty interval $[p_{2m} + 2\alpha\ell, p_{2m+1} - 2\alpha\ell]$. -/
theorem splicedFrontCurv_eq_const_on_upperPlateau {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) :
    p (upFrontIdx m) + 2 * α * ℓ < p (downFrontIdx m) - 2 * α * ℓ ∧
    ∀ s ∈ Icc (p (upFrontIdx m) + 2 * α * ℓ) (p (downFrontIdx m) - 2 * α * ℓ),
      splicedFrontCurv N p ψtilde s = κs := by
  have hlt : upFrontIdx m < downFrontIdx m := by change 2 * m.1 < 2 * m.1 + 1; omega
  refine ⟨by linarith [hp_sep _ _ hlt], fun s hs ↦ ?_⟩
  rw [splicedFrontCurv_eq_sum_pairs, Finset.sum_eq_single m]
  · rw [hprof.eq_const_right _ (by linarith [hs.1]), hprof.eq_zero_left _ (by linarith [hs.2]),
      sub_zero]
  · intro k _ hkm
    rcases lt_or_gt_of_ne hkm with hkm_lt | hmk_lt
    · have hidx : downFrontIdx k < upFrontIdx m := by
        change 2 * k.1 + 1 < 2 * m.1; have : k.1 < m.1 := hkm_lt; omega
      exact pairTerm_eq_zero_right hprof hαℓ hp_sep k (by linarith [hp_sep _ _ hidx, hs.1])
    · have hidx : downFrontIdx m < upFrontIdx k := by
        change 2 * m.1 + 1 < 2 * k.1; have : m.1 < k.1 := hmk_lt; omega
      exact pairTerm_eq_zero_left hprof hαℓ hp_sep k (by linarith [hp_sep _ _ hidx, hs.2])
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Interior lower plateaus at $0$: `splicedFrontCurv` vanishes on each of the $N - 1$ interior
gaps $[p_{2m+1} + 2\alpha\ell, p_{2(m+1)} - 2\alpha\ell]$ (complemented by the wrap-around boundary
plateau via `splicedFrontCurv_eq_zero_of_le_left` and `splicedFrontCurv_eq_zero_of_ge_right`). -/
theorem splicedFrontCurv_eq_zero_on_lowerPlateau {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) {m₁ m₂ : Fin N}
    (hsucc : m₂.1 = m₁.1 + 1) :
    p (downFrontIdx m₁) + 2 * α * ℓ < p (upFrontIdx m₂) - 2 * α * ℓ ∧
    ∀ s ∈ Icc (p (downFrontIdx m₁) + 2 * α * ℓ) (p (upFrontIdx m₂) - 2 * α * ℓ),
      splicedFrontCurv N p ψtilde s = 0 := by
  have hlt : downFrontIdx m₁ < upFrontIdx m₂ := by change 2 * m₁.1 + 1 < 2 * m₂.1; omega
  refine ⟨by linarith [hp_sep _ _ hlt], fun s hs ↦ ?_⟩
  rw [splicedFrontCurv_eq_sum_pairs]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases le_or_gt k.1 m₁.1 with hle | hgt
  · have hdk : p (downFrontIdx k) ≤ p (downFrontIdx m₁) := by
      rcases eq_or_lt_of_le hle with heq | hklt
      · rw [show k = m₁ from Fin.ext heq]
      · linarith [hp_sep (downFrontIdx k) (downFrontIdx m₁)
          (by change 2 * k.1 + 1 < 2 * m₁.1 + 1; omega)]
    exact pairTerm_eq_zero_right hprof hαℓ hp_sep k (by linarith [hs.1])
  · have huk : p (upFrontIdx m₂) ≤ p (upFrontIdx k) := by
      rcases eq_or_lt_of_le (show m₂.1 ≤ k.1 by omega) with heq | hklt
      · rw [show k = m₂ from Fin.ext heq.symm]
      · linarith [hp_sep (upFrontIdx m₂) (upFrontIdx k) (by change 2 * m₂.1 < 2 * k.1; omega)]
    exact pairTerm_eq_zero_left hprof hαℓ hp_sep k (by linarith [hs.2])

private lemma splicedFrontCurv_eventuallyEq_pair {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) {s : ℝ}
    (hs_lo : p (upFrontIdx m) - 2 * α * ℓ ≤ s) (hs_hi : s ≤ p (downFrontIdx m) + 2 * α * ℓ) :
    splicedFrontCurv N p ψtilde =ᶠ[𝓝 s]
      fun u ↦ ψtilde (u - p (upFrontIdx m)) - ψtilde (u - p (downFrontIdx m)) := by
  have hleft : ∀ᶠ u in 𝓝 s, ∀ k : Fin N, k < m → p (downFrontIdx k) + 2 * α * ℓ < u := by
    rw [eventually_all]; intro k
    by_cases hkm : k < m
    · have hidx : downFrontIdx k < upFrontIdx m := by
        change 2 * k.1 + 1 < 2 * m.1; have : k.1 < m.1 := hkm; omega
      exact (eventually_gt_nhds (by linarith [hp_sep _ _ hidx])).mono fun _ hu _ ↦ hu
    · exact Eventually.of_forall fun _ h ↦ absurd h hkm
  have hright : ∀ᶠ u in 𝓝 s, ∀ k : Fin N, m < k → u < p (upFrontIdx k) - 2 * α * ℓ := by
    rw [eventually_all]; intro k
    by_cases hmk : m < k
    · have hidx : downFrontIdx m < upFrontIdx k := by
        change 2 * m.1 + 1 < 2 * k.1; have : m.1 < k.1 := hmk; omega
      exact (eventually_lt_nhds (by linarith [hp_sep _ _ hidx])).mono fun _ hu _ ↦ hu
    · exact Eventually.of_forall fun _ h ↦ absurd h hmk
  filter_upwards [hleft, hright] with u hu_l hu_r
  rw [splicedFrontCurv_eq_sum_pairs, Finset.sum_eq_single m]
  · intro k _ hkm
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · exact pairTerm_eq_zero_right hprof hαℓ hp_sep k (hu_l k hlt).le
    · exact pairTerm_eq_zero_left hprof hαℓ hp_sep k (hu_r k hgt).le
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma splicedFrontCurv_eventuallyEq_upFront {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) {s : ℝ}
    (hs : |s - p (upFrontIdx m)| ≤ 2 * α * ℓ) :
    splicedFrontCurv N p ψtilde =ᶠ[𝓝 s] fun u ↦ ψtilde (u - p (upFrontIdx m)) := by
  have habs := abs_le.mp hs
  have hsep := hp_sep (upFrontIdx m) (downFrontIdx m) (by change 2 * m.1 < 2 * m.1 + 1; omega)
  filter_upwards [splicedFrontCurv_eventuallyEq_pair hprof hαℓ hp_sep m (by linarith) (by linarith),
    eventually_lt_nhds (show s < p (downFrontIdx m) - 2 * α * ℓ by linarith)] with u hu1 hu2
  rw [hu1, hprof.eq_zero_left (u - p (downFrontIdx m)) (by linarith), sub_zero]

private lemma splicedFrontCurv_eventuallyEq_downFront {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) {s : ℝ}
    (hs : |s - p (downFrontIdx m)| ≤ 2 * α * ℓ) :
    splicedFrontCurv N p ψtilde =ᶠ[𝓝 s] fun u ↦ κs - ψtilde (u - p (downFrontIdx m)) := by
  have habs := abs_le.mp hs
  have hsep := hp_sep (upFrontIdx m) (downFrontIdx m) (by change 2 * m.1 < 2 * m.1 + 1; omega)
  filter_upwards [splicedFrontCurv_eventuallyEq_pair hprof hαℓ hp_sep m (by linarith) (by linarith),
    eventually_gt_nhds (show p (upFrontIdx m) + 2 * α * ℓ < s by linarith)] with u hu1 hu2
  rw [hu1, hprof.eq_const_right _ (by linarith)]

/-- Core up-front agreement: on $|s - p_{2m}| < \alpha\ell$, `splicedFrontCurv` equals
$\psi_h(s - p_{2m})$. -/
theorem splicedFrontCurv_eq_upFront_core {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) {s : ℝ}
    (hs : |s - p (upFrontIdx m)| < α * ℓ) :
    splicedFrontCurv N p ψtilde s = ψh (s - p (upFrontIdx m)) := by
  rw [(splicedFrontCurv_eventuallyEq_upFront hprof hαℓ hp_sep m
    (by linarith [abs_nonneg (s - p (upFrontIdx m))])).eq_of_nhds, hprof.eq_core _ hs]

/-- Core down-front agreement: on $|s - p_{2m+1}| < \alpha\ell$, `splicedFrontCurv` equals
$\kappa_* - \psi_h(s - p_{2m+1})$. -/
theorem splicedFrontCurv_eq_downFront_core {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (m : Fin N) {s : ℝ}
    (hs : |s - p (downFrontIdx m)| < α * ℓ) :
    splicedFrontCurv N p ψtilde s = κs - ψh (s - p (downFrontIdx m)) := by
  rw [(splicedFrontCurv_eventuallyEq_downFront hprof hαℓ hp_sep m
    (by linarith [abs_nonneg (s - p (downFrontIdx m))])).eq_of_nhds, hprof.eq_core _ hs]

/-! ### 2. Unconditional $C^2$ exponential collar error bounds for Allen–Cahn fronts -/

private lemma exists_smoothTransition_deriv_bounds :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1,
      |deriv Real.smoothTransition t| ≤ M₁ ∧
      |deriv (deriv Real.smoothTransition) t| ≤ M₂ := by
  have hc1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hc2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((Real.smoothTransition.contDiff (n := 2)).deriv' (n := 1)).continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max 0 B₁, le_max_left _ _, max 0 B₂, le_max_left _ _, fun t ht ↦
    ⟨((Real.norm_eq_abs _).symm.trans_le (hB₁ t ht)).trans (le_max_right _ _),
     ((Real.norm_eq_abs _).symm.trans_le (hB₂ t ht)).trans (le_max_right _ _)⟩⟩

private lemma rescaled_smoothTransition_bounds {M₁ M₂ L g₀ c b z : ℝ} (hL : 0 < L) (hg₀ : 0 < g₀)
    (hb : b = 0 ∨ b = 1) (hz : c ≤ z ∧ z ≤ c + L)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      |deriv Real.smoothTransition t| ≤ M₁ ∧ |deriv (deriv Real.smoothTransition) t| ≤ M₂) :
    let φ : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - c) / L) - b
    let g : ℝ → ℝ := fun _ ↦ g₀
    ContDiff ℝ 2 φ ∧ |φ z| ≤ 1 ∧
    |surfaceGrad g φ z| ≤ M₁ / (g₀ * L) ∧
    |surfaceLaplacian g φ z| ≤ M₂ / (g₀ * L) ^ 2 := by
  intro φ g
  have hlin (u : ℝ) : HasDerivAt (fun x ↦ (x - c) / L) L⁻¹ u :=
    (((hasDerivAt_id' u).sub_const c).div_const L).congr_deriv (by ring)
  have hdφ (u : ℝ) : HasDerivAt φ (deriv Real.smoothTransition ((u - c) / L) * L⁻¹) u :=
    ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp u
      (hlin u)).sub (hasDerivAt_const u b)).congr_deriv (by simp)
  have hgφ (u : ℝ) : surfaceGrad g φ u = deriv Real.smoothTransition ((u - c) / L) / (g₀ * L) := by
    rw [surfaceGrad_real_apply, (hdφ u).deriv]; dsimp [g]; field_simp [hg₀.ne', hL.ne']
  have hd2 : HasDerivAt (fun u ↦ deriv Real.smoothTransition ((u - c) / L) / (g₀ * L))
      (deriv (deriv Real.smoothTransition) ((z - c) / L) * L⁻¹ / (g₀ * L)) z :=
    ((((Real.smoothTransition.contDiff (n := 2)).deriv' (n := 1)).differentiable one_ne_zero
      _).hasDerivAt.comp z (hlin z)).div_const (g₀ * L)
  have hlapφ : surfaceLaplacian g φ z =
      deriv (deriv Real.smoothTransition) ((z - c) / L) / (g₀ * L) ^ 2 := by
    rw [surfaceLaplacian_def, funext hgφ, surfaceGrad_real_apply, hd2.deriv]
    dsimp [g]; field_simp [hg₀.ne', hL.ne']
  have ht : (z - c) / L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).mpr (by linarith)⟩
  obtain ⟨h1, h2⟩ := hM _ ht
  have h01_lo := Real.smoothTransition.nonneg ((z - c) / L)
  have h01_hi := Real.smoothTransition.le_one ((z - c) / L)
  refine ⟨((Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_id.sub contDiff_const).div_const L)).sub contDiff_const,
    ?_, ?_, ?_⟩
  · rcases hb with rfl | rfl <;> rw [abs_le] <;> dsimp [φ] <;> constructor <;> linarith
  · rw [hgφ z, abs_div, abs_of_pos (mul_pos hg₀ hL)]
    exact div_le_div_of_nonneg_right h1 (mul_pos hg₀ hL).le
  · rw [hlapφ, abs_div, abs_of_pos (sq_pos_of_pos (mul_pos hg₀ hL))]
    exact div_le_div_of_nonneg_right h2 (sq_pos_of_pos (mul_pos hg₀ hL)).le

private lemma allenCahn_cutoffFrontProfile_collar_core_bound :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ∀ {α ℓ g₀ κs z : ℝ},
      0 < α → 0 < ℓ → 0 < g₀ → 0 ≤ κs → α * ℓ ≤ |z| → |z| ≤ 2 * α * ℓ →
      let ψh := allenCahnHeteroclinic α g₀ κs
      let ψtilde := cutoffFrontProfile α ℓ κs ψh
      let g : ℝ → ℝ := fun _ ↦ g₀
      let E := κs * Real.exp (-(κs * g₀ * ℓ))
      |ψtilde z - ψh z| ≤ E ∧
      α * |surfaceGrad g ψtilde z - surfaceGrad g ψh z| ≤ (M₁ / (g₀ * ℓ) + κs) * E ∧
      α ^ 2 * |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z| ≤
        (M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) * E := by
  obtain ⟨M₁, hM₁0, M₂, hM₂0, hM⟩ := exists_smoothTransition_deriv_bounds
  refine ⟨M₁, hM₁0, M₂, hM₂0, fun {α ℓ g₀ κs z} hα hℓ hg₀ hκs hz_lo hz_hi ↦ ?_⟩
  intro ψh ψtilde g E
  have hL : 0 < α * ℓ := mul_pos hα hℓ
  have hE0 : 0 ≤ E := mul_nonneg hκs (Real.exp_pos _).le
  have hM1_div : 0 ≤ M₁ / (g₀ * (α * ℓ)) := div_nonneg hM₁0 (mul_pos hg₀ hL).le
  have hM2_div : 0 ≤ M₂ / (g₀ * (α * ℓ)) ^ 2 := div_nonneg hM₂0 (sq_pos_of_pos (mul_pos hg₀ hL)).le
  have hψh_cd : ContDiff ℝ 2 ψh := contDiff_allenCahnHeteroclinic α g₀ κs
  have htilde_cd : ContDiff ℝ 2 ψtilde :=
    (((Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_id.add contDiff_const).div_const (α * ℓ))).mul hψh_cd).add
      (((Real.smoothTransition.contDiff (n := 2)).comp
        ((contDiff_id.sub contDiff_const).div_const (α * ℓ))).mul (contDiff_const.sub hψh_cd))
  have hprod_est {φ f : ℝ → ℝ} (hev : (fun u ↦ ψtilde u - ψh u) =ᶠ[𝓝 z] fun u ↦ φ u * f u)
      (hφ_cd : ContDiff ℝ 2 φ) (hf_cd : ContDiff ℝ 2 f) (hφ0 : |φ z| ≤ 1)
      (hφ1 : |surfaceGrad g φ z| ≤ M₁ / (g₀ * (α * ℓ)))
      (hφ2 : |surfaceLaplacian g φ z| ≤ M₂ / (g₀ * (α * ℓ)) ^ 2)
      (hf0 : |f z| ≤ E) (hf1 : |surfaceGrad g f z| ≤ α⁻¹ * κs * E)
      (hf2 : |surfaceLaplacian g f z| ≤ (α ^ 2)⁻¹ * κs ^ 2 * E) :
      |ψtilde z - ψh z| ≤ E ∧
      α * |surfaceGrad g ψtilde z - surfaceGrad g ψh z| ≤ (M₁ / (g₀ * ℓ) + κs) * E ∧
      α ^ 2 * |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z| ≤
        (M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) * E := by
    have hsub_g : surfaceGrad g ψtilde z - surfaceGrad g ψh z =
        surfaceGrad g (fun u ↦ ψtilde u - ψh u) z :=
      (surfaceGrad_sub (htilde_cd.differentiable (by norm_num) z)
        (hψh_cd.differentiable (by norm_num) z) g).symm
    have hsub_l : surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z =
        surfaceLaplacian g (fun u ↦ ψtilde u - ψh u) z := by
      have hg1 : ContDiff ℝ 1 (surfaceGrad g ψtilde) :=
        contDiff_surfaceGrad_of contDiff_const le_rfl (fun _ ↦ hg₀.ne') htilde_cd (by norm_num)
      have hg2 : ContDiff ℝ 1 (surfaceGrad g ψh) :=
        contDiff_surfaceGrad_of contDiff_const le_rfl (fun _ ↦ hg₀.ne') hψh_cd (by norm_num)
      have heq : (surfaceGrad g fun u ↦ ψtilde u - ψh u) =
          fun u ↦ surfaceGrad g ψtilde u - surfaceGrad g ψh u :=
        funext fun u ↦ surfaceGrad_sub (htilde_cd.differentiable (by norm_num) u)
          (hψh_cd.differentiable (by norm_num) u) g
      rw [surfaceLaplacian_def, surfaceLaplacian_def, surfaceLaplacian_def, heq,
        surfaceGrad_sub (hg1.differentiable one_ne_zero z) (hg2.differentiable one_ne_zero z) g]
    have he0 : |ψtilde z - ψh z| ≤ E := by
      rw [show ψtilde z - ψh z = φ z * f z from hev.eq_of_nhds, abs_mul]
      simpa using mul_le_mul hφ0 hf0 (abs_nonneg _) zero_le_one
    have he1 : α * |surfaceGrad g ψtilde z - surfaceGrad g ψh z| ≤ (M₁ / (g₀ * ℓ) + κs) * E := by
      rw [hsub_g, surfaceGrad_congr_nhds hev,
        surfaceGrad_mul (hφ_cd.differentiable (by norm_num) z)
          (hf_cd.differentiable (by norm_num) z) g]
      have h1a : |surfaceGrad g φ z * f z| ≤ M₁ / (g₀ * (α * ℓ)) * E := by
        rw [abs_mul]; exact mul_le_mul hφ1 hf0 (abs_nonneg _) hM1_div
      have h1b : |φ z * surfaceGrad g f z| ≤ 1 * (α⁻¹ * κs * E) := by
        rw [abs_mul]; exact mul_le_mul hφ0 hf1 (abs_nonneg _) zero_le_one
      have htri := (abs_add_le (surfaceGrad g φ z * f z) (φ z * surfaceGrad g f z)).trans
        (add_le_add h1a h1b)
      calc α * |surfaceGrad g φ z * f z + φ z * surfaceGrad g f z|
          ≤ α * (M₁ / (g₀ * (α * ℓ)) * E + 1 * (α⁻¹ * κs * E)) :=
            mul_le_mul_of_nonneg_left htri hα.le
        _ = (M₁ / (g₀ * ℓ) + κs) * E := by field_simp [hα.ne', hg₀.ne', hℓ.ne']
    have he2 : α ^ 2 * |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z| ≤
        (M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) * E := by
      rw [hsub_l, surfaceLaplacian_congr_nhds hev,
        surfaceLaplacian_mul_const_speed hg₀.ne' hφ_cd hf_cd z]
      have ht1 : |surfaceLaplacian g φ z * f z| ≤ M₂ / (g₀ * (α * ℓ)) ^ 2 * E := by
        rw [abs_mul]; exact mul_le_mul hφ2 hf0 (abs_nonneg _) hM2_div
      have ht2 : |2 * surfaceGrad g φ z * surfaceGrad g f z| ≤
          2 * (M₁ / (g₀ * (α * ℓ))) * (α⁻¹ * κs * E) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hφ1 hf1 (abs_nonneg _) hM1_div) (by norm_num)
      have ht3 : |φ z * surfaceLaplacian g f z| ≤ 1 * ((α ^ 2)⁻¹ * κs ^ 2 * E) := by
        rw [abs_mul]; exact mul_le_mul hφ0 hf2 (abs_nonneg _) zero_le_one
      have htri : |surfaceLaplacian g φ z * f z + 2 * surfaceGrad g φ z * surfaceGrad g f z +
            φ z * surfaceLaplacian g f z| ≤
          M₂ / (g₀ * (α * ℓ)) ^ 2 * E + 2 * (M₁ / (g₀ * (α * ℓ))) * (α⁻¹ * κs * E) +
            1 * ((α ^ 2)⁻¹ * κs ^ 2 * E) := by
        linarith [abs_add_le
          (surfaceLaplacian g φ z * f z + 2 * surfaceGrad g φ z * surfaceGrad g f z)
          (φ z * surfaceLaplacian g f z),
          abs_add_le (surfaceLaplacian g φ z * f z) (2 * surfaceGrad g φ z * surfaceGrad g f z),
          ht1, ht2, ht3]
      calc α ^ 2 * |surfaceLaplacian g φ z * f z + 2 * surfaceGrad g φ z * surfaceGrad g f z +
              φ z * surfaceLaplacian g f z|
          ≤ α ^ 2 * (M₂ / (g₀ * (α * ℓ)) ^ 2 * E +
              2 * (M₁ / (g₀ * (α * ℓ))) * (α⁻¹ * κs * E) + 1 * ((α ^ 2)⁻¹ * κs ^ 2 * E)) :=
            mul_le_mul_of_nonneg_left htri (sq_nonneg α)
        _ = (M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) * E := by
            field_simp [hα.ne', hg₀.ne', hℓ.ne']
    exact ⟨he0, he1, he2⟩
  have hmid (x : ℝ) : |κs - 2 * ψh x| ≤ κs := by
    have hb := allenCahnHeteroclinic_bounds (α := α) (g₀ := g₀) hκs x
    rw [abs_le]; constructor <;> linarith
  rcases le_or_gt z 0 with hz_neg | hz_pos
  · rw [abs_of_nonpos hz_neg] at hz_lo hz_hi
    let φL : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - -(2 * (α * ℓ))) / (α * ℓ)) - 1
    have hφL := rescaled_smoothTransition_bounds (c := -(2 * (α * ℓ))) (b := 1) (z := z) hL hg₀
      (Or.inr rfl) ⟨by linarith, by linarith⟩ hM
    have hevL : (fun u ↦ ψtilde u - ψh u) =ᶠ[𝓝 z] fun u ↦ φL u * ψh u := by
      filter_upwards [eventually_lt_nhds (show z < α * ℓ by linarith)] with u hu
      dsimp [ψtilde, φL]; rw [cutoffFrontProfile_def]
      have h0 : Real.smoothTransition ((u - α * ℓ) / (α * ℓ)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
      rw [h0, show u - -(2 * (α * ℓ)) = u + 2 * α * ℓ by ring]; ring
    have hb := allenCahnHeteroclinic_bounds (α := α) (g₀ := g₀) hκs z
    have hf0 : |ψh z| ≤ E := by
      rw [abs_of_nonneg hb.1]
      refine (allenCahnHeteroclinic_le_exp hκs z).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) hκs)
      have hc : 0 ≤ κs * g₀ / α := div_nonneg (mul_nonneg hκs hg₀.le) hα.le
      have hmul : κs * g₀ / α * z ≤ κs * g₀ / α * (-(α * ℓ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      rwa [show κs * g₀ / α * -(α * ℓ) = -(κs * g₀ * ℓ) by field_simp [hα.ne']] at hmul
    have hf1 : |surfaceGrad g ψh z| ≤ α⁻¹ * κs * E := by
      rw [surfaceGrad_allenCahnHeteroclinic hα.ne' hg₀.ne' z,
        show α⁻¹ * allenCahnHeteroclinic α g₀ κs z * (κs - allenCahnHeteroclinic α g₀ κs z) =
          α⁻¹ * (ψh z * (κs - ψh z)) by dsimp [ψh]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hα), abs_mul, abs_of_nonneg hb.1,
        abs_of_nonneg (by linarith)]
      have hle : ψh z * (κs - ψh z) ≤ E * κs :=
        mul_le_mul (by rwa [abs_of_nonneg hb.1] at hf0) (by linarith) (by linarith) hE0
      nlinarith [inv_pos.mpr hα]
    have hf2 : |surfaceLaplacian g ψh z| ≤ (α ^ 2)⁻¹ * κs ^ 2 * E := by
      rw [surfaceLaplacian_allenCahnHeteroclinic hα.ne' hg₀.ne' z,
        show (α ^ 2)⁻¹ * allenCahnHeteroclinic α g₀ κs z *
            (κs - allenCahnHeteroclinic α g₀ κs z) * (κs - 2 * allenCahnHeteroclinic α g₀ κs z) =
          (α ^ 2)⁻¹ * (ψh z * ((κs - ψh z) * (κs - 2 * ψh z))) by dsimp [ψh]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hα)), abs_mul, abs_of_nonneg hb.1,
        abs_mul, abs_of_nonneg (by linarith)]
      have hle1 : (κs - ψh z) * |κs - 2 * ψh z| ≤ κs * κs :=
        mul_le_mul (by linarith) (hmid z) (abs_nonneg _) hκs
      have hle2 : ψh z * ((κs - ψh z) * |κs - 2 * ψh z|) ≤ E * (κs * κs) :=
        mul_le_mul (by rwa [abs_of_nonneg hb.1] at hf0) hle1
          (mul_nonneg (by linarith) (abs_nonneg _)) hE0
      have hpos : 0 < (α ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hα)
      calc (α ^ 2)⁻¹ * (ψh z * ((κs - ψh z) * |κs - 2 * ψh z|))
          ≤ (α ^ 2)⁻¹ * (E * (κs * κs)) := mul_le_mul_of_nonneg_left hle2 hpos.le
        _ = (α ^ 2)⁻¹ * κs ^ 2 * E := by ring
    exact hprod_est hevL hφL.1 hψh_cd hφL.2.1 hφL.2.2.1 hφL.2.2.2 hf0 hf1 hf2
  · rw [abs_of_pos hz_pos] at hz_lo hz_hi
    let φR : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - α * ℓ) / (α * ℓ)) - 0
    have hφR := rescaled_smoothTransition_bounds (c := α * ℓ) (b := 0) (z := z) hL hg₀
      (Or.inl rfl) ⟨by linarith, by linarith⟩ hM
    let fR : ℝ → ℝ := fun u ↦ κs - ψh u
    have hevR : (fun u ↦ ψtilde u - ψh u) =ᶠ[𝓝 z] fun u ↦ φR u * fR u := by
      filter_upwards [eventually_gt_nhds (show -(α * ℓ) < z by linarith)] with u hu
      dsimp [ψtilde, φR, fR]; rw [cutoffFrontProfile_def]
      have h1 : Real.smoothTransition ((u + 2 * α * ℓ) / (α * ℓ)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr (by linarith))
      rw [h1]; ring
    have hb := allenCahnHeteroclinic_bounds (α := α) (g₀ := g₀) hκs z
    have hf0_raw : κs - ψh z ≤ E := by
      rw [← allenCahnHeteroclinic_neg α g₀ κs z]
      refine (allenCahnHeteroclinic_le_exp hκs (-z)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) hκs)
      have hc : 0 ≤ κs * g₀ / α := div_nonneg (mul_nonneg hκs hg₀.le) hα.le
      have hmul : κs * g₀ / α * (-z) ≤ κs * g₀ / α * (-(α * ℓ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      rwa [show κs * g₀ / α * -(α * ℓ) = -(κs * g₀ * ℓ) by field_simp [hα.ne']] at hmul
    have hf0 : |fR z| ≤ E := by dsimp [fR]; rw [abs_of_nonneg (by linarith)]; exact hf0_raw
    have hg_fR : surfaceGrad g fR z = -surfaceGrad g ψh z := by
      dsimp [fR]
      rw [surfaceGrad_sub (differentiableAt_const _) (hψh_cd.differentiable (by norm_num) z) g,
        surfaceGrad_const, zero_sub]
    have hl_fR : surfaceLaplacian g fR z = -surfaceLaplacian g ψh z := by
      have hg_all : surfaceGrad g fR = fun u ↦ -surfaceGrad g ψh u := funext fun u ↦ by
        dsimp [fR]
        rw [surfaceGrad_sub (differentiableAt_const _) (hψh_cd.differentiable (by norm_num) u) g,
          surfaceGrad_const, zero_sub]
      rw [surfaceLaplacian_def, hg_all, surfaceGrad_neg, ← surfaceLaplacian_def]
    have hf1 : |surfaceGrad g fR z| ≤ α⁻¹ * κs * E := by
      rw [hg_fR, abs_neg, surfaceGrad_allenCahnHeteroclinic hα.ne' hg₀.ne' z,
        show α⁻¹ * allenCahnHeteroclinic α g₀ κs z * (κs - allenCahnHeteroclinic α g₀ κs z) =
          α⁻¹ * (ψh z * (κs - ψh z)) by dsimp [ψh]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hα), abs_mul, abs_of_nonneg hb.1,
        abs_of_nonneg (by linarith)]
      have hle : ψh z * (κs - ψh z) ≤ κs * E :=
        mul_le_mul hb.2 hf0_raw (by linarith) hκs
      nlinarith [inv_pos.mpr hα]
    have hf2 : |surfaceLaplacian g fR z| ≤ (α ^ 2)⁻¹ * κs ^ 2 * E := by
      rw [hl_fR, abs_neg, surfaceLaplacian_allenCahnHeteroclinic hα.ne' hg₀.ne' z,
        show (α ^ 2)⁻¹ * allenCahnHeteroclinic α g₀ κs z *
            (κs - allenCahnHeteroclinic α g₀ κs z) * (κs - 2 * allenCahnHeteroclinic α g₀ κs z) =
          (α ^ 2)⁻¹ * (ψh z * ((κs - ψh z) * (κs - 2 * ψh z))) by dsimp [ψh]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hα)), abs_mul, abs_of_nonneg hb.1,
        abs_mul, abs_of_nonneg (by linarith)]
      have hle1 : (κs - ψh z) * |κs - 2 * ψh z| ≤ E * κs :=
        mul_le_mul hf0_raw (hmid z) (abs_nonneg _) hE0
      have hle2 : ψh z * ((κs - ψh z) * |κs - 2 * ψh z|) ≤ κs * (E * κs) :=
        mul_le_mul hb.2 hle1 (mul_nonneg (by linarith) (abs_nonneg _)) hκs
      have hpos : 0 < (α ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hα)
      calc (α ^ 2)⁻¹ * (ψh z * ((κs - ψh z) * |κs - 2 * ψh z|))
          ≤ (α ^ 2)⁻¹ * (κs * (E * κs)) := mul_le_mul_of_nonneg_left hle2 hpos.le
        _ = (α ^ 2)⁻¹ * κs ^ 2 * E := by ring
    exact hprod_est hevR hφR.1 (contDiff_const.sub hψh_cd) hφR.2.1 hφR.2.2.1 hφR.2.2.2 hf0 hf1 hf2

/-- Unconditional $C^2$ exponential collar error bound in $\ell$ for the Allen–Cahn cutoff front:
for fixed $\alpha, g_0, \kappa_*, \ell_0 > 0$, there exists $C \ge 0$ such that for all
$\ell \ge \ell_0$ and $\alpha\ell \le |z| \le 2\alpha\ell$, `cutoffFrontProfile` approximates
`allenCahnHeteroclinic` together with `surfaceGrad` and `surfaceLaplacian` to within
$C e^{-\kappa_* g_0 \ell}$. -/
theorem allenCahn_cutoffFrontProfile_collar_exp_bound_ell {α g₀ κs ℓ₀ : ℝ}
    (hα : 0 < α) (hg₀ : 0 < g₀) (hκs : 0 < κs) (hℓ₀ : 0 < ℓ₀) :
    ∃ C ≥ 0, ∀ ℓ ≥ ℓ₀,
      let ψh := allenCahnHeteroclinic α g₀ κs
      let ψtilde := cutoffFrontProfile α ℓ κs ψh
      let g : ℝ → ℝ := fun _ ↦ g₀
      ∀ z, α * ℓ ≤ |z| → |z| ≤ 2 * α * ℓ →
        |ψtilde z - ψh z| ≤ C * Real.exp (-(κs * g₀ * ℓ)) ∧
        |surfaceGrad g ψtilde z - surfaceGrad g ψh z| ≤ C * Real.exp (-(κs * g₀ * ℓ)) ∧
        |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z| ≤
          C * Real.exp (-(κs * g₀ * ℓ)) := by
  obtain ⟨M₁, hM₁, M₂, hM₂, hcore⟩ := allenCahn_cutoffFrontProfile_collar_core_bound
  let c₁ := (M₁ / (g₀ * ℓ₀) + κs) * κs / α
  let c₂ := (M₂ / (g₀ * ℓ₀) ^ 2 + 2 * (M₁ / (g₀ * ℓ₀)) * κs + κs ^ 2) * κs / α ^ 2
  let C := max κs (max c₁ c₂)
  refine ⟨C, le_trans hκs.le (le_max_left _ _), fun ℓ hℓ z hz_lo hz_hi ↦ ?_⟩
  have hℓ_pos : 0 < ℓ := hℓ₀.trans_le hℓ
  obtain ⟨e0, e1, e2⟩ := hcore hα hℓ_pos hg₀ hκs.le hz_lo hz_hi
  have hexp : 0 < Real.exp (-(κs * g₀ * ℓ)) := Real.exp_pos _
  have hdiv1 : M₁ / (g₀ * ℓ) ≤ M₁ / (g₀ * ℓ₀) :=
    div_le_div_of_nonneg_left hM₁ (mul_pos hg₀ hℓ₀) (mul_le_mul_of_nonneg_left hℓ hg₀.le)
  have hdiv2 : M₂ / (g₀ * ℓ) ^ 2 ≤ M₂ / (g₀ * ℓ₀) ^ 2 :=
    div_le_div_of_nonneg_left hM₂ (sq_pos_of_pos (mul_pos hg₀ hℓ₀))
      (pow_le_pow_left₀ (mul_pos hg₀ hℓ₀).le (mul_le_mul_of_nonneg_left hℓ hg₀.le) 2)
  refine ⟨e0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp.le), ?_, ?_⟩
  · have h1 : |surfaceGrad (fun _ ↦ g₀) (cutoffFrontProfile α ℓ κs (allenCahnHeteroclinic α g₀ κs))
        z - surfaceGrad (fun _ ↦ g₀) (allenCahnHeteroclinic α g₀ κs) z| ≤
        c₁ * Real.exp (-(κs * g₀ * ℓ)) := by
      refine le_of_mul_le_mul_left ?_ hα
      calc α * |surfaceGrad (fun _ ↦ g₀)
              (cutoffFrontProfile α ℓ κs (allenCahnHeteroclinic α g₀ κs)) z -
            surfaceGrad (fun _ ↦ g₀) (allenCahnHeteroclinic α g₀ κs) z|
          ≤ (M₁ / (g₀ * ℓ) + κs) * (κs * Real.exp (-(κs * g₀ * ℓ))) := e1
        _ ≤ (M₁ / (g₀ * ℓ₀) + κs) * (κs * Real.exp (-(κs * g₀ * ℓ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hκs.le hexp.le)
        _ = α * (c₁ * Real.exp (-(κs * g₀ * ℓ))) := by dsimp [c₁]; field_simp [hα.ne']
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hexp.le)
  · have h2 : |surfaceLaplacian (fun _ ↦ g₀)
        (cutoffFrontProfile α ℓ κs (allenCahnHeteroclinic α g₀ κs)) z -
        surfaceLaplacian (fun _ ↦ g₀) (allenCahnHeteroclinic α g₀ κs) z| ≤
        c₂ * Real.exp (-(κs * g₀ * ℓ)) := by
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
      have hcoef : M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2 ≤
          M₂ / (g₀ * ℓ₀) ^ 2 + 2 * (M₁ / (g₀ * ℓ₀)) * κs + κs ^ 2 := by nlinarith
      have hmul : α ^ 2 * |surfaceLaplacian (fun _ ↦ g₀)
            (cutoffFrontProfile α ℓ κs (allenCahnHeteroclinic α g₀ κs)) z -
          surfaceLaplacian (fun _ ↦ g₀) (allenCahnHeteroclinic α g₀ κs) z| ≤
          α ^ 2 * (c₂ * Real.exp (-(κs * g₀ * ℓ))) := calc
        _ ≤ (M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) *
              (κs * Real.exp (-(κs * g₀ * ℓ))) := e2
        _ ≤ (M₂ / (g₀ * ℓ₀) ^ 2 + 2 * (M₁ / (g₀ * ℓ₀)) * κs + κs ^ 2) *
              (κs * Real.exp (-(κs * g₀ * ℓ))) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hκs.le hexp.le)
        _ = α ^ 2 * (c₂ * Real.exp (-(κs * g₀ * ℓ))) := by dsimp [c₂]; field_simp [hα.ne']
      exact le_of_mul_le_mul_left hmul hα2
    exact h2.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hexp.le)

/-- Unconditional $C^2$ exponential collar error bound in $\alpha$ for fixed physical collar scale
$L_c = \alpha\ell > 0$: there exist $C \ge 0$ and $\nu > 0$ independent of $\alpha$ such that for
all $0 < \alpha \le 1$, $\ell = L_c / \alpha$, and $\alpha\ell \le |z| \le 2\alpha\ell$, the $C^2$
error between `cutoffFrontProfile` and `allenCahnHeteroclinic` is at most $C e^{-\nu / \alpha}$. -/
theorem allenCahn_cutoffFrontProfile_collar_exp_bound {Lc g₀ κs : ℝ}
    (hLc : 0 < Lc) (hg₀ : 0 < g₀) (hκs : 0 < κs) :
    ∃ C ≥ 0, ∃ ν > 0, ∀ α, 0 < α → α ≤ 1 →
      let ℓ := Lc / α
      let ψh := allenCahnHeteroclinic α g₀ κs
      let ψtilde := cutoffFrontProfile α ℓ κs ψh
      let g : ℝ → ℝ := fun _ ↦ g₀
      ∀ z, α * ℓ ≤ |z| → |z| ≤ 2 * α * ℓ →
        |ψtilde z - ψh z| ≤ C * Real.exp (-(ν / α)) ∧
        |surfaceGrad g ψtilde z - surfaceGrad g ψh z| ≤ C * Real.exp (-(ν / α)) ∧
        |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z| ≤ C * Real.exp (-(ν / α)) := by
  obtain ⟨M₁, hM₁, M₂, hM₂, hcore⟩ := allenCahn_cutoffFrontProfile_collar_core_bound
  let ν := κs * g₀ * Lc / 2
  have hν : 0 < ν := by positivity
  let c₁ := (M₁ / (g₀ * Lc) + κs) * κs * (2 / ν)
  let c₂ := (M₂ / (g₀ * Lc) ^ 2 + 2 * (M₁ / (g₀ * Lc)) * κs + κs ^ 2) * κs * (2 / ν) ^ 2
  let C := max κs (max c₁ c₂)
  refine ⟨C, le_trans hκs.le (le_max_left _ _), ν, hν, fun α hα hα1 ↦ ?_⟩
  intro ℓ ψh ψtilde g z hz_lo hz_hi
  have hℓ_pos : 0 < ℓ := div_pos hLc hα
  have hLc_le : Lc ≤ ℓ := le_div_self hLc.le hα hα1
  obtain ⟨e0, e1, e2⟩ := hcore hα hℓ_pos hg₀ hκs.le hz_lo hz_hi
  let x := ν / (2 * α)
  have hx : 0 < x := by positivity
  have hxe : x * Real.exp (-x) ≤ 1 := by
    have hle : x ≤ Real.exp x :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_split : Real.exp (-(κs * g₀ * ℓ)) =
      Real.exp (-x) * Real.exp (-x) * Real.exp (-(ν / α)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    dsimp [ℓ, ν, x]; field_simp [hα.ne']; ring
  have hexp_le : Real.exp (-(κs * g₀ * ℓ)) ≤ Real.exp (-(ν / α)) := by
    rw [hexp_split]
    have hprod : Real.exp (-x) * Real.exp (-x) ≤ 1 := by
      simpa using mul_le_mul hexp_le1 hexp_le1 (Real.exp_pos _).le zero_le_one
    simpa using mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  have hinv1 : α⁻¹ * Real.exp (-(κs * g₀ * ℓ)) ≤ 2 / ν * Real.exp (-(ν / α)) := by
    have hαx : α⁻¹ = 2 / ν * x := by dsimp [x]; field_simp [hα.ne', hν.ne']
    rw [hαx, hexp_split]
    have h1 : x * Real.exp (-x) * Real.exp (-x) ≤ 1 := by
      calc x * Real.exp (-x) * Real.exp (-x) ≤ 1 * 1 :=
            mul_le_mul hxe hexp_le1 (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
    calc 2 / ν * x * (Real.exp (-x) * Real.exp (-x) * Real.exp (-(ν / α)))
        = 2 / ν * (x * Real.exp (-x) * Real.exp (-x)) * Real.exp (-(ν / α)) := by ring
      _ ≤ 2 / ν * 1 * Real.exp (-(ν / α)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
            (Real.exp_pos _).le
      _ = 2 / ν * Real.exp (-(ν / α)) := by ring
  have hinv2 : (α ^ 2)⁻¹ * Real.exp (-(κs * g₀ * ℓ)) ≤ (2 / ν) ^ 2 * Real.exp (-(ν / α)) := by
    have hαx : (α ^ 2)⁻¹ = (2 / ν) ^ 2 * x ^ 2 := by dsimp [x]; field_simp [hα.ne', hν.ne']
    rw [hαx, hexp_split]
    have h2 : (x * Real.exp (-x)) * (x * Real.exp (-x)) ≤ 1 := by
      simpa using mul_le_mul hxe hxe (by positivity) zero_le_one
    calc (2 / ν) ^ 2 * x ^ 2 * (Real.exp (-x) * Real.exp (-x) * Real.exp (-(ν / α)))
        = (2 / ν) ^ 2 * ((x * Real.exp (-x)) * (x * Real.exp (-x))) * Real.exp (-(ν / α)) := by
            ring
      _ ≤ (2 / ν) ^ 2 * 1 * Real.exp (-(ν / α)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
            (Real.exp_pos _).le
      _ = (2 / ν) ^ 2 * Real.exp (-(ν / α)) := by ring
  have hdiv1 : M₁ / (g₀ * ℓ) ≤ M₁ / (g₀ * Lc) :=
    div_le_div_of_nonneg_left hM₁ (mul_pos hg₀ hLc) (mul_le_mul_of_nonneg_left hLc_le hg₀.le)
  have hdiv2 : M₂ / (g₀ * ℓ) ^ 2 ≤ M₂ / (g₀ * Lc) ^ 2 :=
    div_le_div_of_nonneg_left hM₂ (sq_pos_of_pos (mul_pos hg₀ hLc))
      (pow_le_pow_left₀ (mul_pos hg₀ hLc).le (mul_le_mul_of_nonneg_left hLc_le hg₀.le) 2)
  have hexp_pos : 0 < Real.exp (-(ν / α)) := Real.exp_pos _
  refine ⟨(e0.trans (mul_le_mul_of_nonneg_left hexp_le hκs.le)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_pos.le), ?_, ?_⟩
  · have h1 : |surfaceGrad g ψtilde z - surfaceGrad g ψh z| ≤ c₁ * Real.exp (-(ν / α)) := by
      have h1' : |surfaceGrad g ψtilde z - surfaceGrad g ψh z| ≤
          (M₁ / (g₀ * Lc) + κs) * κs * (α⁻¹ * Real.exp (-(κs * g₀ * ℓ))) := by
        have hm := mul_le_mul_of_nonneg_left e1 (inv_pos.mpr hα).le
        rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hm
        refine hm.trans ?_
        calc α⁻¹ * ((M₁ / (g₀ * ℓ) + κs) * (κs * Real.exp (-(κs * g₀ * ℓ))))
            = (M₁ / (g₀ * ℓ) + κs) * κs * (α⁻¹ * Real.exp (-(κs * g₀ * ℓ))) := by ring
          _ ≤ (M₁ / (g₀ * Lc) + κs) * κs * (α⁻¹ * Real.exp (-(κs * g₀ * ℓ))) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      calc |surfaceGrad g ψtilde z - surfaceGrad g ψh z|
          ≤ (M₁ / (g₀ * Lc) + κs) * κs * (2 / ν * Real.exp (-(ν / α))) :=
            h1'.trans (mul_le_mul_of_nonneg_left hinv1 (by positivity))
        _ = c₁ * Real.exp (-(ν / α)) := by dsimp [c₁]; ring
    exact h1.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hexp_pos.le)
  · have h2 : |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z| ≤
        c₂ * Real.exp (-(ν / α)) := by
      have hcoef : M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2 ≤
          M₂ / (g₀ * Lc) ^ 2 + 2 * (M₁ / (g₀ * Lc)) * κs + κs ^ 2 := by nlinarith
      have h2' : |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z| ≤
          (M₂ / (g₀ * Lc) ^ 2 + 2 * (M₁ / (g₀ * Lc)) * κs + κs ^ 2) * κs *
            ((α ^ 2)⁻¹ * Real.exp (-(κs * g₀ * ℓ))) := by
        have hm := mul_le_mul_of_nonneg_left e2 (inv_pos.mpr (sq_pos_of_pos hα)).le
        rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hα).ne', one_mul] at hm
        refine hm.trans ?_
        calc (α ^ 2)⁻¹ * ((M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) *
                (κs * Real.exp (-(κs * g₀ * ℓ))))
            = (M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) * κs *
                ((α ^ 2)⁻¹ * Real.exp (-(κs * g₀ * ℓ))) := by ring
          _ ≤ (M₂ / (g₀ * Lc) ^ 2 + 2 * (M₁ / (g₀ * Lc)) * κs + κs ^ 2) * κs *
                ((α ^ 2)⁻¹ * Real.exp (-(κs * g₀ * ℓ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hκs.le) (by positivity)
      calc |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z|
          ≤ (M₂ / (g₀ * Lc) ^ 2 + 2 * (M₁ / (g₀ * Lc)) * κs + κs ^ 2) * κs *
              ((2 / ν) ^ 2 * Real.exp (-(ν / α))) :=
            h2'.trans (mul_le_mul_of_nonneg_left hinv2 (by positivity))
        _ = c₂ * Real.exp (-(ν / α)) := by dsimp [c₂]; ring
    exact h2.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hexp_pos.le)

/-! ### 3. Periodic residual localization and unconditional exponential residual bounds -/

/-- Union of the $4N$ transition collars
$\bigcup_{i=0}^{2N-1} \{s \in \mathbb{R} \mid \alpha\ell \le |s - p_i| \le 2\alpha\ell\}$ where
$\tilde\psi_h$ transitions from $\psi_h$ to $0$ or $\kappa_*$. -/
def frontTransitionCollars (N : ℕ) (α ℓ : ℝ) (p : Fin (2 * N) → ℝ) : Set ℝ :=
  ⋃ i : Fin (2 * N), {s : ℝ | α * ℓ ≤ |s - p i| ∧ |s - p i| ≤ 2 * α * ℓ}

lemma mem_frontTransitionCollars_iff (N : ℕ) (α ℓ : ℝ) (p : Fin (2 * N) → ℝ) (s : ℝ) :
    s ∈ frontTransitionCollars N α ℓ p ↔
      ∃ i : Fin (2 * N), α * ℓ ≤ |s - p i| ∧ |s - p i| ≤ 2 * α * ℓ := by
  simp [frontTransitionCollars]

/-- $1$-periodic union of transition collars
$\{s \in \mathbb{R} \mid \exists k \in \mathbb{Z},\; s - k \in \text{frontTransitionCollars}\}$. -/
def periodicFrontTransitionCollars (N : ℕ) (α ℓ : ℝ) (p : Fin (2 * N) → ℝ) : Set ℝ :=
  {s : ℝ | ∃ k : ℤ, s - (k : ℝ) ∈ frontTransitionCollars N α ℓ p}

lemma mem_periodicFrontTransitionCollars_iff (N : ℕ) (α ℓ : ℝ) (p : Fin (2 * N) → ℝ) (s : ℝ) :
    s ∈ periodicFrontTransitionCollars N α ℓ p ↔
      ∃ k : ℤ, s - (k : ℝ) ∈ frontTransitionCollars N α ℓ p := Iff.rfl

private lemma splicedFrontCurv_eventually_const_outside {N : ℕ} {α ℓ κs : ℝ} {ψh ψtilde : ℝ → ℝ}
    {p : Fin (2 * N) → ℝ} (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) {s : ℝ}
    (hout : ∀ i : Fin (2 * N), 2 * α * ℓ < |s - p i|) :
    ∃ c : ℝ, (c = 0 ∨ c = κs) ∧ splicedFrontCurv N p ψtilde =ᶠ[𝓝 s] fun _ ↦ c := by
  by_cases hplat : ∃ m : Fin N, p (upFrontIdx m) + 2 * α * ℓ < s ∧
      s < p (downFrontIdx m) - 2 * α * ℓ
  · obtain ⟨m, hm1, hm2⟩ := hplat
    refine ⟨κs, Or.inr rfl, ?_⟩
    filter_upwards [Ioo_mem_nhds hm1 hm2] with u hu
    exact (splicedFrontCurv_eq_const_on_upperPlateau hprof hαℓ hp_sep m).2 u ⟨hu.1.le, hu.2.le⟩
  · push Not at hplat; refine ⟨0, Or.inl rfl, ?_⟩
    have hev : ∀ᶠ u in 𝓝 s, ∀ m : Fin N,
        ψtilde (u - p (upFrontIdx m)) - ψtilde (u - p (downFrontIdx m)) = 0 := by
      rw [eventually_all]; intro m; have habs_u := hout (upFrontIdx m)
      rcases lt_or_ge s (p (upFrontIdx m)) with hsu | hus
      · rw [abs_of_neg (by linarith)] at habs_u
        exact (eventually_lt_nhds (by linarith)).mono fun u hu ↦
          pairTerm_eq_zero_left hprof hαℓ hp_sep m hu.le
      · rw [abs_of_nonneg (by linarith)] at habs_u
        have hdm := hplat m (by linarith); have habs_d := hout (downFrontIdx m)
        have hgt : p (downFrontIdx m) + 2 * α * ℓ < s := by
          rcases lt_or_ge s (p (downFrontIdx m)) with hsd | hds
          · rw [abs_of_neg (by linarith)] at habs_d; linarith
          · rw [abs_of_nonneg (by linarith)] at habs_d; linarith
        exact (eventually_gt_nhds hgt).mono fun u hu ↦
          pairTerm_eq_zero_right hprof hαℓ hp_sep m hu.le
    filter_upwards [hev] with u hu
    rw [splicedFrontCurv_eq_sum_pairs]; exact Finset.sum_eq_zero fun m _ ↦ hu m

/-- Residual localization on `splicedFrontCurv`: when $g \equiv g_0 \ne 0$ is constant,
$|\Gamma| = L_*$, $W(0) = W(\kappa_*) = W'(0) = W'(\kappa_*) = 0$, $W(\kappa_* - u) = W(u)$, and
$\psi_h$ solves the $\nu_1 = \nu_2 = 0$ heteroclinic ODE and first integral, both components of
`facetingIntrinsicGrad` and `facetingNormalVelocity` vanish identically outside
`frontTransitionCollars`. -/
theorem facetingIntrinsicGrad_splicedFrontCurv_eq_zero_outside {N : ℕ} {α β Ls ℓ κs g₀ : ℝ}
    {W ψh ψtilde : ℝ → ℝ} {p : Fin (2 * N) → ℝ}
    (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 < α * ℓ) (hg₀ : g₀ ≠ 0)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j)
    (hW : ContDiff ℝ 1 W) (hψh : ContDiff ℝ 2 ψh)
    (hW0 : W 0 = 0) (hWκ : W κs = 0) (hdW0 : deriv W 0 = 0) (hdWκ : deriv W κs = 0)
    (hW_symm : ∀ y, W (κs - y) = W y) (hL : curveLength (fun _ ↦ g₀) = Ls)
    (hode : ∀ z, α ^ 2 * surfaceLaplacian (fun _ ↦ g₀) ψh z - deriv W (ψh z) = 0)
    (hfint : ∀ z, α ^ 2 / 2 * surfaceGrad (fun _ ↦ g₀) ψh z ^ 2 - W (ψh z) = 0)
    {s : ℝ} (hs : s ∉ frontTransitionCollars N α ℓ p) :
    let ψN := splicedFrontCurv N p ψtilde
    let g : ℝ → ℝ := fun _ ↦ g₀
    (facetingIntrinsicGrad α β Ls W ψN g).1 s = 0 ∧
    (facetingIntrinsicGrad α β Ls W ψN g).2 s = 0 ∧
    facetingNormalVelocity α β Ls W ψN g s = 0 := by
  intro ψN g
  have hdW_symm := deriv_symm_of_even_reflect hW hW_symm
  have hpoint : ∀ x ∉ frontTransitionCollars N α ℓ p,
      (facetingIntrinsicGrad α β Ls W ψN g).1 x = 0 ∧
      (facetingIntrinsicGrad α β Ls W ψN g).2 x = 0 := by
    intro x hx; rw [mem_frontTransitionCollars_iff] at hx; push Not at hx
    by_cases hnear : ∃ i : Fin (2 * N), |x - p i| ≤ 2 * α * ℓ
    · obtain ⟨i, hi_le⟩ := hnear
      have hi_lt : |x - p i| < α * ℓ :=
        lt_of_not_ge fun hge ↦ lt_irrefl _ ((hx i hge).trans_le hi_le)
      obtain ⟨m | m, rfl⟩ := (frontPairEquiv N).surjective i
      · change |x - p (upFrontIdx m)| < α * ℓ at hi_lt
        have hev : ψN =ᶠ[𝓝 x] fun u ↦ ψh (u - p (upFrontIdx m)) := by
          filter_upwards [splicedFrontCurv_eventuallyEq_upFront hprof hαℓ.le hp_sep m hi_le,
            (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
              (isOpen_Ioo.mem_nhds (abs_lt.mp hi_lt))] with u hu1 hu2
          exact hu1.trans (hprof.eq_core _ (abs_lt.mpr hu2))
        rw [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_snd_apply, hL, sub_self,
          mul_zero, add_zero, hev.eq_of_nhds, surfaceGrad_congr_nhds hev,
          surfaceLaplacian_congr_nhds hev, surfaceGrad_shift_const, surfaceLaplacian_shift_const]
        exact ⟨by linarith [hode (x - p (upFrontIdx m))],
          div_eq_zero_iff.mpr (Or.inl (by linarith [hfint (x - p (upFrontIdx m))]))⟩
      · change |x - p (downFrontIdx m)| < α * ℓ at hi_lt
        have hev : ψN =ᶠ[𝓝 x] fun u ↦ κs - ψh (u - p (downFrontIdx m)) := by
          filter_upwards [splicedFrontCurv_eventuallyEq_downFront hprof hαℓ.le hp_sep m hi_le,
            (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
              (isOpen_Ioo.mem_nhds (abs_lt.mp hi_lt))] with u hu1 hu2
          exact hu1.trans (congrArg (κs - ·) (hprof.eq_core _ (abs_lt.mpr hu2)))
        rw [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_snd_apply, hL, sub_self,
          mul_zero, add_zero, hev.eq_of_nhds, surfaceGrad_congr_nhds hev,
          surfaceLaplacian_congr_nhds hev,
          surfaceGrad_const_sub_shift (hψh.differentiable (by norm_num)),
          surfaceLaplacian_const_sub_shift hψh, hdW_symm, hW_symm]
        exact ⟨by linarith [hode (x - p (downFrontIdx m))],
          div_eq_zero_iff.mpr (Or.inl (by have := hfint (x - p (downFrontIdx m)); nlinarith))⟩
    · push Not at hnear
      obtain ⟨c, hc0κ, hev⟩ := splicedFrontCurv_eventually_const_outside hprof hαℓ.le hp_sep hnear
      have hev' : ψN =ᶠ[𝓝 x] fun _ ↦ c := hev
      rw [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_snd_apply, hL, sub_self, mul_zero,
        add_zero, hev'.eq_of_nhds, surfaceGrad_congr_nhds hev', surfaceLaplacian_congr_nhds hev',
        surfaceGrad_const, surfaceLaplacian_const]
      rcases hc0κ with rfl | rfl <;> simp [hW0, hWκ, hdW0, hdWκ]
  obtain ⟨h1s, h2s⟩ := hpoint s hs; refine ⟨h1s, h2s, ?_⟩
  have hclosed : IsClosed (frontTransitionCollars N α ℓ p) :=
    isClosed_iUnion_of_finite fun i ↦
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).inter
        (isClosed_le (continuous_id.sub continuous_const).abs continuous_const)
  have hev1 : (facetingIntrinsicGrad α β Ls W ψN g).1 =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [hclosed.isOpen_compl.mem_nhds hs] with u hu; exact (hpoint u hu).1
  rw [facetingNormalVelocity_eq_neg_extrinsicToIntrinsicAdj_fst hg₀,
    extrinsicToIntrinsicAdj_fst_apply, h2s, mul_zero, add_zero, surfaceHelmholtz_def,
    h1s, mul_zero, sub_zero, surfaceLaplacian_congr_nhds hev1, surfaceLaplacian_const]
  ring

private lemma facetingIntrinsicGrad_periodicSplicedFrontCurv_eq_fract {N : ℕ}
    {α β Ls ℓ κs g₀ : ℝ} {W ψh ψtilde : ℝ → ℝ} {p : Fin (2 * N) → ℝ}
    (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 ≤ α * ℓ)
    (hp_lo : ∀ i, 2 * α * ℓ < p i) (hp_hi : ∀ i, p i < 1 - 2 * α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j) (s : ℝ) :
    let ψper := periodicSplicedFrontCurv N p ψtilde
    let ψN := splicedFrontCurv N p ψtilde
    let g : ℝ → ℝ := fun _ ↦ g₀
    (facetingIntrinsicGrad α β Ls W ψper g).1 s =
      (facetingIntrinsicGrad α β Ls W ψN g).1 (Int.fract s) ∧
    (facetingIntrinsicGrad α β Ls W ψper g).2 s =
      (facetingIntrinsicGrad α β Ls W ψN g).2 (Int.fract s) ∧
    facetingNormalVelocity α β Ls W ψper g s =
      facetingNormalVelocity α β Ls W ψN g (Int.fract s) := by
  intro ψper ψN g
  have hev := periodicSplicedFrontCurv_eventuallyEq_shift hprof hαℓ hp_lo hp_hi hp_sep s
  have hg1 (x : ℝ) : (facetingIntrinsicGrad α β Ls W ψper g).1 x =
      (facetingIntrinsicGrad α β Ls W ψN g).1 (Int.fract x) := by
    have hevx := periodicSplicedFrontCurv_eventuallyEq_shift hprof hαℓ hp_lo hp_hi hp_sep x
    dsimp only [ψper, ψN, g]
    rw [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_fst_apply,
      surfaceLaplacian_congr_nhds hevx, surfaceLaplacian_shift_const,
      periodicSplicedFrontCurv_def, Int.fract]
  have hg2 : (facetingIntrinsicGrad α β Ls W ψper g).2 s =
      (facetingIntrinsicGrad α β Ls W ψN g).2 (Int.fract s) := by
    dsimp only [ψper, ψN, g]
    rw [facetingIntrinsicGrad_snd_apply, facetingIntrinsicGrad_snd_apply,
      surfaceGrad_congr_nhds hev, surfaceGrad_shift_const,
      periodicSplicedFrontCurv_def, Int.fract]
  refine ⟨hg1 s, hg2, ?_⟩
  have hev1 : (facetingIntrinsicGrad α β Ls W ψper g).1 =ᶠ[𝓝 s]
      fun u ↦ (facetingIntrinsicGrad α β Ls W ψN g).1 (u - (⌊s⌋ : ℝ)) := by
    filter_upwards [hev.eventually_nhds] with u hu
    have hu' : periodicSplicedFrontCurv N p ψtilde =ᶠ[𝓝 u]
        fun w ↦ splicedFrontCurv N p ψtilde (w - (⌊s⌋ : ℝ)) := hu
    dsimp only [ψper, ψN, g]
    rw [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_fst_apply,
      surfaceLaplacian_congr_nhds hu', surfaceLaplacian_shift_const, hu'.eq_of_nhds]
  have hper_eq : ψper s = ψN (Int.fract s) := rfl
  rw [facetingNormalVelocity_def, facetingNormalVelocity_def,
    show (fun u ↦ -α ^ 2 * surfaceLaplacian g ψper u + deriv W (ψper u)) =
      (facetingIntrinsicGrad α β Ls W ψper g).1 from rfl,
    show (fun u ↦ -α ^ 2 * surfaceLaplacian g ψN u + deriv W (ψN u)) =
      (facetingIntrinsicGrad α β Ls W ψN g).1 from rfl,
    surfaceHelmholtz_def, surfaceHelmholtz_def, surfaceLaplacian_congr_nhds hev1,
    surfaceLaplacian_shift_const, hg1 s, surfaceGrad_congr_nhds hev, surfaceGrad_shift_const,
    hper_eq]; rfl

/-- Periodic residual localization: on $\mathbb{R} \setminus \text{periodicFrontTransitionCollars}$,
both components of `facetingIntrinsicGrad` and `facetingNormalVelocity` evaluated on the smooth
$1$-periodic `periodicSplicedFrontCurv` vanish identically. -/
theorem facetingIntrinsicGrad_periodicSplicedFrontCurv_eq_zero_outside {N : ℕ}
    {α β Ls ℓ κs g₀ : ℝ} {W ψh ψtilde : ℝ → ℝ} {p : Fin (2 * N) → ℝ}
    (hprof : ModifiedFrontProfile α ℓ κs ψh ψtilde) (hαℓ : 0 < α * ℓ) (hg₀ : g₀ ≠ 0)
    (hp_lo : ∀ i, 2 * α * ℓ < p i) (hp_hi : ∀ i, p i < 1 - 2 * α * ℓ)
    (hp_sep : ∀ i j, i < j → p i + 4 * α * ℓ < p j)
    (hW : ContDiff ℝ 1 W) (hψh : ContDiff ℝ 2 ψh)
    (hW0 : W 0 = 0) (hWκ : W κs = 0) (hdW0 : deriv W 0 = 0) (hdWκ : deriv W κs = 0)
    (hW_symm : ∀ y, W (κs - y) = W y) (hL : curveLength (fun _ ↦ g₀) = Ls)
    (hode : ∀ z, α ^ 2 * surfaceLaplacian (fun _ ↦ g₀) ψh z - deriv W (ψh z) = 0)
    (hfint : ∀ z, α ^ 2 / 2 * surfaceGrad (fun _ ↦ g₀) ψh z ^ 2 - W (ψh z) = 0)
    {s : ℝ} (hs : s ∉ periodicFrontTransitionCollars N α ℓ p) :
    let ψper := periodicSplicedFrontCurv N p ψtilde
    let g : ℝ → ℝ := fun _ ↦ g₀
    (facetingIntrinsicGrad α β Ls W ψper g).1 s = 0 ∧
    (facetingIntrinsicGrad α β Ls W ψper g).2 s = 0 ∧
    facetingNormalVelocity α β Ls W ψper g s = 0 := by
  intro ψper g
  have hfr_not : Int.fract s ∉ frontTransitionCollars N α ℓ p := fun hmem ↦
    hs ⟨⌊s⌋, hmem⟩
  obtain ⟨e1, e2, e3⟩ := facetingIntrinsicGrad_periodicSplicedFrontCurv_eq_fract
    (α := α) (β := β) (Ls := Ls) (g₀ := g₀) (W := W) hprof hαℓ.le hp_lo hp_hi hp_sep s
  obtain ⟨z1, z2, z3⟩ := facetingIntrinsicGrad_splicedFrontCurv_eq_zero_outside
    hprof hαℓ hg₀ hp_sep hW hψh hW0 hWκ hdW0 hdWκ hW_symm hL hode hfint hfr_not
  exact ⟨e1.trans z1, e2.trans z2, e3.trans z3⟩

/-- Unconditional global exponential residual bound in $\ell$ on `periodicSplicedFrontCurv` for the
Allen–Cahn double well: for fixed $g_0, \kappa_*, \ell_0 > 0$, there exists $C \ge 0$ independent of
$\alpha, \beta, L_*, N, p, \ell, s$ such that for all $\alpha > 0$, $\ell \ge \ell_0$,
non-overlapping $p$, and balanced perimeter $|\Gamma| = L_*$, both intrinsic-gradient components of
`periodicSplicedFrontCurv` are bounded by $C e^{-\kappa_* g_0 \ell}$ at every $s \in \mathbb{R}$. -/
theorem facetingIntrinsicGrad_periodicSplicedFrontCurv_allenCahn_exp_bound_ell
    {g₀ κs ℓ₀ : ℝ} (hg₀ : 0 < g₀) (hκs : 0 < κs) (hℓ₀ : 0 < ℓ₀) :
    let W := allenCahnDoubleWell κs
    let g : ℝ → ℝ := fun _ ↦ g₀
    ∃ C ≥ 0, ∀ (α β Ls ℓ : ℝ) (N : ℕ) (p : Fin (2 * N) → ℝ),
      0 < α → ℓ₀ ≤ ℓ →
      (∀ i, 2 * α * ℓ < p i) → (∀ i, p i < 1 - 2 * α * ℓ) →
      (∀ i j, i < j → p i + 4 * α * ℓ < p j) → curveLength g = Ls →
      let ψtilde := cutoffFrontProfile α ℓ κs (allenCahnHeteroclinic α g₀ κs)
      let ψper := periodicSplicedFrontCurv N p ψtilde
      ∀ s : ℝ,
        |(facetingIntrinsicGrad α β Ls W ψper g).1 s| ≤ C * Real.exp (-(κs * g₀ * ℓ)) ∧
        |g₀ * (facetingIntrinsicGrad α β Ls W ψper g).2 s| ≤ C * Real.exp (-(κs * g₀ * ℓ)) := by
  intro W g
  obtain ⟨M₁, hM₁, M₂, hM₂, hcore⟩ := allenCahn_cutoffFrontProfile_collar_core_bound
  have hW_cd : ContDiff ℝ 2 W := contDiff_allenCahnDoubleWell κs
  obtain ⟨L₁, hL₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := κs)).exists_bound_of_continuousOn
    (hW_cd.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨L₂, hL₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := κs)).exists_bound_of_continuousOn
    ((hW_cd.deriv' (n := 1)).continuous_deriv le_rfl).continuousOn
  let B₁ := max 0 L₁; let B₂ := max 0 L₂
  let D₁ := (M₁ / (g₀ * ℓ₀) + κs) * κs
  let D₂ := (M₂ / (g₀ * ℓ₀) ^ 2 + 2 * (M₁ / (g₀ * ℓ₀)) * κs + κs ^ 2) * κs
  let C := max (D₂ + B₂ * κs) (D₁ * (2 * κs ^ 2 + D₁) / 2 + B₁ * κs)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hlipW {x y : ℝ} (hx : x ∈ Icc 0 κs) (hy : y ∈ Icc 0 κs) :
      |W y - W x| ≤ B₁ * |y - x| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ hW_cd.differentiable (by norm_num) u)
      (fun u hu ↦ (hL₁ u hu).trans (le_max_right 0 L₁)) (convex_Icc 0 κs) hx hy
  have hlipdW {x y : ℝ} (hx : x ∈ Icc 0 κs) (hy : y ∈ Icc 0 κs) :
      |deriv W y - deriv W x| ≤ B₂ * |y - x| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hW_cd.deriv' (n := 1)).differentiable one_ne_zero u)
      (fun u hu ↦ (hL₂ u hu).trans (le_max_right 0 L₂)) (convex_Icc 0 κs) hx hy
  refine ⟨C, hC0, fun α β Ls ℓ N p hα hℓ hp_lo hp_hi hp_sep hL ↦ ?_⟩
  intro ψtilde ψper s
  have hℓ_pos : 0 < ℓ := hℓ₀.trans_le hℓ
  have hαℓ : 0 < α * ℓ := mul_pos hα hℓ_pos
  let ψh := allenCahnHeteroclinic α g₀ κs
  obtain ⟨hW0, hWκ, hdW0, hdWκ, hW_symm, hode, hfint, hprof⟩ :=
    modifiedFrontProfile_allenCahn hα hℓ_pos hg₀ hκs.le
  change ∀ u, W (κs - u) = W u at hW_symm
  change ModifiedFrontProfile α ℓ κs ψh ψtilde at hprof
  have hdW_symm := deriv_symm_of_even_reflect (hW_cd.of_le (by norm_num)) hW_symm
  obtain ⟨ef1, ef2, -⟩ := facetingIntrinsicGrad_periodicSplicedFrontCurv_eq_fract
    (α := α) (β := β) (Ls := Ls) (g₀ := g₀) (W := W) hprof hαℓ.le hp_lo hp_hi hp_sep s
  rw [ef1, ef2]
  let x := Int.fract s
  have hexp_pos : 0 < Real.exp (-(κs * g₀ * ℓ)) := Real.exp_pos _
  have hexp_le1 : Real.exp (-(κs * g₀ * ℓ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  by_cases hx : x ∈ frontTransitionCollars N α ℓ p
  · obtain ⟨i, hi_lo, hi_hi⟩ := (mem_frontTransitionCollars_iff N α ℓ p x).mp hx
    have htilde_mem (z : ℝ) : ψtilde z ∈ Icc 0 κs := by
      have h0 := hprof.eq_zero_left (-(2 * α * ℓ) - 1) (by linarith)
      have h1 := hprof.eq_const_right (2 * α * ℓ + 1) (by linarith)
      rcases le_total z (-(2 * α * ℓ) - 1) with hz | hz
      · rw [hprof.eq_zero_left _ (by linarith)]; exact ⟨le_rfl, hκs.le⟩
      · rcases le_total (2 * α * ℓ + 1) z with hz' | hz'
        · rw [hprof.eq_const_right _ (by linarith)]; exact ⟨hκs.le, le_rfl⟩
        · exact ⟨h0 ▸ hprof.monotone hz, h1 ▸ hprof.monotone hz'⟩
    have hcore_est (z : ℝ) (hz_lo : α * ℓ ≤ |z|) (hz_hi : |z| ≤ 2 * α * ℓ) :
        |-α ^ 2 * surfaceLaplacian g ψtilde z + deriv W (ψtilde z)| ≤
          C * Real.exp (-(κs * g₀ * ℓ)) ∧
        |-(α ^ 2 / 2) * surfaceGrad g ψtilde z ^ 2 + W (ψtilde z)| ≤
          C * Real.exp (-(κs * g₀ * ℓ)) := by
      obtain ⟨e0, e1, e2⟩ := hcore hα hℓ_pos hg₀ hκs.le hz_lo hz_hi
      have hdiv1 : M₁ / (g₀ * ℓ) ≤ M₁ / (g₀ * ℓ₀) :=
        div_le_div_of_nonneg_left hM₁ (mul_pos hg₀ hℓ₀) (mul_le_mul_of_nonneg_left hℓ hg₀.le)
      have hdiv2 : M₂ / (g₀ * ℓ) ^ 2 ≤ M₂ / (g₀ * ℓ₀) ^ 2 :=
        div_le_div_of_nonneg_left hM₂ (sq_pos_of_pos (mul_pos hg₀ hℓ₀))
          (pow_le_pow_left₀ (mul_pos hg₀ hℓ₀).le (mul_le_mul_of_nonneg_left hℓ hg₀.le) 2)
      have he1' : |α * surfaceGrad g ψtilde z - α * surfaceGrad g ψh z| ≤
          D₁ * Real.exp (-(κs * g₀ * ℓ)) := by
        rw [← mul_sub, abs_mul, abs_of_pos hα]
        calc α * |surfaceGrad g ψtilde z - surfaceGrad g ψh z|
            ≤ (M₁ / (g₀ * ℓ) + κs) * (κs * Real.exp (-(κs * g₀ * ℓ))) := e1
          _ ≤ (M₁ / (g₀ * ℓ₀) + κs) * (κs * Real.exp (-(κs * g₀ * ℓ))) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hκs.le hexp_pos.le)
          _ = D₁ * Real.exp (-(κs * g₀ * ℓ)) := by dsimp [D₁]; ring
      have he2' : |α ^ 2 * surfaceLaplacian g ψtilde z - α ^ 2 * surfaceLaplacian g ψh z| ≤
          D₂ * Real.exp (-(κs * g₀ * ℓ)) := by
        rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hα)]
        have hcoef : M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2 ≤
            M₂ / (g₀ * ℓ₀) ^ 2 + 2 * (M₁ / (g₀ * ℓ₀)) * κs + κs ^ 2 := by nlinarith
        calc α ^ 2 * |surfaceLaplacian g ψtilde z - surfaceLaplacian g ψh z|
            ≤ (M₂ / (g₀ * ℓ) ^ 2 + 2 * (M₁ / (g₀ * ℓ)) * κs + κs ^ 2) *
                (κs * Real.exp (-(κs * g₀ * ℓ))) := e2
          _ ≤ (M₂ / (g₀ * ℓ₀) ^ 2 + 2 * (M₁ / (g₀ * ℓ₀)) * κs + κs ^ 2) *
                (κs * Real.exp (-(κs * g₀ * ℓ))) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg hκs.le hexp_pos.le)
          _ = D₂ * Real.exp (-(κs * g₀ * ℓ)) := by dsimp [D₂]; ring
      have hb := allenCahnHeteroclinic_bounds (α := α) (g₀ := g₀) hκs.le z
      have hαg_h : |α * surfaceGrad g ψh z| ≤ κs ^ 2 := by
        rw [surfaceGrad_allenCahnHeteroclinic hα.ne' hg₀.ne' z,
          show α * (α⁻¹ * ψh z * (κs - ψh z)) = ψh z * (κs - ψh z) by field_simp [hα.ne'],
          abs_of_nonneg (mul_nonneg hb.1 (by linarith))]
        nlinarith [hb.1, hb.2]
      have hD1_0 : 0 ≤ D₁ := by positivity
      have hsum_g : |α * surfaceGrad g ψtilde z + α * surfaceGrad g ψh z| ≤ 2 * κs ^ 2 + D₁ := by
        have hdiff_D1 : |α * surfaceGrad g ψtilde z - α * surfaceGrad g ψh z| ≤ D₁ :=
          he1'.trans (by simpa using mul_le_mul_of_nonneg_left hexp_le1 hD1_0)
        have htri1 := abs_sub_abs_le_abs_sub (α * surfaceGrad g ψtilde z) (α * surfaceGrad g ψh z)
        have htri2 := abs_add_le (α * surfaceGrad g ψtilde z) (α * surfaceGrad g ψh z)
        linarith
      have hc1 : |-α ^ 2 * surfaceLaplacian g ψtilde z + deriv W (ψtilde z)| ≤
          (D₂ + B₂ * κs) * Real.exp (-(κs * g₀ * ℓ)) := by
        rw [show -α ^ 2 * surfaceLaplacian g ψtilde z + deriv W (ψtilde z) =
            -(α ^ 2 * surfaceLaplacian g ψtilde z - α ^ 2 * surfaceLaplacian g ψh z) +
              (deriv W (ψtilde z) - deriv W (ψh z)) by linarith [hode z]]
        have hdW_le := (hlipdW hb (htilde_mem z)).trans
          (mul_le_mul_of_nonneg_left e0 (le_max_left 0 L₂))
        calc _ ≤ |-(α ^ 2 * surfaceLaplacian g ψtilde z - α ^ 2 * surfaceLaplacian g ψh z)| +
              |deriv W (ψtilde z) - deriv W (ψh z)| := abs_add_le _ _
          _ ≤ (D₂ + B₂ * κs) * Real.exp (-(κs * g₀ * ℓ)) := by rw [abs_neg]; linarith
      have hc2 : |-(α ^ 2 / 2) * surfaceGrad g ψtilde z ^ 2 + W (ψtilde z)| ≤
          (D₁ * (2 * κs ^ 2 + D₁) / 2 + B₁ * κs) * Real.exp (-(κs * g₀ * ℓ)) := by
        rw [show -(α ^ 2 / 2) * surfaceGrad g ψtilde z ^ 2 + W (ψtilde z) =
            -((α * surfaceGrad g ψtilde z - α * surfaceGrad g ψh z) *
              (α * surfaceGrad g ψtilde z + α * surfaceGrad g ψh z)) / 2 +
              (W (ψtilde z) - W (ψh z)) by linarith [hfint z]]
        have hprod : |(α * surfaceGrad g ψtilde z - α * surfaceGrad g ψh z) *
            (α * surfaceGrad g ψtilde z + α * surfaceGrad g ψh z)| ≤
            D₁ * Real.exp (-(κs * g₀ * ℓ)) * (2 * κs ^ 2 + D₁) := by
          rw [abs_mul]; exact mul_le_mul he1' hsum_g (abs_nonneg _) (by positivity)
        have hW_le := (hlipW hb (htilde_mem z)).trans
          (mul_le_mul_of_nonneg_left e0 (le_max_left 0 L₁))
        calc _ ≤ |-((α * surfaceGrad g ψtilde z - α * surfaceGrad g ψh z) *
                (α * surfaceGrad g ψtilde z + α * surfaceGrad g ψh z)) / 2| +
              |W (ψtilde z) - W (ψh z)| := abs_add_le _ _
          _ ≤ (D₁ * (2 * κs ^ 2 + D₁) / 2 + B₁ * κs) * Real.exp (-(κs * g₀ * ℓ)) := by
              rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      exact ⟨hc1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_pos.le),
        hc2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hexp_pos.le)⟩
    obtain ⟨m | m, rfl⟩ := (frontPairEquiv N).surjective i
    · change α * ℓ ≤ |x - p (upFrontIdx m)| at hi_lo
      change |x - p (upFrontIdx m)| ≤ 2 * α * ℓ at hi_hi
      have hev := splicedFrontCurv_eventuallyEq_upFront hprof hαℓ.le hp_sep m hi_hi
      rw [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_snd_apply,
        mul_div_cancel₀ _ hg₀.ne', hL, sub_self, mul_zero, add_zero, hev.eq_of_nhds,
        surfaceGrad_congr_nhds hev, surfaceLaplacian_congr_nhds hev, surfaceGrad_shift_const,
        surfaceLaplacian_shift_const]
      exact hcore_est (x - p (upFrontIdx m)) hi_lo hi_hi
    · change α * ℓ ≤ |x - p (downFrontIdx m)| at hi_lo
      change |x - p (downFrontIdx m)| ≤ 2 * α * ℓ at hi_hi
      have hev := splicedFrontCurv_eventuallyEq_downFront hprof hαℓ.le hp_sep m hi_hi
      obtain ⟨hc1, hc2⟩ := hcore_est (x - p (downFrontIdx m)) hi_lo hi_hi
      rw [facetingIntrinsicGrad_fst_apply, facetingIntrinsicGrad_snd_apply,
        mul_div_cancel₀ _ hg₀.ne', hL, sub_self, mul_zero, add_zero, hev.eq_of_nhds,
        surfaceGrad_congr_nhds hev, surfaceLaplacian_congr_nhds hev,
        surfaceGrad_const_sub_shift (hprof.smooth.differentiable (by simp)),
        surfaceLaplacian_const_sub_shift (hprof.smooth.of_le (by simp)), hdW_symm, hW_symm]
      refine ⟨?_, by simpa only [neg_sq] using hc2⟩
      rwa [show -α ^ 2 * -surfaceLaplacian g ψtilde (x - p (downFrontIdx m)) +
        -deriv W (ψtilde (x - p (downFrontIdx m))) =
        -(-α ^ 2 * surfaceLaplacian g ψtilde (x - p (downFrontIdx m)) +
          deriv W (ψtilde (x - p (downFrontIdx m)))) by ring, abs_neg]
  · obtain ⟨z1, z2, -⟩ := facetingIntrinsicGrad_splicedFrontCurv_eq_zero_outside
      hprof hαℓ hg₀.ne' hp_sep (hW_cd.of_le (by norm_num))
      (contDiff_allenCahnHeteroclinic α g₀ κs) hW0 hWκ hdW0 hdWκ hW_symm hL hode hfint hx
    rw [z1, z2, mul_zero, abs_zero]
    exact ⟨mul_nonneg hC0 hexp_pos.le, mul_nonneg hC0 hexp_pos.le⟩

/-- Unconditional global exponential residual bound in $\alpha$ on `periodicSplicedFrontCurv` for
fixed physical collar width $L_c > 0$: there exist $C \ge 0$ and $\nu > 0$ independent of
$\alpha, \beta, L_*, N, p, s$ such that for all $0 < \alpha \le 1$, $\ell = L_c / \alpha$,
non-overlapping $p$, and $|\Gamma| = L_*$, both intrinsic-gradient components of
`periodicSplicedFrontCurv` are bounded by $C e^{-\nu / \alpha}$ at every $s \in \mathbb{R}$. -/
theorem facetingIntrinsicGrad_periodicSplicedFrontCurv_allenCahn_exp_bound
    {Lc g₀ κs : ℝ} (hLc : 0 < Lc) (hg₀ : 0 < g₀) (hκs : 0 < κs) :
    let W := allenCahnDoubleWell κs
    let g : ℝ → ℝ := fun _ ↦ g₀
    ∃ C ≥ 0, ∃ ν > 0, ∀ (α β Ls : ℝ) (N : ℕ) (p : Fin (2 * N) → ℝ),
      0 < α → α ≤ 1 →
      let ℓ := Lc / α
      (∀ i, 2 * α * ℓ < p i) → (∀ i, p i < 1 - 2 * α * ℓ) →
      (∀ i j, i < j → p i + 4 * α * ℓ < p j) → curveLength g = Ls →
      let ψtilde := cutoffFrontProfile α ℓ κs (allenCahnHeteroclinic α g₀ κs)
      let ψper := periodicSplicedFrontCurv N p ψtilde
      ∀ s : ℝ,
        |(facetingIntrinsicGrad α β Ls W ψper g).1 s| ≤ C * Real.exp (-(ν / α)) ∧
        |g₀ * (facetingIntrinsicGrad α β Ls W ψper g).2 s| ≤ C * Real.exp (-(ν / α)) := by
  intro W g
  obtain ⟨C, hC0, hbound⟩ :=
    facetingIntrinsicGrad_periodicSplicedFrontCurv_allenCahn_exp_bound_ell hg₀ hκs hLc
  refine ⟨C, hC0, κs * g₀ * Lc, by positivity, fun α β Ls N p hα hα1 ↦ ?_⟩
  intro ℓ hp_lo hp_hi hp_sep hL ψtilde ψper s
  have hLc_le : Lc ≤ ℓ := le_div_self hLc.le hα hα1
  have hexp : κs * g₀ * ℓ = κs * g₀ * Lc / α := by dsimp [ℓ]; ring
  simpa only [hexp] using hbound α β Ls ℓ N p hα hLc_le hp_lo hp_hi hp_sep hL s

end Papers.arxiv_2501_15342
