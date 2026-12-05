module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import PaperLib.Analysis.Holder.Integral.ModulusSpace
public import PaperLib.Probability.FunctionalLimit.Modulus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonlinear Volterra Integral Operator and Uniform Modulus Bounds

Kernel regularity `(H1)`, nonlinearity regularity `(H2)`, the nonlinear Volterra integral operator
`T` on `C(unitInterval, ℝ)`, fixed-point solution predicate, and uniform modulus-of-continuity
bounds for `T x` and `T x - T y` on `unitInterval`.

## Main declarations

* `Papers.arxiv_2510_05801.kernelSlice`, `Papers.arxiv_2510_05801.IsAdmissibleKernel`,
  `Papers.arxiv_2510_05801.IsAdmissibleKernel.K_G_nonneg`,
  `Papers.arxiv_2510_05801.abs_kernel_le_norm`,
  `Papers.arxiv_2510_05801.IsAdmissibleKernel.abs_sub_le`: uniform `C_ρ[0, 1]` regularity `(H1)`
  of `G(·, s)` on `unitInterval`.
* `Papers.arxiv_2510_05801.zeroSliceSup`, `Papers.arxiv_2510_05801.IsAdmissibleNonlinearity`,
  `Papers.arxiv_2510_05801.IsAdmissibleNonlinearity.phi_nonneg`,
  `Papers.arxiv_2510_05801.IsAdmissibleNonlinearity.abs_apply_le`,
  `Papers.arxiv_2510_05801.IsAdmissibleNonlinearity.abs_apply_le_of_norm`,
  `Papers.arxiv_2510_05801.IsAdmissibleNonlinearity.abs_apply_le_linear`,
  `Papers.arxiv_2510_05801.isAdmissibleNonlinearity_sqrt_abs`: modulus-controlled nonlinearity
  `(H2)`, global linear growth via step-size-`1` chaining, and the `1/2`-Hölder square-root
  witness.
* `Papers.arxiv_2510_05801.unitClampIcc`,
  `Papers.arxiv_2510_05801.continuous_volterraIntegral`,
  `Papers.arxiv_2510_05801.volterraOp`, `Papers.arxiv_2510_05801.volterraOp_sub_apply`,
  `Papers.arxiv_2510_05801.norm_volterraOp_le`,
  `Papers.arxiv_2510_05801.norm_volterraOp_sub_le_of_bound`,
  `Papers.arxiv_2510_05801.IsVolterraSolution`: the nonlinear Volterra operator
  `(T x)(t) = ∫ s in 0..t, G(t, s) f(s, x(s))` on `C(unitInterval, ℝ)` and fixed-point solutions.
* `Papers.arxiv_2510_05801.modulusOfContinuity_volterraOp_sub_le`,
  `Papers.arxiv_2510_05801.modulusOfContinuity_volterraOp_le`,
  `Papers.arxiv_2510_05801.modulusOfContinuity_volterraOp_le_of_bounds`: uniform modulus
  estimates for `T x - T y` and `T x`.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`):
  * `\eqref{eqn:MainEq0}`, `\eqref{eqn:MainEq}`, `\eqref{eqn:OpeartorT}`:
    `Papers.arxiv_2510_05801.volterraOp`, `Papers.arxiv_2510_05801.IsVolterraSolution`.
  * `\eqref{eqn:AssumG}`: `Papers.arxiv_2510_05801.kernelSlice`,
    `Papers.arxiv_2510_05801.IsAdmissibleKernel`.
  * `\eqref{eqn:AssumF}`: `Papers.arxiv_2510_05801.zeroSliceSup`,
    `Papers.arxiv_2510_05801.IsAdmissibleNonlinearity`.
  * `\label{lem:ModulusT}`, `\eqref{eqn:ModulusT}`:
    `Papers.arxiv_2510_05801.modulusOfContinuity_volterraOp_le`,
    `Papers.arxiv_2510_05801.modulusOfContinuity_volterraOp_le_of_bounds`,
    `Papers.arxiv_2510_05801.modulusOfContinuity_volterraOp_sub_le`.
-/

public section

namespace Papers.arxiv_2510_05801

open Filter MeasureTheory Metric Set Topology

/-! ### Kernel regularity `(H1)` -/

section KernelRegularity

/-- First-variable slice `t ↦ G(t, s)` of a continuous kernel
`G : C(unitInterval × unitInterval, ℝ)` at fixed second coordinate `s : unitInterval`. -/
def kernelSlice (G : C(unitInterval × unitInterval, ℝ)) (s : unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ G (t, s), G.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Definitional expansion of `kernelSlice`. -/
theorem kernelSlice_def (G : C(unitInterval × unitInterval, ℝ)) (s : unitInterval) :
    kernelSlice G s =
      ⟨fun t ↦ G (t, s), G.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by rfl

@[simp, grind =] theorem kernelSlice_apply (G : C(unitInterval × unitInterval, ℝ))
    (s t : unitInterval) : kernelSlice G s t = G (t, s) := by rfl

/-- Uniform slice-modulus regularity of a kernel `G`: for every `s ∈ [0, 1]`, the slice
`t ↦ G(t, s)` belongs to `C_ρ[0, 1]` with `modulusNorm ρ (kernelSlice G s) ≤ K_G`. -/
@[expose] def IsAdmissibleKernel (ρ : ℝ → ℝ) (K_G : ℝ)
    (G : C(unitInterval × unitInterval, ℝ)) : Prop :=
  (∀ s : unitInterval, IntegralHolder.MemModulusSpace ρ (kernelSlice G s)) ∧
    (∀ s : unitInterval, IntegralHolder.modulusNorm ρ (kernelSlice G s) ≤ K_G)

/-- Definitional expansion of `IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_def (ρ : ℝ → ℝ) (K_G : ℝ) (G : C(unitInterval × unitInterval, ℝ)) :
    IsAdmissibleKernel ρ K_G G =
      ((∀ s : unitInterval, IntegralHolder.MemModulusSpace ρ (kernelSlice G s)) ∧
        (∀ s : unitInterval, IntegralHolder.modulusNorm ρ (kernelSlice G s) ≤ K_G)) := rfl

@[simp, grind =] theorem isAdmissibleKernel_iff {ρ : ℝ → ℝ} {K_G : ℝ}
    {G : C(unitInterval × unitInterval, ℝ)} :
    IsAdmissibleKernel ρ K_G G ↔
      (∀ s : unitInterval, IntegralHolder.MemModulusSpace ρ (kernelSlice G s)) ∧
        (∀ s : unitInterval, IntegralHolder.modulusNorm ρ (kernelSlice G s) ≤ K_G) := Iff.rfl

/-- Any admissible kernel constant `K_G` is nonnegative. -/
theorem IsAdmissibleKernel.K_G_nonneg {ρ : ℝ → ℝ} {K_G : ℝ}
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G) : 0 ≤ K_G :=
  (IntegralHolder.modulusNorm_nonneg ρ (kernelSlice G 0)).trans (hG.2 0)

/-- Pointwise bound `|G(t, s)| ≤ ‖G‖` on `unitInterval × unitInterval`. -/
theorem abs_kernel_le_norm (G : C(unitInterval × unitInterval, ℝ)) (t s : unitInterval) :
    |G (t, s)| ≤ ‖G‖ := by
  simpa only [Real.norm_eq_abs] using G.norm_coe_le_norm (t, s)

/-- Uniform first-variable increment bound `|G(t, s) - G(τ, s)| ≤ K_G * ρ (dist t τ)` for an
admissible kernel `G`. -/
theorem IsAdmissibleKernel.abs_sub_le {ρ : ℝ → ℝ} [IntegralHolder.IsModulusOfContinuity ρ]
    {K_G : ℝ} {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    (t τ s : unitInterval) : |G (t, s) - G (τ, s)| ≤ K_G * ρ (dist t τ) := by
  simpa only [kernelSlice_apply] using
    (IntegralHolder.abs_sub_le_modulusNorm_mul (hG.1 s) t τ).trans
      (mul_le_mul_of_nonneg_right (hG.2 s)
        (IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg dist_nonneg))

end KernelRegularity

/-! ### Nonlinearity regularity `(H2)` -/

section NonlinearityRegularity

/-- Supremum `M_f = sup_{t ∈ [0, 1]} |f(t, 0)|` of the zero-state slice of `f`. -/
noncomputable def zeroSliceSup (f : C(unitInterval × ℝ, ℝ)) : ℝ :=
  ‖(⟨fun t : unitInterval ↦ f (t, 0),
      f.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, ℝ))‖

/-- Definitional expansion of `zeroSliceSup`. -/
theorem zeroSliceSup_def (f : C(unitInterval × ℝ, ℝ)) :
    zeroSliceSup f =
      ‖(⟨fun t : unitInterval ↦ f (t, 0),
          f.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, ℝ))‖ := by
  rfl

/-- Nonnegativity of `zeroSliceSup f`. -/
theorem zeroSliceSup_nonneg (f : C(unitInterval × ℝ, ℝ)) : 0 ≤ zeroSliceSup f := norm_nonneg _

/-- Pointwise bound `|f(t, 0)| ≤ zeroSliceSup f` for all `t : unitInterval`. -/
theorem abs_apply_zero_le_zeroSliceSup (f : C(unitInterval × ℝ, ℝ)) (t : unitInterval) :
    |f (t, 0)| ≤ zeroSliceSup f := by
  rw [zeroSliceSup_def]
  simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk] using
    (⟨fun s : unitInterval ↦ f (s, 0),
      f.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
        C(unitInterval, ℝ)).norm_coe_le_norm t

/-- If `f(t, 0) = 0` for all `t ∈ [0, 1]`, then `zeroSliceSup f = 0`. -/
theorem zeroSliceSup_eq_zero_of_forall_zero {f : C(unitInterval × ℝ, ℝ)}
    (h : ∀ t : unitInterval, f (t, 0) = 0) : zeroSliceSup f = 0 := by
  rw [zeroSliceSup_def, norm_eq_zero]; ext t; exact h t

/-- Uniform state-modulus regularity of a nonlinearity `f`: `φ` is nondecreasing on `[0, ∞)` and
controls state increments `|f(t, u) - f(t, v)| ≤ φ |u - v|` uniformly in `t ∈ [0, 1]`. -/
@[expose] def IsAdmissibleNonlinearity (φ : ℝ → ℝ) (f : C(unitInterval × ℝ, ℝ)) : Prop :=
  MonotoneOn φ (Set.Ici 0) ∧ ∀ (t : unitInterval) (u v : ℝ), |f (t, u) - f (t, v)| ≤ φ |u - v|

/-- Definitional expansion of `IsAdmissibleNonlinearity`. -/
theorem isAdmissibleNonlinearity_def (φ : ℝ → ℝ) (f : C(unitInterval × ℝ, ℝ)) :
    IsAdmissibleNonlinearity φ f =
      (MonotoneOn φ (Set.Ici 0) ∧
        ∀ (t : unitInterval) (u v : ℝ), |f (t, u) - f (t, v)| ≤ φ |u - v|) := rfl

@[simp, grind =] theorem isAdmissibleNonlinearity_iff {φ : ℝ → ℝ} {f : C(unitInterval × ℝ, ℝ)} :
    IsAdmissibleNonlinearity φ f ↔
      MonotoneOn φ (Set.Ici 0) ∧
        ∀ (t : unitInterval) (u v : ℝ), |f (t, u) - f (t, v)| ≤ φ |u - v| := Iff.rfl

/-- Under `IsAdmissibleNonlinearity φ f`, `φ` is nonnegative on `[0, ∞)`. -/
theorem IsAdmissibleNonlinearity.phi_nonneg {φ : ℝ → ℝ} {f : C(unitInterval × ℝ, ℝ)}
    (hf : IsAdmissibleNonlinearity φ f) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ φ d := by
  have h0 : 0 ≤ φ 0 := by simpa using hf.2 0 0 0
  exact h0.trans (hf.1 le_rfl hd hd)

/-- Pointwise growth bound `|f(t, u)| ≤ φ |u| + zeroSliceSup f`. -/
theorem IsAdmissibleNonlinearity.abs_apply_le {φ : ℝ → ℝ} {f : C(unitInterval × ℝ, ℝ)}
    (hf : IsAdmissibleNonlinearity φ f) (t : unitInterval) (u : ℝ) :
    |f (t, u)| ≤ φ |u| + zeroSliceSup f := by
  have htri : |f (t, u)| ≤ |f (t, u) - f (t, 0)| + |f (t, 0)| := by
    simpa only [sub_add_cancel] using abs_add_le (f (t, u) - f (t, 0)) (f (t, 0))
  have hinc : |f (t, u) - f (t, 0)| ≤ φ |u| := by simpa only [sub_zero] using hf.2 t u 0
  exact htri.trans (add_le_add hinc (abs_apply_zero_le_zeroSliceSup f t))

/-- Uniform composition bound `|f(s, x(s))| ≤ φ ‖x‖ + zeroSliceSup f` on `unitInterval`. -/
theorem IsAdmissibleNonlinearity.abs_apply_le_of_norm {φ : ℝ → ℝ} {f : C(unitInterval × ℝ, ℝ)}
    (hf : IsAdmissibleNonlinearity φ f) (x : C(unitInterval, ℝ)) (s : unitInterval) :
    |f (s, x s)| ≤ φ ‖x‖ + zeroSliceSup f := by
  have hxs : |x s| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using x.norm_coe_le_norm s
  exact (hf.abs_apply_le s (x s)).trans
    (add_le_add (hf.1 (abs_nonneg _) (norm_nonneg x) hxs) le_rfl)

/-- Global linear growth bound `|f(t, u)| ≤ zeroSliceSup f + φ 1 * (|u| + 1)` obtained by chaining
`⌊|u|⌋₊ + 1` equal steps of length at most `1` from `0` to `u`. -/
theorem IsAdmissibleNonlinearity.abs_apply_le_linear {φ : ℝ → ℝ} {f : C(unitInterval × ℝ, ℝ)}
    (hf : IsAdmissibleNonlinearity φ f) (t : unitInterval) (u : ℝ) :
    |f (t, u)| ≤ zeroSliceSup f + φ 1 * (|u| + 1) := by
  let N : ℕ := ⌊|u|⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos ⌊|u|⌋₊
  have hu_lt_N : |u| < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one |u|
  have hN_le : (N : ℝ) ≤ |u| + 1 := by dsimp [N]; push_cast; linarith [Nat.floor_le (abs_nonneg u)]
  have hstep_le : |u| / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hu_lt_N.le
  have hstep_nn : 0 ≤ |u| / (N : ℝ) := div_nonneg (abs_nonneg u) hN_pos.le
  let z : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ) * u
  have hchain : ∀ m : ℕ, |f (t, z m) - f (t, 0)| ≤ (m : ℝ) * φ 1 := fun m ↦ by
    induction m with
    | zero => simp [z]
    | succ k ih =>
      have hdiff : z (k + 1) - z k = u / (N : ℝ) := by dsimp [z]; push_cast; ring
      have hstep : |f (t, z (k + 1)) - f (t, z k)| ≤ φ 1 :=
        (hf.2 t (z (k + 1)) (z k)).trans (by
          rw [hdiff, abs_div, abs_of_pos hN_pos]; exact hf.1 hstep_nn zero_le_one hstep_le)
      have htri : |f (t, z (k + 1)) - f (t, 0)| ≤
          |f (t, z (k + 1)) - f (t, z k)| + |f (t, z k) - f (t, 0)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (f (t, z (k + 1)) - f (t, z k)) (f (t, z k) - f (t, 0))
      calc |f (t, z (k + 1)) - f (t, 0)|
          ≤ φ 1 + (k : ℝ) * φ 1 := htri.trans (add_le_add hstep ih)
        _ = ((k + 1 : ℕ) : ℝ) * φ 1 := by push_cast; ring
  have hzN : z N = u := by dsimp [z]; rw [div_self hN_pos.ne', one_mul]
  have htot : |f (t, u) - f (t, 0)| ≤ φ 1 * (|u| + 1) := by
    calc |f (t, u) - f (t, 0)| = |f (t, z N) - f (t, 0)| := by rw [hzN]
      _ ≤ (N : ℝ) * φ 1 := hchain N
      _ = φ 1 * (N : ℝ) := mul_comm _ _
      _ ≤ φ 1 * (|u| + 1) := mul_le_mul_of_nonneg_left hN_le (hf.phi_nonneg zero_le_one)
  have htri0 : |f (t, u)| ≤ |f (t, 0)| + |f (t, u) - f (t, 0)| := by
    simpa only [add_sub_cancel] using abs_add_le (f (t, 0)) (f (t, u) - f (t, 0))
  exact htri0.trans (add_le_add (abs_apply_zero_le_zeroSliceSup f t) htot)

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have haux : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → Real.sqrt x - Real.sqrt y ≤ Real.sqrt (x - y) := by
    intro x y hy hyx
    have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
    refine sub_le_iff_le_add.mpr ((Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩)
    calc x = (x - y) + y := (sub_add_cancel x y).symm
      _ = (Real.sqrt (x - y)) ^ 2 + (Real.sqrt y) ^ 2 := by
          rw [Real.sq_sqrt hxy, Real.sq_sqrt hy]
      _ ≤ (Real.sqrt (x - y) + Real.sqrt y) ^ 2 := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg (x - y)) (Real.sqrt_nonneg y)]
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact haux hb hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact haux ha hab

/-- The non-Lipschitz `1/2`-Hölder square-root nonlinearity `(t, u) ↦ √|u|` satisfies
`IsAdmissibleNonlinearity Real.sqrt`. -/
theorem isAdmissibleNonlinearity_sqrt_abs :
    IsAdmissibleNonlinearity Real.sqrt
      ⟨fun p : unitInterval × ℝ ↦ Real.sqrt |p.2|,
        Real.continuous_sqrt.comp continuous_snd.abs⟩ := by
  refine ⟨fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h, fun _ u v ↦ ?_⟩
  exact (abs_sqrt_sub_sqrt_le (abs_nonneg u) (abs_nonneg v)).trans
    (Real.sqrt_le_sqrt (abs_abs_sub_abs_le_abs_sub u v))

end NonlinearityRegularity

/-! ### Nonlinear Volterra integral operator `T` -/

section VolterraOperator

/-- Clamping retraction `s ↦ max 0 (min 1 s)` from `ℝ` onto `unitInterval`. -/
def unitClampIcc (s : ℝ) : unitInterval :=
  ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional expansion of `unitClampIcc`. -/
theorem unitClampIcc_def (s : ℝ) :
    unitClampIcc s = ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ := by
  rfl

/-- Underlying real value of `unitClampIcc s`. -/
theorem coe_unitClampIcc (s : ℝ) : (unitClampIcc s : ℝ) = max 0 (min 1 s) := by rfl

@[simp, grind =] theorem unitClampIcc_coe (t : unitInterval) : unitClampIcc (t : ℝ) = t :=
  Subtype.ext (by simp [coe_unitClampIcc, min_eq_right t.2.2, max_eq_right t.2.1])

/-- On `Set.Icc 0 1`, `unitClampIcc` is the identity. -/
theorem unitClampIcc_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (unitClampIcc s : ℝ) = s := by
  simp [coe_unitClampIcc, min_eq_right hs.2, max_eq_right hs.1]

/-- Continuity of the clamping retraction `unitClampIcc : ℝ → unitInterval`. -/
@[continuity, fun_prop]
theorem continuous_unitClampIcc : Continuous unitClampIcc :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma abs_volterraRaw_sub_le (G : C(unitInterval × unitInterval, ℝ))
    (g : C(unitInterval, ℝ)) {B E : ℝ} (hB : 0 ≤ B) (hg : ∀ u : unitInterval, |g u| ≤ B)
    (hE : 0 ≤ E) {t τ : unitInterval}
    (hGsub : ∀ u : unitInterval, |G (t, u) - G (τ, u)| ≤ E) :
    |(∫ s in (0 : ℝ)..(t : ℝ), G (t, unitClampIcc s) * g (unitClampIcc s)) -
      (∫ s in (0 : ℝ)..(τ : ℝ), G (τ, unitClampIcc s) * g (unitClampIcc s))| ≤
      B * (E + dist t τ * ‖G‖) := by
  have hcont_t : Continuous (fun s : ℝ ↦ G (t, unitClampIcc s) * g (unitClampIcc s)) :=
    (G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
      (g.continuous.comp continuous_unitClampIcc)
  have hcont_τ : Continuous (fun s : ℝ ↦ G (τ, unitClampIcc s) * g (unitClampIcc s)) :=
    (G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
      (g.continuous.comp continuous_unitClampIcc)
  have hsplit :
      (∫ s in (0 : ℝ)..(t : ℝ), G (t, unitClampIcc s) * g (unitClampIcc s)) -
        (∫ s in (0 : ℝ)..(τ : ℝ), G (τ, unitClampIcc s) * g (unitClampIcc s)) =
      (∫ s in (0 : ℝ)..(τ : ℝ),
          (G (t, unitClampIcc s) - G (τ, unitClampIcc s)) * g (unitClampIcc s)) +
        (∫ s in (τ : ℝ)..(t : ℝ), G (t, unitClampIcc s) * g (unitClampIcc s)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (τ : ℝ))
      (hcont_t.intervalIntegrable 0 τ) (hcont_t.intervalIntegrable τ t),
      add_sub_right_comm, ← intervalIntegral.integral_sub
        (hcont_t.intervalIntegrable 0 τ) (hcont_τ.intervalIntegrable 0 τ)]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
  have hI₁ :
      |∫ s in (0 : ℝ)..(τ : ℝ),
          (G (t, unitClampIcc s) - G (τ, unitClampIcc s)) * g (unitClampIcc s)| ≤ B * E := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ : ℝ))
      (C := E * B) (f := fun s ↦
        (G (t, unitClampIcc s) - G (τ, unitClampIcc s)) * g (unitClampIcc s)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hGsub (unitClampIcc s)) (hg (unitClampIcc s)) (abs_nonneg _) hE
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg τ.2.1] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left τ.2.2 (mul_nonneg hE hB)).trans_eq (by ring))
  have hI₂ :
      |∫ s in (τ : ℝ)..(t : ℝ), G (t, unitClampIcc s) * g (unitClampIcc s)| ≤
        B * (dist t τ * ‖G‖) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (τ : ℝ)) (b := (t : ℝ))
      (C := ‖G‖ * B) (f := fun s ↦ G (t, unitClampIcc s) * g (unitClampIcc s)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_kernel_le_norm G t (unitClampIcc s)) (hg (unitClampIcc s))
          (abs_nonneg _) (norm_nonneg G)
    have hdist : |(t : ℝ) - (τ : ℝ)| = dist t τ := by rw [Subtype.dist_eq, Real.dist_eq]
    rw [Real.norm_eq_abs, hdist] at hb
    exact hb.trans_eq (by ring)
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hI₁ hI₂).trans_eq (by ring))

/-- Continuity of the nonlinear Volterra integral
`t ↦ ∫ s in 0..t, G(t, unitClampIcc s) * f(unitClampIcc s, x(unitClampIcc s))` on `unitInterval`. -/
theorem continuous_volterraIntegral (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) :
    Continuous (fun t : unitInterval ↦
      ∫ s in (0 : ℝ)..(t : ℝ),
        G (t, unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))) := by
  let g : C(unitInterval, ℝ) :=
    ⟨fun u ↦ f (u, x u), f.continuous.comp (continuous_id.prodMk x.continuous)⟩
  have hg : ∀ u : unitInterval, |g u| ≤ ‖g‖ := fun u ↦ by
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm u
  rw [continuous_iff_continuousAt]
  intro t
  have hlim : Tendsto (fun τ : unitInterval ↦
      ‖g‖ * (G.modulusOfContinuity (dist t τ) + dist t τ * ‖G‖)) (𝓝 t) (𝓝 0) := by
    have hd : Tendsto (fun τ : unitInterval ↦ dist t τ) (𝓝 t) (𝓝 0) := by
      simpa only [id_eq, dist_self] using ((continuous_const (y := t)).dist continuous_id).tendsto t
    have hm : Tendsto (fun τ : unitInterval ↦ G.modulusOfContinuity (dist t τ)) (𝓝 t) (𝓝 0) :=
      G.tendsto_modulusOfContinuity_zero.comp hd
    simpa using tendsto_const_nhds.mul (hm.add (hd.mul tendsto_const_nhds))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine abs_volterraRaw_sub_le G g (norm_nonneg g) hg (G.modulusOfContinuity_nonneg _) fun u ↦ ?_
  have hdist : dist (t, u) (τ, u) ≤ dist t τ := by simp [Prod.dist_eq, dist_nonneg]
  simpa only [Real.dist_eq] using G.dist_le_modulusOfContinuity dist_nonneg hdist

/-- Nonlinear Volterra integral operator `(T x)(t) = ∫_0^t G(t, s) f(s, x(s)) ds` on
`C(unitInterval, ℝ)`. -/
noncomputable def volterraOp (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ),
      G (t, unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s)),
    continuous_volterraIntegral G f x⟩

/-- Definitional expansion of `volterraOp`. -/
theorem volterraOp_def (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) :
    volterraOp G f x =
      ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          G (t, unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s)),
        continuous_volterraIntegral G f x⟩ := by rfl

@[simp, grind =] theorem volterraOp_apply (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) (t : unitInterval) :
    volterraOp G f x t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        G (t, unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s)) := by rfl

@[simp high, grind =] theorem volterraOp_apply_zero (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) :
    volterraOp G f x 0 = 0 := by simp [volterraOp_apply]

/-- Integral representation of `(volterraOp G f x - volterraOp G f y) t`. -/
theorem volterraOp_sub_apply (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x y : C(unitInterval, ℝ)) (t : unitInterval) :
    (volterraOp G f x - volterraOp G f y) t =
      ∫ s in (0 : ℝ)..(t : ℝ), G (t, unitClampIcc s) *
        (f (unitClampIcc s, x (unitClampIcc s)) - f (unitClampIcc s, y (unitClampIcc s))) := by
  have hcont_x : Continuous (fun s : ℝ ↦
      G (t, unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))) :=
    (G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
      (f.continuous.comp
        (continuous_unitClampIcc.prodMk (x.continuous.comp continuous_unitClampIcc)))
  have hcont_y : Continuous (fun s : ℝ ↦
      G (t, unitClampIcc s) * f (unitClampIcc s, y (unitClampIcc s))) :=
    (G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
      (f.continuous.comp
        (continuous_unitClampIcc.prodMk (y.continuous.comp continuous_unitClampIcc)))
  rw [ContinuousMap.sub_apply, volterraOp_apply, volterraOp_apply,
    ← intervalIntegral.integral_sub (hcont_x.intervalIntegrable 0 t)
      (hcont_y.intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Uniform-norm bound `‖volterraOp G f x‖ ≤ ‖G‖ * (φ ‖x‖ + zeroSliceSup f)` for an admissible
nonlinearity `f`. -/
theorem norm_volterraOp_le {φ : ℝ → ℝ} (G : C(unitInterval × unitInterval, ℝ))
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : C(unitInterval, ℝ)) :
    ‖volterraOp G f x‖ ≤ ‖G‖ * (φ ‖x‖ + zeroSliceSup f) := by
  have hB : 0 ≤ φ ‖x‖ + zeroSliceSup f :=
    add_nonneg (hf.phi_nonneg (norm_nonneg x)) (zeroSliceSup_nonneg f)
  refine (volterraOp G f x).norm_le (mul_nonneg (norm_nonneg G) hB) |>.mpr fun t ↦ ?_
  rw [volterraOp_apply]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := ‖G‖ * (φ ‖x‖ + zeroSliceSup f))
    (f := fun s ↦ G (t, unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))) fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_kernel_le_norm G t (unitClampIcc s))
        (hf.abs_apply_le_of_norm x (unitClampIcc s)) (abs_nonneg _) (norm_nonneg G)
  rw [sub_zero, abs_of_nonneg t.2.1] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (norm_nonneg G) hB)).trans_eq
    (mul_one _))

/-- Uniform-norm difference bound `‖volterraOp G f x - volterraOp G f y‖ ≤ ‖G‖ * B` whenever
`|f(s, x(s)) - f(s, y(s))| ≤ B` on `unitInterval`. -/
theorem norm_volterraOp_sub_le_of_bound (G : C(unitInterval × unitInterval, ℝ))
    {f : C(unitInterval × ℝ, ℝ)} {x y : C(unitInterval, ℝ)} {B : ℝ}
    (hsub : ∀ s : unitInterval, |f (s, x s) - f (s, y s)| ≤ B) (hB : 0 ≤ B) :
    ‖volterraOp G f x - volterraOp G f y‖ ≤ ‖G‖ * B := by
  refine (volterraOp G f x - volterraOp G f y).norm_le (mul_nonneg (norm_nonneg G) hB) |>.mpr
    fun t ↦ ?_
  rw [volterraOp_sub_apply]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := ‖G‖ * B) (f := fun s ↦ G (t, unitClampIcc s) *
      (f (unitClampIcc s, x (unitClampIcc s)) - f (unitClampIcc s, y (unitClampIcc s))))
    fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_kernel_le_norm G t (unitClampIcc s)) (hsub (unitClampIcc s))
        (abs_nonneg _) (norm_nonneg G)
  rw [sub_zero, abs_of_nonneg t.2.1] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (norm_nonneg G) hB)).trans_eq
    (mul_one _))

/-- Fixed-point solution predicate `x = volterraOp G f x` for the nonlinear Volterra equation
`x(t) = ∫_0^t G(t, s) f(s, x(s)) ds` on `C(unitInterval, ℝ)`. -/
@[expose] def IsVolterraSolution (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) : Prop :=
  x = volterraOp G f x

/-- Definitional expansion of `IsVolterraSolution`. -/
theorem isVolterraSolution_def (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) :
    IsVolterraSolution G f x = (x = volterraOp G f x) := rfl

@[simp, grind =] theorem isVolterraSolution_iff {G : C(unitInterval × unitInterval, ℝ)}
    {f : C(unitInterval × ℝ, ℝ)} {x : C(unitInterval, ℝ)} :
    IsVolterraSolution G f x ↔ x = volterraOp G f x := Iff.rfl

/-- Every continuous solution of the Volterra integral equation vanishes at `t = 0`. -/
theorem IsVolterraSolution.apply_zero {G : C(unitInterval × unitInterval, ℝ)}
    {f : C(unitInterval × ℝ, ℝ)} {x : C(unitInterval, ℝ)}
    (hx : IsVolterraSolution G f x) : x 0 = 0 := by
  have h := DFunLike.congr_fun hx 0
  rwa [volterraOp_apply_zero] at h

end VolterraOperator

/-! ### Modulus-of-continuity bounds for `volterraOp` -/

section ModulusBounds

/-- Uniform modulus-of-continuity estimate for differences `volterraOp G f x - volterraOp G f y`
under a pointwise bound `|f(s, x(s)) - f(s, y(s))| ≤ B` on `unitInterval`. -/
theorem modulusOfContinuity_volterraOp_sub_le {ρ : ℝ → ℝ} [IntegralHolder.IsModulusOfContinuity ρ]
    {K_G : ℝ} {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} {x y : C(unitInterval, ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hsub : ∀ s : unitInterval, |f (s, x s) - f (s, y s)| ≤ B)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    (volterraOp G f x - volterraOp G f y).modulusOfContinuity σ ≤
      B * (K_G * ρ σ + σ * ‖G‖) := by
  have hKG : 0 ≤ K_G := hG.K_G_nonneg
  have hE : 0 ≤ K_G * ρ σ :=
    mul_nonneg hKG (IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg hσ.1.le)
  have hRHS_nn : 0 ≤ B * (K_G * ρ σ + σ * ‖G‖) :=
    mul_nonneg hB (add_nonneg hE (mul_nonneg hσ.1.le (norm_nonneg G)))
  let g : C(unitInterval, ℝ) :=
    ⟨fun u ↦ f (u, x u) - f (u, y u),
      (f.continuous.comp (continuous_id.prodMk x.continuous)).sub
        (f.continuous.comp (continuous_id.prodMk y.continuous))⟩
  refine ((volterraOp G f x - volterraOp G f y).modulusOfContinuity_le_iff hσ.1.le hRHS_nn).mpr
    fun t τ htτ ↦ ?_
  rw [Real.dist_eq, volterraOp_sub_apply, volterraOp_sub_apply]
  refine (abs_volterraRaw_sub_le G g hB hsub hE fun u ↦ ?_).trans ?_
  · exact (hG.abs_sub_le t τ u).trans (mul_le_mul_of_nonneg_left
      (IntegralHolder.IsModulusOfContinuity.monotoneOn dist_nonneg hσ.1.le htτ) hKG)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right htτ (norm_nonneg G))) hB

/-- Uniform modulus-of-continuity bound for `volterraOp G f x` on `σ ∈ (0, 1]` for an admissible
kernel `G` and admissible nonlinearity `f`. -/
theorem modulusOfContinuity_volterraOp_le {ρ : ℝ → ℝ} [IntegralHolder.IsModulusOfContinuity ρ]
    {K_G : ℝ} {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {φ : ℝ → ℝ} {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : C(unitInterval, ℝ)) {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    (volterraOp G f x).modulusOfContinuity σ ≤
      (φ ‖x‖ + zeroSliceSup f) * (K_G * ρ σ + σ * ‖G‖) := by
  let B : ℝ := φ ‖x‖ + zeroSliceSup f
  have hB : 0 ≤ B := add_nonneg (hf.phi_nonneg (norm_nonneg x)) (zeroSliceSup_nonneg f)
  have hKG : 0 ≤ K_G := hG.K_G_nonneg
  have hE : 0 ≤ K_G * ρ σ :=
    mul_nonneg hKG (IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg hσ.1.le)
  have hRHS_nn : 0 ≤ B * (K_G * ρ σ + σ * ‖G‖) :=
    mul_nonneg hB (add_nonneg hE (mul_nonneg hσ.1.le (norm_nonneg G)))
  let g : C(unitInterval, ℝ) :=
    ⟨fun u ↦ f (u, x u), f.continuous.comp (continuous_id.prodMk x.continuous)⟩
  refine ((volterraOp G f x).modulusOfContinuity_le_iff hσ.1.le hRHS_nn).mpr fun t τ htτ ↦ ?_
  rw [Real.dist_eq, volterraOp_apply, volterraOp_apply]
  refine (abs_volterraRaw_sub_le G g hB (hf.abs_apply_le_of_norm x) hE fun u ↦ ?_).trans ?_
  · exact (hG.abs_sub_le t τ u).trans (mul_le_mul_of_nonneg_left
      (IntegralHolder.IsModulusOfContinuity.monotoneOn dist_nonneg hσ.1.le htτ) hKG)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right htτ (norm_nonneg G))) hB

/-- General-bound corollary of `modulusOfContinuity_volterraOp_le` for upper bounds `‖G‖ ≤ M_G` and
`zeroSliceSup f ≤ M_f`. -/
theorem modulusOfContinuity_volterraOp_le_of_bounds {ρ : ℝ → ℝ}
    [IntegralHolder.IsModulusOfContinuity ρ] {K_G M_G : ℝ}
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {φ : ℝ → ℝ} {M_f : ℝ} {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x : C(unitInterval, ℝ)) (hMG : ‖G‖ ≤ M_G) (hMf : zeroSliceSup f ≤ M_f)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    (volterraOp G f x).modulusOfContinuity σ ≤
      (φ ‖x‖ + M_f) * (K_G * ρ σ + σ * M_G) := by
  have h1 : φ ‖x‖ + zeroSliceSup f ≤ φ ‖x‖ + M_f := add_le_add le_rfl hMf
  have h2 : K_G * ρ σ + σ * ‖G‖ ≤ K_G * ρ σ + σ * M_G :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hMG hσ.1.le)
  have h2_nn : 0 ≤ K_G * ρ σ + σ * ‖G‖ :=
    add_nonneg (mul_nonneg hG.K_G_nonneg
      (IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg hσ.1.le))
      (mul_nonneg hσ.1.le (norm_nonneg G))
  have h1'_nn : 0 ≤ φ ‖x‖ + M_f :=
    (add_nonneg (hf.phi_nonneg (norm_nonneg x)) (zeroSliceSup_nonneg f)).trans h1
  exact (modulusOfContinuity_volterraOp_le hG hf x hσ).trans (mul_le_mul h1 h2 h2_nn h1'_nn)

end ModulusBounds

end Papers.arxiv_2510_05801
