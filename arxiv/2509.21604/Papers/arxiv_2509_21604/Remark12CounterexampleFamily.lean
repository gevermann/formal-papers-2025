module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.Remark12CounterexampleBase

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Compactness.Compact

/-!
# Perturbed Phase Family for the Remark 1.2 Parameter-Varying Counterexample

Constructs the perturbed phase sequence `c5ModeOmega m` and the compactly parametrized phase family
`c5FamilyOmega : c5ParamSet → FourWaveTorusSpace 11 → ℝ`, proves that every perturbed mode has
empty critical zero set while every fiber has a nonempty zero level set, and establishes the
uniform `C^5` convergence bound `norm_iteratedFDeriv_c5DiffLift_le` on the covering space `E11`.
-/

public section

open Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology
open scoped Papers.arxiv_2509_21604

noncomputable section

namespace Papers.arxiv_2509_21604

/-! ### Perturbed phase family `\Omega_k` -/

private lemma torusRadialLift_eq_sum (q : E11) :
    torusRadialLift q = ∑ i : Fin 11, ((1 - Real.cos (q.1 i)) + (1 - Real.cos (q.2 i))) := rfl

private lemma c5BaseOmegaLift_eq (q : E11) :
    c5BaseOmegaLift q = torusRadialLift q ^ 3 * Real.cos (q.1 0) := rfl

private lemma projFst11_apply (i : Fin 11) (q : E11) : projFst11 i q = q.1 i := rfl

private lemma projSnd11_apply (i : Fin 11) (q : E11) : projSnd11 i q = q.2 i := rfl

/-- Length scale `\delta_m = 1 / (10(m + 2))` for the `m`-th perturbed mode. -/
def c5Delta (m : ℕ) : ℝ := 1 / (10 * ((m : ℝ) + 2))

/-- Radial cutoff scale `s_m = \delta_m^2` for the `m`-th perturbed mode. -/
def c5Scale (m : ℕ) : ℝ := c5Delta m ^ 2

/-- Plateau height `\varepsilon_m = s_m^6` for the `m`-th perturbed mode. -/
def c5Eps (m : ℕ) : ℝ := c5Scale m ^ 6

/-- Explicit formula for `c5Delta m`. -/
lemma c5Delta_eq_one_div (m : ℕ) : c5Delta m = 1 / (10 * ((m : ℝ) + 2)) := by rfl

/-- Relation `c5Scale m = c5Delta m ^ 2`. -/
lemma c5Scale_eq_sq (m : ℕ) : c5Scale m = c5Delta m ^ 2 := by rfl

/-- Relation `c5Eps m = c5Delta m ^ 12`. -/
lemma c5Eps_eq_pow (m : ℕ) : c5Eps m = c5Delta m ^ 12 := by
  simp only [c5Eps, c5Scale]
  ring

/-- Positivity of `c5Delta m`. -/
lemma c5Delta_pos (m : ℕ) : 0 < c5Delta m := by dsimp [c5Delta]; positivity

/-- Upper bound `c5Delta m ≤ 1 / 20`. -/
lemma c5Delta_le (m : ℕ) : c5Delta m ≤ 1 / 20 := by
  dsimp [c5Delta]
  rw [one_div_le_one_div (by positivity) (by norm_num)]
  linarith

/-- Positivity of `c5Scale m`. -/
lemma c5Scale_pos (m : ℕ) : 0 < c5Scale m := sq_pos_of_pos (c5Delta_pos m)

/-- Upper bound `c5Scale m ≤ 1 / 400`. -/
lemma c5Scale_le (m : ℕ) : c5Scale m ≤ 1 / 400 := by
  have h := pow_le_pow_left₀ (c5Delta_pos m).le (c5Delta_le m) 2
  dsimp [c5Scale]
  linarith

/-- Positivity of `c5Eps m`. -/
lemma c5Eps_pos (m : ℕ) : 0 < c5Eps m := pow_pos (c5Scale_pos m) 6

/-- Upper bound `c5Eps m ≤ 1 / 2`. -/
lemma c5Eps_le_half (m : ℕ) : c5Eps m ≤ 1 / 2 := by
  have h := pow_le_pow_left₀ (c5Scale_pos m).le (c5Scale_le m) 6
  dsimp [c5Eps]
  norm_num at h
  linarith

/-- Perturbed `C^\infty` phase `\Omega_m` replacing `\Omega_0` by `\varepsilon_m` near `0`. -/
def c5ModeOmega (m : ℕ) (p : FourWaveTorusSpace 11) : ℝ :=
  c5BaseOmega p + c5Bump (torusRadial p / c5Scale m) * (c5Eps m - c5BaseOmega p)

/-- On the plateau `torusRadial p ≤ c5Scale m / 2`, `c5ModeOmega m p` equals `c5Eps m`. -/
lemma c5ModeOmega_eq_eps_of_radial_le (m : ℕ) {p : FourWaveTorusSpace 11}
    (hp : torusRadial p ≤ c5Scale m / 2) : c5ModeOmega m p = c5Eps m := by
  have hbump1 : c5Bump (torusRadial p / c5Scale m) = 1 := by
    apply c5Bump_eq_one_of_abs_le
    rw [abs_of_nonneg (div_nonneg (torusRadial_nonneg p) (c5Scale_pos m).le),
      div_le_iff₀ (c5Scale_pos m)]
    linarith
  simp only [c5ModeOmega, hbump1, one_mul]
  ring

/-- Covering lift of the perturbation `\Omega_m - \Omega_0` on `E11`. -/
def c5DiffLift (m : ℕ) (q : E11) : ℝ :=
  c5Bump (torusRadialLift q / c5Scale m) * (c5Eps m - c5BaseOmegaLift q)

/-- Compatibility of `c5ModeOmega m - c5BaseOmega` with `c5DiffLift m` under `fourWaveCover 11`. -/
lemma c5ModeOmega_sub_base_cover (m : ℕ) (q : E11) :
    c5ModeOmega m (fourWaveCover 11 q) - c5BaseOmega (fourWaveCover 11 q) = c5DiffLift m q := by
  simp only [c5ModeOmega, c5DiffLift, torusRadial_comp_cover, c5BaseOmega_comp_cover]
  ring

/-- Smoothness of `c5DiffLift m` on `E11`. -/
lemma contDiff_c5DiffLift (m : ℕ) : ContDiff ℝ ∞ (c5DiffLift m) :=
  (c5Bump.contDiff.comp (contDiff_torusRadialLift.div_const (c5Scale m))).mul
    (contDiff_const.sub contDiff_c5BaseOmegaLift)

/-- Smoothness of `c5ModeOmega m` on `FourWaveTorusSpace 11`. -/
lemma contMDiff_c5ModeOmega (m : ℕ) :
    ContMDiff (fourWaveModel 11) 𝓘(ℝ) ∞ (c5ModeOmega m) :=
  contMDiff_c5BaseOmega.add
    ((c5Bump.contDiff.contMDiff.comp (contMDiff_torusRadial.div_const (c5Scale m))).mul
      (contMDiff_const.sub contMDiff_c5BaseOmega))

/-- Every zero of `c5ModeOmega m` lies in the region `1 ≤ torusRadial p`. -/
lemma c5ModeOmega_zero_implies_radial_ge_one (m : ℕ) {p : FourWaveTorusSpace 11}
    (hp : c5ModeOmega m p = 0) : 1 ≤ torusRadial p := by
  obtain ⟨⟨x, y⟩, rfl⟩ := surjective_fourWaveCover 11 p
  have hge_s : c5Scale m ≤ torusRadial (fourWaveCover 11 (x, y)) := by
    by_contra hlt
    push Not at hlt
    have h1cos : 1 - Real.cos (x 0) ≤ torusRadial (fourWaveCover 11 (x, y)) := by
      rw [torusRadial_comp_cover, torusRadialLift_eq_sum]
      have hterm : (1 - Real.cos (x 0)) + (1 - Real.cos (y 0)) ≤
          ∑ i : Fin 11, ((1 - Real.cos (x i)) + (1 - Real.cos (y i))) :=
        Finset.single_le_sum (fun i _ ↦ add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
          (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ 0)
      linarith [Real.cos_le_one (y 0)]
    have hcos_pos : 0 < Real.cos (x 0) := by linarith [c5Scale_le m]
    have hbase_eq : c5BaseOmega (fourWaveCover 11 (x, y)) =
        torusRadial (fourWaveCover 11 (x, y)) ^ 3 * Real.cos (x 0) := by
      rw [c5BaseOmega_comp_cover, c5BaseOmegaLift_eq, torusRadial_comp_cover]
    have hmode_rew : c5ModeOmega m (fourWaveCover 11 (x, y)) =
        (1 - c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m)) *
          c5BaseOmega (fourWaveCover 11 (x, y)) +
        c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m) * c5Eps m := by
      dsimp only [c5ModeOmega]; ring
    by_cases hR0 : torusRadial (fourWaveCover 11 (x, y)) = 0
    · have hb1 : c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m) = 1 := by
        rw [hR0, zero_div]
        exact c5Bump_eq_one_of_abs_le (by norm_num)
      rw [hmode_rew, hb1, sub_self, zero_mul, zero_add, one_mul] at hp
      linarith [c5Eps_pos m]
    · have hR_pos : 0 < torusRadial (fourWaveCover 11 (x, y)) :=
        lt_of_le_of_ne (torusRadial_nonneg _) (Ne.symm hR0)
      have hbase_pos : 0 < c5BaseOmega (fourWaveCover 11 (x, y)) := by
        rw [hbase_eq]; positivity
      have hb0 : 0 ≤ c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m) := c5Bump.nonneg
      have hb1 : c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m) ≤ 1 := c5Bump.le_one
      have hpos : 0 < c5ModeOmega m (fourWaveCover 11 (x, y)) := by
        rw [hmode_rew]
        rcases eq_or_lt_of_le hb0 with hbe | hbp
        · rw [← hbe]; linarith
        · have h1 : 0 ≤ (1 - c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m)) *
              c5BaseOmega (fourWaveCover 11 (x, y)) :=
            mul_nonneg (sub_nonneg.mpr hb1) hbase_pos.le
          have h2 : 0 < c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m) * c5Eps m :=
            mul_pos hbp (c5Eps_pos m)
          linarith
      linarith
  have hdiv_ge : 1 ≤ |torusRadial (fourWaveCover 11 (x, y)) / c5Scale m| := by
    rw [abs_of_nonneg (div_nonneg (torusRadial_nonneg _) (c5Scale_pos m).le),
      one_le_div (c5Scale_pos m)]
    exact hge_s
  have hb0 : c5Bump (torusRadial (fourWaveCover 11 (x, y)) / c5Scale m) = 0 :=
    c5Bump_eq_zero_of_one_le hdiv_ge
  rw [c5ModeOmega, hb0, zero_mul, add_zero, c5BaseOmega_comp_cover, c5BaseOmegaLift_eq] at hp
  have hR_pos : 0 < torusRadialLift (x, y) := by
    rw [← torusRadial_comp_cover]
    exact lt_of_lt_of_le (c5Scale_pos m) hge_s
  have hcos0 : Real.cos (x 0) = 0 := by
    rcases mul_eq_zero.mp hp with h | h
    · exact absurd (eq_zero_of_pow_eq_zero h) hR_pos.ne'
    · exact h
  rw [torusRadial_comp_cover, torusRadialLift_eq_sum]
  have hterm : (1 - Real.cos (x 0)) + (1 - Real.cos (y 0)) ≤
      ∑ i : Fin 11, ((1 - Real.cos (x i)) + (1 - Real.cos (y i))) :=
    Finset.single_le_sum (fun i _ ↦ add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ 0)
  linarith [Real.cos_le_one (y 0)]

/-- Every perturbed mode `c5ModeOmega m` has empty critical zero set. -/
lemma criticalZeroSet_c5ModeOmega_eq_empty (m : ℕ) :
    criticalZeroSet (fourWaveModel 11) (c5ModeOmega m) = ∅ := by
  ext p
  simp only [mem_criticalZeroSet, mem_empty_iff_false, iff_false, not_and]
  intro hΩ0 hmv0
  have hR1 : 1 ≤ torusRadial p := c5ModeOmega_zero_implies_radial_ge_one m hΩ0
  have hR_gt : c5Scale m < torusRadial p := lt_of_le_of_lt (c5Scale_le m) (by linarith)
  have hopen : IsOpen {p' : FourWaveTorusSpace 11 | c5Scale m < torusRadial p'} :=
    isOpen_lt continuous_const contMDiff_torusRadial.continuous
  have hev : c5ModeOmega m =ᶠ[𝓝 p] c5BaseOmega := by
    filter_upwards [hopen.mem_nhds hR_gt] with p' hp'
    have hdiv : 1 ≤ |torusRadial p' / c5Scale m| := by
      rw [abs_of_nonneg (div_nonneg (torusRadial_nonneg p') (c5Scale_pos m).le),
        one_le_div (c5Scale_pos m)]
      exact hp'.le
    simp only [c5ModeOmega, c5Bump_eq_zero_of_one_le hdiv, zero_mul, add_zero]
  have hbase0 : c5BaseOmega p = 0 := by rw [← hev.eq_of_nhds]; exact hΩ0
  have hbase_mv0 : mvfderiv (fourWaveModel 11) c5BaseOmega p = 0 := by
    rw [← hev.mvfderiv_eq]; exact hmv0
  have hp_crit : p ∈ criticalZeroSet (fourWaveModel 11) c5BaseOmega :=
    (mem_criticalZeroSet _).mpr ⟨hbase0, hbase_mv0⟩
  rw [criticalZeroSet_c5BaseOmega, mem_singleton_iff] at hp_crit
  rw [hp_crit, (torusRadial_eq_zero_iff _).mpr rfl] at hR1
  norm_num at hR1

/-- Parameter-varying phase family `\Omega_k` on `c5ParamSet`. -/
def c5FamilyOmega (k : c5ParamSet) (p : FourWaveTorusSpace 11) : ℝ :=
  @dite _ (∃ m : ℕ, (k : ℝ) = 1 / ((m : ℝ) + 2)) (Classical.propDecidable _)
    (fun h ↦ c5ModeOmega h.choose p) (fun _ ↦ c5BaseOmega p)

/-- Fiber of `c5FamilyOmega` at `k = 0`. -/
lemma c5FamilyOmega_at_zero (p : FourWaveTorusSpace 11) :
    c5FamilyOmega ⟨0, mem_insert 0 _⟩ p = c5BaseOmega p := by
  classical
  unfold c5FamilyOmega
  rw [dite_eq_right]
  rintro ⟨m, hm⟩
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  linarith

/-- Fiber of `c5FamilyOmega` at `k = 1 / (m + 2)`. -/
lemma c5FamilyOmega_at_mode (m : ℕ) (p : FourWaveTorusSpace 11) :
    c5FamilyOmega ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ p = c5ModeOmega m p := by
  classical
  unfold c5FamilyOmega
  have hex : ∃ m' : ℕ, (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((m' : ℝ) + 2) := ⟨m, rfl⟩
  rw [dite_eq_left hex]
  have hm_eq : hex.choose = m := by
    have hspec : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((hex.choose : ℝ) + 2) := hex.choose_spec
    have h1 : (m : ℝ) + 2 = (hex.choose : ℝ) + 2 :=
      inv_inj.mp (by rw [← one_div, ← one_div]; exact hspec)
    exact Nat.cast_injective (by linarith : (hex.choose : ℝ) = (m : ℝ))
  rw [hm_eq]

/-- Each fiber `c5FamilyOmega k` is `C^5` on `FourWaveTorusSpace 11`. -/
lemma contMDiff_c5FamilyOmega (k : c5ParamSet) :
    ContMDiff (fourWaveModel 11) 𝓘(ℝ) 5 (c5FamilyOmega k) := by
  rcases k.2 with hk0 | ⟨m, hm⟩
  · have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
    have hfn : c5FamilyOmega k = c5BaseOmega := funext fun p ↦ by rw [hk_eq, c5FamilyOmega_at_zero]
    rw [hfn]
    exact contMDiff_c5BaseOmega.of_le (by norm_cast)
  · have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
    have hfn : c5FamilyOmega k = c5ModeOmega m :=
      funext fun p ↦ by rw [hk_eq, c5FamilyOmega_at_mode]
    rw [hfn]
    exact (contMDiff_c5ModeOmega m).of_le (by norm_cast)

/-- Every fiber `c5FamilyOmega k` has a nonempty zero level set. -/
lemma zeroLevelSet_c5FamilyOmega_nonempty (k : c5ParamSet) :
    (zeroLevelSet (c5FamilyOmega k)).Nonempty := by
  let p₀ : FourWaveTorusSpace 11 := fourWaveCover 11 (Pi.single 0 (Real.pi / 2), 0)
  have hR1 : torusRadial p₀ = 1 := by
    rw [torusRadial_comp_cover, torusRadialLift_eq_sum, Finset.sum_eq_single (0 : Fin 11)]
    · simp [Pi.single_eq_same, Real.cos_pi_div_two]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hbase0 : c5BaseOmega p₀ = 0 := by
    simp [p₀, c5BaseOmega_comp_cover, c5BaseOmegaLift_eq, Real.cos_pi_div_two]
  refine ⟨p₀, ?_⟩
  rw [mem_zeroLevelSet]
  rcases k.2 with hk0 | ⟨m, hm⟩
  · have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
    rw [hk_eq, c5FamilyOmega_at_zero, hbase0]
  · have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
    rw [hk_eq, c5FamilyOmega_at_mode, c5ModeOmega, hbase0, hR1]
    have hdiv : 1 ≤ |1 / c5Scale m| := by
      rw [abs_of_pos (div_pos one_pos (c5Scale_pos m)), one_le_div (c5Scale_pos m)]
      linarith [c5Scale_le m]
    rw [c5Bump_eq_zero_of_one_le hdiv, zero_mul, add_zero]

/-! ### Uniform `C^5` convergence on the covering space `E11` -/

private lemma abs_iteratedDeriv_cos_sin_le :
    ∀ j : ℕ, (∀ t : ℝ, |iteratedDeriv j Real.cos t| ≤ 1) ∧
      (∀ t : ℝ, |iteratedDeriv j Real.sin t| ≤ 1) := by
  intro j
  induction j with
  | zero =>
    exact ⟨fun t ↦ by simpa using Real.abs_cos_le_one t,
      fun t ↦ by simpa using Real.abs_sin_le_one t⟩
  | succ j ih =>
    constructor
    · intro t
      have hd : deriv Real.cos = -Real.sin := funext fun s ↦ (Real.hasDerivAt_cos s).deriv
      rw [iteratedDeriv_succ', hd, iteratedDeriv_neg, abs_neg]
      exact ih.2 t
    · intro t
      have hd : deriv Real.sin = Real.cos := funext fun s ↦ (Real.hasDerivAt_sin s).deriv
      rw [iteratedDeriv_succ', hd]
      exact ih.1 t

private lemma iteratedDeriv_comp_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ∀ j : ℕ, ∀ t : ℝ, iteratedDeriv j (fun s ↦ f (a * s)) t =
      a ^ j * iteratedDeriv j f (a * t) := by
  intro j
  induction j generalizing f with
  | zero => intro t; simp
  | succ j ih =>
    intro t
    have hderiv : deriv (fun s ↦ f (a * s)) = fun s ↦ a * deriv f (a * s) := by
      ext s
      have h1 : HasDerivAt (fun r ↦ a * r) a s := by simpa using (hasDerivAt_id s).const_mul a
      have h2 : HasDerivAt (fun r ↦ f (a * r)) (deriv f (a * s) * a) s :=
        ((hf.differentiable (by simp)) (a * s)).hasDerivAt.comp s h1
      simpa [mul_comm] using h2.deriv
    have hd_smooth : ContDiff ℝ ∞ (deriv f) := by
      rw [contDiff_infty_iff_deriv] at hf
      exact hf.2
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih hd_smooth, pow_succ',
      ← mul_assoc, ← iteratedDeriv_succ']

private lemma abs_iteratedDeriv_rescaled_one_sub_cos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ j : ℕ, ∀ t : ℝ, |t| ≤ 3 →
      |iteratedDeriv j (fun s ↦ (1 - Real.cos (δ * s)) / δ ^ 2) t| ≤ 5 := by
  intro j t ht
  have hrew : (fun s : ℝ ↦ (1 - Real.cos (δ * s)) / δ ^ 2) =
      fun s ↦ (δ ^ 2)⁻¹ * (1 - Real.cos (δ * s)) := by
    ext s; ring
  rw [hrew]
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos hδ0),
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    have h1 := one_sub_cos_le_half_sq (δ * t)
    have h2 : (δ ^ 2)⁻¹ * (1 - Real.cos (δ * t)) ≤ (δ ^ 2)⁻¹ * ((δ * t) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (δ ^ 2)⁻¹ * ((δ * t) ^ 2 / 2) = t ^ 2 / 2 := by
      field_simp [hδ0.ne']
    have ht2 : t ^ 2 ≤ 9 := by
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    linarith
  | succ k =>
    have hd : deriv (fun s ↦ (δ ^ 2)⁻¹ * (1 - Real.cos (δ * s))) =
        fun s ↦ δ⁻¹ * Real.sin (δ * s) := by
      ext s
      have h1 : HasDerivAt (fun r ↦ δ * r) δ s := by simpa using (hasDerivAt_id s).const_mul δ
      have h2 := (Real.hasDerivAt_cos (δ * s)).comp s h1
      have h3 : HasDerivAt (fun r ↦ (δ ^ 2)⁻¹ * (1 - Real.cos (δ * r)))
          ((δ ^ 2)⁻¹ * (0 - -Real.sin (δ * s) * δ)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub h2).const_mul (δ ^ 2)⁻¹
      rw [h3.deriv]
      field_simp [hδ0.ne']
      ring
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field]
    cases k with
    | zero =>
      rw [iteratedDeriv_zero, abs_mul, abs_inv, abs_of_pos hδ0]
      have h1 : δ⁻¹ * |Real.sin (δ * t)| ≤ δ⁻¹ * |δ * t| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
      rw [abs_mul, abs_of_pos hδ0] at h1
      have h2 : δ⁻¹ * (δ * |t|) = |t| := by field_simp [hδ0.ne']
      linarith
    | succ k' =>
      rw [iteratedDeriv_comp_const_mul Real.contDiff_sin δ (k' + 1) t, abs_mul, abs_mul, abs_inv,
        abs_of_pos hδ0, abs_pow, abs_of_pos hδ0, pow_succ', ← mul_assoc (δ⁻¹),
        ← mul_assoc (δ⁻¹), inv_mul_cancel₀ hδ0.ne', one_mul]
      have hpow : δ ^ k' ≤ 1 := pow_le_one₀ hδ0.le hδ1
      have hsin := (abs_iteratedDeriv_cos_sin_le (k' + 1)).2 (δ * t)
      have hprod : δ ^ k' * |iteratedDeriv (k' + 1) Real.sin (δ * t)| ≤ 1 * 1 :=
        mul_le_mul hpow hsin (abs_nonneg _) zero_le_one
      linarith

private lemma norm_iteratedFDeriv_comp_clm_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (L : E11 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (j : ℕ) (u : E11) :
    ‖iteratedFDeriv ℝ j (g ∘ ⇑L) u‖ ≤ |iteratedDeriv j g (L u)| := by
  have hcomp := L.iteratedFDeriv_comp_right hg u (i := j) (by simp)
  rw [hcomp]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j g (L u)) (fun _ : Fin j ↦ L)
  have hprod : ∏ _i : Fin j, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
  rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h2
  exact h2

private lemma exists_global_bound_iteratedFDeriv_c5Bump :
    ∃ B > 0, ∀ i ≤ 5, ∀ t : ℝ, ‖iteratedFDeriv ℝ i c5Bump t‖ ≤ B := by
  have hbound : ∀ i : ℕ, ∃ M ≥ 0, ∀ t : ℝ, ‖iteratedFDeriv ℝ i c5Bump t‖ ≤ M := by
    intro i
    have hcont : Continuous (fun t : ℝ ↦ ‖iteratedFDeriv ℝ i c5Bump t‖) :=
      ((c5Bump.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : t ∈ closedBall (0 : ℝ) 1
    · have h1 := hM t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · have hgt : 1 < dist t (0 : ℝ) := by
        simpa [Metric.mem_closedBall] using ht
      have hopen : IsOpen {s : ℝ | (1 : ℝ) < dist s 0} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev : (c5Bump : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hopen.mem_nhds hgt] with s hs
        exact c5Bump_eq_zero_of_one_le (by simpa [Real.dist_eq] using hs.le)
      have hzero : iteratedFDeriv ℝ i (c5Bump : ℝ → ℝ) t = 0 := by
        rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero]
        rfl
      rw [hzero, norm_zero]
      exact le_max_right _ _
  choose M hM0 hM using hbound
  refine ⟨1 + ∑ i ∈ Finset.range 6, M i,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ hM0 i), fun i hi t ↦ ?_⟩
  have hmem : i ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (fun k _ ↦ hM0 k) hmem
  linarith [hM i t]

private def c5RescaledRadial (m : ℕ) (z : E11) : ℝ :=
  torusRadialLift (c5Delta m • z) / c5Scale m

private def c5RescaledDiff (m : ℕ) (z : E11) : ℝ :=
  c5Bump (c5RescaledRadial m z) *
    (c5Delta m ^ 6 - c5RescaledRadial m z ^ 3 * Real.cos (c5Delta m * z.1 0))

private lemma contDiff_c5RescaledRadial (m : ℕ) : ContDiff ℝ ∞ (c5RescaledRadial m) :=
  (contDiff_torusRadialLift.comp (contDiff_const_smul (c5Delta m))).div_const (c5Scale m)

private lemma contDiff_c5RescaledDiff (m : ℕ) : ContDiff ℝ ∞ (c5RescaledDiff m) := by
  have hψ := contDiff_c5RescaledRadial m
  have hcs : ContDiff ℝ ∞ (fun z : E11 ↦ Real.cos (c5Delta m * z.1 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (projFst11 0).contDiff)
  exact ((c5Bump.contDiff (n := (⊤ : ℕ∞))).comp hψ).mul
    (contDiff_const.sub ((hψ.pow 3).mul hcs))

private lemma norm_iteratedFDeriv_c5RescaledRadial_le (m : ℕ) {u : E11}
    (hu : u ∈ closedBall (0 : E11) 3) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (c5RescaledRadial m) u‖ ≤ 110 := by
  have hδ0 : 0 < c5Delta m := c5Delta_pos m
  have hδ1 : c5Delta m ≤ 1 := (c5Delta_le m).trans (by norm_num)
  have hu_norm : ‖u‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  let g : ℝ → ℝ := fun s ↦ (1 - Real.cos (c5Delta m * s)) / c5Delta m ^ 2
  have hg_smooth : ContDiff ℝ ∞ g :=
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _
  have hψ_eq : c5RescaledRadial m =
      ∑ l : Fin 11, (g ∘ ⇑(projFst11 l) + g ∘ ⇑(projSnd11 l)) := by
    ext z
    simp only [c5RescaledRadial, torusRadialLift_eq_sum, c5Scale, g, Finset.sum_apply,
      Pi.add_apply, Function.comp_apply, projFst11_apply, projSnd11_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hterm_cd : ∀ l : Fin 11, ContDiffAt ℝ (i : ℕ∞ω)
      (g ∘ ⇑(projFst11 l) + g ∘ ⇑(projSnd11 l)) u := fun l ↦
    ((hg_smooth.comp (projFst11 l).contDiff).add
      (hg_smooth.comp (projSnd11 l).contDiff)).contDiffAt.of_le (by simp)
  rw [hψ_eq, iteratedFDeriv_sum_apply fun l _ ↦ hterm_cd l]
  refine (norm_sum_le _ _).trans ?_
  have hsum_le : ∑ l : Fin 11, ‖iteratedFDeriv ℝ i (g ∘ ⇑(projFst11 l) +
      g ∘ ⇑(projSnd11 l)) u‖ ≤ ∑ _l : Fin 11, (10 : ℝ) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [iteratedFDeriv_add_apply
      ((hg_smooth.comp (projFst11 l).contDiff).contDiffAt.of_le (by simp))
      ((hg_smooth.comp (projSnd11 l).contDiff).contDiffAt.of_le (by simp))]
    have h1 := norm_iteratedFDeriv_comp_clm_le hg_smooth (projFst11 l)
      (opNorm_projFst11_le l) i u
    have h2 := norm_iteratedFDeriv_comp_clm_le hg_smooth (projSnd11 l)
      (opNorm_projSnd11_le l) i u
    have hu1 : |projFst11 l u| ≤ 3 :=
      ((norm_le_pi_norm u.1 l).trans (le_max_left _ _)).trans hu_norm
    have hu2 : |projSnd11 l u| ≤ 3 :=
      ((norm_le_pi_norm u.2 l).trans (le_max_right _ _)).trans hu_norm
    have hb1 := abs_iteratedDeriv_rescaled_one_sub_cos hδ0 hδ1 i (projFst11 l u) hu1
    have hb2 := abs_iteratedDeriv_rescaled_one_sub_cos hδ0 hδ1 i (projSnd11 l u) hu2
    exact (norm_add_le _ _).trans (by linarith)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  norm_num at hsum_le ⊢
  exact hsum_le

private lemma sum_range_choose_le_32 {n : ℕ} (hn : n ≤ 5) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) ≤ 2 ^ 5 := by
  have h1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h1]
  exact pow_le_pow_right₀ (by norm_num) hn

private lemma norm_iteratedFDeriv_c5RescaledDiff_le {B_β : ℝ} (hB_β_pos : 0 < B_β)
    (hB_β : ∀ i ≤ 5, ∀ t : ℝ, ‖iteratedFDeriv ℝ i c5Bump t‖ ≤ B_β)
    (m : ℕ) {j : ℕ} (hj : j ≤ 5) {u : E11} (hu : u ∈ closedBall (0 : E11) 3) :
    ‖iteratedFDeriv ℝ j (c5RescaledDiff m) u‖ ≤
      2 ^ 5 * (120 * B_β * (110 : ℝ) ^ 5) * (1 + 2 ^ 5 * (2 ^ 5 * 110 * (2 ^ 5 * 110 ^ 2))) := by
  have hδ0 : 0 < c5Delta m := c5Delta_pos m
  have hδ1 : c5Delta m ≤ 1 := (c5Delta_le m).trans (by norm_num)
  let M_ψ : ℝ := 110
  let M_β : ℝ := 120 * B_β * M_ψ ^ 5
  let M_sq : ℝ := 2 ^ 5 * M_ψ ^ 2
  let M_cu : ℝ := 2 ^ 5 * M_ψ * M_sq
  let M_rhs : ℝ := 1 + 2 ^ 5 * M_cu
  have hψ_smooth : ContDiff ℝ ∞ (c5RescaledRadial m) := contDiff_c5RescaledRadial m
  have hψ_bound : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (c5RescaledRadial m) u‖ ≤ M_ψ :=
    norm_iteratedFDeriv_c5RescaledRadial_le m hu
  have hβψ_bound : ∀ i ≤ 5, ‖iteratedFDeriv ℝ i (c5Bump ∘ c5RescaledRadial m) u‖ ≤ M_β := by
    intro i hi
    have h := norm_iteratedFDeriv_comp_le (c5Bump.contDiff (n := (⊤ : ℕ∞))) hψ_smooth
      (by simp) u (C := B_β) (D := M_ψ)
      (fun k hk ↦ hB_β k (hk.trans hi) (c5RescaledRadial m u))
      (fun k hk1 _ ↦ (hψ_bound k).trans
        (by
          have h1 : M_ψ ^ 1 ≤ M_ψ ^ k := pow_le_pow_right₀ (by norm_num [M_ψ]) hk1
          simpa using h1))
    have hfac : (i.factorial : ℝ) ≤ 120 := by
      have hnat : i.factorial ≤ Nat.factorial 5 := Nat.factorial_le hi
      exact_mod_cast hnat
    have hpow : M_ψ ^ i ≤ M_ψ ^ 5 := pow_le_pow_right₀ (by norm_num [M_ψ]) hi
    have hmul : (i.factorial : ℝ) * B_β * M_ψ ^ i ≤ M_β :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfac hB_β_pos.le) hpow
        (by positivity) (by positivity)
    exact h.trans hmul
  have hψ2_bound : ∀ i ≤ 5,
      ‖iteratedFDeriv ℝ i (fun z ↦ c5RescaledRadial m z * c5RescaledRadial m z) u‖ ≤ M_sq := by
    intro i hi
    refine (norm_iteratedFDeriv_mul_le hψ_smooth hψ_smooth u (by simp)).trans ?_
    have hterm : ∑ k ∈ Finset.range (i + 1),
        (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k (c5RescaledRadial m) u‖ *
          ‖iteratedFDeriv ℝ (i - k) (c5RescaledRadial m) u‖ ≤
        ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (M_ψ * M_ψ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hψ_bound k) (hψ_bound (i - k)) (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at hterm
    refine hterm.trans ?_
    have hsc := sum_range_choose_le_32 hi
    have : (2 : ℝ) ^ 5 * (M_ψ * M_ψ) = M_sq := by dsimp [M_sq]; ring
    nlinarith [mul_le_mul_of_nonneg_right hsc (show (0 : ℝ) ≤ M_ψ * M_ψ by positivity)]
  have hψ3_bound : ∀ i ≤ 5, ‖iteratedFDeriv ℝ i (fun z ↦ c5RescaledRadial m z ^ 3) u‖ ≤ M_cu := by
    intro i hi
    have hrew : (fun z ↦ c5RescaledRadial m z ^ 3) =
        fun z ↦ c5RescaledRadial m z * (c5RescaledRadial m z * c5RescaledRadial m z) := by
      ext z; ring
    rw [hrew]
    refine (norm_iteratedFDeriv_mul_le hψ_smooth (hψ_smooth.mul hψ_smooth) u (by simp)).trans ?_
    have hterm : ∑ k ∈ Finset.range (i + 1),
        (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k (c5RescaledRadial m) u‖ *
          ‖iteratedFDeriv ℝ (i - k) (fun z ↦ c5RescaledRadial m z * c5RescaledRadial m z) u‖ ≤
        ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (M_ψ * M_sq) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hψ_bound k) (hψ2_bound (i - k) ((Nat.sub_le i k).trans hi))
          (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at hterm
    refine hterm.trans ?_
    have hsc := sum_range_choose_le_32 hi
    have : (2 : ℝ) ^ 5 * (M_ψ * M_sq) = M_cu := by dsimp [M_cu]; ring
    nlinarith [mul_le_mul_of_nonneg_right hsc (show (0 : ℝ) ≤ M_ψ * M_sq by positivity)]
  let cs : E11 → ℝ := fun z ↦ Real.cos (c5Delta m * z.1 0)
  have hcs_smooth : ContDiff ℝ ∞ cs :=
    Real.contDiff_cos.comp (contDiff_const.mul (projFst11 0).contDiff)
  have hcs_bound : ∀ i : ℕ, ‖iteratedFDeriv ℝ i cs u‖ ≤ 1 := by
    intro i
    let g : ℝ → ℝ := fun s ↦ Real.cos (c5Delta m * s)
    have hg : ContDiff ℝ ∞ g := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have h1 := norm_iteratedFDeriv_comp_clm_le hg (projFst11 0) (opNorm_projFst11_le 0) i u
    have h2 : |iteratedDeriv i g (projFst11 0 u)| ≤ 1 := by
      rw [iteratedDeriv_comp_const_mul Real.contDiff_cos (c5Delta m) i (projFst11 0 u),
        abs_mul, abs_pow, abs_of_pos hδ0]
      exact (mul_le_mul (pow_le_one₀ hδ0.le hδ1)
        ((abs_iteratedDeriv_cos_sin_le i).1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact h1.trans h2
  have hrhs_bound : ∀ i ≤ 5,
      ‖iteratedFDeriv ℝ i (fun z ↦ c5Delta m ^ 6 - c5RescaledRadial m z ^ 3 * cs z) u‖ ≤
        M_rhs := by
    intro i hi
    have hsub_cd1 : ContDiffAt ℝ (i : ℕ∞ω) (fun _ : E11 ↦ c5Delta m ^ 6) u :=
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E11 ↦ c5Delta m ^ 6)).contDiffAt.of_le (by simp)
    have hsub_cd2 : ContDiffAt ℝ (i : ℕ∞ω) (fun z : E11 ↦ c5RescaledRadial m z ^ 3 * cs z) u :=
      ((hψ_smooth.pow 3).mul hcs_smooth).contDiffAt.of_le (by simp)
    change ‖iteratedFDeriv ℝ i
      ((fun _ : E11 ↦ c5Delta m ^ 6) - fun z ↦ c5RescaledRadial m z ^ 3 * cs z) u‖ ≤ M_rhs
    rw [iteratedFDeriv_sub_apply hsub_cd1 hsub_cd2]
    refine (norm_sub_le _ _).trans ?_
    have hconst_le : ‖iteratedFDeriv ℝ i (fun _ : E11 ↦ c5Delta m ^ 6) u‖ ≤ 1 := by
      cases i with
      | zero =>
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
          Real.norm_eq_abs, abs_of_pos (pow_pos hδ0 6)]
        exact pow_le_one₀ hδ0.le hδ1
      | succ k =>
        rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact zero_le_one
    have hprod_le :
        ‖iteratedFDeriv ℝ i (fun z ↦ c5RescaledRadial m z ^ 3 * cs z) u‖ ≤ 2 ^ 5 * M_cu := by
      refine (norm_iteratedFDeriv_mul_le (hψ_smooth.pow 3) hcs_smooth u (by simp)).trans ?_
      have hterm : ∑ k ∈ Finset.range (i + 1),
          (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun z ↦ c5RescaledRadial m z ^ 3) u‖ *
            ‖iteratedFDeriv ℝ (i - k) cs u‖ ≤
          ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * M_cu := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul (hψ3_bound k (hki.trans hi)) (hcs_bound (i - k))
            (norm_nonneg _) (by positivity)).trans (by linarith))
          (Nat.cast_nonneg _)
      rw [← Finset.sum_mul] at hterm
      exact hterm.trans (mul_le_mul_of_nonneg_right (sum_range_choose_le_32 hi) (by positivity))
    dsimp only [M_rhs]
    linarith
  refine (norm_iteratedFDeriv_mul_le ((c5Bump.contDiff (n := (⊤ : ℕ∞))).comp hψ_smooth)
    (contDiff_const.sub ((hψ_smooth.pow 3).mul hcs_smooth)) u (by simp)).trans ?_
  have hterm : ∑ k ∈ Finset.range (j + 1),
      (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k (c5Bump ∘ c5RescaledRadial m) u‖ *
        ‖iteratedFDeriv ℝ (j - k)
          (fun z ↦ c5Delta m ^ 6 - c5RescaledRadial m z ^ 3 * cs z) u‖ ≤
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (M_β * M_rhs) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hβψ_bound k (hkj.trans hj)) (hrhs_bound (j - k) ((Nat.sub_le j k).trans hj))
        (norm_nonneg _) (by positivity))
      (Nat.cast_nonneg _)
  rw [← Finset.sum_mul] at hterm
  have hmul_le : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * (M_β * M_rhs) ≤
      2 ^ 5 * (M_β * M_rhs) :=
    mul_le_mul_of_nonneg_right (sum_range_choose_le_32 hj) (by positivity)
  have hEq : 2 ^ 5 * (M_β * M_rhs) =
      2 ^ 5 * (120 * B_β * (110 : ℝ) ^ 5) *
        (1 + 2 ^ 5 * (2 ^ 5 * 110 * (2 ^ 5 * 110 ^ 2))) := by
    dsimp only [M_β, M_rhs, M_cu, M_sq, M_ψ]; ring
  exact (hterm.trans hmul_le).trans_eq hEq

private lemma abs_sub_round_two_pi_le {δ t : ℝ} (hδ0 : 0 < δ) (ht : 1 - Real.cos t ≤ δ ^ 2) :
    |t - (round (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi)| ≤ 3 * δ := by
  let t' : ℝ := t - (round (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
  have ht'_pi : |t'| ≤ Real.pi := by
    have hr := abs_sub_round (t / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_right hr h2pi.le
    have hrew : |t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)| * (2 * Real.pi) = |t'| := by
      calc |t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)| * (2 * Real.pi)
          = |t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)| * |2 * Real.pi| := by
              rw [abs_of_pos h2pi]
        _ = |(t / (2 * Real.pi) - (round (t / (2 * Real.pi)) : ℝ)) * (2 * Real.pi)| :=
              (abs_mul _ _).symm
        _ = |t'| := by
              congr 1; dsimp only [t']; field_simp [h2pi.ne']
    linarith
  have hcos_eq : Real.cos t' = Real.cos t := by
    have h1 : t = t' + (round (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by dsimp [t']; ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  have hsin_sq : Real.sin (t' / 2) ^ 2 ≤ δ ^ 2 / 2 := by
    have h1 : 1 - Real.cos t' = 2 * Real.sin (t' / 2) ^ 2 := by
      have hc := Real.cos_two_mul (t' / 2)
      have hs := Real.sin_sq_add_cos_sq (t' / 2)
      rw [show 2 * (t' / 2) = t' by ring] at hc
      linarith
    linarith
  have hj : 2 / Real.pi * |t' / 2| ≤ Real.sin |t' / 2| :=
    Real.mul_le_sin (abs_nonneg _) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hsin_abs : Real.sin |t' / 2| = |Real.sin (t' / 2)| := by
    rcases le_or_gt 0 (t' / 2) with h | h
    · have ht'_le : t' / 2 ≤ Real.pi := by
        have := abs_of_nonneg (by linarith : 0 ≤ t')
        linarith [Real.pi_pos]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h ht'_le)]
    · have hsin_neg : Real.sin (t' / 2) < 0 := by
        have h1 : 0 < -(t' / 2) := neg_pos.mpr h
        have h2 : -(t' / 2) < Real.pi := by
          have := abs_of_neg (by linarith : t' < 0)
          linarith [Real.pi_pos]
        have hpos : 0 < Real.sin (-(t' / 2)) := Real.sin_pos_of_pos_of_lt_pi h1 h2
        rw [Real.sin_neg] at hpos
        linarith
      rw [abs_of_neg h, Real.sin_neg, abs_of_neg hsin_neg]
  rw [hsin_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
  have hj' : |t'| / Real.pi ≤ |Real.sin (t' / 2)| := by
    have : 2 / Real.pi * (|t'| / 2) = |t'| / Real.pi := by ring
    linarith
  have hsq : (|t'| / Real.pi) ^ 2 ≤ δ ^ 2 / 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hj' 2
    rw [sq_abs] at h1
    exact h1.trans hsin_sq
  have hsq2 : |t'| ^ 2 ≤ (3 * δ) ^ 2 := by
    rw [div_pow] at hsq
    have h1 := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hsq
    have hpi2 : Real.pi ^ 2 / 2 ≤ 9 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have h2 : δ ^ 2 / 2 * Real.pi ^ 2 = δ ^ 2 * (Real.pi ^ 2 / 2) := by ring
    nlinarith [sq_nonneg δ]
  have hsr := Real.sqrt_le_sqrt hsq2
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity)] at hsr

/-- Uniform `O(1 / (m + 2))` bound on all `E11`-derivatives of order `≤ 5` of `c5DiffLift m`. -/
lemma norm_iteratedFDeriv_c5DiffLift_le :
    ∃ C > 0, ∀ m : ℕ, ∀ j ≤ 5, ∀ q : E11,
      ‖iteratedFDeriv ℝ j (c5DiffLift m) q‖ ≤ C / ((m : ℝ) + 2) := by
  obtain ⟨B_β, hB_β_pos, hB_β⟩ := exists_global_bound_iteratedFDeriv_c5Bump
  let C_h : ℝ :=
    2 ^ 5 * (120 * B_β * (110 : ℝ) ^ 5) * (1 + 2 ^ 5 * (2 ^ 5 * 110 * (2 ^ 5 * 110 ^ 2)))
  have hC_h_pos : 0 < C_h := by positivity
  refine ⟨C_h / 10, by positivity, fun m j hj q ↦ ?_⟩
  by_cases hR : c5Scale m < torusRadialLift q
  · have hopen : IsOpen {r : E11 | c5Scale m < torusRadialLift r} :=
      isOpen_lt continuous_const contDiff_torusRadialLift.continuous
    have hev : c5DiffLift m =ᶠ[𝓝 q] 0 := by
      filter_upwards [hopen.mem_nhds hR] with r hr
      have hdiv : 1 ≤ |torusRadialLift r / c5Scale m| := by
        rw [abs_of_nonneg (div_nonneg (torusRadialLift_nonneg r) (c5Scale_pos m).le),
          one_le_div (c5Scale_pos m)]
        exact hr.le
      simp only [c5DiffLift, c5Bump_eq_zero_of_one_le hdiv, zero_mul, Pi.zero_apply]
    have hzero : iteratedFDeriv ℝ j (c5DiffLift m) q = 0 := by
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero]
      rfl
    rw [hzero, norm_zero]
    positivity
  · push Not at hR
    let kx : Fin 11 → ℤ := fun i ↦ round (q.1 i / (2 * Real.pi))
    let ky : Fin 11 → ℤ := fun i ↦ round (q.2 i / (2 * Real.pi))
    let c : E11 := (fun i ↦ (kx i : ℝ) * (2 * Real.pi), fun i ↦ (ky i : ℝ) * (2 * Real.pi))
    let q' : E11 := q - c
    have hshift_eq : ∀ r : E11, c5DiffLift m (r + c) = c5DiffLift m r := by
      intro r
      have hcos_shift : ∀ (t : ℝ) (k : ℤ), Real.cos (t + (k : ℝ) * (2 * Real.pi)) = Real.cos t :=
        fun t k ↦ Real.cos_add_int_mul_two_pi t k
      have hR_eq : torusRadialLift (r + c) = torusRadialLift r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [c, Prod.fst_add, Prod.snd_add, Pi.add_apply, hcos_shift]
      simp only [c5DiffLift, c5BaseOmegaLift_eq, hR_eq, c, Prod.fst_add, Pi.add_apply, hcos_shift]
    have hfd_shift : iteratedFDeriv ℝ j (c5DiffLift m) q =
        iteratedFDeriv ℝ j (c5DiffLift m) q' := by
      have hfun : (fun r : E11 ↦ c5DiffLift m (r + c)) = c5DiffLift m := funext hshift_eq
      have h1 := congrArg (fun f ↦ iteratedFDeriv ℝ j f q') hfun
      rw [iteratedFDeriv_comp_add_right] at h1
      simpa [q'] using h1
    rw [hfd_shift]
    let u₀ : E11 := (c5Delta m)⁻¹ • q'
    have hδ0 : 0 < c5Delta m := c5Delta_pos m
    have hu₀_mem : u₀ ∈ closedBall (0 : E11) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖q'‖ ≤ 3 * c5Delta m := by
        rw [Prod.norm_def, max_le_iff]
        constructor <;> rw [pi_norm_le_iff_of_nonneg (by positivity)] <;> intro i
        · have hterm : 1 - Real.cos (q.1 i) ≤ torusRadialLift q := by
            have h1 : (1 - Real.cos (q.1 i)) + (1 - Real.cos (q.2 i)) ≤ torusRadialLift q :=
              Finset.single_le_sum (fun l _ ↦ add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
                (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ i)
            linarith [Real.cos_le_one (q.2 i)]
          exact abs_sub_round_two_pi_le hδ0 (hterm.trans hR)
        · have hterm : 1 - Real.cos (q.2 i) ≤ torusRadialLift q := by
            have h1 : (1 - Real.cos (q.1 i)) + (1 - Real.cos (q.2 i)) ≤ torusRadialLift q :=
              Finset.single_le_sum (fun l _ ↦ add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
                (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ i)
            linarith [Real.cos_le_one (q.1 i)]
          exact abs_sub_round_two_pi_le hδ0 (hterm.trans hR)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ0]
      have h1 := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hδ0.le)
      have h2 : (c5Delta m)⁻¹ * (3 * c5Delta m) = 3 := by field_simp [hδ0.ne']
      linarith
    have hq'_eq : c5Delta m • u₀ = q' := smul_inv_smul₀ hδ0.ne' q'
    have hscale_fun : (fun z : E11 ↦ c5DiffLift m (c5Delta m • z)) =
        fun z ↦ c5Delta m ^ 6 * c5RescaledDiff m z := by
      ext z
      simp only [c5DiffLift, c5RescaledDiff, c5RescaledRadial, c5Eps, c5Scale, c5BaseOmegaLift_eq,
        Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      field_simp [hδ0.ne']
    have hderiv_eq : c5Delta m ^ j • iteratedFDeriv ℝ j (c5DiffLift m) q' =
        c5Delta m ^ 6 • iteratedFDeriv ℝ j (c5RescaledDiff m) u₀ := by
      have h1 := congrFun (iteratedFDeriv_comp_const_smul (c5Delta m)
        ((contDiff_c5DiffLift m).of_le (by simp) : ContDiff ℝ j (c5DiffLift m))) u₀
      rw [hq'_eq] at h1
      rw [← h1, hscale_fun]
      simpa [smul_eq_mul] using
        iteratedFDeriv_const_smul_apply' (a := c5Delta m ^ 6)
          ((contDiff_c5RescaledDiff m).contDiffAt.of_le (by simp))
    have hnorm_eq : c5Delta m ^ j * ‖iteratedFDeriv ℝ j (c5DiffLift m) q'‖ =
        c5Delta m ^ 6 * ‖iteratedFDeriv ℝ j (c5RescaledDiff m) u₀‖ := by
      have := congrArg (‖·‖) hderiv_eq
      simpa only [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hδ0] using this
    have hpow_split : c5Delta m ^ 6 = c5Delta m ^ j * c5Delta m ^ (6 - j) := by
      rw [← pow_add, show j + (6 - j) = 6 by omega]
    rw [hpow_split, mul_assoc] at hnorm_eq
    have hnorm_cancel : ‖iteratedFDeriv ℝ j (c5DiffLift m) q'‖ =
        c5Delta m ^ (6 - j) * ‖iteratedFDeriv ℝ j (c5RescaledDiff m) u₀‖ :=
      mul_left_cancel₀ (pow_ne_zero j hδ0.ne') hnorm_eq
    rw [hnorm_cancel]
    have hδ_pow : c5Delta m ^ (6 - j) ≤ c5Delta m := by
      have h1 : c5Delta m ^ (6 - j) ≤ c5Delta m ^ 1 :=
        pow_le_pow_of_le_one hδ0.le ((c5Delta_le m).trans (by norm_num)) (by omega)
      simpa using h1
    have hh_bd : ‖iteratedFDeriv ℝ j (c5RescaledDiff m) u₀‖ ≤ C_h :=
      norm_iteratedFDeriv_c5RescaledDiff_le hB_β_pos hB_β m hj hu₀_mem
    have hprod := mul_le_mul hδ_pow hh_bd (norm_nonneg _) hδ0.le
    have hdiv_eq : c5Delta m * C_h = (C_h / 10) / ((m : ℝ) + 2) := by
      dsimp [c5Delta]
      field_simp [show ((m : ℝ) + 2) ≠ 0 by positivity]
    linarith

end Papers.arxiv_2509_21604
