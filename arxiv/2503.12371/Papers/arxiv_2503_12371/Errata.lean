module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Stan, "Localization of critical points in annular conical sets via the method of Nehari
manifold", arXiv:2503.12371 (v1), https://arxiv.org/abs/2503.12371. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_12371.AnnularNehari

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Section 2 Counterexample (`arXiv:2503.12371v1`)

Section 2 (`main.tex`, line 173) defines a nondegenerate cone $K \subset H$ solely by the
algebraic conditions $K \setminus \{0\} \neq \emptyset$, $\mathbb{R}_+ K \subset K$, and
$K + K \subset K$, omitting closedness of $K$ in $H$ (contrast Section 1.2, line 113, where
wedges/cones are closed convex subsets). However, the proofs of Theorem `\ref{th principala}`
(line 312) and Theorem `\ref{corolar}` (line 379) rely on $\mathcal{N}$ being closed in $H$.

This module constructs a counterexample on the finite-dimensional Hilbert space
$H = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with the non-closed algebraic cone
$$K_{\mathrm{open}} = \{(x, y) \in \mathbb{R}^2 \mid x > 0 \text{ and } y > 0\} \cup \{0\}$$
and the $C^\infty$ energy functional
$$E(x, y) = \frac{1}{2}(x^2 + y^2) - \frac{1}{4}(x^4 + 2y^4)$$
on the annulus $r = 1/2$, $R = 2$:
1. $K_{\mathrm{open}}$ satisfies `IsAlgebraicCone` (line 173),
   $E \in C^\infty(\mathbb{R}^2, \mathbb{R})$, $N(K_{\mathrm{open}}) \subseteq K_{\mathrm{open}}$,
   $N$ is completely continuous, and all of `(h1)`–`(h4)` hold on $K_{\mathrm{open}}$ and
   $\mathcal{N}$.
2. Nevertheless, $\inf_{\mathcal{N}} E = 1/8$, whereas every $u \in \mathcal{N}$ satisfies
   $E(u) > 1/8$, so Theorem `\ref{corolar}` fails without assuming `IsClosed K`.

## Main declarations

- `Papers.«arxiv-2503.12371».nonClosedConeCounterexampleCone`,
  `Papers.«arxiv-2503.12371».nonClosedConeCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».isAlgebraicCone_nonClosedConeCounterexampleCone`,
  `Papers.«arxiv-2503.12371».not_isClosed_nonClosedConeCounterexampleCone`,
  `Papers.«arxiv-2503.12371».not_exists_min_nonClosedConeCounterexample`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2503_12371

section NonClosedConeCounterexample

noncomputable section

/-- Non-closed algebraic cone `{(x, y) ∈ ℝ² | 0 < x ∧ 0 < y} ∪ {0}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def nonClosedConeCounterexampleCone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | 0 < u 0 ∧ 0 < u 1} ∪ {0}

/-- Smooth energy functional `E(x, y) = (1 / 2) * (x ^ 2 + y ^ 2) - (1 / 4) * (x ^ 4 + 2 * y ^ 4)`
on `EuclideanSpace ℝ (Fin 2)`. -/
def nonClosedConeCounterexampleEnergy (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) - (1 / 4 : ℝ) * (u 0 ^ 4 + 2 * u 1 ^ 4)

/-- `nonClosedConeCounterexampleCone` satisfies all three algebraic conditions of line 173. -/
theorem isAlgebraicCone_nonClosedConeCounterexampleCone :
    IsAlgebraicCone nonClosedConeCounterexampleCone := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hu₁_pos : 0 < u₁ 0 ∧ 0 < u₁ 1 := by simp [u₁]
  refine ⟨⟨u₁, Or.inl hu₁_pos, fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [u₁] at this⟩, ?_, ?_⟩
  · rintro c hc _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · exact Or.inr (zero_smul ℝ u)
    · rcases hu with ⟨hx, hy⟩ | rfl
      · exact Or.inl ⟨mul_pos hc_pos hx, mul_pos hc_pos hy⟩
      · exact Or.inr (smul_zero c)
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases hu with ⟨hux, huy⟩ | rfl
    · rcases hv with ⟨hvx, hvy⟩ | rfl
      · exact Or.inl ⟨add_pos hux hvx, add_pos huy hvy⟩
      · change u + 0 ∈ nonClosedConeCounterexampleCone
        rw [add_zero]
        exact Or.inl ⟨hux, huy⟩
    · simpa using hv

/-- `nonClosedConeCounterexampleCone` is not closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isClosed_nonClosedConeCounterexampleCone :
    ¬ IsClosed nonClosedConeCounterexampleCone := by
  intro hcl
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[1 / ((n : ℝ) + 1), 1]
  have hmem : ∀ n : ℕ, seq n ∈ nonClosedConeCounterexampleCone := fun n ↦ by
    refine Or.inl ⟨?_, by simp [seq]⟩
    simp only [seq, Matrix.cons_val_zero]
    positivity
  have hlim : Tendsto seq atTop (𝓝 (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim0 := Metric.tendsto_nhds.mp ht0 ε hε
    filter_upwards [hlim0] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    rw [dist_eq_norm]
    have hsq : ‖seq n - (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [seq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hnorm_eq : ‖seq n - (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = |1 / ((n : ℝ) + 1)| := by
      refine sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp ?_
      rw [hsq, sq_abs]
    rwa [hnorm_eq]
  have h01 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ nonClosedConeCounterexampleCone :=
    hcl.mem_of_tendsto hlim (Eventually.of_forall hmem)
  rcases h01 with ⟨hx, _⟩ | h0
  · simp at hx
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp at this

private abbrev coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Explicit Fréchet derivative of `nonClosedConeCounterexampleEnergy`. -/
theorem hasFDerivAt_nonClosedConeCounterexampleEnergy (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nonClosedConeCounterexampleEnergy
      (innerSL ℝ (!₂[u 0 - u 0 ^ 3, u 1 - 2 * u 1 ^ 3] : EuclideanSpace ℝ (Fin 2))) u := by
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (coordCLM 0) u :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (coordCLM 1) u :=
    (coordCLM 1).hasFDerivAt
  have hE : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) - (1 / 4 : ℝ) * (v 0 ^ 4 + 2 * v 1 ^ 4))
      (((1 / 2 : ℝ) • ((2 • u 0 ^ (2 - 1)) • coordCLM 0 + (2 • u 1 ^ (2 - 1)) • coordCLM 1)) -
        ((1 / 4 : ℝ) • ((4 • u 0 ^ (4 - 1)) • coordCLM 0 +
          (2 : ℝ) • (4 • u 1 ^ (4 - 1)) • coordCLM 1))) u :=
    (((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)).sub
      (((h0.pow 4).add ((h1.pow 4).const_mul (2 : ℝ))).const_mul (1 / 4 : ℝ))
  refine hE.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, coordCLM, PiLp.proj_apply]
  ring

/-- `nonClosedConeCounterexampleEnergy` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_nonClosedConeCounterexampleEnergy :
    ContDiff ℝ ω nonClosedConeCounterexampleEnergy := by
  have h0 : ContDiff ℝ ω (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (coordCLM 0).contDiff
  have h1 : ContDiff ℝ ω (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (coordCLM 1).contDiff
  unfold nonClosedConeCounterexampleEnergy
  exact (((h0.pow 2).add (h1.pow 2)).const_smul (1 / 2 : ℝ)).sub
    (((h0.pow 4).add ((h1.pow 4).const_smul (2 : ℝ))).const_smul (1 / 4 : ℝ))

/-- Gradient formula
`gradient nonClosedConeCounterexampleEnergy u = !₂[u 0 - u 0 ^ 3, u 1 - 2 * u 1 ^ 3]`. -/
theorem gradient_nonClosedConeCounterexampleEnergy (u : EuclideanSpace ℝ (Fin 2)) :
    gradient nonClosedConeCounterexampleEnergy u =
      (!₂[u 0 - u 0 ^ 3, u 1 - 2 * u 1 ^ 3] : EuclideanSpace ℝ (Fin 2)) := by
  rw [(hasFDerivAt_nonClosedConeCounterexampleEnergy u).hasGradientAt.gradient]
  apply ext_inner_right ℝ
  intro y
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- `fixedPointOp nonClosedConeCounterexampleEnergy` maps `nonClosedConeCounterexampleCone`
into itself. -/
theorem mapsTo_fixedPointOp_nonClosedConeCounterexample :
    MapsTo (fixedPointOp nonClosedConeCounterexampleEnergy)
      nonClosedConeCounterexampleCone nonClosedConeCounterexampleCone := by
  intro u hu
  rw [fixedPointOp_apply, gradient_nonClosedConeCounterexampleEnergy]
  rcases hu with ⟨hx, hy⟩ | rfl
  · refine Or.inl ⟨?_, ?_⟩
    · change 0 < u 0 - (u 0 - u 0 ^ 3)
      have : u 0 - (u 0 - u 0 ^ 3) = u 0 ^ 3 := by ring
      rw [this]; positivity
    · change 0 < u 1 - (u 1 - 2 * u 1 ^ 3)
      have : u 1 - (u 1 - 2 * u 1 ^ 3) = 2 * u 1 ^ 3 := by ring
      rw [this]; positivity
  · refine Or.inr ?_
    ext i; fin_cases i <;> simp

/-- `fixedPointOp nonClosedConeCounterexampleEnergy` is completely continuous on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompletelyContinuous_fixedPointOp_nonClosedConeCounterexample :
    IsCompletelyContinuous (fixedPointOp nonClosedConeCounterexampleEnergy) := by
  have hcont_g : Continuous (gradient nonClosedConeCounterexampleEnergy) := by
    have heq : gradient nonClosedConeCounterexampleEnergy = fun u : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
          ![u 0 - u 0 ^ 3, u 1 - 2 * u 1 ^ 3] := by
      ext u i
      rw [gradient_nonClosedConeCounterexampleEnergy]
      fin_cases i <;> rfl
    rw [heq]
    refine ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv).continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · have hc0 : Continuous (fun a : EuclideanSpace ℝ (Fin 2) ↦ a 0 - a 0 ^ 3) :=
        (coordCLM 0).continuous.sub ((coordCLM 0).continuous.pow 3)
      simpa using hc0
    · have hc1 : Continuous (fun a : EuclideanSpace ℝ (Fin 2) ↦ a 1 - 2 * a 1 ^ 3) :=
        (coordCLM 1).continuous.sub (continuous_const.mul ((coordCLM 1).continuous.pow 3))
      simpa using hc1
  exact IsCompletelyContinuous.of_continuous (continuous_id.sub hcont_g)

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_gradient_counterexample (u : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    ⟪gradient nonClosedConeCounterexampleEnergy (τ • u), u⟫_ℝ =
      τ * (u 0 ^ 2 + u 1 ^ 2) - τ ^ 3 * (u 0 ^ 4 + 2 * u 1 ^ 4) := by
  rw [gradient_nonClosedConeCounterexampleEnergy]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- On `nonClosedConeCounterexampleCone` with `r = 1 / 2` and `R = 2`, `(h1)`–`(h4)` all hold, yet
no element of `annularNehariManifold` attains the infimum `1 / 8`. -/
theorem not_exists_min_nonClosedConeCounterexample :
    HasAnnularFiberSignChange nonClosedConeCounterexampleEnergy
        nonClosedConeCounterexampleCone (1 / 2) 2 ∧
      BddBelow (nonClosedConeCounterexampleEnergy ''
        annularNehariManifold nonClosedConeCounterexampleEnergy
          nonClosedConeCounterexampleCone (1 / 2) 2) ∧
      (∃ C₁ > 0, ∀ u ∈ annularNehariManifold nonClosedConeCounterexampleEnergy
        nonClosedConeCounterexampleCone (1 / 2) 2,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2), ‖w₁‖ = 1 → ‖w₂‖ = 1 →
          |secondDerivForm nonClosedConeCounterexampleEnergy u w₁ w₂| ≤ C₁) ∧
      (∃ C₂ > 0, ∀ u ∈ annularNehariManifold nonClosedConeCounterexampleEnergy
        nonClosedConeCounterexampleCone (1 / 2) 2,
        C₂ ≤ |secondDerivForm nonClosedConeCounterexampleEnergy u u u|) ∧
      sInf (nonClosedConeCounterexampleEnergy ''
        annularNehariManifold nonClosedConeCounterexampleEnergy
          nonClosedConeCounterexampleCone (1 / 2) 2) = 1 / 8 ∧
      ¬ ∃ uStar ∈ annularNehariManifold nonClosedConeCounterexampleEnergy
        nonClosedConeCounterexampleCone (1 / 2) 2,
        nonClosedConeCounterexampleEnergy uStar =
          sInf (nonClosedConeCounterexampleEnergy ''
            annularNehariManifold nonClosedConeCounterexampleEnergy
              nonClosedConeCounterexampleCone (1 / 2) 2) ∧
          gradient nonClosedConeCounterexampleEnergy uStar = 0 := by
  set E := nonClosedConeCounterexampleEnergy
  set K := nonClosedConeCounterexampleCone
  set r : ℝ := 1 / 2
  set R : ℝ := 2
  have hu_pos_of_mem : ∀ u ∈ K \ {0}, 0 < u 0 ∧ 0 < u 1 := by
    rintro u ⟨hu, hne⟩
    rcases hu with h | h0
    · exact h
    · exact absurd h0 hne
  have hA_bounds : ∀ u ∈ K \ {0},
      (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) ^ 2 < u 0 ^ 4 + 2 * u 1 ^ 4 ∧
        u 0 ^ 4 + 2 * u 1 ^ 4 < 2 * (u 0 ^ 2 + u 1 ^ 2) ^ 2 := by
    intro u hu
    obtain ⟨hx, hy⟩ := hu_pos_of_mem u hu
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (u 0 ^ 2 - u 1 ^ 2), sq_pos_of_pos hy]
    · nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hy]
  -- Check (h1)
  have hh1 : HasAnnularFiberSignChange E K r R := by
    refine HasAnnularFiberSignChange.of_exists fun u hu ↦ ?_
    obtain ⟨hx, hy⟩ := hu_pos_of_mem u hu
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
    have hq_pos : 0 < u 0 ^ 4 + 2 * u 1 ^ 4 := by positivity
    let s₀ : ℝ := Real.sqrt ((u 0 ^ 2 + u 1 ^ 2) / (u 0 ^ 4 + 2 * u 1 ^ 4))
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (div_pos (by positivity) hq_pos)
    have hs₀_sq : s₀ ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / (u 0 ^ 4 + 2 * u 1 ^ 4) :=
      Real.sq_sqrt (div_nonneg (by positivity) hq_pos.le)
    obtain ⟨hA_lo, hA_hi⟩ := hA_bounds u hu
    have hs₀_gt : r / ‖u‖ < s₀ := by
      rw [div_lt_iff₀ hnorm_pos]
      refine sq_lt_sq₀ (by positivity) (by positivity) |>.mp ?_
      rw [mul_pow, hs₀_sq, norm_sq_fin2, div_mul_eq_mul_div, lt_div_iff₀ hq_pos]
      have : r ^ 2 = 1 / 4 := by norm_num [r]
      rw [this]
      nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hy]
    have hs₀_lt : s₀ < R / ‖u‖ := by
      rw [lt_div_iff₀ hnorm_pos]
      refine sq_lt_sq₀ (by positivity) (by positivity) |>.mp ?_
      rw [mul_pow, hs₀_sq, norm_sq_fin2, div_mul_eq_mul_div, div_lt_iff₀ hq_pos]
      have : R ^ 2 = 4 := by norm_num [R]
      rw [this]
      nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hy]
    refine ⟨s₀, ⟨hs₀_gt, hs₀_lt⟩, ?_, ?_⟩
    · intro τ hτ
      have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos (by norm_num [r]) hnorm_pos) hτ.1
      rw [inner_gradient_counterexample]
      have hτ2 : τ ^ 2 < s₀ ^ 2 := sq_lt_sq₀ hτ_pos.le hs₀_pos.le |>.mpr hτ.2
      rw [hs₀_sq, lt_div_iff₀ hq_pos] at hτ2
      have hfac : τ * (u 0 ^ 2 + u 1 ^ 2) - τ ^ 3 * (u 0 ^ 4 + 2 * u 1 ^ 4) =
          τ * ((u 0 ^ 2 + u 1 ^ 2) - τ ^ 2 * (u 0 ^ 4 + 2 * u 1 ^ 4)) := by ring
      rw [hfac]
      exact mul_pos hτ_pos (by linarith)
    · intro τ hτ
      have hτ_pos : 0 < τ := hs₀_pos.trans hτ.1
      rw [inner_gradient_counterexample]
      have hτ2 : s₀ ^ 2 < τ ^ 2 := sq_lt_sq₀ hs₀_pos.le hτ_pos.le |>.mpr hτ.1
      rw [hs₀_sq, div_lt_iff₀ hq_pos] at hτ2
      have hfac : τ * (u 0 ^ 2 + u 1 ^ 2) - τ ^ 3 * (u 0 ^ 4 + 2 * u 1 ^ 4) =
          τ * ((u 0 ^ 2 + u 1 ^ 2) - τ ^ 2 * (u 0 ^ 4 + 2 * u 1 ^ 4)) := by ring
      rw [hfac]
      exact mul_neg_of_pos_of_neg hτ_pos (by linarith)
  -- Characterization of elements of 𝒩
  have hN_char : ∀ v ∈ annularNehariManifold E K r R,
      (0 < v 0 ∧ 0 < v 1) ∧ r ≤ ‖v‖ ∧ ‖v‖ ≤ R ∧
        v 0 ^ 2 + v 1 ^ 2 = v 0 ^ 4 + 2 * v 1 ^ 4 ∧
        E v = (1 / 4 : ℝ) * ‖v‖ ^ 2 ∧
        (1 / 8 : ℝ) < E v := by
    intro v hv
    have hE' : Continuous (fderiv ℝ E) :=
      (contDiff_nonClosedConeCounterexampleEnergy.fderiv_right (m := 1) le_top).continuous
    rw [annularNehariManifold_eq_shell isAlgebraicCone_nonClosedConeCounterexampleCone
      (by norm_num : (0 : ℝ) < r) hE' hh1] at hv
    obtain ⟨hv_ann, hv_orth⟩ := hv
    obtain ⟨hx, hy⟩ := hu_pos_of_mem v hv_ann.1
    have h1 : ⟪gradient E ((1 : ℝ) • v), v⟫_ℝ = 0 := by simpa using hv_orth
    rw [inner_gradient_counterexample] at h1
    have hq : v 0 ^ 2 + v 1 ^ 2 = v 0 ^ 4 + 2 * v 1 ^ 4 := by linarith
    have hEv : E v = (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      dsimp only [E, nonClosedConeCounterexampleEnergy]
      rw [norm_sq_fin2]
      linarith
    have hEv_gt : (1 / 8 : ℝ) < E v := by
      rw [hEv, norm_sq_fin2]
      have hlt : v 0 ^ 4 + 2 * v 1 ^ 4 < 2 * (v 0 ^ 2 + v 1 ^ 2) ^ 2 := by
        nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hy]
      nlinarith [sq_pos_of_pos hx, sq_pos_of_pos hy]
    exact ⟨⟨hx, hy⟩, hv_ann.2.1, hv_ann.2.2, hq, hEv, hEv_gt⟩
  -- Check (h2)
  have hh2 : BddBelow (E '' annularNehariManifold E K r R) :=
    ⟨1 / 8, by rintro _ ⟨v, hv, rfl⟩; exact (hN_char v hv).2.2.2.2.2.le⟩
  -- Explicit formula for E''(u)(w₁, w₂)
  have hE2 : ∀ u w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      secondDerivForm E u w₁ w₂ =
        ⟪w₁, w₂⟫_ℝ - 3 * (u 0 ^ 2 * w₁ 0 * w₂ 0 + 2 * u 1 ^ 2 * w₁ 1 * w₂ 1) := by
    intro u w₁ w₂
    have hfd_eq : fderiv ℝ E = fun x : EuclideanSpace ℝ (Fin 2) ↦
        innerSL ℝ (!₂[x 0 - x 0 ^ 3, x 1 - 2 * x 1 ^ 3] : EuclideanSpace ℝ (Fin 2)) :=
      funext fun x ↦ (hasFDerivAt_nonClosedConeCounterexampleEnergy x).fderiv
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (coordCLM 0) u :=
      (coordCLM 0).hasFDerivAt
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (coordCLM 1) u :=
      (coordCLM 1).hasFDerivAt
    have hcomp : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ⟪!₂[x 0 - x 0 ^ 3, x 1 - 2 * x 1 ^ 3], w₁⟫_ℝ)
        (w₁ 0 • (coordCLM 0 - (3 • u 0 ^ (3 - 1)) • coordCLM 0) +
          w₁ 1 • (coordCLM 1 - (2 : ℝ) • (3 • u 1 ^ (3 - 1)) • coordCLM 1)) u := by
      have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ⟪!₂[x 0 - x 0 ^ 3, x 1 - 2 * x 1 ^ 3], w₁⟫_ℝ) =
          fun x ↦ (x 0 - x 0 ^ 3) * w₁ 0 + (x 1 - 2 * x 1 ^ 3) * w₁ 1 := by
        ext x
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hfn]
      exact ((h0.sub (h0.pow 3)).mul_const (w₁ 0)).add
        ((h1.sub ((h1.pow 3).const_mul (2 : ℝ))).mul_const (w₁ 1))
    have hclm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ E x w₁)
        (w₁ 0 • (coordCLM 0 - (3 • u 0 ^ (3 - 1)) • coordCLM 0) +
          w₁ 1 • (coordCLM 1 - (2 : ℝ) • (3 • u 1 ^ (3 - 1)) • coordCLM 1)) u := by
      simpa only [hfd_eq, innerSL_apply_apply] using hcomp
    have hfd2 : fderiv ℝ (fderiv ℝ E) u w₂ w₁ =
        (w₁ 0 • (coordCLM 0 - (3 • u 0 ^ (3 - 1)) • coordCLM 0) +
          w₁ 1 • (coordCLM 1 - (2 : ℝ) • (3 • u 1 ^ (3 - 1)) • coordCLM 1)) w₂ := by
      have hdiff : DifferentiableAt ℝ (fderiv ℝ E) u :=
        (contDiff_nonClosedConeCounterexampleEnergy.fderiv_right (m := 1) le_top).differentiable
          one_ne_zero u
      have hclm_eq := (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const w₁ u)).fderiv
      have hw₂ := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L w₂) hclm_eq
      simpa using hw₂.symm.trans
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L w₂) hclm.fderiv)
    rw [secondDerivForm_apply, hfd2]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, coordCLM, PiLp.proj_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  -- Check (h3)
  have hh3 : ∃ C₁ > 0, ∀ u ∈ annularNehariManifold E K r R,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2), ‖w₁‖ = 1 → ‖w₂‖ = 1 →
        |secondDerivForm E u w₁ w₂| ≤ C₁ := by
    refine ⟨100, by norm_num, fun u hu w₁ w₂ hw₁ hw₂ ↦ ?_⟩
    obtain ⟨_, _, huR, _, _, _⟩ := hN_char u hu
    have hu0 : |u 0| ≤ 2 := (PiLp.norm_apply_le u 0).trans (by simpa [R] using huR)
    have hu1 : |u 1| ≤ 2 := (PiLp.norm_apply_le u 1).trans (by simpa [R] using huR)
    have hw10 : |w₁ 0| ≤ 1 := (PiLp.norm_apply_le w₁ 0).trans hw₁.le
    have hw11 : |w₁ 1| ≤ 1 := (PiLp.norm_apply_le w₁ 1).trans hw₁.le
    have hw20 : |w₂ 0| ≤ 1 := (PiLp.norm_apply_le w₂ 0).trans hw₂.le
    have hw21 : |w₂ 1| ≤ 1 := (PiLp.norm_apply_le w₂ 1).trans hw₂.le
    have hinner : |⟪w₁, w₂⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm w₁ w₂).trans (by rw [hw₁, hw₂]; norm_num)
    rw [hE2]
    have hsq0 : u 0 ^ 2 ≤ 4 := by nlinarith [abs_nonneg (u 0), sq_abs (u 0)]
    have hsq1 : u 1 ^ 2 ≤ 4 := by nlinarith [abs_nonneg (u 1), sq_abs (u 1)]
    have hp0 : |u 0 ^ 2 * w₁ 0 * w₂ 0| ≤ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (w₁ 0), abs_nonneg (w₂ 0),
        mul_nonneg (sq_nonneg (u 0)) (abs_nonneg (w₁ 0))]
    have hp1 : |u 1 ^ 2 * w₁ 1 * w₂ 1| ≤ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (w₁ 1), abs_nonneg (w₂ 1),
        mul_nonneg (sq_nonneg (u 1)) (abs_nonneg (w₁ 1))]
    have htri := abs_sub_le ⟪w₁, w₂⟫_ℝ 0
      (3 * (u 0 ^ 2 * w₁ 0 * w₂ 0 + 2 * u 1 ^ 2 * w₁ 1 * w₂ 1))
    rw [sub_zero, zero_sub, abs_neg,
      abs_mul (3 : ℝ) (u 0 ^ 2 * w₁ 0 * w₂ 0 + 2 * u 1 ^ 2 * w₁ 1 * w₂ 1),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at htri
    have hsum := abs_add_le (u 0 ^ 2 * w₁ 0 * w₂ 0) (2 * u 1 ^ 2 * w₁ 1 * w₂ 1)
    have h2_eq : |2 * u 1 ^ 2 * w₁ 1 * w₂ 1| = 2 * |u 1 ^ 2 * w₁ 1 * w₂ 1| := by
      rw [show 2 * u 1 ^ 2 * w₁ 1 * w₂ 1 = 2 * (u 1 ^ 2 * w₁ 1 * w₂ 1) by ring,
        abs_mul, abs_of_nonneg (by norm_num)]
    rw [h2_eq] at hsum
    linarith
  -- Check (h4)
  have hh4 : ∃ C₂ > 0, ∀ u ∈ annularNehariManifold E K r R,
      C₂ ≤ |secondDerivForm E u u u| := by
    refine ⟨1 / 2, by norm_num, fun u hu ↦ ?_⟩
    obtain ⟨_, hur, _, hq, _, _⟩ := hN_char u hu
    rw [hE2, real_inner_self_eq_norm_sq, norm_sq_fin2]
    have heq : u 0 ^ 2 + u 1 ^ 2 - 3 * (u 0 ^ 2 * u 0 * u 0 + 2 * u 1 ^ 2 * u 1 * u 1) =
        -(2 * ‖u‖ ^ 2) := by
      rw [norm_sq_fin2]
      linarith
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have hr2 : (1 / 4 : ℝ) ≤ ‖u‖ ^ 2 := by
      have : r ^ 2 = 1 / 4 := by norm_num [r]
      rw [← this]
      exact sq_le_sq₀ (by norm_num [r]) (norm_nonneg u) |>.mpr hur
    linarith
  -- Compute sInf (E '' 𝒩) = 1 / 8 using the sequence u_n = (1 / (n + 1), 1)
  have h_inf : sInf (E '' annularNehariManifold E K r R) = 1 / 8 := by
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto_of_tendsto' (b := (atTop : Filter ℕ))
        (f := fun _ : ℕ ↦ sInf (E '' annularNehariManifold E K r R))
        (g := fun n : ℕ ↦ E (nehariScale E K r R (!₂[1 / ((n : ℝ) + 1), 1]) •
          (!₂[1 / ((n : ℝ) + 1), 1] : EuclideanSpace ℝ (Fin 2))))
        tendsto_const_nhds ?_ fun n ↦ ?_
      · have hseq_ev : ∀ n : ℕ,
            E (nehariScale E K r R (!₂[1 / ((n : ℝ) + 1), 1]) •
              (!₂[1 / ((n : ℝ) + 1), 1] : EuclideanSpace ℝ (Fin 2))) =
              ((1 / ((n : ℝ) + 1)) ^ 2 + 1) ^ 2 /
                (4 * ((1 / ((n : ℝ) + 1)) ^ 4 + 2)) := by
          intro n
          let u : EuclideanSpace ℝ (Fin 2) := !₂[1 / ((n : ℝ) + 1), 1]
          have hu_mem : u ∈ K \ {0} := by
            refine ⟨Or.inl ⟨?_, by simp [u]⟩, fun h0 ↦ ?_⟩
            · simp only [u, Matrix.cons_val_zero]; positivity
            · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
              simp [u] at this
          have hs_mem : nehariScale E K r R u • u ∈ annularNehariManifold E K r R :=
            ⟨u, hu_mem, rfl⟩
          obtain ⟨_, _, _, hq, hEv, _⟩ := hN_char (nehariScale E K r R u • u) hs_mem
          have hq' : nehariScale E K r R u ^ 2 * (u 0 ^ 2 + u 1 ^ 2) =
              nehariScale E K r R u ^ 4 * (u 0 ^ 4 + 2 * u 1 ^ 4) := by
            simp only [PiLp.smul_apply, smul_eq_mul] at hq
            linarith
          have hs_pos : 0 < nehariScale E K r R u :=
            (div_pos (by norm_num [r]) (norm_pos_iff.mpr hu_mem.2)).trans
              (nehariScale_spec hh1 hu_mem).1.1
          have hden_pos : 0 < u 0 ^ 4 + 2 * u 1 ^ 4 := by
            have := (hu_pos_of_mem u hu_mem).2
            positivity
          have hs_sq : nehariScale E K r R u ^ 2 =
              (u 0 ^ 2 + u 1 ^ 2) / (u 0 ^ 4 + 2 * u 1 ^ 4) := by
            rw [eq_div_iff hden_pos.ne']
            have hmul : nehariScale E K r R u ^ 2 *
                ((u 0 ^ 2 + u 1 ^ 2) - nehariScale E K r R u ^ 2 * (u 0 ^ 4 + 2 * u 1 ^ 4)) =
                0 := by linarith
            rcases mul_eq_zero.mp hmul with h0 | h0
            · exact absurd h0 (pow_ne_zero 2 hs_pos.ne')
            · linarith
          rw [hEv, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, hs_sq, norm_sq_fin2]
          simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hden_pos.ne']
        simp_rw [hseq_ev]
        have hlim0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hnum : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) ^ 2 + 1) ^ 2) atTop (𝓝 1) := by
          simpa using ((hlim0.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
        have hden : Tendsto (fun n : ℕ ↦ 4 * ((1 / ((n : ℝ) + 1)) ^ 4 + 2)) atTop (𝓝 8) := by
          have hd := (tendsto_const_nhds (x := (4 : ℝ))).mul
            ((hlim0.pow 4).add (tendsto_const_nhds (x := (2 : ℝ))))
          norm_num at hd
          simpa using hd
        have hdiv := hnum.div hden (by norm_num)
        exact hdiv.congr fun _ ↦ rfl
      · refine csInf_le hh2 ⟨_, ⟨!₂[1 / ((n : ℝ) + 1), 1], ?_, rfl⟩, rfl⟩
        refine ⟨Or.inl ⟨?_, by simp⟩, fun h0 ↦ ?_⟩
        · simp only [Matrix.cons_val_zero]; positivity
        · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
          simp at this
    · have h11 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ K \ {0} :=
        ⟨Or.inl ⟨by norm_num, by norm_num⟩, fun h0 ↦ by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
          simp at this⟩
      refine le_csInf ⟨E (nehariScale E K r R !₂[1, 1] • !₂[1, 1]),
        ⟨nehariScale E K r R !₂[1, 1] • !₂[1, 1], ⟨!₂[1, 1], h11, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (hN_char v hv).2.2.2.2.2.le
  -- No element of 𝒩 attains sInf (E '' 𝒩) = 1 / 8
  refine ⟨hh1, hh2, hh3, hh4, h_inf, ?_⟩
  rintro ⟨uStar, huStar, hmin, _⟩
  rw [h_inf] at hmin
  linarith [(hN_char uStar huStar).2.2.2.2.2]

end

end NonClosedConeCounterexample

end Papers.arxiv_2503_12371
