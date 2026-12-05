module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem

/-!
# Convex Entropy Pair, Gradient, Hessian, and Blow-Up Bounds

Section 4.2 (Theorem 4.4, Remark 4.5) definitions, Hessian symmetry, and Remark 4.5 lower/blow-up
bounds (`arXiv:2502.17205v2`, `main.tex:1110–1145`).

## Main definitions

* `convexEntropy`, `convexEntropyFlux`: explicit convex entropy pair $(\bar E, \bar Q^*)$.
* `gradConvexEntropy`, `convexEntropyHessian`: exact gradient and Hessian $H_{\bar E}(\mathbf{U})$
  with repaired `(0,1)/(1,0)` entry.

## Main results

* `convexEntropyHessian_isSymm`: symmetry of $H_{\bar E}$.
* `convexEntropy_lower_bound`, `convexEntropy_blowup_small_film`, `convexEntropy_tendsto_atTop_f`:
  Remark 4.5 lower bounds and blow-up at small thicknesses.

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix Topology

/-! ### Explicit convex entropy/entropy-flux pair (Theorem 4.4, `main.tex:1113–1122`) -/

/-- Explicit convex entropy $\bar E(f, b, g, q) =
\frac{1}{fb} + \frac{f^{3/2}}{\sqrt{b}} + \frac{1}{fb+gq} + \frac{g^{3/2}}{\sqrt{q}}$. -/
def convexEntropy (U : State) : ℝ :=
  1 / (U 0 * U 1) + U 0 ^ (3 / 2 : ℝ) / Real.sqrt (U 1) +
    1 / (U 0 * U 1 + U 2 * U 3) + U 2 ^ (3 / 2 : ℝ) / Real.sqrt (U 3)

lemma convexEntropy_def (U : State) :
    convexEntropy U = 1 / (U 0 * U 1) + U 0 ^ (3 / 2 : ℝ) / Real.sqrt (U 1) +
      1 / (U 0 * U 1 + U 2 * U 3) + U 2 ^ (3 / 2 : ℝ) / Real.sqrt (U 3) := by
  unfold convexEntropy; rfl

/-- Associated entropy flux $\bar Q^*(f, b, g, q)$ with repaired factor $g^{3/2}/\sqrt{q}$. -/
def convexEntropyFlux (U : State) : ℝ :=
  -(3 / 2 : ℝ) * Real.log (U 0 * U 1 * (U 0 * U 1 + U 2 * U 3)) +
    (1 / 2 : ℝ) * U 0 ^ (5 / 2 : ℝ) * Real.sqrt (U 1) -
    (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3)) +
    (U 2 ^ (3 / 2 : ℝ) / Real.sqrt (U 3)) * (U 0 * U 1 + (1 / 2 : ℝ) * (U 2 * U 3))

lemma convexEntropyFlux_def (U : State) :
    convexEntropyFlux U = -(3 / 2 : ℝ) * Real.log (U 0 * U 1 * (U 0 * U 1 + U 2 * U 3)) +
      (1 / 2 : ℝ) * U 0 ^ (5 / 2 : ℝ) * Real.sqrt (U 1) -
      (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3)) +
      (U 2 ^ (3 / 2 : ℝ) / Real.sqrt (U 3)) * (U 0 * U 1 + (1 / 2 : ℝ) * (U 2 * U 3)) := by
  unfold convexEntropyFlux; rfl

/-! ### Exact gradient and Hessian of $\bar E$ (`main.tex:1126–1130`) -/

/-- Exact gradient $\nabla_{\mathbf{U}} \bar E(\mathbf{U})$. -/
def gradConvexEntropy (U : State) : State :=
  let s := U 0 * U 1 + U 2 * U 3
  mkState (-(1 / (U 0 ^ 2 * U 1)) + (3 / 2 : ℝ) * Real.sqrt (U 0) / Real.sqrt (U 1) - U 1 / s ^ 2)
    (-(1 / (U 0 * U 1 ^ 2)) -
      (1 / 2 : ℝ) * (U 0 * Real.sqrt (U 0)) / (U 1 * Real.sqrt (U 1)) - U 0 / s ^ 2)
    (-(U 3 / s ^ 2) + (3 / 2 : ℝ) * Real.sqrt (U 2) / Real.sqrt (U 3))
    (-(U 2 / s ^ 2) - (1 / 2 : ℝ) * (U 2 * Real.sqrt (U 2)) / (U 3 * Real.sqrt (U 3)))

@[simp] lemma gradConvexEntropy_apply (U : State) :
    gradConvexEntropy U = let s := U 0 * U 1 + U 2 * U 3
      mkState (-(1 / (U 0 ^ 2 * U 1)) + (3 / 2 : ℝ) * Real.sqrt (U 0) / Real.sqrt (U 1) -
          U 1 / s ^ 2)
        (-(1 / (U 0 * U 1 ^ 2)) -
          (1 / 2 : ℝ) * (U 0 * Real.sqrt (U 0)) / (U 1 * Real.sqrt (U 1)) - U 0 / s ^ 2)
        (-(U 3 / s ^ 2) + (3 / 2 : ℝ) * Real.sqrt (U 2) / Real.sqrt (U 3))
        (-(U 2 / s ^ 2) - (1 / 2 : ℝ) * (U 2 * Real.sqrt (U 2)) / (U 3 * Real.sqrt (U 3))) := by
  unfold gradConvexEntropy; rfl

/-- Exact Hessian matrix $H_{\bar E}(\mathbf{U})$ (`main.tex:1128–1129`, repaired
`(0,1)/(1,0)`). -/
def convexEntropyHessian (U : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    let f := U 0; let b := U 1; let g := U 2; let q := U 3; let s := f * b + g * q
    match i, j with
    | 0, 0 => 2 * b ^ 2 / s ^ 3 + 2 / (b * f ^ 3) + 3 / (4 * Real.sqrt f * Real.sqrt b)
    | 0, 1 | 1, 0 =>
      1 / (f ^ 2 * b ^ 2) - 3 * Real.sqrt f / (4 * b * Real.sqrt b) + (f * b - g * q) / s ^ 3
    | 0, 2 | 2, 0 => 2 * b * q / s ^ 3 | 0, 3 | 3, 0 => 2 * b * g / s ^ 3
    | 1, 1 =>
      2 * f ^ 2 / s ^ 3 + 2 / (f * b ^ 3) + 3 * f * Real.sqrt f / (4 * b ^ 2 * Real.sqrt b)
    | 1, 2 | 2, 1 => 2 * f * q / s ^ 3 | 1, 3 | 3, 1 => 2 * f * g / s ^ 3
    | 2, 2 => 2 * q ^ 2 / s ^ 3 + 3 / (4 * Real.sqrt g * Real.sqrt q)
    | 2, 3 | 3, 2 => (g * q - f * b) / s ^ 3 - 3 * Real.sqrt g / (4 * q * Real.sqrt q)
    | 3, 3 => 2 * g ^ 2 / s ^ 3 + 3 * g * Real.sqrt g / (4 * q ^ 2 * Real.sqrt q)

lemma convexEntropyHessian_apply (U : State) (i j : Fin 4) :
    convexEntropyHessian U i j =
      (let f := U 0; let b := U 1; let g := U 2; let q := U 3; let s := f * b + g * q
       match i, j with
       | 0, 0 => 2 * b ^ 2 / s ^ 3 + 2 / (b * f ^ 3) + 3 / (4 * Real.sqrt f * Real.sqrt b)
       | 0, 1 | 1, 0 =>
         1 / (f ^ 2 * b ^ 2) - 3 * Real.sqrt f / (4 * b * Real.sqrt b) + (f * b - g * q) / s ^ 3
       | 0, 2 | 2, 0 => 2 * b * q / s ^ 3 | 0, 3 | 3, 0 => 2 * b * g / s ^ 3
       | 1, 1 =>
         2 * f ^ 2 / s ^ 3 + 2 / (f * b ^ 3) + 3 * f * Real.sqrt f / (4 * b ^ 2 * Real.sqrt b)
       | 1, 2 | 2, 1 => 2 * f * q / s ^ 3 | 1, 3 | 3, 1 => 2 * f * g / s ^ 3
       | 2, 2 => 2 * q ^ 2 / s ^ 3 + 3 / (4 * Real.sqrt g * Real.sqrt q)
       | 2, 3 | 3, 2 => (g * q - f * b) / s ^ 3 - 3 * Real.sqrt g / (4 * q * Real.sqrt q)
       | 3, 3 => 2 * g ^ 2 / s ^ 3 + 3 * g * Real.sqrt g / (4 * q ^ 2 * Real.sqrt q)) := by
  unfold convexEntropyHessian; rfl

/-- Symmetry of $H_{\bar E}(\mathbf{U})$ (`Hᵀ = H`). -/
theorem convexEntropyHessian_isSymm (U : State) : (convexEntropyHessian U).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-! ### Remark 4.5: lower bound and blow-up at small thicknesses (`main.tex:1142–1145`) -/

/-- Remark 4.5 lower bound: $\bar E > \frac{1}{fb} + \frac{1}{fb + gq}$ and
$\bar E > \frac{3}{2 g q}$ on $\mathcal{U}$. -/
theorem convexEntropy_lower_bound {U : State} (hU : InStateSpace U) :
    1 / (U 0 * U 1) + 1 / (U 0 * U 1 + U 2 * U 3) < convexEntropy U ∧
      3 / (2 * (U 2 * U 3)) < convexEntropy U := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, hfg⟩
  have hlow : 1 / (U 0 * U 1) + 1 / (U 0 * U 1 + U 2 * U 3) < convexEntropy U := by
    rw [convexEntropy_def]; linarith [(by positivity : 0 < U 0 ^ (3 / 2 : ℝ) / Real.sqrt (U 1)),
      (by positivity : 0 < U 2 ^ (3 / 2 : ℝ) / Real.sqrt (U 3))]
  have h1 := one_div_lt_one_div_of_lt (mul_pos hf hb) hfg
  have h2 := one_div_lt_one_div_of_lt (add_pos (mul_pos hf hb) (mul_pos hg hq))
    (show U 0 * U 1 + U 2 * U 3 < 2 * (U 2 * U 3) by linarith)
  exact ⟨hlow, by linarith [show (3 : ℝ) / (2 * (U 2 * U 3)) =
    1 / (U 2 * U 3) + 1 / (2 * (U 2 * U 3)) by ring]⟩

/-- Remark 4.5 blow-up criterion: $\bar E(\mathbf{U})$ exceeds $M$ when $fb$ or $gq$ is
sufficiently small inside $\mathcal{U}$. -/
theorem convexEntropy_blowup_small_film (M : ℝ) {U : State} (hU : InStateSpace U)
    (hsmall : U 0 * U 1 ≤ 1 / max M 1 ∨ U 2 * U 3 ≤ 1 / max M 1) : M < convexEntropy U := by
  rcases convexEntropy_lower_bound hU with ⟨hlow1, hlow2⟩
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hle : M ≤ max M 1 := le_max_left M 1
  rcases hsmall with h | h
  · have := one_div_le_one_div_of_le (mul_pos hf hb) h; rw [one_div_one_div] at this
    linarith [div_pos one_pos (add_pos (mul_pos hf hb) (mul_pos hg hq))]
  · have := one_div_le_one_div_of_le (mul_pos hg hq) h; rw [one_div_one_div] at this
    linarith [div_pos one_pos (mul_pos hg hq),
      show (3 : ℝ) / (2 * (U 2 * U 3)) = (3 / 2) * (1 / (U 2 * U 3)) by ring]

/-- Remark 4.5 asymptotic blow-up $\bar E(f, b, g, q) \to +\infty$ as $f \to 0^+$. -/
theorem convexEntropy_tendsto_atTop_f {b g q : ℝ} (hb : 0 < b) (hg : 0 < g) (hq : 0 < q) :
    Filter.Tendsto (fun f ↦ convexEntropy (mkState f b g q)) (𝓝[>] 0) Filter.atTop := by
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) (by
    filter_upwards [self_mem_nhdsWithin] with f hf
    have hfp : 0 < f := Set.mem_Ioi.mp hf
    simp only [convexEntropy_def, mkState_zero, mkState_one, mkState_two, mkState_three,
      one_div, Pi.inv_apply]
    linarith [div_nonneg (Real.rpow_nonneg hfp.le (3 / 2 : ℝ)) (Real.sqrt_nonneg b),
      inv_nonneg.mpr (by positivity : 0 ≤ f * b + g * q),
      div_nonneg (Real.rpow_nonneg hg.le (3 / 2 : ℝ)) (Real.sqrt_nonneg q)]) <|
    Filter.Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.mpr
      ⟨((by simpa using (continuous_id.mul_const b).continuousAt (x := 0) |>.tendsto :
          Filter.Tendsto (fun f : ℝ ↦ f * b) (𝓝 0) (𝓝 0))).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with f hf; exact mul_pos (Set.mem_Ioi.mp hf) hb⟩

end Papers.arxiv_2502_17205
