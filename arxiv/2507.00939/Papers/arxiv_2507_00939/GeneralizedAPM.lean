module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Convergence
   Rate Analysis for Monotone Accelerated Proximal Gradient Method", arXiv:2507.00939 (v3),
   https://arxiv.org/abs/2507.00939. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2507_00939.StrongConvexRate

/-!
# Generalized Accelerated Proximal Gradient Method (`G-APM`) and Strong-Convex Linear Rate

Formalization of Section 5 of Wang and Peypouquet
(`arXiv:2507.00939v3`): the non-monotone Generalized Accelerated Proximal-gradient Method (`G-APM`),
its `γ = 1` reduction to `TauCeti.IsAcceleratedProxGradSeq` (`APM` / FISTA), its inertial
iterate identity and Lyapunov energy estimates, the improved strong-convex linear-plus-sublinear
rate at `s = 1 / L` and `γ = 2 / 3`, and an infinite-dimensional benchmark on `ℓ²(ℕ)`.

## Main declarations

* `Papers.arxiv_2507_00939.IsGAPMSeq`, `Papers.arxiv_2507_00939.isGAPMSeq_def`,
  `Papers.arxiv_2507_00939.isGAPMSeq_iff`, `Papers.arxiv_2507_00939.isGAPMSeq_one_iff`,
  `Papers.arxiv_2507_00939.gapmStep`, `Papers.arxiv_2507_00939.gapmState`,
  `Papers.arxiv_2507_00939.gapmX`, `Papers.arxiv_2507_00939.gapmY`,
  `Papers.arxiv_2507_00939.isGAPMSeq_gapm`:
  trajectory predicate and canonical recursion for `G-APM`.
* `Papers.arxiv_2507_00939.isAcceleratedProxGradSeq_of_isGAPMSeq_one`,
  `Papers.arxiv_2507_00939.gapmY_one_eq_fistaX`,
  `Papers.arxiv_2507_00939.gapmX_one_eq_fistaY`:
  exact specialization at `γ = 1` to `TauCeti.IsAcceleratedProxGradSeq`, `fistaX`, and `fistaY`.
* `Papers.arxiv_2507_00939.IsGAPMSeq.y_succ_ne_top`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.inertial_identity`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.mapmXi_succ_sub`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.energy_succ_sub_le`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.energy_succ_le`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.energy_succ_sub_le_neg_mapmLinearRate_mul`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.energy_le_energy_zero_mul_rpow`:
  effective-domain invariance, inertial iterate identity, and Lyapunov energy bounds.
* `Papers.arxiv_2507_00939.IsGAPMSeq.compositeObj_y_sub_le_strongConvex`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.exists_linear_rate_strongConvex`,
  `Papers.arxiv_2507_00939.IsGAPMSeq.compositeObj_y_sub_le_one_div_two_thirds`,
  `Papers.arxiv_2507_00939.gapmY_compositeObj_sub_le_strongConvex`,
  `Papers.arxiv_2507_00939.gapmY_compositeObj_sub_le_one_div_two_thirds`:
  strong-convex convergence rates for `G-APM`, giving contraction `μ / (3 * L + 5 * μ)` at
  `s = 1 / L` and `γ = 2 / 3`.
* `Papers.arxiv_2507_00939.exists_infinite_dim_lp_gapm_benchmark`:
  non-vacuity and sharpness witness on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence (`main.tex`, `arXiv:2507.00939v3`, §5)

* `\label{Algo: G-APM}`: `IsGAPMSeq`, `gapmStep`, `gapmState`, `gapmX`, `gapmY`, `isGAPMSeq_gapm`,
  `isAcceleratedProxGradSeq_of_isGAPMSeq_one`, `gapmY_one_eq_fistaX`, `gapmX_one_eq_fistaY`.
* `\label{E: iterates_APM}`: `IsGAPMSeq.inertial_identity`, `IsGAPMSeq.mapmXi_succ_sub`,
  `IsGAPMSeq.energy_succ_sub_le`, `IsGAPMSeq.energy_succ_le`.
* Theorem 10: `IsGAPMSeq.compositeObj_y_sub_le_strongConvex`,
  `IsGAPMSeq.compositeObj_y_sub_le_one_div_two_thirds`,
  `gapmY_compositeObj_sub_le_one_div_two_thirds`.

## References

* Z. Wang and J. Peypouquet, *Convergence Rate Analysis for Monotone Accelerated Proximal Gradient
  Method*, `arXiv:2507.00939v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00939

open Set TauCeti
open scoped RealInnerProductSpace

/-! ### Generalized Accelerated Proximal-gradient Method (`G-APM`) -/

section GAPM

section NormedDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Trajectory predicate for the Generalized Accelerated Proximal-gradient Method (`G-APM`) with
stepsize `s` and correction parameter `γ`: for every `k : ℕ`,
`y (k + 1) = prox_{s g}(x k - s • grad_f (x k))` and
`x (k + 1) = y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k) +`
`(t k * (γ - 1) / t (k + 1)) • (y (k + 1) - x k)`. -/
def IsGAPMSeq (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ,
    y (k + 1) = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
    x (k + 1) = y (k + 1) +
      ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
      (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (y (k + 1) - x k)

/-- Defining formula for `Papers.arxiv_2507_00939.IsGAPMSeq`. -/
theorem isGAPMSeq_def (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x y : ℕ → H) :
    IsGAPMSeq grad_f g s γ x y =
      (∀ k : ℕ,
        y (k + 1) = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
        x (k + 1) = y (k + 1) +
          ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
          (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (y (k + 1) - x k)) := by rfl

/-- Unfolding equivalence for `Papers.arxiv_2507_00939.IsGAPMSeq`. -/
@[grind =]
theorem isGAPMSeq_iff {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H} :
    IsGAPMSeq grad_f g s γ x y ↔
      ∀ k : ℕ,
        y (k + 1) = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
        x (k + 1) = y (k + 1) +
          ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
          (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (y (k + 1) - x k) := Iff.rfl

/-- Specialization of `IsGAPMSeq` at `γ = 1`, where `G-APM` reduces to `APM`. -/
theorem isGAPMSeq_one_iff {grad_f : H → H} {g : H → EReal} {s : ℝ} {x y : ℕ → H} :
    IsGAPMSeq grad_f g s 1 x y ↔
      ∀ k : ℕ,
        y (k + 1) = proxGradStep grad_f g (Real.toNNReal s) (x k) ∧
        x (k + 1) = y (k + 1) +
          ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) := by
  simp only [isGAPMSeq_iff, sub_self, mul_zero, zero_div, zero_smul, add_zero]

/-- Single step of the canonical `G-APM` state transition `(x_k, y_k) ↦ (x_{k+1}, y_{k+1})`. -/
def gapmStep (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (k : ℕ) (p : H × H) : H × H :=
  let yNext := proxGradStep grad_f g (Real.toNNReal s) p.1
  let xNext := yNext +
    ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (yNext - p.2) +
    (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (yNext - p.1)
  (xNext, yNext)

/-- Defining formula for `Papers.arxiv_2507_00939.gapmStep`. -/
theorem gapmStep_def (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (k : ℕ) (p : H × H) :
    gapmStep grad_f g s γ k p =
      (let yNext := proxGradStep grad_f g (Real.toNNReal s) p.1
       let xNext := yNext +
         ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (yNext - p.2) +
         (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (yNext - p.1)
       (xNext, yNext)) := by rfl

/-- Canonical coupled state recursion `(x_k, y_k)` for `G-APM` starting from `(x₀, y₀)`. -/
def gapmState (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) : ℕ → H × H
  | 0 => (x₀, y₀)
  | k + 1 => gapmStep grad_f g s γ k (gapmState grad_f g s γ x₀ y₀ k)

/-- Initial `G-APM` state `gapmState ... 0 = (x₀, y₀)`. -/
@[simp, grind =] theorem gapmState_zero (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    gapmState grad_f g s γ x₀ y₀ 0 = (x₀, y₀) := by rfl

/-- Successor `G-APM` state `gapmState ... (k + 1) = gapmStep ... k (gapmState ... k)`. -/
@[simp, grind =] theorem gapmState_succ (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    gapmState grad_f g s γ x₀ y₀ (k + 1) =
      gapmStep grad_f g s γ k (gapmState grad_f g s γ x₀ y₀ k) := by rfl

/-- Recursive characterization of `Papers.arxiv_2507_00939.gapmState`. -/
theorem gapmState_def (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    gapmState grad_f g s γ x₀ y₀ k =
      Nat.casesOn k (x₀, y₀) fun m ↦
        gapmStep grad_f g s γ m (gapmState grad_f g s γ x₀ y₀ m) := by
  cases k <;> rfl

/-- Extrapolated primal sequence `x_k` of the canonical `G-APM` trajectory from `(x₀, y₀)`. -/
def gapmX (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) : H :=
  (gapmState grad_f g s γ x₀ y₀ k).1

/-- Defining formula for `Papers.arxiv_2507_00939.gapmX`. -/
theorem gapmX_def (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    gapmX grad_f g s γ x₀ y₀ k = (gapmState grad_f g s γ x₀ y₀ k).1 := by rfl

/-- Proximal-gradient sequence `y_k` of the canonical `G-APM` trajectory from `(x₀, y₀)`. -/
def gapmY (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) : H :=
  (gapmState grad_f g s γ x₀ y₀ k).2

/-- Defining formula for `Papers.arxiv_2507_00939.gapmY`. -/
theorem gapmY_def (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    gapmY grad_f g s γ x₀ y₀ k = (gapmState grad_f g s γ x₀ y₀ k).2 := by rfl

/-- Initial extrapolated iterate `gapmX ... 0 = x₀`. -/
@[simp, grind =] theorem gapmX_zero (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    gapmX grad_f g s γ x₀ y₀ 0 = x₀ := by rfl

/-- Initial proximal-gradient iterate `gapmY ... 0 = y₀`. -/
@[simp, grind =] theorem gapmY_zero (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    gapmY grad_f g s γ x₀ y₀ 0 = y₀ := by rfl

/-- Successor `gapmY ... (k + 1)`. -/
@[simp, grind =] theorem gapmY_succ (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    gapmY grad_f g s γ x₀ y₀ (k + 1) =
      proxGradStep grad_f g (Real.toNNReal s) (gapmX grad_f g s γ x₀ y₀ k) := by rfl

/-- Successor `gapmX ... (k + 1)`. -/
@[simp, grind =] theorem gapmX_succ (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H)
    (k : ℕ) :
    gapmX grad_f g s γ x₀ y₀ (k + 1) = gapmY grad_f g s γ x₀ y₀ (k + 1) +
      ((nesterovWeight k - 1) / nesterovWeight (k + 1)) •
        (gapmY grad_f g s γ x₀ y₀ (k + 1) - gapmY grad_f g s γ x₀ y₀ k) +
      (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) •
        (gapmY grad_f g s γ x₀ y₀ (k + 1) - gapmX grad_f g s γ x₀ y₀ k) := by rfl

/-- The canonical pair `(gapmX, gapmY)` satisfies `IsGAPMSeq`. -/
theorem isGAPMSeq_gapm (grad_f : H → H) (g : H → EReal) (s γ : ℝ) (x₀ y₀ : H) :
    IsGAPMSeq grad_f g s γ (gapmX grad_f g s γ x₀ y₀) (gapmY grad_f g s γ x₀ y₀) :=
  fun _ ↦ ⟨rfl, rfl⟩

/-- When `γ = 1` and `y 0 = x 0`, any `G-APM` pair `(x, y)` yields a FISTA trajectory `(y, x)`
satisfying `TauCeti.IsAcceleratedProxGradSeq`. -/
theorem isAcceleratedProxGradSeq_of_isGAPMSeq_one {grad_f : H → H} {g : H → EReal} {s : ℝ}
    {x y : ℕ → H} (h : IsGAPMSeq grad_f g s 1 x y) (hy0 : y 0 = x 0) :
    IsAcceleratedProxGradSeq grad_f g (Real.toNNReal s) y x nesterovWeight := by
  rw [isAcceleratedProxGradSeq_iff]
  refine ⟨hy0.symm, isNesterovWeightSeq_nesterovWeight, fun k ↦ ?_⟩
  rw [isGAPMSeq_iff] at h
  obtain ⟨hy, hx⟩ := h k
  refine ⟨hy, ?_⟩
  simpa only [sub_self, mul_zero, zero_div, zero_smul, add_zero] using hx

private lemma gapmY_and_gapmX_one_eq_fista (grad_f : H → H) (g : H → EReal) (s : ℝ) (x₀ : H)
    (k : ℕ) :
    gapmY grad_f g s 1 x₀ x₀ k = fistaX grad_f g (Real.toNNReal s) nesterovWeight x₀ k ∧
    gapmX grad_f g s 1 x₀ x₀ k = fistaY grad_f g (Real.toNNReal s) nesterovWeight x₀ k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hy : gapmY grad_f g s 1 x₀ x₀ (m + 1) =
        fistaX grad_f g (Real.toNNReal s) nesterovWeight x₀ (m + 1) := by
      rw [gapmY_succ, ih.2, fistaX_succ]
    refine ⟨hy, ?_⟩
    rw [gapmX_succ, fistaY_succ, hy, ih.1]
    simp only [sub_self, mul_zero, zero_div, zero_smul, add_zero]

/-- At `γ = 1` from `(x₀, x₀)`, `gapmY` agrees pointwise with `TauCeti.fistaX`. -/
theorem gapmY_one_eq_fistaX (grad_f : H → H) (g : H → EReal) (s : ℝ) (x₀ : H) (k : ℕ) :
    gapmY grad_f g s 1 x₀ x₀ k = fistaX grad_f g (Real.toNNReal s) nesterovWeight x₀ k :=
  (gapmY_and_gapmX_one_eq_fista grad_f g s x₀ k).1

/-- At `γ = 1` from `(x₀, x₀)`, `gapmX` agrees pointwise with `TauCeti.fistaY`. -/
theorem gapmX_one_eq_fistaY (grad_f : H → H) (g : H → EReal) (s : ℝ) (x₀ : H) (k : ℕ) :
    gapmX grad_f g s 1 x₀ x₀ k = fistaY grad_f g (Real.toNNReal s) nesterovWeight x₀ k :=
  (gapmY_and_gapmX_one_eq_fista grad_f g s x₀ k).2

namespace IsGAPMSeq

/-- Proximal-gradient update formula for `y (k + 1)`. -/
theorem y_succ_eq {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H}
    (h : IsGAPMSeq grad_f g s γ x y) (k : ℕ) :
    y (k + 1) = proxGradStep grad_f g (Real.toNNReal s) (x k) := (h k).1

/-- Inertial extrapolation update formula for `x (k + 1)`. -/
theorem x_succ_eq {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H}
    (h : IsGAPMSeq grad_f g s γ x y) (k : ℕ) :
    x (k + 1) = y (k + 1) +
      ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
      (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (y (k + 1) - x k) := (h k).2

/-- Relation `y (k + 1) = x k - s • gradMapping grad_f g (Real.toNNReal s) (x k)` for `s > 0`. -/
theorem y_succ_eq_sub_smul_gradMapping {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H}
    (h : IsGAPMSeq grad_f g s γ x y) (hs : 0 < s) (k : ℕ) :
    y (k + 1) = x k - s • gradMapping grad_f g (Real.toNNReal s) (x k) := by
  rw [h.y_succ_eq k, proxGradStep_eq_sub_smul_gradMapping grad_f g (Real.toNNReal_pos.2 hs) (x k),
    Real.coe_toNNReal s hs.le]

/-- **Inertial iterate identity for `G-APM`**:
`(t_{k+1} - 1) • (x_{k+1} - y_{k+1}) - (t_k - 1) • (x_k - y_k) + (x_{k+1} - x_k) =`
`-(γ * s * t_k) • G_s(x_k)`. -/
theorem inertial_identity {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H}
    (h : IsGAPMSeq grad_f g s γ x y) (hs : 0 < s) (k : ℕ) :
    (nesterovWeight (k + 1) - 1) • (x (k + 1) - y (k + 1)) -
        (nesterovWeight k - 1) • (x k - y k) + (x (k + 1) - x k) =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k) := by
  have htk1 : nesterovWeight (k + 1) ≠ 0 := (nesterovWeight_pos (k + 1)).ne'
  have hy : y (k + 1) - x k = -s • gradMapping grad_f g (Real.toNNReal s) (x k) := by
    rw [h.y_succ_eq_sub_smul_gradMapping hs k]; module
  have hx1 : nesterovWeight (k + 1) • (x (k + 1) - y (k + 1)) =
      (nesterovWeight k - 1) • (y (k + 1) - y k) +
      (nesterovWeight k * (γ - 1)) • (y (k + 1) - x k) := by
    have h1 : x (k + 1) - y (k + 1) =
        ((nesterovWeight k - 1) / nesterovWeight (k + 1)) • (y (k + 1) - y k) +
        (nesterovWeight k * (γ - 1) / nesterovWeight (k + 1)) • (y (k + 1) - x k) := by
      rw [h.x_succ_eq k]; abel
    rw [h1, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ htk1, mul_div_cancel₀ _ htk1]
  calc (nesterovWeight (k + 1) - 1) • (x (k + 1) - y (k + 1)) -
        (nesterovWeight k - 1) • (x k - y k) + (x (k + 1) - x k)
      = nesterovWeight (k + 1) • (x (k + 1) - y (k + 1)) + (y (k + 1) - x k) -
          (nesterovWeight k - 1) • (x k - y k) := by module
    _ = ((nesterovWeight k - 1) • (y (k + 1) - y k) +
          (nesterovWeight k * (γ - 1)) • (y (k + 1) - x k)) +
          (y (k + 1) - x k) - (nesterovWeight k - 1) • (x k - y k) := by rw [hx1]
    _ = (γ * nesterovWeight k) • (y (k + 1) - x k) := by module
    _ = -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k) := by
          rw [hy]; module

/-- Consecutive difference identity `ξ_{k+1} - ξ_k = -(γ * s * t_k) • G_s(x_k)` for `0 < s`
along any `G-APM` sequence. -/
theorem mapmXi_succ_sub {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H}
    (h : IsGAPMSeq grad_f g s γ x y) (hs : 0 < s) (k : ℕ) :
    mapmXi x y (k + 1) - mapmXi x y k =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k) := by
  have hid : mapmXi x y (k + 1) - mapmXi x y k =
      (nesterovWeight (k + 1) - 1) • (x (k + 1) - y (k + 1)) -
        (nesterovWeight k - 1) • (x k - y k) + (x (k + 1) - x k) := by
    rw [mapmXi_def, mapmXi_def]; abel
  rw [hid]; exact h.inertial_identity hs k

end IsGAPMSeq

end NormedDefs

section HilbertConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsGAPMSeq

/-- Every iterate `y (k + 1)` of `G-APM` lies in the effective domain `{w | g w ≠ ⊤}` for `s > 0`
under `IsCompositeObjective`. -/
theorem y_succ_ne_top {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsGAPMSeq grad_f g s γ x y) (k : ℕ) : g (y (k + 1)) ≠ ⊤ := by
  rw [h.y_succ_eq k]
  exact apply_proxGradStep_ne_top grad_f hF.isProper hF.lowerSemicontinuous hF.convex_epigraph
    (Real.toNNReal_pos.2 hs) (x k)

/-- One-step Lyapunov energy difference bound along any `G-APM` sequence with `0 < s` and `0 ≤ γ`
relative to any reference point `xStar` with `g xStar ≠ ⊤`. -/
theorem energy_succ_sub_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s) (hγ : 0 ≤ γ)
    (h : IsGAPMSeq grad_f g s γ x y) {xStar : H} (hxStar : g xStar ≠ ⊤) (k : ℕ) :
    mapmEnergy f g s γ x y xStar (k + 1) - mapmEnergy f g s γ x y xStar k ≤
      -(γ * nesterovWeight k ^ 2 * (2 - γ - s * L) / 2) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
        (μ * γ * s * nesterovWeight k * (nesterovWeight k - 1) / 2) * ‖x k - y k‖ ^ 2 -
        (μ * γ * s * nesterovWeight k / 2) * ‖x k - xStar‖ ^ 2 :=
  energy_succ_sub_le_of_inertial hF hs hγ (h.y_succ_ne_top hF hs)
    (fun j ↦ (congrArg (compositeObj f g) (h.y_succ_eq j)).le) hxStar (h.mapmXi_succ_sub hs k)

/-- Upper bound on `E_{k+1}` along any `G-APM` sequence when `0 < μ`, `0 < s`, `0 ≤ γ`, and
`g xStar ≠ ⊤`. -/
theorem energy_succ_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ) (hs : 0 < s)
    (hγ : 0 ≤ γ) (h : IsGAPMSeq grad_f g s γ x y) {xStar : H} (hxStar : g xStar ≠ ⊤)
    (k : ℕ) :
    mapmEnergy f g s γ x y xStar (k + 1) ≤
      (nesterovWeight k - 1) ^ 2 * ‖x k - y k‖ ^ 2 + 2 * ‖x k - xStar‖ ^ 2 +
        (1 - μ * s * (2 - 4 * γ - s * L)) * (γ * nesterovWeight k ^ 2 / (2 * μ * s)) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 :=
  energy_succ_le_of_inertial hF hμ hs hγ hxStar
    (congrArg (compositeObj f g) (h.y_succ_eq k)).le (h.mapmXi_succ_sub hs k)

/-- One-step multiplicative Lyapunov decay `E_{k+1} - E_k ≤ -mapmLinearRate L μ s γ * E_{k+1}`
for every `k ≥ 2` along a `G-APM` sequence. -/
theorem energy_succ_sub_le_neg_mapmLinearRate_mul {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsGAPMSeq grad_f g s γ x y) {xStar : H} (hxStar : g xStar ≠ ⊤) {k : ℕ} (hk : 2 ≤ k) :
    mapmEnergy f g s γ x y xStar (k + 1) - mapmEnergy f g s γ x y xStar k ≤
      -mapmLinearRate L μ s γ * mapmEnergy f g s γ x y xStar (k + 1) :=
  energy_succ_sub_le_neg_mapmLinearRate_mul_of_inertial hF hμ hs hγ (h.y_succ_ne_top hF hs.1)
    (fun j ↦ (congrArg (compositeObj f g) (h.y_succ_eq j)).le) hxStar hk
    (h.mapmXi_succ_sub hs.1 k)

/-- Geometric Lyapunov energy bound `E_k ≤ E_0 * (1 + mapmLinearRate L μ s γ) ^ (-k + 2)`
(`k ≥ 2`). -/
theorem energy_le_energy_zero_mul_rpow {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsGAPMSeq grad_f g s γ x y) {xStar : H} (hxStar : g xStar ≠ ⊤) {k : ℕ} (hk : 2 ≤ k) :
    mapmEnergy f g s γ x y xStar k ≤
      mapmEnergy f g s γ x y xStar 0 * (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) :=
  energy_le_energy_zero_mul_rpow_of_inertial hF hμ hs hγ (h.y_succ_ne_top hF hs.1)
    (fun j ↦ (congrArg (compositeObj f g) (h.y_succ_eq j)).le) hxStar (h.mapmXi_succ_sub hs.1)
    hk

/-- **Linear-plus-sublinear convergence rate of `G-APM` under strong convexity** (`k ≥ 2`). -/
theorem compositeObj_y_sub_le_strongConvex {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsGAPMSeq grad_f g s γ x y) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) :=
  compositeObj_y_sub_le_strongConvex_of_inertial hF hμ hs hγ (h.y_succ_ne_top hF hs.1)
    (fun j ↦ (congrArg (compositeObj f g) (h.y_succ_eq j)).le) hmin
    (h.mapmXi_succ_sub hs.1) hk

/-- Existential linear-rate formulation under strong convexity for `G-APM` (`k ≥ 2`). -/
theorem exists_linear_rate_strongConvex {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L))
    (h : IsGAPMSeq grad_f g s γ x y) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    ∃ ρ ≥ min (μ * s * (2 - γ - s * L) / (1 - μ * s * (2 - 4 * γ - s * L))) (μ * γ * s / 2),
      ∀ k : ℕ, 2 ≤ k →
        compositeObj f g (y k) - compositeObj f g xStar ≤
          ‖x 0 - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
            (1 + ρ) ^ (-(k : ℝ) + 2) :=
  ⟨mapmLinearRate L μ s γ, le_rfl,
    fun _ hk ↦ h.compositeObj_y_sub_le_strongConvex hF hμ hs hγ hmin hk⟩

/-- Explicit convergence rate of `G-APM` at critical stepsize `s = 1 / L` and `γ = 2 / 3`
(`k ≥ 2`), achieving linear contraction constant `ρ = μ / (3 * L + 5 * μ)`. -/
theorem compositeObj_y_sub_le_one_div_two_thirds {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (h : IsGAPMSeq grad_f g (1 / L) (2 / 3) x y) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (y k) - compositeObj f g xStar ≤
      3 * L * ‖x 0 - xStar‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + μ / (3 * L + 5 * μ)) ^ (-(k : ℝ) + 2) := by
  have hL : 0 < L := hμ.trans_le hF.mu_le_L
  have hL_ne : L ≠ 0 := hL.ne'
  have hs : 1 / L ∈ Ioc 0 (1 / L) := ⟨by positivity, le_rfl⟩
  have hγ : (2 / 3 : ℝ) ∈ Ioo ((1 - 1 / L * L) / 4) (2 - 1 / L * L) := by
    rw [one_div_mul_cancel hL_ne]
    constructor <;> norm_num
  refine (h.compositeObj_y_sub_le_strongConvex hF hμ hs hγ hmin hk).trans_eq ?_
  rw [mapmLinearRate_one_div_two_thirds hμ hF.mu_le_L]
  congr 1
  have htk := two_le_nesterovWeight_two.trans (nesterovWeight_strictMono.monotone hk)
  have htk_pos : 0 < nesterovWeight k := by linarith
  have htk1_pos : 0 < nesterovWeight k - 1 := by linarith
  field_simp
  norm_num

end IsGAPMSeq

/-- Canonical-trajectory strong-convex convergence rate for `gapmY` (`k ≥ 2`). -/
theorem gapmY_compositeObj_sub_le_strongConvex {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioo ((1 - s * L) / 4) (2 - s * L)) (x₀ y₀ : H)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (gapmY grad_f g s γ x₀ y₀ k) - compositeObj f g xStar ≤
      ‖x₀ - xStar‖ ^ 2 / (2 * γ * s * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + mapmLinearRate L μ s γ) ^ (-(k : ℝ) + 2) := by
  simpa only [gapmX_zero] using
    (isGAPMSeq_gapm grad_f g s γ x₀ y₀).compositeObj_y_sub_le_strongConvex hF hμ hs hγ hmin hk

/-- Canonical-trajectory strong-convex rate for `gapmY` at `s = 1 / L` and `γ = 2 / 3`. -/
theorem gapmY_compositeObj_sub_le_one_div_two_thirds {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ : ℝ} (hF : IsCompositeObjective f grad_f g L μ) (hμ : 0 < μ) (x₀ y₀ : H) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 2 ≤ k) :
    compositeObj f g (gapmY grad_f g (1 / L) (2 / 3) x₀ y₀ k) - compositeObj f g xStar ≤
      3 * L * ‖x₀ - xStar‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
        (1 + μ / (3 * L + 5 * μ)) ^ (-(k : ℝ) + 2) := by
  simpa only [gapmX_zero] using (isGAPMSeq_gapm grad_f g (1 / L) (2 / 3) x₀
    y₀).compositeObj_y_sub_le_one_div_two_thirds hF hμ hmin hk

end HilbertConvergence

end GAPM

/-! ### Infinite-dimensional intended-domain joint non-vacuity benchmark -/

/-- **Concrete infinite-dimensional Hilbert-space benchmark on `ℓ²(ℕ)`**:
`lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ` and witnesses sharp `μ = 1` and `L = 2`,
`g` taking both `0` and `⊤`, infeasible start `x₀ ∉ dom(g)` (`x₀ ≠ 0`), and the `G-APM`
strong-convex convergence rate with `s = 1 / 2` and `γ = 2 / 3` for `k ≥ 2`. -/
theorem exists_infinite_dim_lp_gapm_benchmark :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (grad_f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
      (g : lp (fun _ : ℕ ↦ ℝ) 2 → EReal) (x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      IsCompositeObjective f grad_f g 2 1 ∧
      (∀ L' < 2, ¬ HasLipschitzGrad L' f grad_f) ∧ (∀ μ' > 1, ¬ StrongConvexOn univ μ' f) ∧
      (1 / (2 : ℝ)) ∈ Ioc (0 : ℝ) (1 / 2) ∧
      (2 / 3 : ℝ) ∈ Ioo ((1 - (1 / 2 : ℝ) * 2) / 4) (2 - (1 / 2 : ℝ) * 2) ∧
      IsMinOn (erealCompositeObj f g) univ 0 ∧ g x₀ = ⊤ ∧ g 0 = 0 ∧ x₀ ≠ 0 ∧
      g (gapmY grad_f g (1 / 2) (2 / 3) x₀ x₀ 1) ≠ ⊤ ∧
      (∀ k : ℕ, 2 ≤ k →
        compositeObj f g (gapmY grad_f g (1 / 2) (2 / 3) x₀ x₀ k) - compositeObj f g 0 ≤
          3 * 2 * ‖x₀ - 0‖ ^ 2 / (4 * nesterovWeight k * (nesterovWeight k - 1)) *
            (1 + (1 : ℝ) / (3 * 2 + 5 * 1)) ^ (-(k : ℝ) + 2)) := by
  obtain ⟨hnfd, f, grad_f, g, x₀, hF1, _, hL, hμ, hs, hγ, _, _, hmin, hx0_top, hg0, hx0_ne, _⟩ :=
    exists_infinite_dim_lp_mapm_benchmark
  exact ⟨hnfd, f, grad_f, g, x₀, hF1, hL, hμ, hs, hγ, hmin, hx0_top, hg0, hx0_ne,
    (isGAPMSeq_gapm grad_f g (1 / 2) (2 / 3) x₀ x₀).y_succ_ne_top hF1 (by norm_num) 0,
    fun k hk ↦ gapmY_compositeObj_sub_le_one_div_two_thirds hF1 zero_lt_one x₀ x₀ hmin hk⟩

end Papers.arxiv_2507_00939

end
