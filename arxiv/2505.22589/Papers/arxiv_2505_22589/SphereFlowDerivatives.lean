module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22589.SphereFlowCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Second-Order Coordinate-Chart Derivatives for Warped-Sphere Flow

This module formalizes the second-order polar and chart derivative calculus on
`SphereChart.regSet` used in Section 2.3 and Section 3.3 of Bychkov and Litvinov, *On dual
regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under
standard Lean axioms:

1. **Regular-locus lifting**: `SphereChart.eventually_update_mem_regSet` and
   `SphereChart.hasDerivAt_regSet`.
2. **Symbolic derivatives**: `uThetaDeriv`, `hThetaPairDerivFst`, `hKindDerivFst`, `uKindDeriv`,
   and mixed partial commutativity `uThetaDeriv_comm_lt` / `uThetaDeriv_comm_of_ne`.
3. **`HasDerivAt` identities**: `hasDerivAt_uThetaKind`, `hasDerivAt_vTheta_self` / `_lt` / `_gt`,
   `hasDerivAt_hThetaPair_fst`, `hasDerivAt_hKind_fst`, `SphereChart.hasDerivAt_diagLogHalf`,
   `SphereChart.hasDerivAt_realD_regSet`, and `SphereChart.hasDerivAt_hForm_regSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

/-! ### Second-Order Derivatives on `regSet` -/

/-- Local curve along coordinate `i` stays in the open regular locus `cfg.regSet`. -/
theorem SphereChart.eventually_update_mem_regSet (cfg : SphereChart)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) (i : Fin cfg.n) :
    ∀ᶠ s in 𝓝 (x i), Function.update x i s ∈ cfg.regSet :=
  (hasDerivAt_update x i).continuousAt.eventually
    (by dsimp only; rw [Function.update_eq_self]; exact cfg.isOpen_regSet.mem_nhds hx)

/-- `HasDerivAt` lifting for functions agreeing with `F (cfg.angles y)` on `cfg.regSet`. -/
theorem SphereChart.hasDerivAt_regSet (cfg : SphereChart)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) {f : (Fin cfg.n → ℝ) → ℝ}
    (F : (Fin cfg.N → ℝ) → ℝ) (hf : ∀ y ∈ cfg.regSet, f y = F (cfg.angles y))
    (i : Fin cfg.n) (d' : Fin cfg.N → ℝ)
    (hd : ∀ a, cfg.kind i = .theta a →
      HasDerivAt (fun s ↦ F (Function.update (cfg.angles x) a s)) (d' a) (cfg.angles x a)) :
    HasDerivAt (fun s ↦ f (Function.update x i s))
      (match cfg.kind i with | .theta a => d' a | _ => 0) (x i) := by
  cases hk : cfg.kind i with
  | theta a =>
    have hi := (cfg.kind_iff_theta i a).mp hk; subst hi
    have hd' := hd a hk
    rw [cfg.angles_apply] at hd'
    exact hd'.congr_of_eventuallyEq ((cfg.eventually_update_mem_regSet hx _).mono
      fun s hs ↦ by dsimp only; rw [hf _ hs, cfg.angles_update_theta])
  | phi _ | chi =>
    have hnon : ∀ a, cfg.kind i ≠ .theta a := fun a h ↦ by rw [hk] at h; nomatch h
    have hmem : ∀ s, Function.update x i s ∈ cfg.regSet := fun s ↦
      (cfg.mem_regSet_iff _).mpr fun k ↦ by
        rw [cfg.angles_update_nonTheta hnon]; exact (cfg.mem_regSet_iff _).mp hx k
    rw [show (fun s ↦ f (Function.update x i s)) = fun _ ↦ F (cfg.angles x) by
      ext s; rw [hf _ (hmem s), cfg.angles_update_nonTheta hnon]]
    exact hasDerivAt_const _ _

/-- Symbolic polar derivative `∂_{θ_a} uThetaKind(b, ck)` at `θ`. -/
def uThetaDeriv (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (a b : Fin N) : SphereCoord N → ℝ :=
  if a = b then fun
    | .theta j =>
        if j < b then 0
        else if j = b then -(1 + Real.cot (θ b) ^ 2) * (sphereF N κ θ b - 1) +
          2 * Real.cot (θ b) ^ 2 * sphereF N κ θ b * (sphereF N κ θ b - 1)
        else -(1 + Real.cot (θ b) ^ 2) * (2 * sphereF N κ θ j - 1) +
          8 * Real.cot (θ b) ^ 2 * sphereF N κ θ j * (sphereF N κ θ j - 1)
    | .phi j =>
        if j < b then 0
        else if j = b then -(1 + Real.cot (θ b) ^ 2) * (sphereF N κ θ b - 1) +
          2 * Real.cot (θ b) ^ 2 * sphereF N κ θ b * (sphereF N κ θ b - 1) -
          (1 + (Real.cot (θ b))⁻¹ ^ 2)
        else -(1 + Real.cot (θ b) ^ 2) * (2 * sphereF N κ θ j - 1) +
          8 * Real.cot (θ b) ^ 2 * sphereF N κ θ j * (sphereF N κ θ j - 1)
    | .chi => -(1 + Real.cot (θ b) ^ 2)
  else fun
    | .chi => 0
    | .theta j | .phi j =>
        if j < b then 0
        else if j = b then
          if a < b then
            4 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ b * (sphereF N κ θ b - 1)
          else 0
        else if j < a then 0
        else if j = a then
          4 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ a * (sphereF N κ θ a - 1)
        else 8 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ j * (sphereF N κ θ j - 1)

theorem uThetaDeriv_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (a b : Fin N) :
    uThetaDeriv N κ θ a b =
      if a = b then fun
        | .theta j =>
            if j < b then 0
            else if j = b then -(1 + Real.cot (θ b) ^ 2) * (sphereF N κ θ b - 1) +
              2 * Real.cot (θ b) ^ 2 * sphereF N κ θ b * (sphereF N κ θ b - 1)
            else -(1 + Real.cot (θ b) ^ 2) * (2 * sphereF N κ θ j - 1) +
              8 * Real.cot (θ b) ^ 2 * sphereF N κ θ j * (sphereF N κ θ j - 1)
        | .phi j =>
            if j < b then 0
            else if j = b then -(1 + Real.cot (θ b) ^ 2) * (sphereF N κ θ b - 1) +
              2 * Real.cot (θ b) ^ 2 * sphereF N κ θ b * (sphereF N κ θ b - 1) -
              (1 + (Real.cot (θ b))⁻¹ ^ 2)
            else -(1 + Real.cot (θ b) ^ 2) * (2 * sphereF N κ θ j - 1) +
              8 * Real.cot (θ b) ^ 2 * sphereF N κ θ j * (sphereF N κ θ j - 1)
        | .chi => -(1 + Real.cot (θ b) ^ 2)
      else fun
        | .chi => 0
        | .theta j | .phi j =>
            if j < b then 0
            else if j = b then
              if a < b then
                4 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ b * (sphereF N κ θ b - 1)
              else 0
            else if j < a then 0
            else if j = a then
              4 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ a * (sphereF N κ θ a - 1)
            else
              8 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ j * (sphereF N κ θ j - 1) := by
  rfl

theorem uThetaDeriv_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (a b : Fin N) (ck : SphereCoord N) :
    uThetaDeriv N κ θ a b ck =
      (if a = b then fun
        | .theta j =>
            if j < b then 0
            else if j = b then -(1 + Real.cot (θ b) ^ 2) * (sphereF N κ θ b - 1) +
              2 * Real.cot (θ b) ^ 2 * sphereF N κ θ b * (sphereF N κ θ b - 1)
            else -(1 + Real.cot (θ b) ^ 2) * (2 * sphereF N κ θ j - 1) +
              8 * Real.cot (θ b) ^ 2 * sphereF N κ θ j * (sphereF N κ θ j - 1)
        | .phi j =>
            if j < b then 0
            else if j = b then -(1 + Real.cot (θ b) ^ 2) * (sphereF N κ θ b - 1) +
              2 * Real.cot (θ b) ^ 2 * sphereF N κ θ b * (sphereF N κ θ b - 1) -
              (1 + (Real.cot (θ b))⁻¹ ^ 2)
            else -(1 + Real.cot (θ b) ^ 2) * (2 * sphereF N κ θ j - 1) +
              8 * Real.cot (θ b) ^ 2 * sphereF N κ θ j * (sphereF N κ θ j - 1)
        | .chi => -(1 + Real.cot (θ b) ^ 2)
      else fun
        | .chi => 0
        | .theta j | .phi j =>
            if j < b then 0
            else if j = b then
              if a < b then
                4 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ b * (sphereF N κ θ b - 1)
              else 0
            else if j < a then 0
            else if j = a then
              4 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ a * (sphereF N κ θ a - 1)
            else
              8 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ j *
                (sphereF N κ θ j - 1)) ck := by rfl

/-- Polar partial derivative `HasDerivAt` of `uThetaKind`. -/
theorem hasDerivAt_uThetaKind {N : ℕ} {κ : ℝ} (hκ1 : |κ| < 1) {θ : Fin N → ℝ}
    (hθ : ∀ j, Real.sin (θ j) ≠ 0 ∧ Real.cos (θ j) ≠ 0) (a b : Fin N) (ck : SphereCoord N) :
    HasDerivAt (fun s ↦ uThetaKind N κ (Function.update θ a s) b ck)
      (uThetaDeriv N κ θ a b ck) (θ a) := by
  by_cases hab : a = b
  · subst hab; simp only [uThetaDeriv, ↓reduceIte]
    cases ck with
    | chi => simpa [uThetaKind_apply, Function.update_self] using hasDerivAt_cot_of_ne (hθ a).1
    | theta j =>
      simp only [uThetaKind_apply]; by_cases hja : j < a
      · simp only [hja, ↓reduceIte]; exact hasDerivAt_const _ _
      · simp only [hja, ↓reduceIte]; by_cases hjeq : j = a
        · subst hjeq; simp only [↓reduceIte, Function.update_self]
          convert (hasDerivAt_cot_of_ne (hθ j).1).mul
            ((hasDerivAt_sphereF_self hκ1 j (hθ j).1).sub_const 1) using 1
          simp only [Function.update_eq_self]; ring
        · simp only [hjeq, ↓reduceIte, Function.update_self]
          have haj : a < j := lt_of_le_of_ne (not_lt.mp hja) (Ne.symm hjeq)
          convert (hasDerivAt_cot_of_ne (hθ a).1).mul
            (((hasDerivAt_sphereF_of_lt hκ1 haj (hθ a).1).const_mul 2).sub_const 1) using 1
          simp only [Function.update_eq_self]; ring
    | phi j =>
      simp only [uThetaKind_apply]; by_cases hja : j < a
      · simp only [hja, ↓reduceIte]; exact hasDerivAt_const _ _
      · simp only [hja, ↓reduceIte]; by_cases hjeq : j = a
        · subst hjeq; simp only [↓reduceIte, Function.update_self]
          convert ((hasDerivAt_cot_of_ne (hθ j).1).mul
            ((hasDerivAt_sphereF_self hκ1 j (hθ j).1).sub_const 1)).sub
            (hasDerivAt_inv_cot_of_ne (hθ j).2) using 1
          simp only [Function.update_eq_self]; ring
        · simp only [hjeq, ↓reduceIte, Function.update_self]
          have haj : a < j := lt_of_le_of_ne (not_lt.mp hja) (Ne.symm hjeq)
          convert (hasDerivAt_cot_of_ne (hθ a).1).mul
            (((hasDerivAt_sphereF_of_lt hκ1 haj (hθ a).1).const_mul 2).sub_const 1) using 1
          simp only [Function.update_eq_self]; ring
  · simp only [uThetaDeriv, hab, ↓reduceIte]
    have hdiff_tail : ∀ j : Fin N, b < j →
        HasDerivAt (fun s ↦ Real.cot (θ b) * (2 * sphereF N κ (Function.update θ a s) j - 1))
          (if j < a then 0 else if j = a then
            4 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ a * (sphereF N κ θ a - 1)
          else 8 * Real.cot (θ a) * Real.cot (θ b) * sphereF N κ θ j * (sphereF N κ θ j - 1))
          (θ a) := fun j _ ↦ by
      by_cases hja : j < a
      · convert (((hasDerivAt_sphereF_of_gt κ θ hja).const_mul 2).sub_const 1).const_mul
          (Real.cot (θ b)) using 1; simp [hja]
      · simp only [hja, ↓reduceIte]; by_cases hjeq : j = a
        · subst hjeq; simp only [↓reduceIte]
          convert (((hasDerivAt_sphereF_self hκ1 j (hθ j).1).const_mul 2).sub_const 1).const_mul
            (Real.cot (θ b)) using 1; ring
        · simp only [hjeq, ↓reduceIte]
          have haj : a < j := lt_of_le_of_ne (not_lt.mp hja) (Ne.symm hjeq)
          convert (((hasDerivAt_sphereF_of_lt hκ1 haj (hθ a).1).const_mul 2).sub_const 1).const_mul
            (Real.cot (θ b)) using 1; ring
    cases ck with
    | chi =>
      simpa [uThetaKind_apply, Function.update_of_ne (Ne.symm hab)] using
        hasDerivAt_const (θ a) (Real.cot (θ b))
    | theta j =>
      simp only [uThetaKind_apply, Function.update_of_ne (Ne.symm hab)]; by_cases hjb : j < b
      · simp only [hjb, ↓reduceIte]; exact hasDerivAt_const _ _
      · simp only [hjb, ↓reduceIte]; by_cases hjbeq : j = b
        · subst hjbeq; simp only [↓reduceIte]; by_cases hab_lt : a < j
          · simp only [hab_lt, ↓reduceIte]
            convert ((hasDerivAt_sphereF_of_lt hκ1 hab_lt (hθ a).1).sub_const 1).const_mul
              (Real.cot (θ j)) using 1; ring
          · simp only [hab_lt, ↓reduceIte]
            have hba_lt : j < a := lt_of_le_of_ne (not_lt.mp hab_lt) (Ne.symm hab)
            convert ((hasDerivAt_sphereF_of_gt κ θ hba_lt).sub_const 1).const_mul
              (Real.cot (θ j)) using 1; ring
        · simp only [hjbeq, ↓reduceIte]
          exact hdiff_tail j (lt_of_le_of_ne (not_lt.mp hjb) (Ne.symm hjbeq))
    | phi j =>
      simp only [uThetaKind_apply, Function.update_of_ne (Ne.symm hab)]; by_cases hjb : j < b
      · simp only [hjb, ↓reduceIte]; exact hasDerivAt_const _ _
      · simp only [hjb, ↓reduceIte]; by_cases hjbeq : j = b
        · subst hjbeq; simp only [↓reduceIte]; by_cases hab_lt : a < j
          · simp only [hab_lt, ↓reduceIte]
            convert (((hasDerivAt_sphereF_of_lt hκ1 hab_lt (hθ a).1).sub_const 1).const_mul
              (Real.cot (θ j))).sub_const (Real.cot (θ j))⁻¹ using 1; ring
          · simp only [hab_lt, ↓reduceIte]
            have hba_lt : j < a := lt_of_le_of_ne (not_lt.mp hab_lt) (Ne.symm hab)
            convert (((hasDerivAt_sphereF_of_gt κ θ hba_lt).sub_const 1).const_mul
              (Real.cot (θ j))).sub_const (Real.cot (θ j))⁻¹ using 1; ring
        · simp only [hjbeq, ↓reduceIte]
          exact hdiff_tail j (lt_of_le_of_ne (not_lt.mp hjb) (Ne.symm hjbeq))

/-- Polar partial derivative `HasDerivAt` of `vTheta N mChi κ · k` with respect to `θ_k`. -/
theorem hasDerivAt_vTheta_self {N : ℕ} (mChi : ℝ) {κ : ℝ} (hκ1 : |κ| < 1) {θ : Fin N → ℝ}
    {k : Fin N} (hsin : Real.sin (θ k) ≠ 0) :
    HasDerivAt (fun s ↦ vTheta N mChi κ (Function.update θ k s) k)
      (-(1 + Real.cot (θ k) ^ 2) * (mChi * (1 - sphereF N κ θ k) +
          2 * ∑ j ∈ Finset.univ.filter (k < ·), (sphereF N κ θ j - sphereF N κ θ k)) +
        Real.cot (θ k) * (-2 * mChi * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1) +
          2 * ∑ j ∈ Finset.univ.filter (k < ·),
            (4 * Real.cot (θ k) * sphereF N κ θ j * (sphereF N κ θ j - 1) -
              2 * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)))) (θ k) := by
  have hd_sum := hasDerivAt_finset_sum (Finset.univ.filter (k < ·))
    (fun j s ↦ sphereF N κ (Function.update θ k s) j - sphereF N κ (Function.update θ k s) k)
    (fun j ↦ 4 * Real.cot (θ k) * sphereF N κ θ j * (sphereF N κ θ j - 1) -
      2 * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)) (θ k)
    fun j hj ↦ (hasDerivAt_sphereF_of_lt hκ1 (Finset.mem_filter.mp hj).2 hsin).sub
      (hasDerivAt_sphereF_self hκ1 k hsin)
  have hd_in := (((hasDerivAt_sphereF_self hκ1 k hsin).const_sub 1).const_mul mChi).add
    (hd_sum.const_mul 2)
  convert (hasDerivAt_cot_of_ne hsin).mul hd_in using 1
  · ext s; simp [vTheta_apply]
  · simp only [Pi.add_apply, Function.update_eq_self]; ring

/-- Polar partial derivative `HasDerivAt` of `vTheta N mChi κ · b` with respect to `θ_a`
(`a < b`). -/
theorem hasDerivAt_vTheta_lt {N : ℕ} (mChi : ℝ) {κ : ℝ} (hκ1 : |κ| < 1) {θ : Fin N → ℝ}
    {a b : Fin N} (hab : a < b) (hsin : Real.sin (θ a) ≠ 0) :
    HasDerivAt (fun s ↦ vTheta N mChi κ (Function.update θ a s) b)
      (Real.cot (θ b) * (-4 * mChi * Real.cot (θ a) * sphereF N κ θ b * (sphereF N κ θ b - 1) +
        8 * Real.cot (θ a) * ∑ c ∈ Finset.univ.filter (b < ·),
          (sphereF N κ θ c * (sphereF N κ θ c - 1) - sphereF N κ θ b * (sphereF N κ θ b - 1))))
      (θ a) := by
  have hd_sum := hasDerivAt_finset_sum (Finset.univ.filter (b < ·))
    (fun c s ↦ sphereF N κ (Function.update θ a s) c - sphereF N κ (Function.update θ a s) b)
    (fun c ↦ 4 * Real.cot (θ a) * (sphereF N κ θ c * (sphereF N κ θ c - 1) -
      sphereF N κ θ b * (sphereF N κ θ b - 1))) (θ a) fun c hc ↦ by
      convert (hasDerivAt_sphereF_of_lt hκ1 (lt_trans hab (Finset.mem_filter.mp hc).2) hsin).sub
        (hasDerivAt_sphereF_of_lt hκ1 hab hsin) using 1; ring
  convert ((((hasDerivAt_sphereF_of_lt hκ1 hab hsin).const_sub 1).const_mul mChi).add
    (hd_sum.const_mul 2)).const_mul (Real.cot (θ b)) using 1
  · ext s; simp [vTheta_apply, Function.update_of_ne hab.ne']
  · simp_rw [← Finset.mul_sum]; ring

/-- Polar partial derivative `HasDerivAt` of `vTheta N mChi κ · a` with respect to `θ_b`
(`a < b`). -/
theorem hasDerivAt_vTheta_gt {N : ℕ} (mChi : ℝ) {κ : ℝ} (hκ1 : |κ| < 1) {θ : Fin N → ℝ}
    {a b : Fin N} (hab : a < b) (hsin : Real.sin (θ b) ≠ 0) :
    HasDerivAt (fun s ↦ vTheta N mChi κ (Function.update θ b s) a)
      (Real.cot (θ a) * (4 * Real.cot (θ b) * sphereF N κ θ b * (sphereF N κ θ b - 1) +
        8 * Real.cot (θ b) * ∑ c ∈ Finset.univ.filter (b < ·),
          sphereF N κ θ c * (sphereF N κ θ c - 1))) (θ b) := by
  have hd_sum := hasDerivAt_finset_sum (Finset.univ.filter (a < ·))
    (fun c s ↦ sphereF N κ (Function.update θ b s) c - sphereF N κ (Function.update θ b s) a)
    (fun c ↦ if c < b then 0 else if c = b then
      2 * Real.cot (θ b) * sphereF N κ θ b * (sphereF N κ θ b - 1)
    else 4 * Real.cot (θ b) * sphereF N κ θ c * (sphereF N κ θ c - 1)) (θ b) fun c _ ↦ by
      have hda := hasDerivAt_sphereF_of_gt κ θ hab
      by_cases hcb : c < b
      · convert (hasDerivAt_sphereF_of_gt κ θ hcb).sub hda using 1; simp [hcb]
      · simp only [hcb, ↓reduceIte]; by_cases hceq : c = b
        · subst hceq; simp only [↓reduceIte]
          convert (hasDerivAt_sphereF_self hκ1 c hsin).sub hda using 1; ring
        · simp only [hceq, ↓reduceIte]
          have hbc : b < c := lt_of_le_of_ne (not_lt.mp hcb) (Ne.symm hceq)
          convert (hasDerivAt_sphereF_of_lt hκ1 hbc hsin).sub hda using 1; ring
  convert ((((hasDerivAt_sphereF_of_gt κ θ hab).const_sub 1).const_mul mChi).add
    (hd_sum.const_mul 2)).const_mul (Real.cot (θ a)) using 1
  · ext s; simp [vTheta_apply, Function.update_of_ne hab.ne]
  · have hb_mem : b ∈ Finset.univ.filter (a < ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
    rw [← Finset.add_sum_erase _ _ hb_mem]; simp only [lt_irrefl, ↓reduceIte]
    have hsplit : (∑ x ∈ (Finset.univ.filter (a < ·)).erase b,
          if x < b then (0 : ℝ) else if x = b then
            2 * Real.cot (θ b) * sphereF N κ θ b * (sphereF N κ θ b - 1)
          else 4 * Real.cot (θ b) * sphereF N κ θ x * (sphereF N κ θ x - 1)) =
        4 * Real.cot (θ b) * ∑ c ∈ Finset.univ.filter (b < ·),
          sphereF N κ θ c * (sphereF N κ θ c - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ.filter (a < ·)).erase b) (b < ·)]
      have hf1 : ((Finset.univ.filter (a < ·)).erase b).filter (b < ·) =
          Finset.univ.filter (b < ·) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.ne', lt_trans hab h⟩, h⟩⟩
      have hf2 : ∑ x ∈ ((Finset.univ.filter (a < ·)).erase b).filter (fun c ↦ ¬b < c),
          (if x < b then (0 : ℝ) else if x = b then
            2 * Real.cot (θ b) * sphereF N κ θ b * (sphereF N κ θ b - 1)
          else 4 * Real.cot (θ b) * sphereF N κ θ x * (sphereF N κ θ x - 1)) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          obtain ⟨hmem, hnbc⟩ := Finset.mem_filter.mp hc
          simp [lt_of_le_of_ne (not_lt.mp hnbc) (Finset.mem_erase.mp hmem).1]
      rw [hf2, add_zero, hf1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c hc ↦ by
        have hbc := (Finset.mem_filter.mp hc).2; simp [asymm hbc, hbc.ne']; ring
    rw [hsplit]; ring

/-- Symbolic partial derivative `∂_{θ_c} hThetaPair(c, a, k)` with respect to the first index. -/
def hThetaPairDerivFst (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (c a k : Fin N) : ℝ :=
  if c < a ∧ a = k then
    4 * scale * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1) *
      (1 + Real.cot (θ c) ^ 2 - 4 * Real.cot (θ c) ^ 2 * (2 * sphereF N κ θ k - 1))
  else if a < c ∧ c = k then
    4 * scale * Real.cot (θ a) * sphereF N κ θ k * (sphereF N κ θ k - 1) *
      (-(1 + Real.cot (θ k) ^ 2) + 2 * Real.cot (θ k) ^ 2 * (2 * sphereF N κ θ k - 1))
  else 0

theorem hThetaPairDerivFst_def (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (c a k : Fin N) :
    hThetaPairDerivFst N scale κ θ c a k =
      if c < a ∧ a = k then
        4 * scale * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1) *
          (1 + Real.cot (θ c) ^ 2 - 4 * Real.cot (θ c) ^ 2 * (2 * sphereF N κ θ k - 1))
      else if a < c ∧ c = k then
        4 * scale * Real.cot (θ a) * sphereF N κ θ k * (sphereF N κ θ k - 1) *
          (-(1 + Real.cot (θ k) ^ 2) + 2 * Real.cot (θ k) ^ 2 * (2 * sphereF N κ θ k - 1))
      else 0 := by rfl

theorem hThetaPairDerivFst_apply (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (c a k : Fin N) :
    hThetaPairDerivFst N scale κ θ c a k =
      if c < a ∧ a = k then
        4 * scale * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1) *
          (1 + Real.cot (θ c) ^ 2 - 4 * Real.cot (θ c) ^ 2 * (2 * sphereF N κ θ k - 1))
      else if a < c ∧ c = k then
        4 * scale * Real.cot (θ a) * sphereF N κ θ k * (sphereF N κ θ k - 1) *
          (-(1 + Real.cot (θ k) ^ 2) + 2 * Real.cot (θ k) ^ 2 * (2 * sphereF N κ θ k - 1))
      else 0 := by rfl

/-- Polar partial derivative `HasDerivAt` of `hThetaPair(c, a, k)` with respect to `θ_c`. -/
theorem hasDerivAt_hThetaPair_fst {N : ℕ} (scale : ℝ) {κ : ℝ} (hκ1 : |κ| < 1)
    {θ : Fin N → ℝ} (hθ : ∀ j, Real.sin (θ j) ≠ 0 ∧ Real.cos (θ j) ≠ 0)
    (c a k : Fin N) :
    HasDerivAt (fun s ↦ hThetaPair N scale κ (Function.update θ c s) c a k)
      (hThetaPairDerivFst N scale κ θ c a k) (θ c) := by
  simp only [hThetaPair_apply, hThetaPairDerivFst]
  by_cases h1 : c < a ∧ a = k
  · obtain ⟨hck, rfl⟩ := h1; simp only [hck, and_self, ↓reduceIte]
    have hdF := hasDerivAt_sphereF_of_lt hκ1 hck (hθ c).1
    convert (((hasDerivAt_cot_of_ne (hθ c).1).mul (hdF.mul (hdF.sub_const 1))).const_mul
      (-4 * scale * Real.cot (θ a))) using 1
    · ext s; simp only [Pi.mul_apply, Function.update_self, Function.update_of_ne hck.ne']; ring
    · simp only [Pi.mul_apply, Function.update_eq_self]; ring
  · simp only [h1, ↓reduceIte]; by_cases h2 : a < c ∧ c = k
    · obtain ⟨hac, rfl⟩ := h2; simp only [hac, and_self, ↓reduceIte]
      have hdF := hasDerivAt_sphereF_self hκ1 c (hθ c).1
      convert (((hasDerivAt_cot_of_ne (hθ c).1).mul (hdF.mul (hdF.sub_const 1))).const_mul
        (4 * scale * Real.cot (θ a))) using 1
      · ext s; simp only [Pi.mul_apply, Function.update_self, Function.update_of_ne hac.ne]; ring
      · simp only [Pi.mul_apply, Function.update_eq_self]; ring
    · simp only [h2, ↓reduceIte]; exact hasDerivAt_const _ _

/-- Symbolic polar derivative `∂_{θ_c} hKind(.theta c, ckMu, ckNu)` at `θ`. -/
def hKindDerivFst (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (c : Fin N) :
    SphereCoord N → SphereCoord N → ℝ
  | .theta a, .phi k => hThetaPairDerivFst N scale κ θ c a k
  | .phi k, .theta a => -hThetaPairDerivFst N scale κ θ c a k
  | _, _ => 0

theorem hKindDerivFst_def (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (c : Fin N) :
    hKindDerivFst N scale κ θ c = fun
      | .theta a, .phi k => hThetaPairDerivFst N scale κ θ c a k
      | .phi k, .theta a => -hThetaPairDerivFst N scale κ θ c a k
      | _, _ => 0 := by rfl

theorem hKindDerivFst_apply (N : ℕ) (scale κ : ℝ) (θ : Fin N → ℝ) (c : Fin N)
    (c₁ c₂ : SphereCoord N) :
    hKindDerivFst N scale κ θ c c₁ c₂ = match c₁, c₂ with
      | .theta a, .phi k => hThetaPairDerivFst N scale κ θ c a k
      | .phi k, .theta a => -hThetaPairDerivFst N scale κ θ c a k
      | _, _ => 0 := by rfl

/-- Polar partial derivative `HasDerivAt` of `hKind(.theta c, ckMu, ckNu)` along `θ_c`. -/
theorem hasDerivAt_hKind_fst {N : ℕ} (scale : ℝ) {κ : ℝ} (hκ1 : |κ| < 1)
    {θ : Fin N → ℝ} (hθ : ∀ j, Real.sin (θ j) ≠ 0 ∧ Real.cos (θ j) ≠ 0)
    (c : Fin N) (ckMu ckNu : SphereCoord N) :
    HasDerivAt (fun s ↦ hKind N scale κ (Function.update θ c s) (.theta c) ckMu ckNu)
      (hKindDerivFst N scale κ θ c ckMu ckNu) (θ c) := by
  cases ckMu <;> cases ckNu <;> simp only [hKind_apply, hKindDerivFst_apply]
  · exact hasDerivAt_const _ (0 : ℝ)
  · exact hasDerivAt_hThetaPair_fst scale hκ1 hθ c _ _
  · exact hasDerivAt_const _ (0 : ℝ)
  · convert (hasDerivAt_hThetaPair_fst scale hκ1 hθ c _ _).neg using 1
    ext s; exact hThetaPair_swap N scale κ _ c _ _
  all_goals exact hasDerivAt_const _ (0 : ℝ)

/-- Symbolic coordinate derivative of `uKind` indexed by triples of `SphereCoord N`. -/
def uKindDeriv (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) :
    SphereCoord N → SphereCoord N → SphereCoord N → ℝ
  | .theta a, .theta b, ck => uThetaDeriv N κ θ a b ck
  | _, _, _ => 0

theorem uKindDeriv_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) :
    uKindDeriv N κ θ = fun
      | .theta a, .theta b, ck => uThetaDeriv N κ θ a b ck
      | _, _, _ => 0 := by rfl

theorem uKindDeriv_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (c₁ c₂ c₃ : SphereCoord N) :
    uKindDeriv N κ θ c₁ c₂ c₃ = match c₁, c₂, c₃ with
      | .theta a, .theta b, ck => uThetaDeriv N κ θ a b ck
      | _, _, _ => 0 := by rfl

/-- Symmetry of mixed second logarithmic derivatives `uThetaDeriv` for `a < b`. -/
theorem uThetaDeriv_comm_lt {N : ℕ} (κ : ℝ) (θ : Fin N → ℝ) {a b : Fin N}
    (hlt : a < b) (ck : SphereCoord N) :
    uThetaDeriv N κ θ a b ck = uThetaDeriv N κ θ b a ck := by
  simp only [uThetaDeriv, hlt.ne, hlt.ne', ↓reduceIte]
  cases ck with
  | chi => rfl
  | theta j | phi j =>
    by_cases hjb : j < b
    · simp only [hjb, ↓reduceIte]
      by_cases hja : j < a
      · simp only [hja, ↓reduceIte]
      · simp only [hja, ↓reduceIte]
        by_cases hjeq : j = a
        · subst hjeq; simp only [asymm hlt, ↓reduceIte]
        · simp only [hjeq, ↓reduceIte]
    · have hnja : ¬j < a := fun h ↦ hjb (lt_trans h hlt)
      have hnjeq : j ≠ a := fun h ↦ hjb (h ▸ hlt)
      simp only [hjb, hnja, hnjeq, ↓reduceIte]
      by_cases hjbeq : j = b
      · subst hjbeq; simp only [hlt, ↓reduceIte]; ring
      · simp only [hjbeq, ↓reduceIte]; ring

/-- Symmetry of mixed second logarithmic derivatives `uThetaDeriv` for `a ≠ b`. -/
theorem uThetaDeriv_comm_of_ne {N : ℕ} (κ : ℝ) (θ : Fin N → ℝ) {a b : Fin N}
    (hab : a ≠ b) (ck : SphereCoord N) :
    uThetaDeriv N κ θ a b ck = uThetaDeriv N κ θ b a ck := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact uThetaDeriv_comm_lt κ θ hlt ck
  · exact (uThetaDeriv_comm_lt κ θ hgt ck).symm

/-- `HasDerivAt` formula for `diagLogHalf (cfg.realD scale κ t) beta rho` on `cfg.regSet`. -/
theorem SphereChart.hasDerivAt_diagLogHalf (cfg : SphereChart) {scale : ℝ}
    (hscale : scale ≠ 0) {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet) (alpha beta rho : Fin cfg.n) :
    HasDerivAt (fun s ↦ diagLogHalf (cfg.realD scale κ t) beta rho (Function.update x alpha s))
      (uKindDeriv cfg.N (κ t) (cfg.angles x) (cfg.kind alpha) (cfg.kind beta) (cfg.kind rho))
      (x alpha) := by
  let f : (Fin cfg.n → ℝ) → ℝ := diagLogHalf (cfg.realD scale κ t) beta rho
  cases hb : cfg.kind beta with
  | theta b =>
    have hf : ∀ y ∈ cfg.regSet, f y = uThetaKind cfg.N (κ t) (cfg.angles y) b (cfg.kind rho) :=
      fun y hy ↦ by
        dsimp only [f]
        rw [cfg.diagLogHalf_eq_uKind hscale hκ0 hκ1 hy beta rho, hb, uKind_apply]
    have hd := cfg.hasDerivAt_regSet (f := f) hx
      (fun θ' ↦ uThetaKind cfg.N (κ t) θ' b (cfg.kind rho)) hf alpha
      (fun a ↦ uThetaDeriv cfg.N (κ t) (cfg.angles x) a b (cfg.kind rho))
      (fun a _ ↦ hasDerivAt_uThetaKind hκ1 ((cfg.mem_regSet_iff x).mp hx) a b (cfg.kind rho))
    convert hd using 1
    cases cfg.kind alpha <;> simp [uKindDeriv]
  | phi _ | chi =>
    have hf : ∀ y ∈ cfg.regSet, f y = 0 := fun y hy ↦ by
      dsimp only [f]
      rw [cfg.diagLogHalf_eq_uKind hscale hκ0 hκ1 hy beta rho, hb, uKind_apply]
    have hd := cfg.hasDerivAt_regSet (f := f) hx (fun _ ↦ (0 : ℝ)) hf alpha (fun _ ↦ 0)
      (fun _ _ ↦ hasDerivAt_const _ 0)
    cases hka : cfg.kind alpha <;> simpa [uKindDeriv, hka, hb] using hd

/-- Coordinate differentiability of `cfg.realD scale κ t · j` on `cfg.regSet`. -/
theorem SphereChart.hasDerivAt_realD_regSet (cfg : SphereChart) (scale : ℝ)
    {κ : ℝ → ℝ} {t : ℝ} (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1) {x : Fin cfg.n → ℝ}
    (hx : x ∈ cfg.regSet) (alpha j : Fin cfg.n) :
    DifferentiableAt ℝ (fun s ↦ cfg.realD scale κ t (Function.update x alpha s) j) (x alpha) :=
  (cfg.hasDerivAt_regSet (f := fun y ↦ cfg.realD scale κ t y j) hx
    (fun θ' ↦ dKind cfg.N scale (κ t) θ' (cfg.kind j))
    (fun y _ ↦ cfg.realD_apply scale κ t y j) alpha
    (fun a ↦ 2 * dKind cfg.N scale (κ t) (cfg.angles x) (cfg.kind j) *
      uThetaKind cfg.N (κ t) (cfg.angles x) a (cfg.kind j))
    (fun a _ ↦ hasDerivAt_dKind scale hκ0 hκ1 ((cfg.mem_regSet_iff x).mp hx) a
      (cfg.kind j))).differentiableAt

/-- `HasDerivAt` formula for `hForm (cfg.realB scale κ) t · lam mu nu` along coordinate `lam`. -/
theorem SphereChart.hasDerivAt_hForm_regSet (cfg : SphereChart) (scale : ℝ)
    {κ : ℝ → ℝ} {t : ℝ} (hκ1 : |κ t| < 1) {x : Fin cfg.n → ℝ} (hx : x ∈ cfg.regSet)
    (lam mu nu : Fin cfg.n) :
    HasDerivAt (fun s ↦ hForm (cfg.realB scale κ) t (Function.update x lam s) lam mu nu)
      (match cfg.kind lam with
        | .theta c => hKindDerivFst cfg.N scale (κ t) (cfg.angles x) c (cfg.kind mu) (cfg.kind nu)
        | _ => 0) (x lam) := by
  let f : (Fin cfg.n → ℝ) → ℝ := fun y ↦ hForm (cfg.realB scale κ) t y lam mu nu
  have heq : ∀ y ∈ cfg.regSet, f y =
      hKind cfg.N scale (κ t) (cfg.angles y) (cfg.kind lam) (cfg.kind mu) (cfg.kind nu) :=
    fun y hy ↦ cfg.hForm_eq_hKind scale hκ1 hy lam mu nu
  cases hl : cfg.kind lam with
  | theta c =>
    simpa [hl] using cfg.hasDerivAt_regSet (f := f) hx
      (fun θ' ↦ hKind cfg.N scale (κ t) θ' (.theta c) (cfg.kind mu) (cfg.kind nu))
      (fun y hy ↦ by rw [heq y hy, hl]) lam
      (fun a ↦ hKindDerivFst cfg.N scale (κ t) (cfg.angles x) a (cfg.kind mu) (cfg.kind nu))
      (fun a ha ↦ by
        obtain rfl := SphereCoord.theta.inj (hl.symm.trans ha)
        exact hasDerivAt_hKind_fst scale hκ1 ((cfg.mem_regSet_iff x).mp hx) c
          (cfg.kind mu) (cfg.kind nu))
  | phi _ | chi =>
    have hnon : ∀ a, cfg.kind lam ≠ .theta a := fun a h ↦ by rw [hl] at h; nomatch h
    simpa [hl] using cfg.hasDerivAt_regSet (f := f) hx
      (fun θ' ↦ hKind cfg.N scale (κ t) θ' (cfg.kind lam) (cfg.kind mu) (cfg.kind nu))
      heq lam (fun _ ↦ 0) (fun a ha ↦ False.elim (hnon a ha))

end Papers.arxiv_2505_22589
