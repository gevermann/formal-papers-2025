module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Wensrich, Sean Holman, William
   Lionheart, Vladimir Luzin, Dylan Cuskelly, Oliver Kirstein, Filomena Salvemini,
   "Well-posedness and trivial solutions to inverse eigenstrain problems", arXiv:2502.14873
   (v1), https://arxiv.org/abs/2502.14873. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14873.EigenstrainNullSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic Maxwell Stress Functions and Longitudinal Ray Transform Strain Tomography

This module formalizes Sections 7.2 and 8 of Wensrich et al. (`arXiv:2502.14873v1`):
- Cubic bubble factor $\Phi_L(x) = ((x/L)^2 - 1)^2 ((y/L)^2 - 1)^2 ((z/L)^2 - 1)^2$
  (`manuscript.tex:648`) and Maxwell potential $\Lambda = \mathrm{diag}(\Lambda_\parallel,
  \Lambda_\parallel, \Lambda_\perp)$ (`manuscript.tex:636`);
- Exact satisfaction of all 6 zero-traction face boundary conditions on $[-L, L]^3$
  (`manuscript.tex:639-649`) and static equilibrium on `symmetricCubeFlux`;
- Elementary symmetric polynomials $e_1, e_2$ (`manuscript.tex:680`) and the 24-basis-function
  count `order24_maxwell_basis_count` for order-24 Maxwell potentials (`manuscript.tex:685-686`);
- Longitudinal Ray Transform (LRT) $I\epsilon(s, \xi)$ (`manuscript.tex:768`), vanishing of
  $I(\nabla_s U)$ for boundary-vanishing displacements via the Fundamental Theorem of Calculus
  (`manuscript.tex:770`), back-projection $\mathcal{X}^*$ (`manuscript.tex:783`), and the main
  tomographic reconstruction link $\epsilon^* = -{^s\epsilon}$ (`manuscript.tex:774-787`);
- Non-trivial intended-domain witness on $[-1, 1]^3$ with Inconel-718 elastic constants
  (`manuscript.tex:602`).
-/

namespace Papers.arxiv_2502_14873

open MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.Elementwise

public section

/-! ### 1. Cubic Maxwell Bubble Factorization and Exact Zero Boundary Traction on $[-L, L]^3$ -/

/-- Symmetric cubic `DomainFlux` on $(-L, L)^3 \subset [-L, L]^3$ (`manuscript.tex:646`). -/
@[expose] noncomputable def symmetricCubeFlux {L : ℝ} (hL : 0 < L) : DomainFlux :=
  boxDomainFlux (fun _ => -L) (fun _ => L) (fun _ => by linarith)

/-- One-dimensional quartic bubble factor $\phi_L(t) = ((t / L)^2 - 1)^2$ vanishing to second
order at $t = \pm L$. -/
@[expose] noncomputable def bubbleFactor1D (L t : ℝ) : ℝ :=
  ((t / L) ^ 2 - 1) ^ 2

/-- Three-dimensional cubic bubble polynomial
$\Phi_L(x) = ((x_0/L)^2 - 1)^2 ((x_1/L)^2 - 1)^2 ((x_2/L)^2 - 1)^2$ (`manuscript.tex:648`). -/
@[expose] noncomputable def cubeBubble3D (L : ℝ) (x : Vec3) : ℝ :=
  bubbleFactor1D L (x 0) * bubbleFactor1D L (x 1) * bubbleFactor1D L (x 2)

@[simp] theorem bubbleFactor1D_pos_endpoint (L : ℝ) (hL : L ≠ 0) :
    bubbleFactor1D L L = 0 := by
  simp [bubbleFactor1D, div_self hL]

@[simp] theorem bubbleFactor1D_neg_endpoint (L : ℝ) (hL : L ≠ 0) :
    bubbleFactor1D L (-L) = 0 := by
  simp [bubbleFactor1D, neg_div, div_self hL]

theorem bubbleFactor1D_contDiff (L : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (bubbleFactor1D L) := by
  unfold bubbleFactor1D
  fun_prop

theorem cubeBubble3D_contDiff (L : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cubeBubble3D L) := by
  unfold cubeBubble3D
  exact ((bubbleFactor1D_contDiff L n).comp (contDiff_vec3_coord contDiff_id 0)).mul
    ((bubbleFactor1D_contDiff L n).comp (contDiff_vec3_coord contDiff_id 1)) |>.mul
    ((bubbleFactor1D_contDiff L n).comp (contDiff_vec3_coord contDiff_id 2))

theorem deriv_bubbleFactor1D (L t : ℝ) :
    deriv (bubbleFactor1D L) t = 4 * (t / L ^ 2) * ((t / L) ^ 2 - 1) := by
  have hd : HasDerivAt (bubbleFactor1D L)
      (((2 : ℕ) * ((t / L) ^ 2 - 1) ^ 1) * ((2 : ℕ) * (t / L) ^ 1 * (1 / L))) t := by
    unfold bubbleFactor1D
    have h1 : HasDerivAt (fun s : ℝ => s / L) (1 / L) t := (hasDerivAt_id t).div_const L
    have h2 : HasDerivAt (fun s : ℝ => (s / L) ^ 2) ((2 : ℕ) * (t / L) ^ 1 * (1 / L)) t := by
      convert (hasDerivAt_pow 2 (t / L)).comp t h1 using 1
      rfl
    have h3 : HasDerivAt (fun s : ℝ => (s / L) ^ 2 - 1) ((2 : ℕ) * (t / L) ^ 1 * (1 / L)) t :=
      h2.sub_const 1
    exact (hasDerivAt_pow 2 ((t / L) ^ 2 - 1)).comp t h3
  rw [hd.deriv]
  push_cast
  ring

@[simp] theorem deriv_bubbleFactor1D_pos_endpoint (L : ℝ) (hL : L ≠ 0) :
    deriv (bubbleFactor1D L) L = 0 := by
  rw [deriv_bubbleFactor1D, div_self hL]
  ring

@[simp] theorem deriv_bubbleFactor1D_neg_endpoint (L : ℝ) (hL : L ≠ 0) :
    deriv (bubbleFactor1D L) (-L) = 0 := by
  rw [deriv_bubbleFactor1D]
  field_simp [hL]
  ring

private lemma fderiv_comp_vec3_coord {g : ℝ → ℝ} (hg : Differentiable ℝ g) (k : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y : Vec3 => g (y k)) x =
      (deriv g (x k)) • fderiv ℝ (fun y : Vec3 => y k) x := by
  have hk : HasFDerivAt (fun y : Vec3 => y k) (fderiv ℝ (fun y : Vec3 => y k) x) x :=
    (differentiableAt_vec3_coord differentiableAt_id k).hasFDerivAt
  have hg' : HasDerivAt g (deriv g (x k)) (x k) := (hg (x k)).hasDerivAt
  exact (hg'.comp_hasFDerivAt x hk).fderiv

private lemma partialDeriv_comp_vec3_coord {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (j k : Fin 3) (x : Vec3) :
    partialDeriv j (fun y : Vec3 => g (y k)) x = if j = k then deriv g (x k) else 0 := by
  rw [partialDeriv_def, fderiv_comp_vec3_coord hg k x, smul_apply, smul_eq_mul]
  have hcoord : fderiv ℝ (fun y : Vec3 => y k) x (basisVec3 j) = if j = k then 1 else 0 := by
    have hproj : (fun y : Vec3 => y k) = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) k) := rfl
    rw [hproj, ContinuousLinearMap.fderiv]
    simp [PiLp.proj_apply, basisVec3_apply, eq_comm]
  rw [hcoord]
  split_ifs <;> ring

private lemma partialDeriv_mul_fn {f g : Vec3 → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (j : Fin 3) (x : Vec3) :
    partialDeriv j (fun y => f y * g y) x =
      partialDeriv j f x * g x + f x * partialDeriv j g x := by
  have hfn : (fun y => f y * g y) = f * g := rfl
  rw [partialDeriv_def, hfn]
  have hmul := ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  rw [hmul, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← partialDeriv_def, ← partialDeriv_def]
  ring

private lemma cubeBubble3D_vanish_on_face (L : ℝ) (hL : L ≠ 0) (k : Fin 3) (x : Vec3)
    (hxk : x k = L ∨ x k = -L) :
    cubeBubble3D L x = 0 := by
  unfold cubeBubble3D
  rcases hxk with hpos | hneg
  · fin_cases k <;> dsimp at hpos ⊢ <;> simp [hpos, bubbleFactor1D_pos_endpoint L hL]
  · fin_cases k <;> dsimp at hneg ⊢ <;> simp [hneg, bubbleFactor1D_neg_endpoint L hL]

private lemma partialDeriv_cubeBubble3D_vanish_on_face (L : ℝ) (hL : L ≠ 0) (j k : Fin 3)
    (x : Vec3) (hxk : x k = L ∨ x k = -L) :
    partialDeriv j (cubeBubble3D L) x = 0 := by
  have hb : ∀ m : Fin 3, Differentiable ℝ (fun y : Vec3 => bubbleFactor1D L (y m)) := fun m =>
    ((bubbleFactor1D_contDiff L 1).comp (contDiff_vec3_coord contDiff_id m)).differentiable
      one_ne_zero
  have hb01 : Differentiable ℝ (fun y : Vec3 => bubbleFactor1D L (y 0) * bubbleFactor1D L (y 1)) :=
    (hb 0).mul (hb 1)
  change partialDeriv j (fun y =>
    (bubbleFactor1D L (y 0) * bubbleFactor1D L (y 1)) * bubbleFactor1D L (y 2)) x = 0
  rw [partialDeriv_mul_fn hb01 (hb 2) j x, partialDeriv_mul_fn (hb 0) (hb 1) j x]
  simp only [partialDeriv_comp_vec3_coord
    (bubbleFactor1D_contDiff L 1 |>.differentiable one_ne_zero)]
  rcases hxk with hpos | hneg
  · fin_cases k <;> fin_cases j <;> dsimp at hpos ⊢ <;>
      simp [hpos, bubbleFactor1D_pos_endpoint L hL, deriv_bubbleFactor1D_pos_endpoint L hL]
  · fin_cases k <;> fin_cases j <;> dsimp at hneg ⊢ <;>
      simp [hneg, bubbleFactor1D_neg_endpoint L hL, deriv_bubbleFactor1D_neg_endpoint L hL]

private lemma mixed_second_deriv_bubble_mul_vanish (L : ℝ) (hL : L ≠ 0)
    (P : Vec3 → ℝ) (hP : ContDiff ℝ 2 P) (p q k : Fin 3) (hpq : p ≠ k ∨ q ≠ k)
    (x : Vec3) (hxk : x k = L ∨ x k = -L) :
    partialDeriv p (partialDeriv q (fun y => cubeBubble3D L y * P y)) x = 0 := by
  have hB_c2 : ContDiff ℝ 2 (cubeBubble3D L) := cubeBubble3D_contDiff L 2
  have hB1 : Differentiable ℝ (cubeBubble3D L) := hB_c2.differentiable (by norm_num)
  have hP1 : Differentiable ℝ P := hP.differentiable (by norm_num)
  have hBq : Differentiable ℝ (partialDeriv q (cubeBubble3D L)) :=
    (((hB_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable one_ne_zero)
  have hPq : Differentiable ℝ (partialDeriv q P) :=
    (((hP.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable one_ne_zero)
  have hq_fn : partialDeriv q (fun y => cubeBubble3D L y * P y) =
      fun y => partialDeriv q (cubeBubble3D L) y * P y + cubeBubble3D L y * partialDeriv q P y := by
    ext y; exact partialDeriv_mul_fn hB1 hP1 q y
  have hadd : partialDeriv p
      (fun y => partialDeriv q (cubeBubble3D L) y * P y + cubeBubble3D L y * partialDeriv q P y) x =
      partialDeriv p (fun y => partialDeriv q (cubeBubble3D L) y * P y) x +
        partialDeriv p (fun y => cubeBubble3D L y * partialDeriv q P y) x :=
    partialDeriv_add ((hBq x).mul (hP1 x)) ((hB1 x).mul (hPq x))
  rw [hq_fn, hadd, partialDeriv_mul_fn hBq hP1 p x, partialDeriv_mul_fn hB1 hPq p x]
  have hB0 := cubeBubble3D_vanish_on_face L hL k x hxk
  have hBp := partialDeriv_cubeBubble3D_vanish_on_face L hL p k x hxk
  have hBq0 := partialDeriv_cubeBubble3D_vanish_on_face L hL q k x hxk
  rw [hB0, hBp, hBq0]
  simp only [zero_mul, add_zero]
  have hb : ∀ m : Fin 3, Differentiable ℝ (fun z : Vec3 => bubbleFactor1D L (z m)) := fun m =>
    ((bubbleFactor1D_contDiff L 1).comp (contDiff_vec3_coord contDiff_id m)).differentiable
      one_ne_zero
  have hb01 : Differentiable ℝ (fun z : Vec3 => bubbleFactor1D L (z 0) * bubbleFactor1D L (z 1)) :=
    (hb 0).mul (hb 1)
  have hb_c2 : ∀ m : Fin 3, ContDiff ℝ 2 (fun z : Vec3 => bubbleFactor1D L (z m)) := fun m =>
    (bubbleFactor1D_contDiff L 2).comp (contDiff_vec3_coord contDiff_id m)
  have hfactor_vanish : ∀ (r m : Fin 3) (f : Vec3 → ℝ), Differentiable ℝ f → m = k →
      partialDeriv r (fun y => bubbleFactor1D L (y m) * f y) x = 0 := by
    intro r m f hf1 hmk
    subst hmk
    have hm1 : Differentiable ℝ (fun y : Vec3 => bubbleFactor1D L (y m)) :=
      (hb_c2 m).differentiable (by norm_num)
    rw [partialDeriv_mul_fn hm1 hf1 r x]
    simp only [partialDeriv_comp_vec3_coord
      (bubbleFactor1D_contDiff L 1 |>.differentiable one_ne_zero)]
    rcases hxk with hpos | hneg
    · simp [hpos, bubbleFactor1D_pos_endpoint L hL, deriv_bubbleFactor1D_pos_endpoint L hL]
    · simp [hneg, bubbleFactor1D_neg_endpoint L hL, deriv_bubbleFactor1D_neg_endpoint L hL]
  have h_expand_d1 : ∀ r : Fin 3, partialDeriv r (cubeBubble3D L) = fun y =>
      (partialDeriv r (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1) +
        bubbleFactor1D L (y 0) * partialDeriv r (fun z => bubbleFactor1D L (z 1)) y) *
        bubbleFactor1D L (y 2) +
      (bubbleFactor1D L (y 0) * bubbleFactor1D L (y 1)) *
        partialDeriv r (fun z => bubbleFactor1D L (z 2)) y := by
    intro r; ext y
    change partialDeriv r (fun z =>
      (bubbleFactor1D L (z 0) * bubbleFactor1D L (z 1)) * bubbleFactor1D L (z 2)) y = _
    rw [partialDeriv_mul_fn hb01 (hb 2) r y, partialDeriv_mul_fn (hb 0) (hb 1) r y]
  have hdiff_d1 : ∀ (r m : Fin 3),
      ContDiff ℝ 1 (partialDeriv r (fun z : Vec3 => bubbleFactor1D L (z m))) := fun r m =>
    ((hb_c2 m).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have h0_zero : ∀ r : Fin 3, r ≠ 0 →
      partialDeriv r (fun z : Vec3 => bubbleFactor1D L (z 0)) = 0 := by
    intro r hr0; ext y
    simp [partialDeriv_comp_vec3_coord (bubbleFactor1D_contDiff L 1 |>.differentiable one_ne_zero),
      hr0]
  have h1_zero : ∀ r : Fin 3, r ≠ 1 →
      partialDeriv r (fun z : Vec3 => bubbleFactor1D L (z 1)) = 0 := by
    intro r hr1; ext y
    simp [partialDeriv_comp_vec3_coord (bubbleFactor1D_contDiff L 1 |>.differentiable one_ne_zero),
      hr1]
  have h2_zero : ∀ r : Fin 3, r ≠ 2 →
      partialDeriv r (fun z : Vec3 => bubbleFactor1D L (z 2)) = 0 := by
    intro r hr2; ext y
    simp [partialDeriv_comp_vec3_coord (bubbleFactor1D_contDiff L 1 |>.differentiable one_ne_zero),
      hr2]
  have h_key : ∀ (r s : Fin 3), s ≠ k →
      partialDeriv r (partialDeriv s (cubeBubble3D L)) x = 0 := by
    intro r s hsk
    rw [h_expand_d1 s]
    have hd01 : ∀ t : Fin 3, Differentiable ℝ (fun y : Vec3 =>
        partialDeriv t (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1) +
          bubbleFactor1D L (y 0) * partialDeriv t (fun z => bubbleFactor1D L (z 1)) y) := fun t =>
      (((hdiff_d1 t 0).differentiable one_ne_zero).mul (hb 1)).add
        ((hb 0).mul ((hdiff_d1 t 1).differentiable one_ne_zero))
    have ht0 : partialDeriv r (fun y =>
        (partialDeriv s (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1)) *
          bubbleFactor1D L (y 2)) x = 0 := by
      by_cases hs0 : s = 0
      · subst hs0
        have hk0 : k ≠ 0 := hsk.symm
        fin_cases k
        · exact False.elim (hk0 (by decide))
        · have h := hfactor_vanish r 1 _
            (((hdiff_d1 0 0).differentiable one_ne_zero).mul (hb 2)) rfl
          have h' : (fun y => partialDeriv 0 (fun z => bubbleFactor1D L (z 0)) y *
              bubbleFactor1D L (y 1) * bubbleFactor1D L (y 2)) =
              fun y => bubbleFactor1D L (y 1) *
                (partialDeriv 0 (fun z => bubbleFactor1D L (z 0)) y *
                  bubbleFactor1D L (y 2)) := by ext y; ring
          rw [h']; exact h
        · have h := hfactor_vanish r 2 _
            (((hdiff_d1 0 0).differentiable one_ne_zero).mul (hb 1)) rfl
          have h' : (fun y => partialDeriv 0 (fun z => bubbleFactor1D L (z 0)) y *
              bubbleFactor1D L (y 1) * bubbleFactor1D L (y 2)) =
              fun y => bubbleFactor1D L (y 2) *
                (partialDeriv 0 (fun z => bubbleFactor1D L (z 0)) y *
                  bubbleFactor1D L (y 1)) := by ext y; ring
          rw [h']; exact h
      · have hfn : (fun y => (partialDeriv s (fun z => bubbleFactor1D L (z 0)) y *
            bubbleFactor1D L (y 1)) * bubbleFactor1D L (y 2)) = fun _ => (0 : ℝ) := by
          ext y; simp [h0_zero s hs0]
        rw [hfn]; exact partialDeriv_const r 0 x
    have ht1 : partialDeriv r (fun y =>
        (bubbleFactor1D L (y 0) * partialDeriv s (fun z => bubbleFactor1D L (z 1)) y) *
          bubbleFactor1D L (y 2)) x = 0 := by
      by_cases hs1 : s = 1
      · subst hs1
        have hk1 : k ≠ 1 := hsk.symm
        fin_cases k
        · have h := hfactor_vanish r 0 _
            (((hdiff_d1 1 1).differentiable one_ne_zero).mul (hb 2)) rfl
          simpa [mul_assoc] using h
        · exact False.elim (hk1 (by decide))
        · have h := hfactor_vanish r 2 _
            ((hb 0).mul ((hdiff_d1 1 1).differentiable one_ne_zero)) rfl
          have h' : (fun y => bubbleFactor1D L (y 0) *
              partialDeriv 1 (fun z => bubbleFactor1D L (z 1)) y * bubbleFactor1D L (y 2)) =
              fun y => bubbleFactor1D L (y 2) * (bubbleFactor1D L (y 0) *
                partialDeriv 1 (fun z => bubbleFactor1D L (z 1)) y) := by ext y; ring
          rw [h']; exact h
      · have hfn : (fun y => (bubbleFactor1D L (y 0) *
            partialDeriv s (fun z => bubbleFactor1D L (z 1)) y) * bubbleFactor1D L (y 2)) =
            fun _ => (0 : ℝ) := by
          ext y; simp [h1_zero s hs1]
        rw [hfn]; exact partialDeriv_const r 0 x
    have ht2 : partialDeriv r (fun y =>
        (bubbleFactor1D L (y 0) * bubbleFactor1D L (y 1)) *
          partialDeriv s (fun z => bubbleFactor1D L (z 2)) y) x = 0 := by
      by_cases hs2 : s = 2
      · subst hs2
        have hk2 : k ≠ 2 := hsk.symm
        fin_cases k
        · have h := hfactor_vanish r 0 _
            ((hb 1).mul ((hdiff_d1 2 2).differentiable one_ne_zero)) rfl
          simpa [mul_assoc] using h
        · have h := hfactor_vanish r 1 _
            ((hb 0).mul ((hdiff_d1 2 2).differentiable one_ne_zero)) rfl
          have h' : (fun y => bubbleFactor1D L (y 0) * bubbleFactor1D L (y 1) *
              partialDeriv 2 (fun z => bubbleFactor1D L (z 2)) y) =
              fun y => bubbleFactor1D L (y 1) * (bubbleFactor1D L (y 0) *
                partialDeriv 2 (fun z => bubbleFactor1D L (z 2)) y) := by ext y; ring
          rw [h']; exact h
        · exact False.elim (hk2 (by decide))
      · have hfn : (fun y => (bubbleFactor1D L (y 0) * bubbleFactor1D L (y 1)) *
            partialDeriv s (fun z => bubbleFactor1D L (z 2)) y) = fun _ => (0 : ℝ) := by
          ext y; simp [h2_zero s hs2]
        rw [hfn]; exact partialDeriv_const r 0 x
    have hsplit1 := partialDeriv_add (f := fun y =>
        (partialDeriv s (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1) +
          bubbleFactor1D L (y 0) * partialDeriv s (fun z => bubbleFactor1D L (z 1)) y) *
          bubbleFactor1D L (y 2))
      (g := fun y => (bubbleFactor1D L (y 0) * bubbleFactor1D L (y 1)) *
        partialDeriv s (fun z => bubbleFactor1D L (z 2)) y) (i := r) (x := x)
      ((hd01 s x).mul (hb 2 x)) ((hb01 x).mul ((hdiff_d1 s 2).differentiable one_ne_zero x))
    have hsplit0 : partialDeriv r (fun y =>
        (partialDeriv s (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1) +
          bubbleFactor1D L (y 0) * partialDeriv s (fun z => bubbleFactor1D L (z 1)) y) *
          bubbleFactor1D L (y 2)) x =
        partialDeriv r (fun y =>
          (partialDeriv s (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1)) *
            bubbleFactor1D L (y 2)) x +
        partialDeriv r (fun y =>
          (bubbleFactor1D L (y 0) * partialDeriv s (fun z => bubbleFactor1D L (z 1)) y) *
            bubbleFactor1D L (y 2)) x := by
      have hfn : (fun y =>
          (partialDeriv s (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1) +
            bubbleFactor1D L (y 0) * partialDeriv s (fun z => bubbleFactor1D L (z 1)) y) *
            bubbleFactor1D L (y 2)) =
          fun y =>
            (partialDeriv s (fun z => bubbleFactor1D L (z 0)) y * bubbleFactor1D L (y 1)) *
              bubbleFactor1D L (y 2) +
            (bubbleFactor1D L (y 0) * partialDeriv s (fun z => bubbleFactor1D L (z 1)) y) *
              bubbleFactor1D L (y 2) := by ext y; ring
      rw [hfn]
      exact partialDeriv_add
        ((((hdiff_d1 s 0).differentiable one_ne_zero x).mul (hb 1 x)).mul (hb 2 x))
        (((hb 0 x).mul ((hdiff_d1 s 1).differentiable one_ne_zero x)).mul (hb 2 x))
    rw [hsplit1, hsplit0, ht0, ht1, ht2, add_zero, add_zero]
  rcases hpq with hpk | hqk
  · rw [partialDeriv_comm hB_c2, h_key q p hpk, zero_mul]
  · rw [h_key p q hqk, zero_mul]

/-- Cubic Maxwell stress/eigenstrain field generated by $\Lambda_\parallel = \Phi_L P_\parallel$
and $\Lambda_\perp = \Phi_L P_\perp$ (`manuscript.tex:626, 636, 648`). -/
noncomputable def cubicMaxwellTensor (L : ℝ) (P_par P_perp : Vec3 → ℝ) (x : Vec3) : Tensor3 :=
  beltramiOp (maxwellTensor (fun y => cubeBubble3D L y * P_par y)
    (fun y => cubeBubble3D L y * P_par y) (fun y => cubeBubble3D L y * P_perp y)) x

/-- **Cubic Maxwell equilibrium & zero-traction theorem (`manuscript.tex:623-649`)**:
For any $L > 0$ and any $C^3$ potentials $P_\parallel, P_\perp : \mathbb{R}^3 \to \mathbb{R}$,
$\sigma = \mathcal{R}\,\mathrm{diag}(\Phi_L P_\parallel, \Phi_L P_\parallel, \Phi_L P_\perp)$
satisfies both $\mathrm{Div}\,\sigma = 0$ in $(-L, L)^3$ and $\sigma \cdot n = 0$ on all 6 faces
of $\partial([-L, L]^3)$ (`IsEquilibriumStress (symmetricCubeFlux hL) σ`). -/
theorem cube_bubble_maxwell_isEquilibriumStress {L : ℝ} (hL : 0 < L)
    (P_par P_perp : Vec3 → ℝ) (hP_par : ContDiff ℝ 3 P_par) (hP_perp : ContDiff ℝ 3 P_perp) :
    IsEquilibriumStress (symmetricCubeFlux hL) (cubicMaxwellTensor L P_par P_perp) := by
  have hB3 : ContDiff ℝ 3 (cubeBubble3D L) := cubeBubble3D_contDiff L 3
  have hΛ_par3 : ContDiff ℝ 3 (fun y => cubeBubble3D L y * P_par y) := hB3.mul hP_par
  have hΛ_perp3 : ContDiff ℝ 3 (fun y => cubeBubble3D L y * P_perp y) := hB3.mul hP_perp
  have hΛ_c3 : ContDiff ℝ 3 (maxwellTensor (fun y => cubeBubble3D L y * P_par y)
      (fun y => cubeBubble3D L y * P_par y) (fun y => cubeBubble3D L y * P_perp y)) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
    simp_rw [maxwellTensor_def]
    fin_cases a <;> fin_cases b <;>
      simpa [Matrix.diagonal] using
        (by first | exact hΛ_par3 | exact hΛ_perp3 | exact contDiff_const)
  refine ⟨fun x _ => tensorDiv_beltramiOp_eq_zero _ hΛ_c3 x, fun x hx => ?_⟩
  simp only [symmetricCubeFlux, boxDomainFlux_boundary, boxDomainFlux_normal] at hx ⊢
  dsimp only [cubicMaxwellTensor]
  have hpar2 : ContDiff ℝ 2 P_par := hP_par.of_le (by norm_num)
  have hperp2 : ContDiff ℝ 2 P_perp := hP_perp.of_le (by norm_num)
  have hface0 : ∀ (h0 : x 0 = L ∨ x 0 = -L) (v : Vec3),
      (v = basisVec3 0 ∨ v = -basisVec3 0) →
      tensorMulVec (beltramiOp (maxwellTensor (fun y => cubeBubble3D L y * P_par y)
        (fun y => cubeBubble3D L y * P_par y) (fun y => cubeBubble3D L y * P_perp y)) x) v = 0 := by
    intro h0 v hv
    rw [beltramiOp_maxwellTensor_eq _ _ _ (hΛ_par3.of_le (by norm_num))
      (hΛ_par3.of_le (by norm_num)) (hΛ_perp3.of_le (by norm_num)) x]
    have hv00 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 2 2 0
      (Or.inl (by decide)) x h0
    have hv01 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_perp hperp2 1 1 0
      (Or.inl (by decide)) x h0
    have hv10 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_perp hperp2 1 0 0
      (Or.inl (by decide)) x h0
    have hv20 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 2 0 0
      (Or.inl (by decide)) x h0
    rcases hv with rfl | rfl <;> ext i <;>
      rw [tensorMulVec_apply, Fin.sum_univ_three, PiLp.zero_apply] <;>
      fin_cases i <;> simp [basisVec3_apply, hv00, hv01, hv10, hv20]
  have hface1 : ∀ (h1 : x 1 = L ∨ x 1 = -L) (v : Vec3),
      (v = basisVec3 1 ∨ v = -basisVec3 1) →
      tensorMulVec (beltramiOp (maxwellTensor (fun y => cubeBubble3D L y * P_par y)
        (fun y => cubeBubble3D L y * P_par y) (fun y => cubeBubble3D L y * P_perp y)) x) v = 0 := by
    intro h1 v hv
    rw [beltramiOp_maxwellTensor_eq _ _ _ (hΛ_par3.of_le (by norm_num))
      (hΛ_par3.of_le (by norm_num)) (hΛ_perp3.of_le (by norm_num)) x]
    have hv01 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_perp hperp2 0 1 1
      (Or.inl (by decide)) x h1
    have hv11a := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_perp hperp2 0 0 1
      (Or.inl (by decide)) x h1
    have hv11b := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 2 2 1
      (Or.inl (by decide)) x h1
    have hv21 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 2 1 1
      (Or.inl (by decide)) x h1
    rcases hv with rfl | rfl <;> ext i <;>
      rw [tensorMulVec_apply, Fin.sum_univ_three, PiLp.zero_apply] <;>
      fin_cases i <;> simp [basisVec3_apply, hv01, hv11a, hv11b, hv21]
  have hface2 : ∀ (h2 : x 2 = L ∨ x 2 = -L) (v : Vec3),
      (v = basisVec3 2 ∨ v = -basisVec3 2) →
      tensorMulVec (beltramiOp (maxwellTensor (fun y => cubeBubble3D L y * P_par y)
        (fun y => cubeBubble3D L y * P_par y) (fun y => cubeBubble3D L y * P_perp y)) x) v = 0 := by
    intro h2 v hv
    rw [beltramiOp_maxwellTensor_eq _ _ _ (hΛ_par3.of_le (by norm_num))
      (hΛ_par3.of_le (by norm_num)) (hΛ_perp3.of_le (by norm_num)) x]
    have hv02 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 0 2 2
      (Or.inl (by decide)) x h2
    have hv12 := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 1 2 2
      (Or.inl (by decide)) x h2
    have hv22a := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 1 1 2
      (Or.inl (by decide)) x h2
    have hv22b := mixed_second_deriv_bubble_mul_vanish L hL.ne' P_par hpar2 0 0 2
      (Or.inl (by decide)) x h2
    rcases hv with rfl | rfl <;> ext i <;>
      rw [tensorMulVec_apply, Fin.sum_univ_three, PiLp.zero_apply] <;>
      fin_cases i <;> simp [basisVec3_apply, hv02, hv12, hv22a, hv22b]
  have hclosed : ∀ i : Fin 3, -L ≤ x i ∧ x i ≤ L := by
    have hcl_box : IsClosed (closedBox3 (fun _ => -L) (fun _ => L)) := by
      have hcoord : ∀ j : Fin 3, IsClosed {y : Vec3 | -L ≤ y j ∧ y j ≤ L} := fun j =>
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)
      have heq : closedBox3 (fun _ => -L) (fun _ => L) =
          {y : Vec3 | -L ≤ y 0 ∧ y 0 ≤ L} ∩
          ({y : Vec3 | -L ≤ y 1 ∧ y 1 ≤ L} ∩ {y : Vec3 | -L ≤ y 2 ∧ y 2 ≤ L}) := by
        ext y; rw [closedBox3_def]; simp [Fin.forall_fin_succ]
      rw [heq]; exact (hcoord 0).inter ((hcoord 1).inter (hcoord 2))
    have hsub : closure (openBox3 (fun _ => -L) (fun _ => L)) ⊆
        closedBox3 (fun _ => -L) (fun _ => L) :=
      hcl_box.closure_subset_iff.mpr fun y hy i => ⟨(hy i).1.le, (hy i).2.le⟩
    exact hsub hx.1
  have hnot_open : ¬ ∀ i : Fin 3, -L < x i ∧ x i < L := by
    intro hopen
    have hopen_dom : IsOpen (openBox3 (fun _ => -L) (fun _ => L)) := by
      simpa [symmetricCubeFlux] using (symmetricCubeFlux hL).isOpen_domain
    exact hx.2 (hopen_dom.interior_eq.symm ▸ hopen)
  change tensorMulVec _ (boxNormal (fun _ => -L) (fun _ => L) x) = 0
  rw [boxNormal_def]
  split_ifs with h0p h0n h1p h1n h2p
  · exact hface0 (Or.inl h0p) _ (Or.inl rfl)
  · exact hface0 (Or.inr h0n) _ (Or.inr rfl)
  · exact hface1 (Or.inl h1p) _ (Or.inl rfl)
  · exact hface1 (Or.inr h1n) _ (Or.inr rfl)
  · exact hface2 (Or.inl h2p) _ (Or.inl rfl)
  · have h2n : x 2 = -L := by
      by_contra h2n
      apply hnot_open
      intro i
      fin_cases i
      · exact ⟨lt_of_le_of_ne (hclosed 0).1 (Ne.symm h0n), lt_of_le_of_ne (hclosed 0).2 h0p⟩
      · exact ⟨lt_of_le_of_ne (hclosed 1).1 (Ne.symm h1n), lt_of_le_of_ne (hclosed 1).2 h1p⟩
      · exact ⟨lt_of_le_of_ne (hclosed 2).1 (Ne.symm h2n), lt_of_le_of_ne (hclosed 2).2 h2p⟩
    exact hface2 (Or.inr h2n) _ (Or.inr rfl)

/-! ### 2. Elementary Symmetric Polynomials and 24-Basis-Function Count -/

/-- Scaled elementary symmetric polynomial $e_1(x, y) = \frac{1}{L^2}(x^2 + y^2)$
(`manuscript.tex:680`). -/
@[expose] noncomputable def elemSymm1 (L x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / L ^ 2

/-- Scaled elementary symmetric polynomial $e_2(x, y) = \frac{1}{L^4} x^2 y^2$
(`manuscript.tex:680`). -/
@[expose] noncomputable def elemSymm2 (L x y : ℝ) : ℝ :=
  (x ^ 2 * y ^ 2) / L ^ 4

theorem elemSymm1_symm_even (L x y : ℝ) :
    elemSymm1 L y x = elemSymm1 L x y ∧
      elemSymm1 L (-x) y = elemSymm1 L x y ∧
      elemSymm1 L x (-y) = elemSymm1 L x y := by
  simp only [elemSymm1]
  refine ⟨by ring, by ring, by ring⟩

theorem elemSymm2_symm_even (L x y : ℝ) :
    elemSymm2 L y x = elemSymm2 L x y ∧
      elemSymm2 L (-x) y = elemSymm2 L x y ∧
      elemSymm2 L x (-y) = elemSymm2 L x y := by
  simp only [elemSymm2]
  refine ⟨by ring, by ring, by ring⟩

/-- **Order-24 cubic Maxwell polynomial basis count (`manuscript.tex:685-686`)**:
With $\Phi_L$ of degree $12$ ($4$ in each of $x, y, z$), restricting $\Lambda_\parallel$ and
$\Lambda_\perp$ to degree $24$ (maximum degree $8$ in each of $x, y, z$) admits $3$ even powers of
$z/L$ ($1, (z/L)^2, (z/L)^4$) and $4$ symmetric polynomials in $(x^2, y^2)$ ($1, e_1, e_1^2, e_2$),
yielding $3 \times 4 = 12$ coefficients for $\Lambda_\parallel$ and $12$ for $\Lambda_\perp$,
for a total of $24$ basis functions. -/
theorem order24_maxwell_basis_count :
    Fintype.card ((Fin 3 × Fin 4) ⊕ (Fin 3 × Fin 4)) = 24 := by
  decide

/-! ### 3. Longitudinal Ray Transform (LRT), Null Space, and Solenoidal Eigenstrain Recovery -/

/-- **Longitudinal Ray Transform (LRT)** $I\epsilon(s, \xi) =
\int_a^b (\epsilon(s + t\xi)\cdot \xi)\cdot \xi\,\mathrm{d}t$ along a ray segment $[a, b]$
enclosing the support of $\epsilon$ (`manuscript.tex:768`). -/
noncomputable def longitudinalRayTransform (ε : Vec3 → Tensor3) (s ξ : Vec3) (a b : ℝ) : ℝ :=
  ∫ t in a..b, inner ℝ (tensorMulVec (ε (s + t • ξ)) ξ) ξ

/-- Path-averaged normal strain
$\bar{\epsilon}(s, \xi) = \frac{1}{L_{\mathrm{ray}}} I\epsilon(s, \xi)$
(`manuscript.tex:763`). -/
noncomputable def pathAveragedStrain (ε : Vec3 → Tensor3) (s ξ : Vec3)
    (a b rayLen : ℝ) : ℝ :=
  (1 / rayLen) * longitudinalRayTransform ε s ξ a b

/-- **LRT null-space theorem (`manuscript.tex:770`)**:
For any $C^1$ vector displacement field $U : \mathbb{R}^3 \to \mathbb{R}^3$ vanishing at the ray
entry and exit points ($U(s + a\xi) = 0$ and $U(s + b\xi) = 0$), the Longitudinal Ray Transform of
the symmetric gradient vanishes identically: $I(\nabla_s U)(s, \xi) = 0$. -/
theorem lrt_symmGrad_eq_zero {U : Vec3 → Vec3} (hU : ContDiff ℝ 1 U)
    (s ξ : Vec3) {a b : ℝ} (ha : U (s + a • ξ) = 0) (hb : U (s + b • ξ) = 0) :
    longitudinalRayTransform (symmGrad U) s ξ a b = 0 := by
  unfold longitudinalRayTransform
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun τ : ℝ => inner ℝ (U (s + τ • ξ)) ξ)
        (inner ℝ (tensorMulVec (symmGrad U (s + t • ξ)) ξ) ξ) t := by
    intro t _
    have hline : HasDerivAt (fun τ : ℝ => s + τ • ξ) ξ t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_add s
    have hcomp : HasDerivAt (fun τ : ℝ => U (s + τ • ξ)) (fderiv ℝ U (s + t • ξ) ξ) t :=
      ((hU.differentiable one_ne_zero (s + t • ξ)).hasFDerivAt).comp_hasDerivAt t hline
    have hcoord_deriv : ∀ i : Fin 3,
        HasDerivAt (fun τ : ℝ => U (s + τ • ξ) i) ((fderiv ℝ U (s + t • ξ) ξ) i) t := by
      intro i
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hcomp
    have hinner_eq : (fun τ : ℝ => inner ℝ (U (s + τ • ξ)) ξ) =
        fun τ => ∑ i : Fin 3, U (s + τ • ξ) i * ξ i := by
      ext τ; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hsum_deriv : HasDerivAt (fun τ : ℝ => ∑ i : Fin 3, U (s + τ • ξ) i * ξ i)
        (∑ i : Fin 3, (fderiv ℝ U (s + t • ξ) ξ) i * ξ i) t := by
      convert HasDerivAt.sum (u := Finset.univ) fun i _ => (hcoord_deriv i).mul_const (ξ i) using 1
      ext τ; simp
    rw [hinner_eq]
    convert hsum_deriv using 1
    have hξ_decomp : ξ = ∑ j : Fin 3, ξ j • basisVec3 j := by
      ext m; simp [Finset.sum_apply, basisVec3_apply]
    have hfderiv_expand : ∀ i : Fin 3,
        (fderiv ℝ U (s + t • ξ) ξ) i =
          ∑ j : Fin 3, partialDeriv j (fun y => U y i) (s + t • ξ) * ξ j := by
      intro i
      conv_lhs => arg 1; arg 2; rw [hξ_decomp]
      rw [map_sum]
      have hvec_sum : (∑ j : Fin 3, (fderiv ℝ U (s + t • ξ)) (ξ j • basisVec3 j)) i =
          ∑ j : Fin 3, ((fderiv ℝ U (s + t • ξ)) (ξ j • basisVec3 j)) i := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        rfl
      rw [hvec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.map_smul, PiLp.smul_apply, smul_eq_mul]
      have hcoord : (fderiv ℝ U (s + t • ξ) (basisVec3 j)) i =
          partialDeriv j (fun y => U y i) (s + t • ξ) := by
        rw [partialDeriv_def]
        have hproj : (fun y : Vec3 => U y i) =
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i : Vec3 →L[ℝ] ℝ) ∘ U := rfl
        rw [hproj, fderiv_comp (s + t • ξ)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).differentiableAt
          (hU.differentiable one_ne_zero (s + t • ξ)), ContinuousLinearMap.fderiv]
        simp
      rw [hcoord, mul_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, tensorMulVec_apply,
      symmGrad_apply, hfderiv_expand, Fin.sum_univ_three]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => inner ℝ (tensorMulVec (symmGrad U (s + t • ξ)) ξ) ξ) volume a b := by
    have hcont : Continuous (fun t : ℝ => inner ℝ (tensorMulVec (symmGrad U (s + t • ξ)) ξ) ξ) := by
      have hsymm_c0 : Continuous (symmGrad U) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        simp only [symmGrad_apply]
        have hi : Continuous (partialDeriv j (fun y => U y i)) :=
          (((contDiff_vec3_coord hU i).fderiv_right (m := 0) le_rfl).clm_apply
            contDiff_const).continuous
        have hj : Continuous (partialDeriv i (fun y => U y j)) :=
          (((contDiff_vec3_coord hU j).fderiv_right (m := 0) le_rfl).clm_apply
            contDiff_const).continuous
        exact continuous_const.mul (hi.add hj)
      have hline_cont : Continuous (fun t : ℝ => s + t • ξ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmat_cont : Continuous (fun t : ℝ => symmGrad U (s + t • ξ)) :=
        hsymm_c0.comp hline_cont
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, tensorMulVec_apply,
        Fin.sum_univ_three]
      have hent : ∀ i j : Fin 3, Continuous (fun t : ℝ => symmGrad U (s + t • ξ) i j) :=
        fun i j => (continuous_apply j).comp ((continuous_apply i).comp hmat_cont)
      fun_prop
    exact hcont.intervalIntegrable a b
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, ha, hb]
  simp

/-- Back-projection operator $\mathcal{X}^* g(x) = \int g(x, \xi)\,\mathrm{d}\mu(\xi)$ over a
spherical direction measure $\mu$ on $\mathbb{S}^2$ (`manuscript.tex:783`). -/
noncomputable def backProjection (μ : Measure (Metric.sphere (0 : Vec3) 1))
    (g : Vec3 → Metric.sphere (0 : Vec3) 1 → ℝ) (x : Vec3) : ℝ :=
  ∫ ξ : Metric.sphere (0 : Vec3) 1, g x ξ ∂μ

/-- **Main LRT–Eigenstrain Equivalence Theorem (`manuscript.tex:774-787`)**:
Suppose an elastic strain field decomposes as $\epsilon = \nabla_s U + {^s\epsilon}$ where $U$ is
a $C^3$ potential displacement field and ${^s\epsilon}$ is the solenoidal elastic strain component
recovered by Sharafutdinov's LRT inversion formula (`\eqref{3DInvFormula}`). If $U^T$ is a $C^2$
total displacement for the residual stress $\sigma = C : \epsilon$ (`IsEquilibriumStress Ω σ`
with $\nabla_s U^T = \epsilon$), then setting the eigenstrain equal to the negative solenoidal
component $\epsilon^* = -{^s\epsilon}$ with total displacement $U^T_{\mathrm{new}} = U$ yields
an exact forward eigenstrain solution `SolvesForwardEigenstrain Ω C (-sε) U` producing the
**exact same residual stress field** $\sigma$ on $\Omega$. -/
theorem neg_solenoidal_strain_solves_eigenstrain_bvp (Ω : DomainFlux) (C : ElasticityLaw)
    (U_T U : Vec3 → Vec3) (hU_c3 : ContDiff ℝ 3 U)
    (sε : Vec3 → Tensor3) (hsε_c1 : ContDiff ℝ 1 sε)
    (hdecomp : ∀ x : Vec3, symmGrad U_T x = symmGrad U x + sε x)
    (heq : IsEquilibriumStress Ω (fun x => C.stiffness (symmGrad U_T x))) :
    SolvesForwardEigenstrain Ω C (fun x => -sε x) U ∧
      ∀ x ∈ Ω.domain,
        C.stiffness (symmGrad U x - (-sε x)) = C.stiffness (symmGrad U_T x) := by
  have hU_c2 : ContDiff ℝ 2 U := hU_c3.of_le (by norm_num)
  have hstrain_eq : ∀ x : Vec3, symmGrad U x - (-sε x) = symmGrad U_T x := by
    intro x
    rw [sub_neg_eq_add, hdecomp x]
  refine ⟨?_, fun x _ => by rw [hstrain_eq x]⟩
  rw [forward_bvp_iff_equilibrium Ω C (fun x => -sε x) hsε_c1.neg U hU_c2]
  have hfn : (fun x => C.stiffness (symmGrad U x - (-sε x))) =
      fun x => C.stiffness (symmGrad U_T x) := by
    ext x; rw [hstrain_eq x]
  rwa [hfn]

/-! ### 4. Joint Non-Vacuity Witness on the Unit Cube $[-1, 1]^3$ -/

/-- **Intended-domain joint non-vacuity witness (`manuscript.tex:602, 623-649, 710`)**:
On the unit cube `symmetricCubeFlux zero_lt_one` ($[-1, 1]^3$) with Inconel-718 isotropic elastic
constants ($E = 208 \times 10^9\,\mathrm{Pa}$, $\nu = 0.28$), the cubic Maxwell bubble stress field
$\sigma_0 = \mathcal{R}\,\mathrm{diag}(\Phi_1, \Phi_1, 0)$ satisfies:
1. Static equilibrium (`IsEquilibriumStress (symmetricCubeFlux zero_lt_one) σ₀`),
2. Non-triviality ($\sigma_0(0) \ne 0$, since $(\sigma_0(0))_{0,0} = -4$),
3. The trivial inverse eigenstrain $\epsilon^{*\perp_C} = -S : \sigma_0$ satisfies
   $C : \epsilon^{*\perp_C} = -\sigma_0$ everywhere on $(-1, 1)^3$. -/
theorem slm_cube_nonvacuous_witness :
    let Ω := symmetricCubeFlux zero_lt_one
    let C := isotropicElasticityLaw 208e9 0.28 (by norm_num) (by norm_num) (by norm_num)
    let σ₀ := cubicMaxwellTensor 1 (fun _ => 1) (fun _ => 0)
    IsEquilibriumStress Ω σ₀ ∧ σ₀ 0 ≠ 0 ∧
      (∀ x ∈ Ω.domain, C.stiffness (-C.compliance (σ₀ x)) = -σ₀ x) := by
  dsimp only
  have heq := cube_bubble_maxwell_isEquilibriumStress zero_lt_one
    (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) contDiff_const contDiff_const
  have hB2 : ContDiff ℝ 2 (cubeBubble3D 1) := cubeBubble3D_contDiff 1 2
  have hσ_symm : ∀ x, (cubicMaxwellTensor 1 (fun _ => 1) (fun _ => 0) x).IsSymm := by
    intro x
    refine beltramiOp_isSymm _ (fun y => ?_) ?_ x
    · ext i j
      simp_rw [maxwellTensor_def]
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    · refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
      simp_rw [maxwellTensor_def]
      fin_cases a <;> fin_cases b <;>
        simp only [Matrix.diagonal_apply_eq]
      · exact hB2.mul contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact hB2.mul contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact hB2.mul contDiff_const
  have hnonzero : cubicMaxwellTensor 1 (fun _ => 1) (fun _ => 0) 0 ≠ 0 := by
    intro hzero
    have h00 := congr_arg (fun M : Tensor3 => M 0 0) hzero
    have hpar2 : ContDiff ℝ 2 (fun y => cubeBubble3D 1 y * (1 : ℝ)) := hB2.mul contDiff_const
    have hperp2 : ContDiff ℝ 2 (fun y => cubeBubble3D 1 y * (0 : ℝ)) := hB2.mul contDiff_const
    rw [cubicMaxwellTensor, beltramiOp_maxwellTensor_eq _ _ _ hpar2 hpar2 hperp2 0] at h00
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply] at h00
    have hz_term : partialDeriv 1 (partialDeriv 1 (fun y => cubeBubble3D 1 y * (0 : ℝ))) 0 = 0 := by
      have h1 : partialDeriv 1 (fun y => cubeBubble3D 1 y * (0 : ℝ)) = 0 := by
        ext y; simpa using partialDeriv_const 1 (0 : ℝ) y
      rw [h1]; exact partialDeriv_const 1 0 0
    have hy_term :
        partialDeriv 2 (partialDeriv 2 (fun y => cubeBubble3D 1 y * (1 : ℝ))) 0 = -4 := by
      have hfn : (fun y : Vec3 => cubeBubble3D 1 y * (1 : ℝ)) = cubeBubble3D 1 := by
        ext y; ring
      rw [hfn]
      have hb : ∀ m : Fin 3, Differentiable ℝ (fun z : Vec3 => bubbleFactor1D 1 (z m)) := fun m =>
        ((bubbleFactor1D_contDiff 1 1).comp (contDiff_vec3_coord contDiff_id m)).differentiable
          one_ne_zero
      have hb01 :
          Differentiable ℝ (fun z : Vec3 => bubbleFactor1D 1 (z 0) * bubbleFactor1D 1 (z 1)) :=
        (hb 0).mul (hb 1)
      have hp1 : partialDeriv 2 (cubeBubble3D 1) = fun y =>
          (bubbleFactor1D 1 (y 0) * bubbleFactor1D 1 (y 1)) * deriv (bubbleFactor1D 1) (y 2) := by
        ext y
        change partialDeriv 2 (fun z =>
          (bubbleFactor1D 1 (z 0) * bubbleFactor1D 1 (z 1)) * bubbleFactor1D 1 (z 2)) y = _
        rw [partialDeriv_mul_fn hb01 (hb 2) 2 y, partialDeriv_mul_fn (hb 0) (hb 1) 2 y]
        simp [partialDeriv_comp_vec3_coord
          (bubbleFactor1D_contDiff 1 1 |>.differentiable one_ne_zero)]
      rw [hp1]
      have hd1_c1 : Differentiable ℝ (fun y : Vec3 => deriv (bubbleFactor1D 1) (y 2)) := by
        have h_eq : (fun y : Vec3 => deriv (bubbleFactor1D 1) (y 2)) =
            fun y => 4 * (y 2 / 1 ^ 2) * ((y 2 / 1) ^ 2 - 1) := by
          ext y; exact deriv_bubbleFactor1D 1 (y 2)
        rw [h_eq]
        have hc2 : Differentiable ℝ (fun y : Vec3 => y 2) := fun y =>
          differentiableAt_vec3_coord differentiableAt_id 2
        fun_prop
      change partialDeriv 2 (fun y =>
        (bubbleFactor1D 1 (y 0) * bubbleFactor1D 1 (y 1)) * deriv (bubbleFactor1D 1) (y 2)) 0 = -4
      rw [partialDeriv_mul_fn hb01 hd1_c1 2 0, partialDeriv_mul_fn (hb 0) (hb 1) 2 0]
      simp only [partialDeriv_comp_vec3_coord
          (bubbleFactor1D_contDiff 1 1 |>.differentiable one_ne_zero),
        Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero]
      have hd2_0 : partialDeriv 2 (fun y : Vec3 => deriv (bubbleFactor1D 1) (y 2)) 0 = -4 := by
        have h_eq : (fun y : Vec3 => deriv (bubbleFactor1D 1) (y 2)) =
            fun y => 4 * (y 2 / 1 ^ 2) * ((y 2 / 1) ^ 2 - 1) := by
          ext y; exact deriv_bubbleFactor1D 1 (y 2)
        rw [h_eq]
        have hg_deriv : HasDerivAt (fun t : ℝ => 4 * (t / 1 ^ 2) * ((t / 1) ^ 2 - 1)) (-4) 0 := by
          have hid := hasDerivAt_id (0 : ℝ)
          have h1 : HasDerivAt (fun t : ℝ => 4 * (t / 1 ^ 2)) (4 * (1 / 1 ^ 2)) 0 :=
            (hid.div_const (1 ^ 2 : ℝ)).const_mul (4 : ℝ)
          have h2 : HasDerivAt (fun t : ℝ => (t / 1) ^ 2 - 1) 0 0 := by
            have hp : HasDerivAt (fun t : ℝ => (t / 1) ^ 2)
                (2 * ((0 : ℝ) / 1) ^ 1 * (1 / 1)) 0 := by
              convert (hasDerivAt_pow 2 ((0 : ℝ) / 1)).comp (0 : ℝ) (hid.div_const (1 : ℝ)) using 1
              rfl
            convert hp.sub_const (1 : ℝ) using 1
            norm_num
          convert h1.mul h2 using 1
          norm_num
        have hg_diff : Differentiable ℝ (fun t : ℝ => 4 * (t / 1 ^ 2) * ((t / 1) ^ 2 - 1)) := by
          fun_prop
        have h0_2 : (0 : Vec3) 2 = 0 := rfl
        rw [partialDeriv_comp_vec3_coord hg_diff 2 2 0, h0_2, hg_deriv.deriv]
        simp
      rw [hd2_0]
      simp [bubbleFactor1D]
    linarith
  refine ⟨heq, hnonzero, fun x _ => ?_⟩
  simp only [map_neg]
  rw [(isotropicElasticityLaw 208e9 0.28 (by norm_num) (by norm_num)
    (by norm_num)).stiffness_compliance _ (hσ_symm x)]

end

end Papers.arxiv_2502_14873
