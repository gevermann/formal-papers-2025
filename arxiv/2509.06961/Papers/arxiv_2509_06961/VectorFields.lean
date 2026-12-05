module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ariyo, M. E. Egwe, "Equivalence of
   Quaternionic Heisenberg Homogeneous Quasi-norms", arXiv:2509.06961v1,
   https://arxiv.org/abs/2509.06961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.QuaternionicHeisenberg.Homogeneous

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Left-Invariant Vector Fields, Brackets, Kohn-Laplacian, and Dilations on `QuaternionicHeisenberg`

This module formalizes the differential operators, commutation relations, and dilation conventions
in Section 1 of Ariyo and Egwe, *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms*
(`arXiv:2509.06961`), under standard Lean axioms:

- **General-`n` left-invariant fields and sub-Laplacian**: `horizField`, `vertField`, and
  `subLaplacian` (`-(1 / 4) ∑ (X_j^k)^2`), with left-invariance and parabolic dilation scaling.
- **Dimension `n = 1` explicit fields, commutation relations, and Kohn-Laplacian**: `mulAlt`
  (intertwined with `QuaternionicHeisenberg.mul` via `mulAltEquiv`), explicit coordinate fields
  `paperX` matching lines 101–104, all six exact commutation relations `[X_a, X_b] = 4 T_c` (plus
  bracket sign-reversal for `horizField`), exact repaired coordinate formula for `-kohnLaplacian`,
  and disproof of the literal lines 94–96 right-hand side `literalKohnLaplacianRHS`.
- **Parabolic dilation convention discrepancy**: proof that `dilationIntro (r ^ 2) = dilation r`
  for `r ≥ 0` and disproof of degree-1 homogeneity of `koranyiNorm` under `dilationIntro`.
-/

public section

namespace Papers.arxiv_2509_06961

open Filter Function Set Topology
open scoped Quaternion Topology

/-! ### 1. Horizontal Left-Invariant Vector Fields, Brackets, Kohn-Laplacian, and Sub-Laplacian -/

section VectorFields

/-- Standard quaternion basis `(1, i, j, k)` indexed by `Fin 4`. -/
def quatBasis (k : Fin 4) : ℍ :=
  match k with
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩

@[simp, grind =] theorem quatBasis_zero : quatBasis 0 = 1 := by rfl
@[simp, grind =] theorem quatBasis_one : quatBasis 1 = ⟨0, 1, 0, 0⟩ := by rfl
@[simp, grind =] theorem quatBasis_two : quatBasis 2 = ⟨0, 0, 1, 0⟩ := by rfl
@[simp, grind =] theorem quatBasis_three : quatBasis 3 = ⟨0, 0, 0, 1⟩ := by rfl

/-- Left-invariant horizontal vector field `X_j^k` on `QuaternionicHeisenberg n`. -/
noncomputable def horizField {n : ℕ} (j : Fin n) (k : Fin 4)
    (f : QuaternionicHeisenberg n → ℝ) (p : QuaternionicHeisenberg n) : ℝ :=
  deriv (fun s : ℝ ↦ f (p * ⟨WithLp.toLp 2 (Pi.single j (s • quatBasis k)), 0⟩)) 0

/-- Definitional unfolding of `horizField`. -/
theorem horizField_def {n : ℕ} (j : Fin n) (k : Fin 4)
    (f : QuaternionicHeisenberg n → ℝ) (p : QuaternionicHeisenberg n) :
    horizField j k f p =
      deriv (fun s : ℝ ↦ f (p * ⟨WithLp.toLp 2 (Pi.single j (s • quatBasis k)), 0⟩)) 0 := by rfl

/-- Left-invariant vertical vector field `T_a` on `QuaternionicHeisenberg n`. -/
noncomputable def vertField {n : ℕ} (a : Fin 3)
    (f : QuaternionicHeisenberg n → ℝ) (p : QuaternionicHeisenberg n) : ℝ :=
  deriv (fun s : ℝ ↦ f (p * ⟨0, s • EuclideanSpace.single a 1⟩)) 0

/-- Definitional unfolding of `vertField`. -/
theorem vertField_def {n : ℕ} (a : Fin 3)
    (f : QuaternionicHeisenberg n → ℝ) (p : QuaternionicHeisenberg n) :
    vertField a f p = deriv (fun s : ℝ ↦ f (p * ⟨0, s • EuclideanSpace.single a 1⟩)) 0 := by rfl

/-- Hypoelliptic sub-Laplacian `𝔏 = -(1 / 4) ∑_{j, k} (X_j^k)^2` on `QuaternionicHeisenberg n`. -/
noncomputable def subLaplacian (n : ℕ) (f : QuaternionicHeisenberg n → ℝ)
    (p : QuaternionicHeisenberg n) : ℝ :=
  -(1 / 4 : ℝ) * ∑ j : Fin n, ∑ k : Fin 4, horizField j k (horizField j k f) p

/-- Definitional unfolding of `subLaplacian`. -/
theorem subLaplacian_def (n : ℕ) (f : QuaternionicHeisenberg n → ℝ)
    (p : QuaternionicHeisenberg n) :
    subLaplacian n f p =
      -(1 / 4 : ℝ) * ∑ j : Fin n, ∑ k : Fin 4, horizField j k (horizField j k f) p := by rfl

/-- Left-invariance of `horizField`. -/
theorem horizField_comp_mul_left {n : ℕ} (j : Fin n) (k : Fin 4)
    (f : QuaternionicHeisenberg n → ℝ) (g p : QuaternionicHeisenberg n) :
    horizField j k (fun ξ ↦ f (g * ξ)) p = horizField j k f (g * p) := by
  simp only [horizField_def, mul_assoc]

/-- Left-invariance of `vertField`. -/
theorem vertField_comp_mul_left {n : ℕ} (a : Fin 3)
    (f : QuaternionicHeisenberg n → ℝ) (g p : QuaternionicHeisenberg n) :
    vertField a (fun ξ ↦ f (g * ξ)) p = vertField a f (g * p) := by
  simp only [vertField_def, mul_assoc]

/-- Left-invariance of `subLaplacian`. -/
theorem subLaplacian_comp_mul_left (n : ℕ) (f : QuaternionicHeisenberg n → ℝ)
    (g p : QuaternionicHeisenberg n) :
    subLaplacian n (fun ξ ↦ f (g * ξ)) p = subLaplacian n f (g * p) := by
  simp only [subLaplacian_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h : horizField j k (fun ξ ↦ f (g * ξ)) = fun ξ ↦ horizField j k f (g * ξ) :=
    funext fun ξ ↦ horizField_comp_mul_left j k f g ξ
  rw [h, horizField_comp_mul_left]

private theorem deriv_dilation_curve {n : ℕ} {r c : ℝ} (f : QuaternionicHeisenberg n → ℝ)
    (p : QuaternionicHeisenberg n) (γ : ℝ → QuaternionicHeisenberg n)
    (hγ : ∀ s, QuaternionicHeisenberg.dilation r (γ s) = γ (c * s)) :
    deriv (fun s : ℝ ↦ f (QuaternionicHeisenberg.dilation r (p * γ s))) 0 =
      c * deriv (fun u : ℝ ↦ f (QuaternionicHeisenberg.dilation r p * γ u)) 0 := by
  rw [show (fun s : ℝ ↦ f (QuaternionicHeisenberg.dilation r (p * γ s))) =
      fun s ↦ (fun u : ℝ ↦ f (QuaternionicHeisenberg.dilation r p * γ u)) (c * s) by
    ext s; rw [map_mul, hγ]]
  simpa [smul_eq_mul] using
    deriv_comp_mul_left c (fun u : ℝ ↦ f (QuaternionicHeisenberg.dilation r p * γ u)) 0

/-- Dilation scaling of `horizField`: `X_j^k (f ∘ δ_r)(p) = r * X_j^k f (δ_r p)`. -/
theorem horizField_comp_dilation {n : ℕ} (j : Fin n) (k : Fin 4) (r : ℝ)
    (f : QuaternionicHeisenberg n → ℝ) (p : QuaternionicHeisenberg n) :
    horizField j k (fun ξ ↦ f (QuaternionicHeisenberg.dilation r ξ)) p =
      r * horizField j k f (QuaternionicHeisenberg.dilation r p) := by
  refine deriv_dilation_curve f p
    (fun s ↦ ⟨WithLp.toLp 2 (Pi.single j (s • quatBasis k)), 0⟩) fun s ↦ ?_
  refine QuaternionicHeisenberg.ext (PiLp.ext fun m ↦ ?_) (by simp)
  by_cases hm : m = j <;> simp [hm, smul_smul]

/-- Dilation scaling of `vertField`: `T_a (f ∘ δ_r)(p) = r^2 * T_a f (δ_r p)`. -/
theorem vertField_comp_dilation {n : ℕ} (a : Fin 3) (r : ℝ)
    (f : QuaternionicHeisenberg n → ℝ) (p : QuaternionicHeisenberg n) :
    vertField a (fun ξ ↦ f (QuaternionicHeisenberg.dilation r ξ)) p =
      r ^ 2 * vertField a f (QuaternionicHeisenberg.dilation r p) :=
  deriv_dilation_curve f p (fun s ↦ ⟨0, s • EuclideanSpace.single a 1⟩) fun _ ↦
    QuaternionicHeisenberg.ext (by simp) (by simp [smul_smul])

/-- Dilation scaling of `subLaplacian`: `𝔏 (f ∘ δ_r)(p) = r^2 * 𝔏 f (δ_r p)`. -/
theorem subLaplacian_comp_dilation (n : ℕ) (r : ℝ) (f : QuaternionicHeisenberg n → ℝ)
    (p : QuaternionicHeisenberg n) :
    subLaplacian n (fun ξ ↦ f (QuaternionicHeisenberg.dilation r ξ)) p =
      r ^ 2 * subLaplacian n f (QuaternionicHeisenberg.dilation r p) := by
  rw [subLaplacian_def, subLaplacian_def]
  have hsum : (∑ j : Fin n, ∑ k : Fin 4,
      horizField j k (horizField j k (fun ξ ↦ f (QuaternionicHeisenberg.dilation r ξ))) p) =
      r ^ 2 * ∑ j : Fin n, ∑ k : Fin 4,
        horizField j k (horizField j k f) (QuaternionicHeisenberg.dilation r p) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show horizField j k (fun ξ ↦ f (QuaternionicHeisenberg.dilation r ξ)) =
        fun ζ ↦ r * horizField j k f (QuaternionicHeisenberg.dilation r ζ) from
      funext fun ζ ↦ horizField_comp_dilation j k r f ζ,
      horizField_def, deriv_const_mul_field]
    change r * horizField j k (fun ζ ↦ horizField j k f (QuaternionicHeisenberg.dilation r ζ)) p =
      _
    rw [horizField_comp_dilation]; ring
  rw [hsum]; ring

/-- Conjugate-first quaternionic Hermitian dot product `∑ j, star (u j) * v j`. -/
noncomputable def quatDotAlt {n : ℕ} (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) : ℍ :=
  ∑ j : Fin n, star (u.ofLp j) * v.ofLp j

/-- Definitional unfolding of `quatDotAlt`. -/
theorem quatDotAlt_def {n : ℕ} (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotAlt u v = ∑ j : Fin n, star (u.ofLp j) * v.ofLp j := by rfl

@[simp, grind =]
theorem quatDotAlt_add_left {n : ℕ} (u₁ u₂ v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotAlt (u₁ + u₂) v = quatDotAlt u₁ v + quatDotAlt u₂ v := by
  simp [quatDotAlt_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem quatDotAlt_add_right {n : ℕ} (u v₁ v₂ : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotAlt u (v₁ + v₂) = quatDotAlt u v₁ + quatDotAlt u v₂ := by
  simp [quatDotAlt_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem quatDotAlt_zero_left {n : ℕ} (v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotAlt 0 v = 0 := by simp [quatDotAlt_def]
@[simp, grind =] theorem quatDotAlt_zero_right {n : ℕ} (u : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotAlt u 0 = 0 := by simp [quatDotAlt_def]
@[simp, grind =] theorem quatDotAlt_neg_left {n : ℕ} (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotAlt (-u) v = -quatDotAlt u v := by simp [quatDotAlt_def]
@[simp, grind =] theorem quatDotAlt_neg_right {n : ℕ} (u v : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    quatDotAlt u (-v) = -quatDotAlt u v := by simp [quatDotAlt_def]

/-- Alternative quaternionic Heisenberg multiplication `(u, v) ·_{alt} (r, s) =
(u + r, v + s + 2 • Im(∑ j, star u_j * r_j))`, matching lines 101–104 and 110 of the paper. -/
noncomputable def mulAlt {n : ℕ} (p q : QuaternionicHeisenberg n) : QuaternionicHeisenberg n :=
  ⟨p.horiz + q.horiz,
    p.vert + q.vert + (2 : ℝ) • QuaternionicHeisenberg.quatIm (quatDotAlt p.horiz q.horiz)⟩

/-- Definitional unfolding of `mulAlt`. -/
theorem mulAlt_def {n : ℕ} (p q : QuaternionicHeisenberg n) :
    mulAlt p q = ⟨p.horiz + q.horiz,
      p.vert + q.vert + (2 : ℝ) • QuaternionicHeisenberg.quatIm (quatDotAlt p.horiz q.horiz)⟩ := by
  rfl

@[simp, grind =]
theorem mulAlt_horiz {n : ℕ} (p q : QuaternionicHeisenberg n) :
    (mulAlt p q).horiz = p.horiz + q.horiz := by rfl

@[simp, grind =]
theorem mulAlt_vert {n : ℕ} (p q : QuaternionicHeisenberg n) :
    (mulAlt p q).vert =
      p.vert + q.vert + (2 : ℝ) • QuaternionicHeisenberg.quatIm (quatDotAlt p.horiz q.horiz) := by
  rfl

/-- Associativity of `mulAlt`. -/
theorem mulAlt_assoc {n : ℕ} (p q r : QuaternionicHeisenberg n) :
    mulAlt (mulAlt p q) r = mulAlt p (mulAlt q r) := by
  refine QuaternionicHeisenberg.ext ?_ ?_
  · simp [add_assoc]
  · simp only [mulAlt_vert, mulAlt_horiz, quatDotAlt_add_left, quatDotAlt_add_right, map_add,
      smul_add]
    abel

@[simp, grind =]
theorem mulAlt_one_left {n : ℕ} (p : QuaternionicHeisenberg n) : mulAlt 1 p = p := by
  refine QuaternionicHeisenberg.ext ?_ ?_ <;> simp [mulAlt_def]

@[simp, grind =]
theorem mulAlt_one_right {n : ℕ} (p : QuaternionicHeisenberg n) : mulAlt p 1 = p := by
  refine QuaternionicHeisenberg.ext ?_ ?_ <;> simp [mulAlt_def]

private theorem quatIm_quatDotAlt_self {n : ℕ} (u : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    QuaternionicHeisenberg.quatIm (quatDotAlt u u) = 0 := by
  have hstar : star (quatDotAlt u u) = quatDotAlt u u := by
    simp [quatDotAlt_def, star_sum, star_mul]
  have hneg : QuaternionicHeisenberg.quatIm (quatDotAlt u u) =
      -QuaternionicHeisenberg.quatIm (quatDotAlt u u) := by
    conv_lhs => rw [← hstar, QuaternionicHeisenberg.quatIm_star]
  have h2 : (2 : ℝ) • QuaternionicHeisenberg.quatIm (quatDotAlt u u) = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

@[simp, grind =]
theorem mulAlt_inv_left {n : ℕ} (p : QuaternionicHeisenberg n) : mulAlt p⁻¹ p = 1 := by
  refine QuaternionicHeisenberg.ext ?_ ?_
  · simp [mulAlt_horiz]
  · simp [mulAlt_vert, quatIm_quatDotAlt_self]

/-- Involution `(q, t) ↦ (star q, -t)` on `QuaternionicHeisenberg n` intertwining the canonical
group law `*` with `mulAlt`. -/
noncomputable def mulAltEquiv (n : ℕ) :
    QuaternionicHeisenberg n ≃ QuaternionicHeisenberg n where
  toFun p := ⟨WithLp.toLp 2 (fun j ↦ star (p.horiz.ofLp j)), -p.vert⟩
  invFun p := ⟨WithLp.toLp 2 (fun j ↦ star (p.horiz.ofLp j)), -p.vert⟩
  left_inv p := QuaternionicHeisenberg.ext (PiLp.ext fun j ↦ by simp) (neg_neg _)
  right_inv p := QuaternionicHeisenberg.ext (PiLp.ext fun j ↦ by simp) (neg_neg _)

@[simp, grind =]
theorem mulAltEquiv_apply (n : ℕ) (p : QuaternionicHeisenberg n) :
    mulAltEquiv n p = ⟨WithLp.toLp 2 (fun j ↦ star (p.horiz.ofLp j)), -p.vert⟩ := by rfl

@[simp, grind =]
theorem mulAltEquiv_symm_apply (n : ℕ) (p : QuaternionicHeisenberg n) :
    (mulAltEquiv n).symm p =
      ⟨WithLp.toLp 2 (fun j ↦ star (p.horiz.ofLp j)), -p.vert⟩ := by rfl

/-- `mulAltEquiv n` is a group isomorphism between `(QuaternionicHeisenberg n, *)` and
`(QuaternionicHeisenberg n, mulAlt)`. -/
theorem mulAltEquiv_map_mul (n : ℕ) (p q : QuaternionicHeisenberg n) :
    mulAltEquiv n (p * q) = mulAlt (mulAltEquiv n p) (mulAltEquiv n q) := by
  refine QuaternionicHeisenberg.ext (PiLp.ext fun j ↦ ?_) ?_
  · simp [mulAltEquiv_apply]
  · have hdot : quatDotAlt
        (WithLp.toLp 2 (fun j ↦ star (p.horiz.ofLp j)))
        (WithLp.toLp 2 (fun j ↦ star (q.horiz.ofLp j))) =
        star (QuaternionicHeisenberg.quatDot q.horiz p.horiz) := by
      simp [quatDotAlt_def, QuaternionicHeisenberg.quatDot_def, star_sum, star_mul]
    simp only [mulAltEquiv_apply, mulAlt_vert, QuaternionicHeisenberg.mul_vert, hdot,
      QuaternionicHeisenberg.quatIm_star, smul_neg]
    abel

/-- Coordinate target space `ℝ⁴ × ℝ³` for `QuaternionicHeisenberg 1`. -/
abbrev CoordSpaceOne : Type := (Fin 4 → ℝ) × (Fin 3 → ℝ)

/-- Coordinate equivalence `QuaternionicHeisenberg 1 ≃ ℝ⁴ × ℝ³`. -/
def coordsOne : QuaternionicHeisenberg 1 ≃ CoordSpaceOne where
  toFun p :=
    (fun k : Fin 4 ↦ match k with
      | 0 => (p.horiz.ofLp 0).re | 1 => (p.horiz.ofLp 0).imI
      | 2 => (p.horiz.ofLp 0).imJ | 3 => (p.horiz.ofLp 0).imK,
      p.vert.ofLp)
  invFun x :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟨x.1 0, x.1 1, x.1 2, x.1 3⟩), WithLp.toLp 2 x.2⟩
  left_inv p := by
    refine QuaternionicHeisenberg.ext (PiLp.ext fun j ↦ ?_) rfl
    fin_cases j; ext <;> rfl
  right_inv x := Prod.ext (funext fun k ↦ by fin_cases k <;> rfl) rfl

@[simp, grind =]
theorem coordsOne_apply (p : QuaternionicHeisenberg 1) :
    coordsOne p =
      (fun k : Fin 4 ↦ match k with
        | 0 => (p.horiz.ofLp 0).re | 1 => (p.horiz.ofLp 0).imI
        | 2 => (p.horiz.ofLp 0).imJ | 3 => (p.horiz.ofLp 0).imK,
        p.vert.ofLp) := by rfl

@[simp, grind =]
theorem coordsOne_symm_apply (x : CoordSpaceOne) :
    coordsOne.symm x =
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟨x.1 0, x.1 1, x.1 2, x.1 3⟩), WithLp.toLp 2 x.2⟩ := by rfl

/-- Equivalence between `C^m` regularity in `coordsOne` and in
`QuaternionicHeisenberg.homeomorphEuclideanProd`. -/
theorem contDiffAt_homeomorphEuclideanProd_iff {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (f ∘ coordsOne.symm) (coordsOne p) ↔
      ContDiffAt ℝ m (f ∘ QuaternionicHeisenberg.homeomorphEuclideanProd.symm)
        (QuaternionicHeisenberg.homeomorphEuclideanProd p) := by
  let E := (Fin 1 → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3)
  let L : E ≃L[ℝ] CoordSpaceOne :=
    { toFun := fun y ↦ (fun k ↦ (y.1 0).ofLp k, y.2.ofLp)
      invFun := fun x ↦ (fun _ ↦ WithLp.toLp 2 x.1, WithLp.toLp 2 x.2)
      left_inv := fun y ↦ Prod.ext (funext fun j ↦ by fin_cases j; rfl) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ rfl) rfl
      map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ rfl) rfl
      continuous_toFun :=
        ((continuous_pi fun k ↦
            (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).comp
              ((continuous_apply (0 : Fin 1)).comp continuous_fst)).prodMk
          ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp continuous_snd))
      continuous_invFun :=
        ((continuous_pi fun _ ↦
            (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp continuous_fst).prodMk
          ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp continuous_snd)) }
  have hL_apply : ∀ q : QuaternionicHeisenberg 1,
      L (QuaternionicHeisenberg.homeomorphEuclideanProd q) = coordsOne q := fun q ↦ by
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · simp only [L, ContinuousLinearEquiv.coe_mk,
        QuaternionicHeisenberg.homeomorphEuclideanProd_apply, coordsOne_apply]
      fin_cases k <;> rfl
    · simp [L, QuaternionicHeisenberg.homeomorphEuclideanProd_apply]
  have hsymm1 : ⇑(QuaternionicHeisenberg.homeomorphEuclideanProd (n := 1)).symm =
      coordsOne.symm ∘ L := funext fun y ↦ coordsOne.injective <| by
    rw [Function.comp_apply, coordsOne.apply_symm_apply, ← hL_apply,
      QuaternionicHeisenberg.homeomorphEuclideanProd.apply_symm_apply]
  have hsymm2 : ⇑coordsOne.symm =
      ⇑(QuaternionicHeisenberg.homeomorphEuclideanProd (n := 1)).symm ∘ L.symm := funext fun x ↦ by
    rw [hsymm1, Function.comp_assoc]; simp
  constructor
  · intro h
    rw [hsymm1, ← Function.comp_assoc]
    rw [← hL_apply p] at h
    exact h.comp _ L.toContinuousLinearMap.contDiff.contDiffAt
  · intro h
    have hp : QuaternionicHeisenberg.homeomorphEuclideanProd p = L.symm (coordsOne p) := by
      rw [← hL_apply p, L.symm_apply_apply]
    rw [hsymm2, ← Function.comp_assoc]
    rw [hp] at h
    exact h.comp _ L.symm.toContinuousLinearMap.contDiff.contDiffAt

/-- Explicit left-invariant horizontal vector fields `X_0, X_1, X_2, X_3` on
`QuaternionicHeisenberg 1` generated by `mulAlt` (lines 101–104). -/
noncomputable def paperX (k : Fin 4) (f : QuaternionicHeisenberg 1 → ℝ)
    (p : QuaternionicHeisenberg 1) : ℝ :=
  deriv (fun s : ℝ ↦
    f (mulAlt p ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ s • quatBasis k), 0⟩)) 0

/-- Definitional unfolding of `paperX`. -/
theorem paperX_def (k : Fin 4) (f : QuaternionicHeisenberg 1 → ℝ)
    (p : QuaternionicHeisenberg 1) :
    paperX k f p =
      deriv (fun s : ℝ ↦
        f (mulAlt p ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ s • quatBasis k), 0⟩)) 0 := by rfl

private noncomputable def paperDir (k : Fin 4) (q : CoordSpaceOne) : CoordSpaceOne :=
  (Pi.single k 1, fun a : Fin 3 ↦ match k, a with
    | 0, 0 => -2 * q.1 1 | 0, 1 => -2 * q.1 2 | 0, 2 => -2 * q.1 3
    | 1, 0 =>  2 * q.1 0 | 1, 1 => -2 * q.1 3 | 1, 2 =>  2 * q.1 2
    | 2, 0 =>  2 * q.1 3 | 2, 1 =>  2 * q.1 0 | 2, 2 => -2 * q.1 1
    | 3, 0 => -2 * q.1 2 | 3, 1 =>  2 * q.1 1 | 3, 2 =>  2 * q.1 0)

private noncomputable def linPaperDir (k : Fin 4) : CoordSpaceOne →L[ℝ] CoordSpaceOne :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (0, (paperDir k q).2)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (funext fun a ↦ by
        fin_cases k <;> fin_cases a <;> dsimp [paperDir] <;> ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (funext fun a ↦ by
        fin_cases k <;> fin_cases a <;> dsimp [paperDir] <;> ring) }

@[simp]
private theorem linPaperDir_apply (k : Fin 4) (q : CoordSpaceOne) :
    linPaperDir k q = (0, (paperDir k q).2) := by rfl

private theorem hasFDerivAt_paperDir (k : Fin 4) (q : CoordSpaceOne) :
    HasFDerivAt (paperDir k) (linPaperDir k) q := by
  have h_eq : paperDir k = fun w ↦ (Pi.single k 1, (0 : Fin 3 → ℝ)) + linPaperDir k w :=
    funext fun _ ↦ Prod.ext (funext fun _ ↦ by simp [paperDir])
      (funext fun _ ↦ by simp [paperDir])
  rw [h_eq]
  exact (linPaperDir k).hasFDerivAt.const_add _

private theorem coordsOne_mulAlt_curve (k : Fin 4) (p : QuaternionicHeisenberg 1) (s : ℝ) :
    coordsOne (mulAlt p ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ s • quatBasis k), 0⟩) =
      coordsOne p + s • paperDir k (coordsOne p) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)
  · fin_cases k <;> fin_cases i <;>
      simp [coordsOne, mulAlt, quatBasis, paperDir]
  · fin_cases k <;> fin_cases a <;>
      simp [coordsOne, mulAlt, quatDotAlt_def, quatBasis, paperDir,
        QuaternionicHeisenberg.quatIm_apply_zero, QuaternionicHeisenberg.quatIm_apply_one,
        QuaternionicHeisenberg.quatIm_apply_two] <;> ring

private theorem deriv_along_coordsOne {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p))
    {v : CoordSpaceOne} {γ : ℝ → QuaternionicHeisenberg 1}
    (hγ : ∀ s, coordsOne (γ s) = coordsOne p + s • v) :
    deriv (fun s : ℝ ↦ f (γ s)) 0 = fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p) v := by
  rw [show (fun s : ℝ ↦ f (γ s)) = fun s ↦ (f ∘ coordsOne.symm) (coordsOne p + s • v) by
    ext s; simp only [Function.comp_apply, ← hγ s, coordsOne.symm_apply_apply]]
  have hline : HasDerivAt (fun s : ℝ ↦ coordsOne p + s • v) v 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (coordsOne p)
  exact ((by simpa using hf.hasFDerivAt :
    HasFDerivAt (f ∘ coordsOne.symm) (fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p))
      (coordsOne p + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) hline).deriv

/-- Coordinate formula for `vertField a` on `QuaternionicHeisenberg 1`. -/
theorem vertField_one_eq_fderiv (a : Fin 3) {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p)) :
    vertField a f p = fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p) (0, Pi.single a 1) := by
  refine deriv_along_coordsOne hf (v := (0, Pi.single a 1)) fun s ↦ ?_
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> simp [coordsOne]
  · fin_cases i <;> fin_cases a <;> simp [coordsOne]

private theorem paperX_eq_fderiv_dir {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p)) (k : Fin 4) :
    paperX k f p = fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p) (paperDir k (coordsOne p)) :=
  deriv_along_coordsOne hf (coordsOne_mulAlt_curve k p)

private theorem paperX_decomp_aux {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p))
    (k : Fin 4) (c0 c1 c2 : ℝ)
    (h0 : (paperDir k (coordsOne p)).2 0 = c0) (h1 : (paperDir k (coordsOne p)).2 1 = c1)
    (h2 : (paperDir k (coordsOne p)).2 2 = c2) :
    paperX k f p = fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p) (Pi.single k 1, 0) +
      c0 * vertField 0 f p + c1 * vertField 1 f p + c2 * vertField 2 f p := by
  have hv : paperDir k (coordsOne p) = (Pi.single k 1, 0) +
      c0 • ((0, Pi.single 0 1) : CoordSpaceOne) +
      c1 • ((0, Pi.single 1 1) : CoordSpaceOne) +
      c2 • ((0, Pi.single 2 1) : CoordSpaceOne) := by
    refine Prod.ext (funext fun i ↦ by simp [paperDir]) (funext fun a ↦ ?_)
    fin_cases a
    · simp [← h0]
    · simp [← h1]
    · simp [← h2]
  rw [paperX_eq_fderiv_dir hf k, vertField_one_eq_fderiv 0 hf, vertField_one_eq_fderiv 1 hf,
    vertField_one_eq_fderiv 2 hf, hv, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Explicit coordinate formula for `paperX 0` (line 101):
`X_0 = ∂_0 - 2 x_1 T_1 - 2 x_2 T_2 - 2 x_3 T_3`. -/
theorem paperX_zero_eq_fderiv {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p)) :
    let F := f ∘ coordsOne.symm
    let x := (coordsOne p).1
    paperX 0 f p = fderiv ℝ F (coordsOne p) (Pi.single 0 1, 0) -
      2 * x 1 * vertField 0 f p - 2 * x 2 * vertField 1 f p - 2 * x 3 * vertField 2 f p := by
  intro F x
  rw [paperX_decomp_aux hf 0 (-2 * x 1) (-2 * x 2) (-2 * x 3) rfl rfl rfl]; ring

/-- Explicit coordinate formula for `paperX 1` (line 102):
`X_1 = ∂_1 + 2 x_0 T_1 - 2 x_3 T_2 + 2 x_2 T_3`. -/
theorem paperX_one_eq_fderiv {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p)) :
    let F := f ∘ coordsOne.symm
    let x := (coordsOne p).1
    paperX 1 f p = fderiv ℝ F (coordsOne p) (Pi.single 1 1, 0) +
      2 * x 0 * vertField 0 f p - 2 * x 3 * vertField 1 f p + 2 * x 2 * vertField 2 f p := by
  intro F x
  rw [paperX_decomp_aux hf 1 (2 * x 0) (-2 * x 3) (2 * x 2) rfl rfl rfl]; ring

/-- Explicit coordinate formula for `paperX 2` (line 103):
`X_2 = ∂_2 + 2 x_3 T_1 + 2 x_0 T_2 - 2 x_1 T_3`. -/
theorem paperX_two_eq_fderiv {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p)) :
    let F := f ∘ coordsOne.symm
    let x := (coordsOne p).1
    paperX 2 f p = fderiv ℝ F (coordsOne p) (Pi.single 2 1, 0) +
      2 * x 3 * vertField 0 f p + 2 * x 0 * vertField 1 f p - 2 * x 1 * vertField 2 f p := by
  intro F x
  rw [paperX_decomp_aux hf 2 (2 * x 3) (2 * x 0) (-2 * x 1) rfl rfl rfl]; ring

/-- Explicit coordinate formula for `paperX 3` (line 104):
`X_3 = ∂_3 - 2 x_2 T_1 + 2 x_1 T_2 + 2 x_0 T_3`. -/
theorem paperX_three_eq_fderiv {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p)) :
    let F := f ∘ coordsOne.symm
    let x := (coordsOne p).1
    paperX 3 f p = fderiv ℝ F (coordsOne p) (Pi.single 3 1, 0) -
      2 * x 2 * vertField 0 f p + 2 * x 1 * vertField 1 f p + 2 * x 0 * vertField 2 f p := by
  intro F x
  rw [paperX_decomp_aux hf 3 (-2 * x 2) (2 * x 1) (2 * x 0) rfl rfl rfl]; ring

private theorem eventually_differentiableAt_of_contDiffAt_two
    {F : CoordSpaceOne → ℝ} {q : CoordSpaceOne} (hF : ContDiffAt ℝ 2 F q) :
    ∀ᶠ w in 𝓝 q, DifferentiableAt ℝ F w := by
  obtain ⟨u, hu, h'u⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hu with ⟨v, hv, hv_open, hqv⟩
  filter_upwards [hv_open.mem_nhds hqv] with w hw
  exact ((h'u.mono hv w hw).contDiffAt (hv_open.mem_nhds hw)).differentiableAt two_ne_zero

private theorem deriv_along_dir {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p))
    (D : QuaternionicHeisenberg 1 → ℝ) (V : CoordSpaceOne → CoordSpaceOne)
    (L : CoordSpaceOne →L[ℝ] CoordSpaceOne) (hV : HasFDerivAt V L (coordsOne p))
    (hD : ∀ ξ, DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne ξ) →
      D ξ = fderiv ℝ (f ∘ coordsOne.symm) (coordsOne ξ) (V (coordsOne ξ)))
    (w : CoordSpaceOne) (g : ℝ → QuaternionicHeisenberg 1)
    (hg : ∀ s, coordsOne (g s) = coordsOne p + s • w) :
    deriv (fun s : ℝ ↦ D (g s)) 0 =
      fderiv ℝ (fderiv ℝ (f ∘ coordsOne.symm)) (coordsOne p) w (V (coordsOne p)) +
        fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p) (L w) := by
  have hev_s : (fun s : ℝ ↦ D (g s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p + s • w)
        (V (coordsOne p + s • w)) := by
    have hcont : Continuous fun s : ℝ ↦ coordsOne p + s • w :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun s : ℝ ↦ coordsOne p + s • w) (𝓝 0) (𝓝 (coordsOne p)) := by
      simpa only [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hev_q : ∀ᶠ s in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p + s • w) :=
      htend.eventually (eventually_differentiableAt_of_contDiffAt_two hf)
    filter_upwards [hev_q] with s hs
    have hgs := hg s
    rw [hD (g s) (hgs ▸ hs), hgs]
  rw [hev_s.deriv_eq]
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ (f ∘ coordsOne.symm)) (coordsOne p) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hprod : HasFDerivAt (fun q : CoordSpaceOne ↦ fderiv ℝ (f ∘ coordsOne.symm) q (V q))
      ((fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p)).comp L +
        (fderiv ℝ (fderiv ℝ (f ∘ coordsOne.symm)) (coordsOne p)).flip (V (coordsOne p)))
      (coordsOne p + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact hF'_diff.hasFDerivAt.clm_apply hV
  have hline : HasDerivAt (fun s : ℝ ↦ coordsOne p + s • w) w 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (coordsOne p)
  have hder := (hprod.comp_hasDerivAt (0 : ℝ) hline).deriv
  change deriv (fun s : ℝ ↦
      fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p + s • w) (V (coordsOne p + s • w))) 0 =
    ((fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p)).comp L +
      (fderiv ℝ (fderiv ℝ (f ∘ coordsOne.symm)) (coordsOne p)).flip (V (coordsOne p))) w at hder
  rw [hder]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

private theorem paperX_bracket_eq_fderiv (a b : Fin 4) {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    paperX a (paperX b f) p - paperX b (paperX a f) p =
      fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p)
        (linPaperDir b (paperDir a (coordsOne p)) - linPaperDir a (paperDir b (coordsOne p))) := by
  have hab := deriv_along_dir hf (paperX b f) (paperDir b) (linPaperDir b)
    (hasFDerivAt_paperDir b _) (fun _ h ↦ paperX_eq_fderiv_dir h b)
    (paperDir a (coordsOne p))
    (fun s ↦ mulAlt p ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ s • quatBasis a), 0⟩)
    (coordsOne_mulAlt_curve a p)
  have hba := deriv_along_dir hf (paperX a f) (paperDir a) (linPaperDir a)
    (hasFDerivAt_paperDir a _) (fun _ h ↦ paperX_eq_fderiv_dir h a)
    (paperDir b (coordsOne p))
    (fun s ↦ mulAlt p ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ s • quatBasis b), 0⟩)
    (coordsOne_mulAlt_curve b p)
  rw [paperX_def, hab, paperX_def, hba,
    hf.isSymmSndFDerivAt (by simp) (paperDir a (coordsOne p)) (paperDir b (coordsOne p)),
    map_sub]
  ring

private theorem bracket_paperX_aux (a b : Fin 4) (j : Fin 3)
    {f : QuaternionicHeisenberg 1 → ℝ} {p : QuaternionicHeisenberg 1}
    (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p))
    (hvec : (linPaperDir b (paperDir a (coordsOne p)) -
      linPaperDir a (paperDir b (coordsOne p))).2 = (4 : ℝ) • Pi.single j 1) :
    paperX a (paperX b f) p - paperX b (paperX a f) p = 4 * vertField j f p := by
  have hv : linPaperDir b (paperDir a (coordsOne p)) -
      linPaperDir a (paperDir b (coordsOne p)) = (4 : ℝ) • (0, Pi.single j 1) :=
    Prod.ext (by simp) hvec
  rw [paperX_bracket_eq_fderiv a b hf,
    vertField_one_eq_fderiv j (hf.differentiableAt two_ne_zero), hv, map_smul, smul_eq_mul]

/-- Commutation relation `[X_0, X_1] f = 4 T_1 f` (line 110). -/
theorem bracket_paperX_zero_one {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    paperX 0 (paperX 1 f) p - paperX 1 (paperX 0 f) p = 4 * vertField 0 f p :=
  bracket_paperX_aux 0 1 0 hf
    (funext fun i ↦ by fin_cases i <;> simp [linPaperDir_apply, paperDir]; ring)

/-- Commutation relation `[X_3, X_2] f = 4 T_1 f` (line 110). -/
theorem bracket_paperX_three_two {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    paperX 3 (paperX 2 f) p - paperX 2 (paperX 3 f) p = 4 * vertField 0 f p :=
  bracket_paperX_aux 3 2 0 hf
    (funext fun i ↦ by fin_cases i <;> simp [linPaperDir_apply, paperDir]; ring)

/-- Commutation relation `[X_0, X_2] f = 4 T_2 f` (line 110). -/
theorem bracket_paperX_zero_two {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    paperX 0 (paperX 2 f) p - paperX 2 (paperX 0 f) p = 4 * vertField 1 f p :=
  bracket_paperX_aux 0 2 1 hf
    (funext fun i ↦ by fin_cases i <;> simp [linPaperDir_apply, paperDir]; ring)

/-- Commutation relation `[X_1, X_3] f = 4 T_2 f` (line 110). -/
theorem bracket_paperX_one_three {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    paperX 1 (paperX 3 f) p - paperX 3 (paperX 1 f) p = 4 * vertField 1 f p :=
  bracket_paperX_aux 1 3 1 hf
    (funext fun i ↦ by fin_cases i <;> simp [linPaperDir_apply, paperDir]; ring)

/-- Commutation relation `[X_0, X_3] f = 4 T_3 f` (line 110). -/
theorem bracket_paperX_zero_three {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    paperX 0 (paperX 3 f) p - paperX 3 (paperX 0 f) p = 4 * vertField 2 f p :=
  bracket_paperX_aux 0 3 2 hf
    (funext fun i ↦ by fin_cases i <;> simp [linPaperDir_apply, paperDir]; ring)

/-- Commutation relation `[X_2, X_1] f = 4 T_3 f` (line 110). -/
theorem bracket_paperX_two_one {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    paperX 2 (paperX 1 f) p - paperX 1 (paperX 2 f) p = 4 * vertField 2 f p :=
  bracket_paperX_aux 2 1 2 hf
    (funext fun i ↦ by fin_cases i <;> simp [linPaperDir_apply, paperDir]; ring)

private noncomputable def horizDir (k : Fin 4) (q : CoordSpaceOne) : CoordSpaceOne :=
  (Pi.single k 1, fun a : Fin 3 ↦ match k, a with
    | 0, 0 => -2 * q.1 1 | 0, 1 => -2 * q.1 2 | 0, 2 => -2 * q.1 3
    | 1, 0 =>  2 * q.1 0 | 1, 1 =>  2 * q.1 3 | 1, 2 => -2 * q.1 2
    | 2, 0 => -2 * q.1 3 | 2, 1 =>  2 * q.1 0 | 2, 2 =>  2 * q.1 1
    | 3, 0 =>  2 * q.1 2 | 3, 1 => -2 * q.1 1 | 3, 2 =>  2 * q.1 0)

private noncomputable def linHorizDir (k : Fin 4) : CoordSpaceOne →L[ℝ] CoordSpaceOne :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (0, (horizDir k q).2)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (funext fun a ↦ by
        fin_cases k <;> fin_cases a <;> dsimp [horizDir] <;> ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (funext fun a ↦ by
        fin_cases k <;> fin_cases a <;> dsimp [horizDir] <;> ring) }

@[simp]
private theorem linHorizDir_apply (k : Fin 4) (q : CoordSpaceOne) :
    linHorizDir k q = (0, (horizDir k q).2) := by rfl

private theorem hasFDerivAt_horizDir (k : Fin 4) (q : CoordSpaceOne) :
    HasFDerivAt (horizDir k) (linHorizDir k) q := by
  have h_eq : horizDir k = fun w ↦ (Pi.single k 1, (0 : Fin 3 → ℝ)) + linHorizDir k w :=
    funext fun _ ↦ Prod.ext (funext fun _ ↦ by simp [horizDir])
      (funext fun _ ↦ by simp [horizDir])
  rw [h_eq]
  exact (linHorizDir k).hasFDerivAt.const_add _

private theorem coordsOne_mul_curve (k : Fin 4) (p : QuaternionicHeisenberg 1) (s : ℝ) :
    coordsOne (p * ⟨WithLp.toLp 2 (Pi.single 0 (s • quatBasis k)), 0⟩) =
      coordsOne p + s • horizDir k (coordsOne p) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)
  · fin_cases k <;> fin_cases i <;>
      simp [coordsOne, QuaternionicHeisenberg.mul_horiz, quatBasis, horizDir]
  · fin_cases k <;> fin_cases a <;>
      simp [coordsOne, QuaternionicHeisenberg.mul_vert, QuaternionicHeisenberg.quatDot_def,
        quatBasis, horizDir, QuaternionicHeisenberg.quatIm_apply_zero,
        QuaternionicHeisenberg.quatIm_apply_one, QuaternionicHeisenberg.quatIm_apply_two] <;>
      ring

private theorem horizField_one_eq_fderiv_dir {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1}
    (hf : DifferentiableAt ℝ (f ∘ coordsOne.symm) (coordsOne p)) (k : Fin 4) :
    horizField 0 k f p =
      fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p) (horizDir k (coordsOne p)) :=
  deriv_along_coordsOne hf (coordsOne_mul_curve k p)

private theorem horizField_bracket_eq_fderiv (a b : Fin 4) {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    horizField 0 a (horizField 0 b f) p - horizField 0 b (horizField 0 a f) p =
      fderiv ℝ (f ∘ coordsOne.symm) (coordsOne p)
        (linHorizDir b (horizDir a (coordsOne p)) - linHorizDir a (horizDir b (coordsOne p))) := by
  have hab := deriv_along_dir hf (horizField 0 b f) (horizDir b) (linHorizDir b)
    (hasFDerivAt_horizDir b _) (fun _ h ↦ horizField_one_eq_fderiv_dir h b)
    (horizDir a (coordsOne p))
    (fun s ↦ p * ⟨WithLp.toLp 2 (Pi.single 0 (s • quatBasis a)), 0⟩)
    (coordsOne_mul_curve a p)
  have hba := deriv_along_dir hf (horizField 0 a f) (horizDir a) (linHorizDir a)
    (hasFDerivAt_horizDir a _) (fun _ h ↦ horizField_one_eq_fderiv_dir h a)
    (horizDir b (coordsOne p))
    (fun s ↦ p * ⟨WithLp.toLp 2 (Pi.single 0 (s • quatBasis b)), 0⟩)
    (coordsOne_mul_curve b p)
  rw [horizField_def, hab, horizField_def, hba,
    hf.isSymmSndFDerivAt (by simp) (horizDir a (coordsOne p)) (horizDir b (coordsOne p)),
    map_sub]
  ring

private theorem bracket_horizField_aux (a b : Fin 4) (c : ℝ) (j : Fin 3)
    {f : QuaternionicHeisenberg 1 → ℝ} {p : QuaternionicHeisenberg 1}
    (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p))
    (hvec : (linHorizDir b (horizDir a (coordsOne p)) -
      linHorizDir a (horizDir b (coordsOne p))).2 = c • Pi.single j 1) :
    horizField 0 a (horizField 0 b f) p - horizField 0 b (horizField 0 a f) p =
      c * vertField j f p := by
  have hv : linHorizDir b (horizDir a (coordsOne p)) -
      linHorizDir a (horizDir b (coordsOne p)) = c • (0, Pi.single j 1) :=
    Prod.ext (by simp) hvec
  rw [horizField_bracket_eq_fderiv a b hf,
    vertField_one_eq_fderiv j (hf.differentiableAt two_ne_zero), hv, map_smul, smul_eq_mul]

/-- Sign reversal under line 88's `QuaternionicHeisenberg.mul` (`n = 1`):
`[X_0^0, X_0^a] = 4 T_a` while `[X_0^3, X_0^2] = -4 T_1`, `[X_0^1, X_0^3] = -4 T_2`, and
`[X_0^2, X_0^1] = -4 T_3`. -/
theorem bracket_horizField_sign_reversal {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    (horizField 0 0 (horizField 0 1 f) p - horizField 0 1 (horizField 0 0 f) p =
      4 * vertField 0 f p) ∧
    (horizField 0 3 (horizField 0 2 f) p - horizField 0 2 (horizField 0 3 f) p =
      -4 * vertField 0 f p) ∧
    (horizField 0 0 (horizField 0 2 f) p - horizField 0 2 (horizField 0 0 f) p =
      4 * vertField 1 f p) ∧
    (horizField 0 1 (horizField 0 3 f) p - horizField 0 3 (horizField 0 1 f) p =
      -4 * vertField 1 f p) ∧
    (horizField 0 0 (horizField 0 3 f) p - horizField 0 3 (horizField 0 0 f) p =
      4 * vertField 2 f p) ∧
    (horizField 0 2 (horizField 0 1 f) p - horizField 0 1 (horizField 0 2 f) p =
      -4 * vertField 2 f p) :=
  ⟨bracket_horizField_aux 0 1 4 0 hf
      (funext fun i ↦ by fin_cases i <;> simp [linHorizDir_apply, horizDir]; ring),
   bracket_horizField_aux 3 2 (-4) 0 hf
      (funext fun i ↦ by fin_cases i <;> simp [linHorizDir_apply, horizDir]; ring),
   bracket_horizField_aux 0 2 4 1 hf
      (funext fun i ↦ by fin_cases i <;> simp [linHorizDir_apply, horizDir]; ring),
   bracket_horizField_aux 1 3 (-4) 1 hf
      (funext fun i ↦ by fin_cases i <;> simp [linHorizDir_apply, horizDir]; ring),
   bracket_horizField_aux 0 3 4 2 hf
      (funext fun i ↦ by fin_cases i <;> simp [linHorizDir_apply, horizDir]; ring),
   bracket_horizField_aux 2 1 (-4) 2 hf
      (funext fun i ↦ by fin_cases i <;> simp [linHorizDir_apply, horizDir]; ring)⟩

/-- The Kohn-Laplacian `Δ_{ℍ×ℝ³} = X_0^2 + X_1^2 + X_2^2 + X_3^2` on
`QuaternionicHeisenberg 1`. -/
noncomputable def kohnLaplacian (f : QuaternionicHeisenberg 1 → ℝ)
    (p : QuaternionicHeisenberg 1) : ℝ :=
  ∑ k : Fin 4, paperX k (paperX k f) p

/-- Definitional unfolding of `kohnLaplacian`. -/
theorem kohnLaplacian_def (f : QuaternionicHeisenberg 1 → ℝ)
    (p : QuaternionicHeisenberg 1) :
    kohnLaplacian f p = ∑ k : Fin 4, paperX k (paperX k f) p := by rfl

/-- Exact repaired coordinate formula for `-kohnLaplacian f p` on `C^2` functions:
`-Δ_x F - 4 * ‖x‖^2 * Δ_t F - 4 * (C_1 T_1 F + C_2 T_2 F + C_3 T_3 F)`. -/
theorem neg_kohnLaplacian_eq_fderiv {f : QuaternionicHeisenberg 1 → ℝ}
    {p : QuaternionicHeisenberg 1} (hf : ContDiffAt ℝ 2 (f ∘ coordsOne.symm) (coordsOne p)) :
    let F := f ∘ coordsOne.symm
    let H := fderiv ℝ (fderiv ℝ F) (coordsOne p)
    let x := (coordsOne p).1
    let dx : Fin 4 → CoordSpaceOne := fun k ↦ (Pi.single k 1, 0)
    let dt : Fin 3 → CoordSpaceOne := fun a ↦ (0, Pi.single a 1);
    (-kohnLaplacian f p) =
      -(∑ k : Fin 4, H (dx k) (dx k)) -
        4 * ‖p.horiz‖ ^ 2 * (∑ a : Fin 3, H (dt a) (dt a)) -
        4 * ((-x 1 * H (dx 0) (dt 0) + x 0 * H (dx 1) (dt 0) +
              x 3 * H (dx 2) (dt 0) - x 2 * H (dx 3) (dt 0)) +
             (-x 2 * H (dx 0) (dt 1) - x 3 * H (dx 1) (dt 1) +
              x 0 * H (dx 2) (dt 1) + x 1 * H (dx 3) (dt 1)) +
             (-x 3 * H (dx 0) (dt 2) + x 2 * H (dx 1) (dt 2) -
              x 1 * H (dx 2) (dt 2) + x 0 * H (dx 3) (dt 2))) := by
  intro F H x dx dt
  have hsq : ∀ k : Fin 4, paperX k (paperX k f) p =
      H (paperDir k (coordsOne p)) (paperDir k (coordsOne p)) := fun k ↦ by
    have h := deriv_along_dir hf (paperX k f) (paperDir k) (linPaperDir k)
      (hasFDerivAt_paperDir k _) (fun _ hd ↦ paperX_eq_fderiv_dir hd k)
      (paperDir k (coordsOne p))
      (fun s ↦ mulAlt p ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ s • quatBasis k), 0⟩)
      (coordsOne_mulAlt_curve k p)
    have hvan : linPaperDir k (paperDir k (coordsOne p)) = 0 :=
      Prod.ext (by simp)
        (funext fun i ↦ by fin_cases k <;> fin_cases i <;> simp [linPaperDir_apply, paperDir])
    rw [paperX_def, h, hvan, map_zero, add_zero]
  have hnorm : ‖p.horiz‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simp only [x, coordsOne_apply]
  have hsymm : ∀ u v : CoordSpaceOne, H u v = H v u := fun u v ↦
    hf.isSymmSndFDerivAt (by simp) u v
  have hdir (k : Fin 4) : paperDir k (coordsOne p) = match k with
      | 0 => dx 0 + (-2 * x 1) • dt 0 + (-2 * x 2) • dt 1 + (-2 * x 3) • dt 2
      | 1 => dx 1 + (2 * x 0) • dt 0 + (-2 * x 3) • dt 1 + (2 * x 2) • dt 2
      | 2 => dx 2 + (2 * x 3) • dt 0 + (2 * x 0) • dt 1 + (-2 * x 1) • dt 2
      | 3 => dx 3 + (-2 * x 2) • dt 0 + (2 * x 1) • dt 1 + (2 * x 0) • dt 2 := by
    fin_cases k <;> refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      fin_cases i <;> simp [paperDir, dx, dt, x]
  rw [kohnLaplacian_def, Fin.sum_univ_four, hsq 0, hsq 1, hsq 2, hsq 3,
    Fin.sum_univ_four, Fin.sum_univ_three, hdir 0, hdir 1, hdir 2, hdir 3, hnorm]
  dsimp only
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hsymm (dt 0) (dx 0), hsymm (dt 1) (dx 0), hsymm (dt 2) (dx 0),
    hsymm (dt 0) (dx 1), hsymm (dt 1) (dx 1), hsymm (dt 2) (dx 1),
    hsymm (dt 0) (dx 2), hsymm (dt 1) (dx 2), hsymm (dt 2) (dx 2),
    hsymm (dt 0) (dx 3), hsymm (dt 1) (dx 3), hsymm (dt 2) (dx 3),
    hsymm (dt 1) (dt 0), hsymm (dt 2) (dt 0), hsymm (dt 2) (dt 1)]
  ring

/-- Literal right-hand side written in lines 94–96 of the paper for `-Δ` (erroneously containing
`+4|x|^2 Δ_t` and `+1 · C_a T_a`). -/
noncomputable def literalKohnLaplacianRHS (f : QuaternionicHeisenberg 1 → ℝ)
    (p : QuaternionicHeisenberg 1) : ℝ :=
  let F := f ∘ coordsOne.symm
  let H := fderiv ℝ (fderiv ℝ F) (coordsOne p)
  let x := (coordsOne p).1
  let dx : Fin 4 → CoordSpaceOne := fun k ↦ (Pi.single k 1, 0)
  let dt : Fin 3 → CoordSpaceOne := fun a ↦ (0, Pi.single a 1);
  (-(∑ k : Fin 4, H (dx k) (dx k))) + 4 * ‖p.horiz‖ ^ 2 * (∑ a : Fin 3, H (dt a) (dt a)) +
    ((-x 1 * H (dx 0) (dt 0) + x 0 * H (dx 1) (dt 0) +
      x 3 * H (dx 2) (dt 0) - x 2 * H (dx 3) (dt 0)) +
     (-x 2 * H (dx 0) (dt 1) - x 3 * H (dx 1) (dt 1) +
      x 0 * H (dx 2) (dt 1) + x 1 * H (dx 3) (dt 1)) +
     (-x 3 * H (dx 0) (dt 2) + x 2 * H (dx 1) (dt 2) -
      x 1 * H (dx 2) (dt 2) + x 0 * H (dx 3) (dt 2)))

/-- Definitional unfolding of `literalKohnLaplacianRHS`. -/
theorem literalKohnLaplacianRHS_def (f : QuaternionicHeisenberg 1 → ℝ)
    (p : QuaternionicHeisenberg 1) :
    literalKohnLaplacianRHS f p =
      let F := f ∘ coordsOne.symm
      let H := fderiv ℝ (fderiv ℝ F) (coordsOne p)
      let x := (coordsOne p).1
      let dx : Fin 4 → CoordSpaceOne := fun k ↦ (Pi.single k 1, 0)
      let dt : Fin 3 → CoordSpaceOne := fun a ↦ (0, Pi.single a 1);
      (-(∑ k : Fin 4, H (dx k) (dx k))) + 4 * ‖p.horiz‖ ^ 2 * (∑ a : Fin 3, H (dt a) (dt a)) +
        ((-x 1 * H (dx 0) (dt 0) + x 0 * H (dx 1) (dt 0) +
          x 3 * H (dx 2) (dt 0) - x 2 * H (dx 3) (dt 0)) +
         (-x 2 * H (dx 0) (dt 1) - x 3 * H (dx 1) (dt 1) +
          x 0 * H (dx 2) (dt 1) + x 1 * H (dx 3) (dt 1)) +
         (-x 3 * H (dx 0) (dt 2) + x 2 * H (dx 1) (dt 2) -
          x 1 * H (dx 2) (dt 2) + x 0 * H (dx 3) (dt 2))) := by rfl

/-- **Source erratum disproof (lines 94–96)**: the literal formula `literalKohnLaplacianRHS` does
not equal `-kohnLaplacian f p` even on smooth polynomials. -/
theorem literalKohnLaplacianRHS_ne :
    ∃ (f : QuaternionicHeisenberg 1 → ℝ) (p : QuaternionicHeisenberg 1),
      ContDiff ℝ ⊤ (f ∘ coordsOne.symm) ∧
        -kohnLaplacian f p ≠ literalKohnLaplacianRHS f p := by
  let f : QuaternionicHeisenberg 1 → ℝ := fun q ↦ (q.vert 0) ^ 2
  let p : QuaternionicHeisenberg 1 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℍ)), 0⟩
  have hF_eq : f ∘ coordsOne.symm = fun z : CoordSpaceOne ↦ (z.2 0) ^ 2 := funext fun _ ↦ rfl
  have hF_smooth : ContDiff ℝ ⊤ (f ∘ coordsOne.symm) := by
    rw [hF_eq]
    exact ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd).pow 2
  have hp_norm : ‖p.horiz‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [p]
  let L : CoordSpaceOne →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 3 → ℝ))
  have hF_fderiv : fderiv ℝ (f ∘ coordsOne.symm) = fun z : CoordSpaceOne ↦ (2 * z.2 0) • L := by
    funext z
    have hmul : HasFDerivAt (fun w : CoordSpaceOne ↦ L w * L w) (L z • L + L z • L) z :=
      L.hasFDerivAt.mul L.hasFDerivAt
    have heq : (fun w : CoordSpaceOne ↦ L w * L w) = f ∘ coordsOne.symm := funext fun w ↦ by
      rw [hF_eq]; simp [L, sq]
    rw [heq] at hmul; rw [hmul.fderiv]
    apply ContinuousLinearMap.ext; intro v; simp [L, two_mul]; ring
  have hH : fderiv ℝ (fderiv ℝ (f ∘ coordsOne.symm)) (coordsOne p) =
      (2 : ℝ) • L.smulRight L := by
    have hsmul : HasFDerivAt (fun z : CoordSpaceOne ↦ (2 * L z) • L)
        (((2 : ℝ) • L).smulRight L) (coordsOne p) :=
      (((2 : ℝ) • L).hasFDerivAt).smul_const L
    have heq : (fun z : CoordSpaceOne ↦ (2 * L z) • L) = fderiv ℝ (f ∘ coordsOne.symm) := by
      funext z; rw [hF_fderiv]; rfl
    rw [heq] at hsmul; rw [hsmul.fderiv]
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    simp [L]; ring
  refine ⟨f, p, hF_smooth, ?_⟩
  rw [neg_kohnLaplacian_eq_fderiv (hF_smooth.contDiffAt.of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)),
    literalKohnLaplacianRHS_def, hp_norm]
  dsimp only
  rw [hH]
  simp [L, Fin.sum_univ_three]
  norm_num

end VectorFields

/-! ### 2. Parabolic Dilation Convention Discrepancy (`line 112` vs. `line 136`) -/

section DilationDiscrepancy

/-- Introduction dilation formula from line 112: `δ_ρ(u, t) = (√ρ • u, ρ • t)`. -/
noncomputable def dilationIntro {n : ℕ} (ρ : ℝ) (p : QuaternionicHeisenberg n) :
    QuaternionicHeisenberg n :=
  ⟨Real.sqrt ρ • p.horiz, ρ • p.vert⟩

/-- Definitional unfolding of `dilationIntro`. -/
theorem dilationIntro_def {n : ℕ} (ρ : ℝ) (p : QuaternionicHeisenberg n) :
    dilationIntro ρ p = ⟨Real.sqrt ρ • p.horiz, ρ • p.vert⟩ := by rfl

@[simp, grind =] theorem dilationIntro_horiz {n : ℕ} (ρ : ℝ) (p : QuaternionicHeisenberg n) :
    (dilationIntro ρ p).horiz = Real.sqrt ρ • p.horiz := by rfl
@[simp, grind =] theorem dilationIntro_vert {n : ℕ} (ρ : ℝ) (p : QuaternionicHeisenberg n) :
    (dilationIntro ρ p).vert = ρ • p.vert := by rfl

/-- Reparameterization identity: `dilationIntro (r ^ 2) p = QuaternionicHeisenberg.dilation r p`
for all `r ≥ 0`. -/
theorem dilationIntro_sq_eq_dilation {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (p : QuaternionicHeisenberg n) :
    dilationIntro (r ^ 2) p = QuaternionicHeisenberg.dilation r p := by
  refine QuaternionicHeisenberg.ext ?_ ?_
  · simp [QuaternionicHeisenberg.dilation_horiz, Real.sqrt_sq hr]
  · simp [QuaternionicHeisenberg.dilation_vert]

/-- Under `dilationIntro ρ` (`ρ ≥ 0`), `koranyiNorm` scales by `√ρ` rather than `ρ`. -/
theorem koranyiNorm_dilationIntro {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p : QuaternionicHeisenberg n) :
    QuaternionicHeisenberg.koranyiNorm (dilationIntro ρ p) =
      Real.sqrt ρ * QuaternionicHeisenberg.koranyiNorm p := by
  have hr : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have h : dilationIntro (Real.sqrt ρ ^ 2) p = dilationIntro ρ p := by rw [Real.sq_sqrt hρ]
  rw [← h, dilationIntro_sq_eq_dilation hr p, QuaternionicHeisenberg.koranyiNorm_dilation,
    abs_of_nonneg hr]

/-- **Line-112 vs. line-136 discrepancy disproof**: `koranyiNorm` is not degree-1 homogeneous
with respect to the introduction dilation `dilationIntro ρ` (at `ρ = 4`, scaling is `2 ≠ 4`). -/
theorem not_degree_one_koranyiNorm_dilationIntro (n : ℕ) :
    ¬ (∀ ρ : ℝ, 0 < ρ → ∀ p : QuaternionicHeisenberg n,
      QuaternionicHeisenberg.koranyiNorm (dilationIntro ρ p) =
        ρ * QuaternionicHeisenberg.koranyiNorm p) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, EuclideanSpace.single 0 1⟩
  have hp : QuaternionicHeisenberg.koranyiNorm p = 1 := by
    rw [QuaternionicHeisenberg.koranyiNorm_def]; simp [p]
  have h4 := h 4 (by norm_num) p
  rw [koranyiNorm_dilationIntro (by norm_num) p, hp,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h4
  norm_num at h4

end DilationDiscrepancy

end Papers.arxiv_2509_06961
