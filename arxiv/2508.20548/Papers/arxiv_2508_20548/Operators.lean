module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.VladimirovTaibleson.Fourier

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Non-Archimedean Neumann Normal Operator, Strong Problem, and Local Field Integrals

Formalization of Sections 1 and 2 of Alexandra V. Antoniouk and Anatoly N. Kochubei,
*Non-Archimedean Neumann problem: weak and strong solutions* (`arXiv:2508.20548v1`) under
standard Lean axioms: the non-Archimedean Neumann normal operator $\mathcal{N}_\alpha$ on
$K^n \setminus \Omega$, its ultrametric simplification on closed balls $B_N(K^n)$, the strong
non-Archimedean Neumann problem, and the Section 2 Haar volume, exterior power, ball character
integral, and Fourier multiplier identities.

## Main declarations

* `Papers.arxiv_2508_20548.neumannNormalOp`: non-Archimedean Neumann normal operator
  $(\mathcal{N}_\alpha u)(x) = c_{n, \alpha} \int_\Omega (u(x) - u(y))
  \lVert x - y \rVert_{K^n}^{-(n + \alpha)}\, d\mu_{K^n}(y)$
  (`neumannNormalOp_def`, `neumannNormalOp_const`, `neumannNormalOp_smul`,
  `neumannNormalOp_neg`, `neumannNormalOp_add`, `neumannNormalOp_sub`).
* `Papers.arxiv_2508_20548.integrableOn_neumannNormalIntegrand_localClosedBall`,
  `Papers.arxiv_2508_20548.neumannNormalOp_localClosedBall_eq`,
  `Papers.arxiv_2508_20548.neumannNormalOp_indicator_localClosedBall_of_notMem`:
  ultrametric kernel integrability and closed-form evaluation of $\mathcal{N}_\alpha u$
  on $(B_N(K^n))^c$.
* `Papers.arxiv_2508_20548.IsStrongNeumannSol`: strong non-Archimedean Neumann problem
  $D^{\alpha, n} u = f$ on $\Omega$ and $\mathcal{N}_\alpha u = g$ on $\Omega^c$
  (`isStrongNeumannSol_def`, `isStrongNeumannSol_iff`).
* `Papers.arxiv_2508_20548.section2_ball_volume`,
  `Papers.arxiv_2508_20548.section2_exterior_rpow_integral`,
  `Papers.arxiv_2508_20548.section2_ball_char_integral`,
  `Papers.arxiv_2508_20548.section2_vladimirovOpComplex_fourier`:
  Section 2 Haar ball volume, exterior power integral, rank-zero character ball integral,
  and Fourier multiplier representation of $D^{\alpha, n}$ on $\mathcal{D}(K^n)$.

## Source correspondence

* `Neumann_AK-10.tex`:
  - `\eqref{1-2}`: `neumannNormalOp`, `neumannNormalOp_def`, `neumannNormalOp_const`,
    `neumannNormalOp_smul`, `neumannNormalOp_neg`, `neumannNormalOp_add`,
    `neumannNormalOp_sub`, `integrableOn_neumannNormalIntegrand_localClosedBall`,
    `neumannNormalOp_localClosedBall_eq`,
    `neumannNormalOp_indicator_localClosedBall_of_notMem`.
  - `\eqref{1-3}`: `IsStrongNeumannSol`, `isStrongNeumannSol_def`, `isStrongNeumannSol_iff`.
  - `\label{sec2}` (Fourier multiplier): `section2_vladimirovOpComplex_fourier`.
  - `\eqref{2-1}`: `section2_ball_volume`.
  - `\eqref{2-2}`: `section2_exterior_rpow_integral`.
  - `\eqref{2-3}`: `section2_ball_char_integral`, `section2_ball_char_integral_of_le`,
    `section2_ball_char_integral_of_ge`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson

namespace Papers.arxiv_2508_20548

section NeumannNormalOperator

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- The non-Archimedean Neumann normal operator on $K^n \setminus \Omega$:
$$(\mathcal{N}_\alpha u)(x)
  = c_{n, \alpha} \int_\Omega \frac{u(x) - u(y)}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\,
    d\mu_{K^n}(y).$$ -/
noncomputable def neumannNormalOp (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (u : (Fin n → K) → ℝ) (x : Fin n → K) : ℝ :=
  vladimirovConst K n α *
    ∫ y in Ω, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
      ∂(localVecAddHaar K n)

/-- Unfolding equation for `neumannNormalOp`. -/
theorem neumannNormalOp_def (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (u : (Fin n → K) → ℝ) (x : Fin n → K) :
    neumannNormalOp K n α Ω u x =
      vladimirovConst K n α *
        ∫ y in Ω, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
          ∂(localVecAddHaar K n) := by
  rfl

variable {K}

@[simp] theorem neumannNormalOp_const {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K)) (c : ℝ)
    (x : Fin n → K) :
    neumannNormalOp K n α Ω (fun _ ↦ c) x = 0 := by
  simp [neumannNormalOp]

/-- Scalar homogeneity of `neumannNormalOp`. -/
theorem neumannNormalOp_smul {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K)) (c : ℝ)
    (u : (Fin n → K) → ℝ) (x : Fin n → K) :
    neumannNormalOp K n α Ω (c • u) x = c * neumannNormalOp K n α Ω u x := by
  rw [neumannNormalOp_def, neumannNormalOp_def]
  have hpt (y : Fin n → K) :
      ((c • u) x - (c • u) y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) =
        c * ((u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hpt]; rw [integral_const_mul]; ring

/-- Negation commutes with `neumannNormalOp`. -/
theorem neumannNormalOp_neg {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K)) (u : (Fin n → K) → ℝ)
    (x : Fin n → K) :
    neumannNormalOp K n α Ω (-u) x = -neumannNormalOp K n α Ω u x := by
  simpa using neumannNormalOp_smul α Ω (-1 : ℝ) u x

/-- Pointwise additivity of `neumannNormalOp` under integrability on $\Omega$ at $x$. -/
theorem neumannNormalOp_add {n : ℕ} {α : ℝ} {Ω : Set (Fin n → K)} {u v : (Fin n → K) → ℝ}
    {x : Fin n → K}
    (hu : IntegrableOn (fun y : Fin n → K ↦
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      Ω (localVecAddHaar K n))
    (hv : IntegrableOn (fun y : Fin n → K ↦
      (v x - v y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      Ω (localVecAddHaar K n)) :
    neumannNormalOp K n α Ω (u + v) x =
      neumannNormalOp K n α Ω u x + neumannNormalOp K n α Ω v x := by
  rw [neumannNormalOp_def, neumannNormalOp_def, neumannNormalOp_def]
  have hpt (y : Fin n → K) :
      ((u + v) x - (u + v) y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) =
        (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) +
          (v x - v y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) := by
    simp only [Pi.add_apply]; ring
  simp_rw [hpt]; rw [integral_add hu hv, mul_add]

/-- Pointwise subtractivity of `neumannNormalOp` under integrability on $\Omega$ at $x$. -/
theorem neumannNormalOp_sub {n : ℕ} {α : ℝ} {Ω : Set (Fin n → K)} {u v : (Fin n → K) → ℝ}
    {x : Fin n → K}
    (hu : IntegrableOn (fun y : Fin n → K ↦
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      Ω (localVecAddHaar K n))
    (hv : IntegrableOn (fun y : Fin n → K ↦
      (v x - v y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      Ω (localVecAddHaar K n)) :
    neumannNormalOp K n α Ω (u - v) x =
      neumannNormalOp K n α Ω u x - neumannNormalOp K n α Ω v x := by
  have hnv : IntegrableOn (fun y : Fin n → K ↦
      ((-v) x - (-v) y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      Ω (localVecAddHaar K n) :=
    hv.neg.congr (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.neg_apply]; ring)
  rw [sub_eq_add_neg, neumannNormalOp_add hu hnv, neumannNormalOp_neg, sub_eq_add_neg]

/-- For a function $u$ vanishing outside $\Omega$ and a point $x \in \Omega^c$, the Neumann normal
operator $(\mathcal{N}_\alpha u)(x)$ coincides with $(D^{\alpha, n} u)(x)$. -/
theorem neumannNormalOp_eq_vladimirovOp_of_eqOn_compl_zero {n : ℕ} (α : ℝ)
    {Ω : Set (Fin n → K)} (hΩ : MeasurableSet Ω) {u : (Fin n → K) → ℝ}
    (hu0 : EqOn u 0 Ωᶜ) {x : Fin n → K} (hx : x ∈ Ωᶜ) :
    neumannNormalOp K n α Ω u x = vladimirovOp K n α u x := by
  rw [neumannNormalOp_def, vladimirovOp_def]; congr 1
  have hcompl0 : EqOn (fun y : Fin n → K ↦
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) 0 Ωᶜ := fun y hy ↦ by
    simp only [hu0 hx, hu0 hy, Pi.zero_apply, sub_self, zero_div]
  symm
  calc ∫ y, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
        ∂(localVecAddHaar K n)
    _ = ∫ y in Ω ∪ Ωᶜ, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
          ∂(localVecAddHaar K n) := by rw [Set.union_compl_self, setIntegral_univ]
    _ = (∫ y in Ω, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
          ∂(localVecAddHaar K n)) +
        (∫ y in Ωᶜ, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
          ∂(localVecAddHaar K n)) := by
        by_cases hInt : IntegrableOn (fun y : Fin n → K ↦
            (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
            Ω (localVecAddHaar K n)
        · exact setIntegral_union disjoint_compl_right hΩ.compl hInt
            (integrableOn_zero.congr_fun hcompl0.symm hΩ.compl)
        · have hAll0 : ¬ IntegrableOn (fun y : Fin n → K ↦
              (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
              (Ω ∪ Ωᶜ) (localVecAddHaar K n) :=
            fun hAll ↦ hInt (hAll.mono_set Set.subset_union_left)
          rw [integral_undef hAll0, integral_undef hInt, zero_add,
            setIntegral_congr_fun hΩ.compl hcompl0]
          simp
    _ = ∫ y in Ω, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
          ∂(localVecAddHaar K n) := by
        rw [setIntegral_congr_fun hΩ.compl hcompl0]; simp

omit [MeasurableSpace K] [BorelSpace K] in
private lemma neumannNormalIntegrand_eqOn_localClosedBall {n : ℕ} (α : ℝ) {N : ℤ}
    {x : Fin n → K} (hx : x ∈ (localClosedBall K n N)ᶜ) (u : (Fin n → K) → ℝ) :
    EqOn
      (fun y : Fin n → K ↦
        (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      (fun y : Fin n → K ↦
        ((localSupNorm K n x) ^ ((n : ℝ) + α))⁻¹ * (u x - u y))
      (localClosedBall K n N) := by
  intro y hy
  dsimp only
  have hlt : localSupNorm K n y < localSupNorm K n x :=
    (mem_localClosedBall_iff.mp hy).trans_lt (not_le.mp hx)
  rw [localSupNorm_sub_eq_left_of_lt hlt, div_eq_inv_mul]

/-- **Exterior integrability of the Neumann normal kernel on a closed ball:** for any
$x \in (B_N(K^n))^c$ and any $u \in L^1(B_N(K^n))$, the kernel
$y \mapsto (u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$ is integrable on $B_N(K^n)$. -/
theorem integrableOn_neumannNormalIntegrand_localClosedBall {n : ℕ} (α : ℝ) {N : ℤ}
    {x : Fin n → K} (hx : x ∈ (localClosedBall K n N)ᶜ) {u : (Fin n → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K n N) (localVecAddHaar K n)) :
    IntegrableOn
      (fun y : Fin n → K ↦
        (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      (localClosedBall K n N) (localVecAddHaar K n) := by
  have hconst : IntegrableOn (fun _ : Fin n → K ↦ u x)
      (localClosedBall K n N) (localVecAddHaar K n) :=
    integrableOn_const (hs := (isCompact_localClosedBall n N).measure_lt_top.ne)
  rw [integrableOn_congr_fun (neumannNormalIntegrand_eqOn_localClosedBall α hx u)
    (measurableSet_localClosedBall n N)]
  exact (hconst.sub hu).const_mul _

/-- **Ultrametric simplification of $\mathcal{N}_\alpha$ outside a closed ball:** for
$x \in (B_N(K^n))^c$ and $u \in L^1(B_N(K^n))$,
$$(\mathcal{N}_\alpha u)(x)
  = \frac{c_{n, \alpha}}{\lVert x \rVert_{K^n}^{n + \alpha}}
    \left( q^{n N} u(x) - \int_{B_N(K^n)} u(y)\, d\mu_{K^n}(y) \right).$$ -/
theorem neumannNormalOp_localClosedBall_eq {n : ℕ} (α : ℝ) {N : ℤ}
    {x : Fin n → K} (hx : x ∈ (localClosedBall K n N)ᶜ) {u : (Fin n → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K n N) (localVecAddHaar K n)) :
    neumannNormalOp K n α (localClosedBall K n N) u x =
      vladimirovConst K n α / (localSupNorm K n x) ^ ((n : ℝ) + α) *
        ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) * u x -
          ∫ y in localClosedBall K n N, u y ∂(localVecAddHaar K n)) := by
  have hconst : IntegrableOn (fun _ : Fin n → K ↦ u x)
      (localClosedBall K n N) (localVecAddHaar K n) :=
    integrableOn_const (hs := (isCompact_localClosedBall n N).measure_lt_top.ne)
  rw [neumannNormalOp_def,
    setIntegral_congr_fun (measurableSet_localClosedBall n N)
      (neumannNormalIntegrand_eqOn_localClosedBall α hx u),
    integral_const_mul, integral_sub hconst hu, setIntegral_const,
    measureReal_localVecAddHaar_localClosedBall, smul_eq_mul, div_eq_mul_inv]
  ring

/-- **Exterior evaluation of $\mathcal{N}_\alpha$ on a closed-ball indicator:** for
$x \in (B_N(K^n))^c$,
$$(\mathcal{N}_\alpha \mathbf{1}_{B_N(K^n)})(x)
  = -\frac{c_{n, \alpha} q^{n N}}{\lVert x \rVert_{K^n}^{n + \alpha}}.$$ -/
theorem neumannNormalOp_indicator_localClosedBall_of_notMem {n : ℕ} (α : ℝ) {N : ℤ}
    {x : Fin n → K} (hx : x ∈ (localClosedBall K n N)ᶜ) :
    neumannNormalOp K n α (localClosedBall K n N)
        ((localClosedBall K n N).indicator fun _ ↦ (1 : ℝ)) x =
      -(vladimirovConst K n α * (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) /
        (localSupNorm K n x) ^ ((n : ℝ) + α)) := by
  set B := localClosedBall K n N
  have hind_eq : EqOn (B.indicator fun _ : Fin n → K ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) B :=
    fun _ hy ↦ Set.indicator_of_mem hy _
  have hu_int : IntegrableOn (B.indicator fun _ : Fin n → K ↦ (1 : ℝ))
      B (localVecAddHaar K n) :=
    (integrableOn_const (C := (1 : ℝ))
      (hs := (isCompact_localClosedBall n N).measure_lt_top.ne)).congr_fun
      hind_eq.symm (measurableSet_localClosedBall n N)
  rw [neumannNormalOp_localClosedBall_eq α hx hu_int, Set.indicator_of_notMem hx,
    setIntegral_congr_fun (measurableSet_localClosedBall n N) hind_eq,
    setIntegral_const, measureReal_localVecAddHaar_localClosedBall]
  simp only [smul_eq_mul, mul_one, mul_zero, zero_sub]
  ring

end NeumannNormalOperator

/-! ### Strong Non-Archimedean Neumann Problem -/

section StrongNeumannProblem

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- Strong non-Archimedean Neumann problem: $u : K^n \to \mathbb{R}$ satisfies
$D^{\alpha, n} u = f$ pointwise on $\Omega$ and $\mathcal{N}_\alpha u = g$ pointwise on
$\Omega^c$. -/
def IsStrongNeumannSol (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (f g u : (Fin n → K) → ℝ) : Prop :=
  (∀ x ∈ Ω, vladimirovOp K n α u x = f x) ∧
    (∀ x ∈ Ωᶜ, neumannNormalOp K n α Ω u x = g x)

/-- Unfolding equation for `IsStrongNeumannSol`. -/
theorem isStrongNeumannSol_def (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (f g u : (Fin n → K) → ℝ) :
    IsStrongNeumannSol K n α Ω f g u =
      ((∀ x ∈ Ω, vladimirovOp K n α u x = f x) ∧
        (∀ x ∈ Ωᶜ, neumannNormalOp K n α Ω u x = g x)) := by
  rfl

variable {K}

/-- Characterization of strong non-Archimedean Neumann solutions. -/
@[simp, grind =] theorem isStrongNeumannSol_iff {n : ℕ} {α : ℝ} {Ω : Set (Fin n → K)}
    {f g u : (Fin n → K) → ℝ} :
    IsStrongNeumannSol K n α Ω f g u ↔
      (∀ x ∈ Ω, vladimirovOp K n α u x = f x) ∧
        (∀ x ∈ Ωᶜ, neumannNormalOp K n α Ω u x = g x) := by
  rfl

/-- Every constant function on $K^n$ is a strong solution of the homogeneous Neumann problem. -/
theorem isStrongNeumannSol_const_zero {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K)) (c : ℝ) :
    IsStrongNeumannSol K n α Ω 0 0 (fun _ ↦ c) :=
  ⟨fun x _ ↦ vladimirovOp_const α c x, fun x _ ↦ neumannNormalOp_const α Ω c x⟩

end StrongNeumannProblem

/-! ### Section 2 Local Field Integration and Fourier Multiplier Identities -/

section SectionTwoIdentities

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- **Haar volume of a closed ultrametric ball in $K^n$:**
$\int_{\lVert x \rVert_{K^n} \le q^N} d\mu_{K^n}(x) = q^{n N}$ for $N \in \mathbb{Z}$. -/
theorem section2_ball_volume (n : ℕ) (N : ℤ) :
    ∫ _ in localClosedBall K n N, (1 : ℝ) ∂(localVecAddHaar K n) =
      (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) := by
  rw [setIntegral_const, measureReal_localVecAddHaar_localClosedBall, smul_eq_mul, mul_one]

variable {K}

/-- **Exterior power integral on $K \setminus B_K(-N)$:** for $\alpha > 0$ and $N \in \mathbb{Z}$,
$$\int_{\lvert y \rvert_K > q^N} \frac{1}{\lvert y \rvert_K^{\alpha + 1}}\, d\mu_K(y)
  = \frac{q - 1}{q(q^\alpha - 1)}\, q^{-N \alpha}.$$ -/
theorem section2_exterior_rpow_integral {α : ℝ} (hα : 0 < α) (N : ℤ) :
    ∫ y in (valuationBall K (-N))ᶜ,
        1 / (((normalizedAbsoluteValue K y : ℝ)) ^ (α + 1))
        ∂(localAddHaar K) =
      ((Nat.card 𝓀[K] : ℝ) - 1) /
        ((Nat.card 𝓀[K] : ℝ) * ((Nat.card 𝓀[K] : ℝ) ^ α - 1)) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by
  simp_rw [one_div]
  exact setIntegral_inv_rpow_valuationBall_compl hα N

/-- **One-dimensional ball character integral:** for a rank-zero additive character $\chi$,
$N \in \mathbb{Z}$, and $a \in K$, $\int_{\lvert x \rvert_K \le q^N} \chi(a x)\, d\mu_K(x)$
equals $q^N$ if $\lvert a \rvert_K \le q^{-N}$ and $0$ otherwise. -/
theorem section2_ball_char_integral {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (N : ℤ) (a : K) :
    ∫ x in valuationBall K (-N), χ (a * x) ∂(localAddHaar K) =
      if (normalizedAbsoluteValue K a : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-N) then
        ((Nat.card 𝓀[K] : ℝ) ^ N : ℂ)
      else 0 :=
  setIntegral_valuationBall_addChar hχ N a

/-- First branch of the ball character integral: $\int_{\lvert x \rvert_K \le q^N} \chi(a x)\,
d\mu_K(x) = q^N$ when $\lvert a \rvert_K \le q^{-N}$. -/
theorem section2_ball_char_integral_of_le {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {N : ℤ} {a : K}
    (ha : (normalizedAbsoluteValue K a : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-N)) :
    ∫ x in valuationBall K (-N), χ (a * x) ∂(localAddHaar K) =
      ((Nat.card 𝓀[K] : ℝ) ^ N : ℂ) :=
  setIntegral_valuationBall_addChar_of_le hχ ha

/-- Second branch of the ball character integral: $\int_{\lvert x \rvert_K \le q^N} \chi(a x)\,
d\mu_K(x) = 0$ when $\lvert a \rvert_K \ge q^{-N + 1}$. -/
theorem section2_ball_char_integral_of_ge {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {N : ℤ} {a : K}
    (ha : (Nat.card 𝓀[K] : ℝ) ^ (-N + 1) ≤ (normalizedAbsoluteValue K a : ℝ)) :
    ∫ x in valuationBall K (-N), χ (a * x) ∂(localAddHaar K) = 0 :=
  setIntegral_valuationBall_addChar_of_ge hχ ha

/-- **Fourier multiplier representation of $D^{\alpha, n}$ on $\mathcal{D}(K^n)$:** for a
rank-zero additive character $\chi$, $\alpha > 0$, Bruhat--Schwartz function
$u \in \mathcal{D}(K^n)$, and $x \in K^n$,
$$(D^{\alpha, n} u)(x)
  = \mathcal{F}^{-1}_{\xi \to x}\bigl(\lVert \xi \rVert_{K^n}^\alpha\,
    \mathcal{F}_{x \to \xi} u\bigr).$$ -/
theorem section2_vladimirovOpComplex_fourier {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) (x : Fin n → K) :
    vladimirovOpComplex K n α u x =
      vtInvFourierTransform K χ n
        (fun ξ ↦ (((localSupNorm K n ξ) ^ α : ℝ) : ℂ) *
          vtFourierTransform K χ n u ξ) x :=
  vladimirovOpComplex_eq_vtInvFourierTransform_rpow_mul hχ hα hu x

end SectionTwoIdentities

end Papers.arxiv_2508_20548
