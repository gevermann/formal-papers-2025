module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "A Novel Approach to
   find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and
   Integrable mKdV Equations", arXiv:2508.16542 (v1), https://arxiv.org/abs/2508.16542v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2508_16542.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Modified Method of Variation of Parameters (MMVP) for Higher-Order ODE Systems

This module formalizes Section 2 (`\label{MVP}`, `mvp.tex:61-198`) of Prakash Kumar Das,
*A Novel Approach to find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled
Non-Integrable and Integrable mKdV Equations* (`arXiv:2508.16542v1`) under standard Lean axioms:

- Linearity and matrix-vector compatibility of `linearMatrixODE` (`\eqref{eq1p2}`);
- Truncation invariance of `adomianPoly` (`\eqref{eq1p5}`) and formal power series reduction to
  the infinite linear systems `\eqref{eq1p7}` ($p = 1/2$) and `\eqref{eq1p8}` ($p = 1$);
- Variation of parameters ansatz `vpAnsatz` (`\eqref{eq2p3}`), derivative formulas
  `\eqref{eq2p6}`–`\eqref{eq2p9}` under the $(n - 1)$ vanishing conditions `\eqref{eq2p5}`,
  block Wronskian system `\eqref{eq2p10}`, adjugate/cofactor-minor Cramer formula
  `mmvpParamDeriv` (`\eqref{eq2p11}`), and particular-solution verification `\eqref{eq2p12}`;
- Inductive soundness of the recursive MMVP schemes `\eqref{eq2p13}` and `\eqref{eq2p15}` for
  the reduced linear systems `\eqref{eq1p7}` and `\eqref{eq1p8}`.

## Main declarations

- `Papers.arxiv_2508_16542.linearMatrixODE_add`, `linearMatrixODE_smul`,
  `linearMatrixODE_sum`, `linearMatrixODE_mulVec_const`: linearity and matrix-vector action of
  `linearMatrixODE`.
- `Papers.arxiv_2508_16542.adomianPoly_trunc`: truncation invariance of `adomianPoly` at
  order $M \ge k$.
- `Papers.arxiv_2508_16542.seriesLinearMatrixODE`,
  `seriesLinearMatrixODE_eq_X_mul_iff`, `seriesLinearMatrixODE_eq_X_sq_mul_iff`: formal power
  series reductions `\eqref{eq1p7}` and `\eqref{eq1p8}`.
- `Papers.arxiv_2508_16542.vpAnsatz`, `mmvpParamDeriv`,
  `mmvpParamDeriv_eq_cofactor_minor`, `linearMatrixODE_vpAnsatz_mmvpParamDeriv`: MMVP particular
  solution construction `\eqref{eq2p3}`–`\eqref{eq2p12}`.
- `Papers.arxiv_2508_16542.mmvpRecursiveHalf_solves_reduced`,
  `mmvpRecursiveOne_solves_reduced`: inductive soundness of `\eqref{eq2p13}` and `\eqref{eq2p15}`.

## Source correspondence

- `\eqref{eq1p2}` (`mvp.tex:73-75`): `linearMatrixODE_zero`, `linearMatrixODE_add`,
  `linearMatrixODE_smul`, `linearMatrixODE_sum`, `linearMatrixODE_mulVec_const`.
- `\eqref{eq1p5}` (`mvp.tex:86-88`): `adomianPoly_zero`, `adomianPoly_trunc`.
- `\eqref{eq1p6}`–`\eqref{eq1p8}` (`mvp.tex:91-109`): `seriesLinearMatrixODE`,
  `seriesLinearMatrixODE_eq_X_mul_iff`, `seriesLinearMatrixODE_eq_X_sq_mul_iff`.
- `\eqref{eq2p3}`–`\eqref{eq2p9}` (`mvp.tex:124-157`): `vpAnsatz`, `iteratedDeriv_vpAnsatz_lt`,
  `iteratedDeriv_vpAnsatz_eq`, `linearMatrixODE_vpAnsatz`, `linearMatrixODE_vpAnsatz_of_hom`.
- `\eqref{eq2p10}`–`\eqref{eq2p12}` (`mvp.tex:159-174`): `mmvpParamDeriv`,
  `mmvpParamDeriv_eq_cofactor_minor`, `blockWronskian_mulVec_mmvpParamDeriv`,
  `mmvpParamDeriv_vanish`, `mmvpParamDeriv_top`, `linearMatrixODE_vpAnsatz_mmvpParamDeriv`.
- `\eqref{eq2p13}`, `\eqref{eq2p15}` (`mvp.tex:177-194`): `mmvpRecursiveHalf_solves_reduced`,
  `mmvpRecursiveOne_solves_reduced`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16542

open Matrix BigOperators Filter Topology

/-! ### Private calculus helpers -/

private lemma iteratedDeriv_pi_apply {m k : ℕ} {f : ℝ → Fin m → ℝ} {x : ℝ}
    (hf : ∀ i : Fin m, ContDiffAt ℝ k (fun t ↦ f t i) x) (j : Fin m) :
    iteratedDeriv k f x j = iteratedDeriv k (fun t ↦ f t j) x := by
  have hdecomp : f = fun t ↦ ∑ i : Fin m, f t i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    ext t i; simp [Pi.single_apply]
  rw [hdecomp, iteratedDeriv_fun_sum fun i _ ↦
    (hf i).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ), Finset.sum_apply,
    Finset.sum_eq_single j]
  · rw [iteratedDeriv_smul_const (hf j)]; simp [Pi.single_apply]
  · intro i _ hij; rw [iteratedDeriv_smul_const (hf i)]; simp [hij]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

private lemma contDiffAt_pi_of_coord {m k : ℕ} {f : ℝ → Fin m → ℝ} {x : ℝ}
    (hf : ∀ i : Fin m, ContDiffAt ℝ k (fun t ↦ f t i) x) : ContDiffAt ℝ k f x := by
  have hdecomp : f = fun t ↦ ∑ i : Fin m, f t i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    ext t i; simp [Pi.single_apply]
  rw [hdecomp]
  exact ContDiffAt.sum fun i _ ↦ (hf i).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ)

private lemma hasDerivAt_pi_of_coord {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {x : ℝ}
    (hf : ∀ i : Fin m, HasDerivAt (fun t ↦ f t i) (f' i) x) : HasDerivAt f f' x := by
  convert HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hf i).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ) using 1
  · ext t i; simp [Pi.single_apply]
  · ext i; simp [Pi.single_apply]

private lemma hasDerivAt_matMulVec_of_hasDerivAt {m r n : ℕ}
    {Y : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y t i j)) (hrn : r + 1 ≤ n)
    {u : ℝ → Fin m → ℝ} {u' : ℝ → Fin m → ℝ}
    (hu : ∀ t : ℝ, HasDerivAt u (u' t) t) (x : ℝ) :
    HasDerivAt (fun t ↦ (matIteratedDeriv m r Y t).mulVec (u t))
      ((matIteratedDeriv m (r + 1) Y x).mulVec (u x) +
        (matIteratedDeriv m r Y x).mulVec (u' x)) x := by
  have hle : ((r + 1 : ℕ) : WithTop ℕ∞) ≤ n := Nat.cast_le.mpr hrn
  refine hasDerivAt_pi_of_coord fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, matIteratedDeriv_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℝ) (u := (Finset.univ : Finset (Fin m))) fun j _ ↦ ?_
  have hY_smooth : ContDiff ℝ (r + 1) (fun t ↦ Y t i j) := (hY i j).of_le hle
  have hY_diff : DifferentiableAt ℝ (iteratedDeriv r (fun t ↦ Y t i j)) x :=
    hY_smooth.differentiable_iteratedDeriv r (by exact_mod_cast Nat.lt_succ_self r) x
  have hY_deriv : HasDerivAt (iteratedDeriv r (fun t ↦ Y t i j))
      (iteratedDeriv (r + 1) (fun t ↦ Y t i j) x) x := by
    rw [iteratedDeriv_succ]; exact hY_diff.hasDerivAt
  have hu_j : HasDerivAt (fun t ↦ u t j) (u' x j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
      x (hu x)
  simpa [add_comm] using hY_deriv.fun_mul hu_j

private lemma differentiableAt_matMulVec_of_hasDerivAt {m r n : ℕ}
    {Y : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y t i j)) (hrn : r + 1 ≤ n)
    {u : ℝ → Fin m → ℝ} {u' : ℝ → Fin m → ℝ}
    (hu : ∀ t : ℝ, HasDerivAt u (u' t) t) (x : ℝ) :
    DifferentiableAt ℝ (fun t ↦ (matIteratedDeriv m r Y t).mulVec (u t)) x :=
  (hasDerivAt_matMulVec_of_hasDerivAt hY hrn hu x).differentiableAt

/-! ### Linearity and matrix-vector compatibility of `linearMatrixODE` (`\eqref{eq1p2}`) -/

/-- The linear matrix differential operator sends the zero function to zero. -/
theorem linearMatrixODE_zero (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ) (x : ℝ) :
    linearMatrixODE n m P 0 x = 0 := by
  rw [linearMatrixODE_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : iteratedDeriv (n - j.val) (0 : ℝ → Fin m → ℝ) x = 0 := by
    induction (n - j.val) with
    | zero => simp
    | succ d ih =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (0 : ℝ → Fin m → ℝ) = 0 := by ext t i; simp
      rw [hderiv, ih]
  rw [h0, Matrix.mulVec_zero]

/-- Additivity of `linearMatrixODE` on $C^n$ vector-valued functions. -/
theorem linearMatrixODE_add {n m : ℕ}
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    {y₁ y₂ : ℝ → Fin m → ℝ} {x : ℝ}
    (hy₁ : ContDiffAt ℝ n y₁ x) (hy₂ : ContDiffAt ℝ n y₂ x) :
    linearMatrixODE n m P (y₁ + y₂) x =
      linearMatrixODE n m P y₁ x + linearMatrixODE n m P y₂ x := by
  simp only [linearMatrixODE_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : ((n - j.val : ℕ) : WithTop ℕ∞) ≤ n := Nat.cast_le.mpr (Nat.sub_le n j.val)
  rw [iteratedDeriv_add (hy₁.of_le hle) (hy₂.of_le hle), Matrix.mulVec_add]

/-- Scalar homogeneity of `linearMatrixODE` for real constants. -/
theorem linearMatrixODE_smul {n m : ℕ}
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (y : ℝ → Fin m → ℝ) (x : ℝ) :
    linearMatrixODE n m P (c • y) x = c • linearMatrixODE n m P y x := by
  simp only [linearMatrixODE_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_smul_field, Matrix.mulVec_smul]

/-- Finite-sum linearity of `linearMatrixODE` on $C^n$ vector-valued functions. -/
theorem linearMatrixODE_sum {ι : Type*} {n m : ℕ}
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (s : Finset ι) (y : ι → ℝ → Fin m → ℝ) {x : ℝ}
    (hy : ∀ i ∈ s, ContDiffAt ℝ n (y i) x) :
    linearMatrixODE n m P (∑ i ∈ s, y i) x = ∑ i ∈ s, linearMatrixODE n m P (y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, linearMatrixODE_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' : ContDiffAt ℝ n (y a) x := hy a (Finset.mem_insert_self a t)
    have ht' : ∀ i ∈ t, ContDiffAt ℝ n (y i) x :=
      fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    have htsum : ContDiffAt ℝ n (∑ i ∈ t, y i) x := by
      have hfn : (∑ i ∈ t, y i) = fun z ↦ ∑ i ∈ t, y i z := by ext z i; simp
      rw [hfn]; exact ContDiffAt.sum ht'
    rw [linearMatrixODE_add P ha' htsum, ih ht']

/-- Entrywise iterated differentiation commutes with right multiplication by a constant
vector `c`. -/
theorem matIteratedDeriv_mulVec_const {m k : ℕ}
    {Y : ℝ → Matrix (Fin m) (Fin m) ℝ} {x : ℝ}
    (hY : ∀ i j : Fin m, ContDiff ℝ k (fun t ↦ Y t i j)) (c : Fin m → ℝ) :
    iteratedDeriv k (fun t ↦ (Y t).mulVec c) x = (matIteratedDeriv m k Y x).mulVec c := by
  ext i
  have hcoord : ∀ a : Fin m, ContDiffAt ℝ k (fun t ↦ (Y t).mulVec c a) x := by
    intro a; simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ ↦
      ((hY a j).contDiffAt).mul (contDiffAt_const : ContDiffAt ℝ k (fun _ : ℝ ↦ c j) x)
  rw [iteratedDeriv_pi_apply hcoord i]
  simp only [Matrix.mulVec, dotProduct, matIteratedDeriv_apply]
  rw [iteratedDeriv_fun_sum fun j _ ↦
    ((hY i j).contDiffAt).mul (contDiffAt_const : ContDiffAt ℝ k (fun _ : ℝ ↦ c j) x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_mul_const_field]

/-- Compatibility between `linearMatrixODE` on `t ↦ (Y t).mulVec c` and `linearMatrixODEMat`
on `Y` for a constant vector `c`. -/
theorem linearMatrixODE_mulVec_const {n m : ℕ}
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    {Y : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y t i j)) (c : Fin m → ℝ) (x : ℝ) :
    linearMatrixODE n m P (fun t ↦ (Y t).mulVec c) x =
      (linearMatrixODEMat n m P Y x).mulVec c := by
  simp only [linearMatrixODE_apply, linearMatrixODEMat_apply, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : ((n - j.val : ℕ) : WithTop ℕ∞) ≤ n := Nat.cast_le.mpr (Nat.sub_le n j.val)
  rw [matIteratedDeriv_mulVec_const (fun a b ↦ (hY a b).of_le hle), Matrix.mulVec_mulVec]

/-! ### Subsection 2.1: Adomian polynomial truncation and power series reduction -/

/-- The zeroth Adomian polynomial evaluates the nonlinear operator at $\mathbf{y}_0(x)$. -/
theorem adomianPoly_zero {m : ℕ}
    (N : (Fin m → ℝ) → (Fin m → ℝ)) (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ) :
    adomianPoly N y 0 x = N (y 0 x) := by
  rw [adomianPoly_def]; simp [iteratedDeriv_zero]

private lemma iteratedDeriv_comp_add_pow_succ_zero :
    ∀ (k : ℕ) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : E → F} {u w : ℝ → E},
      ContDiffAt ℝ k g (u 0) → ContDiffAt ℝ k u 0 → ContDiffAt ℝ k w 0 →
      iteratedDeriv k (fun ε : ℝ ↦ g (u ε + ε ^ (k + 1) • w ε)) 0 =
        iteratedDeriv k (fun ε : ℝ ↦ g (u ε)) 0
  | 0, E, F, _, _, _, _, g, u, w, _, _, _ => by simp [iteratedDeriv_zero]
  | k + 1, E, F, _, _, _, _, g, u, w, hg, hu, hw => by
    have hcont_u : ContinuousAt u 0 := hu.continuousAt
    have hcont_w : ContinuousAt w 0 := hw.continuousAt
    have hdiff_g_nhds : ∀ᶠ z in 𝓝 (u 0), DifferentiableAt ℝ g z := by
      filter_upwards [hg.eventually (by simp)] with z hz; exact hz.differentiableAt (by positivity)
    have htend_pert : Tendsto (fun ε : ℝ ↦ u ε + ε ^ (k + 2) • w ε) (𝓝 0) (𝓝 (u 0)) := by
      have h0 : u 0 + (0 : ℝ) ^ (k + 2) • w 0 = u 0 := by simp
      rw [← h0]; exact hcont_u.add ((continuous_pow (k + 2)).continuousAt.smul hcont_w)
    have hdiff_u_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ u ε := by
      filter_upwards [hu.eventually (by simp)] with ε hε; exact hε.differentiableAt (by positivity)
    have hdiff_w_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ w ε := by
      filter_upwards [hw.eventually (by simp)] with ε hε; exact hε.differentiableAt (by positivity)
    let G : E × E → F := fun p ↦ fderiv ℝ g p.1 p.2
    let U : ℝ → E × E := fun ε ↦ (u ε, deriv u ε)
    let W : ℝ → E × E := fun ε ↦ (ε • w ε, (k + 2 : ℝ) • w ε + ε • deriv w ε)
    have hev_pert :
        deriv (fun ε : ℝ ↦ g (u ε + ε ^ (k + 2) • w ε)) =ᶠ[𝓝 (0 : ℝ)]
          fun ε : ℝ ↦ G (U ε + ε ^ (k + 1) • W ε) := by
      filter_upwards [htend_pert.eventually hdiff_g_nhds, hdiff_u_nhds, hdiff_w_nhds] with
        ε hgε huε hwε
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (k + 2)) ((k + 2 : ℝ) * ε ^ (k + 1)) ε := by
        have hd : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (k + 2)) ε :=
          (((contDiff_id : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ t)).pow (k + 2)).differentiable
            (by simp)).differentiableAt
        convert hd.hasDerivAt using 1
        rw [← iteratedDeriv_one, iteratedDeriv_pow]; simp [Nat.cast_add]
      have hterm : HasDerivAt (fun t : ℝ ↦ t ^ (k + 2) • w t)
          (((k + 2 : ℝ) * ε ^ (k + 1)) • w ε + ε ^ (k + 2) • deriv w ε) ε := by
        simpa [add_comm] using hpow.fun_smul hwε.hasDerivAt
      have hsum : HasDerivAt (fun t : ℝ ↦ u t + t ^ (k + 2) • w t)
          (deriv u ε + (((k + 2 : ℝ) * ε ^ (k + 1)) • w ε + ε ^ (k + 2) • deriv w ε)) ε :=
        huε.hasDerivAt.add hterm
      have hcomp : HasDerivAt (fun t : ℝ ↦ g (u t + t ^ (k + 2) • w t))
          (fderiv ℝ g (u ε + ε ^ (k + 2) • w ε)
            (deriv u ε + (((k + 2 : ℝ) * ε ^ (k + 1)) • w ε + ε ^ (k + 2) • deriv w ε))) ε :=
        hgε.hasFDerivAt.comp_hasDerivAt ε hsum
      rw [hcomp.deriv]
      dsimp only [G, U, W, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      have h1 : u ε + ε ^ (k + 2) • w ε = u ε + ε ^ (k + 1) • (ε • w ε) := by
        rw [pow_succ, mul_smul]
      have h2 : deriv u ε + (((k + 2 : ℝ) * ε ^ (k + 1)) • w ε + ε ^ (k + 2) • deriv w ε) =
          deriv u ε + ε ^ (k + 1) • ((k + 2 : ℝ) • w ε + ε • deriv w ε) := by
        rw [smul_add, mul_smul, pow_succ, mul_smul,
          smul_comm (k + 2 : ℝ) (ε ^ k), smul_comm (k + 2 : ℝ) ε, ← mul_smul, ← pow_succ,
          ← mul_smul]
        congr 2; rw [pow_succ, mul_smul]
      rw [h1, h2]
    have hev_base : deriv (fun ε : ℝ ↦ g (u ε)) =ᶠ[𝓝 (0 : ℝ)] fun ε : ℝ ↦ G (U ε) := by
      filter_upwards [hcont_u.eventually hdiff_g_nhds, hdiff_u_nhds] with ε hgε huε
      exact (hgε.hasFDerivAt.comp_hasDerivAt ε huε.hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      hev_pert.iteratedDeriv_eq k, hev_base.iteratedDeriv_eq k]
    have hle_k : (k : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_le.mpr (Nat.le_succ k)
    have hG : ContDiffAt ℝ k G (U 0) :=
      ((hg.fderiv_right_succ).comp (U 0) contDiffAt_fst).clm_apply contDiffAt_snd
    have hu_deriv : ContDiffAt ℝ k (deriv u) 0 :=
      (hu.fderiv_right_succ).clm_apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : ℝ ↦ (1 : ℝ)) 0)
    have hw_deriv : ContDiffAt ℝ k (deriv w) 0 :=
      (hw.fderiv_right_succ).clm_apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : ℝ ↦ (1 : ℝ)) 0)
    have hU : ContDiffAt ℝ k U 0 := (hu.of_le hle_k).prodMk hu_deriv
    have hw_k : ContDiffAt ℝ k w 0 := hw.of_le hle_k
    have hW : ContDiffAt ℝ k W 0 :=
      (contDiffAt_id.smul hw_k).prodMk
        ((hw_k.const_smul (k + 2 : ℝ)).add (contDiffAt_id.smul hw_deriv))
    exact iteratedDeriv_comp_add_pow_succ_zero k hG hU hW

/-- Truncation invariance of the $k$-th Adomian polynomial (`\eqref{eq1p5}`): truncating the
series $\sum_{l=0}^M \bar{\epsilon}^l \mathbf{y}_l(x)$ at any $M \ge k$ yields the exact same
$k$-th derivative at $\bar{\epsilon} = 0$ as truncating at $k$. -/
theorem adomianPoly_trunc {m k M : ℕ} (hkM : k ≤ M)
    {N : (Fin m → ℝ) → (Fin m → ℝ)} (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ)
    (hN : ContDiffAt ℝ k N (y 0 x)) :
    iteratedDeriv k (fun ε : ℝ ↦ N (∑ l ∈ Finset.range (M + 1), (ε ^ l) • y l x)) 0 =
      iteratedDeriv k (fun ε : ℝ ↦ N (∑ l ∈ Finset.range (k + 1), (ε ^ l) • y l x)) 0 := by
  let u : ℝ → Fin m → ℝ := fun ε ↦ ∑ l ∈ Finset.range (k + 1), (ε ^ l) • y l x
  let w : ℝ → Fin m → ℝ := fun ε ↦ ∑ l ∈ Finset.range (M - k), (ε ^ l) • y (l + k + 1) x
  have hu0 : u 0 = y 0 x := by simp [u, Finset.sum_range_succ']
  have hsplit : (fun ε : ℝ ↦ N (∑ l ∈ Finset.range (M + 1), (ε ^ l) • y l x)) =
      fun ε : ℝ ↦ N (u ε + ε ^ (k + 1) • w ε) := by
    ext ε; congr 1
    have hM : M + 1 = (k + 1) + (M - k) := by omega
    rw [hM, Finset.sum_range_add]; congr 1
    simp only [w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, ← pow_add]; congr 2; omega
  have hu : ContDiffAt ℝ k u 0 :=
    ContDiffAt.sum fun l _ ↦ ((contDiff_id.pow l).contDiffAt).smul_const (y l x)
  have hw : ContDiffAt ℝ k w 0 :=
    ContDiffAt.sum fun l _ ↦ ((contDiff_id.pow l).contDiffAt).smul_const (y (l + k + 1) x)
  rw [hsplit]
  exact iteratedDeriv_comp_add_pow_succ_zero k (hu0 ▸ hN) hu hw

/-- `adomianPoly` agrees with the $M$-truncated series formula for every $M \ge k$. -/
theorem adomianPoly_eq_trunc {m k M : ℕ} (hkM : k ≤ M)
    (N : (Fin m → ℝ) → (Fin m → ℝ)) (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ)
    (hN : ContDiffAt ℝ k N (y 0 x)) :
    adomianPoly N y k x =
      ((k.factorial : ℝ)⁻¹) •
        iteratedDeriv k (fun ε : ℝ ↦ N (∑ l ∈ Finset.range (M + 1), (ε ^ l) • y l x)) 0 := by
  rw [adomianPoly_def, adomianPoly_trunc hkM y x hN]

/-- Formal power series of the linear matrix differential operator applied termwise to a
sequence $\mathbf{y}_0, \mathbf{y}_1, \dots$ (`\eqref{eq1p6}`). -/
@[expose] noncomputable def seriesLinearMatrixODE (n m : ℕ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ) : PowerSeries (Fin m → ℝ) :=
  PowerSeries.mk fun k ↦ linearMatrixODE n m P (y k) x

theorem seriesLinearMatrixODE_def (n m : ℕ) (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ) :
    seriesLinearMatrixODE n m P y x = PowerSeries.mk fun k ↦ linearMatrixODE n m P (y k) x := rfl

@[simp]
theorem coeff_seriesLinearMatrixODE (n m : ℕ) (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ) (k : ℕ) :
    PowerSeries.coeff k (seriesLinearMatrixODE n m P y x) = linearMatrixODE n m P (y k) x := by
  rw [seriesLinearMatrixODE_def, PowerSeries.coeff_mk]

/-- Formal power series reduction `\eqref{eq1p7}` ($p = 1/2$ in `\eqref{eq1p6}`). -/
theorem seriesLinearMatrixODE_eq_X_mul_iff {n m : ℕ}
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (N : (Fin m → ℝ) → (Fin m → ℝ)) (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ) :
    seriesLinearMatrixODE n m P y x =
        PowerSeries.X * PowerSeries.mk (fun k ↦ adomianPoly N y k x) ↔
      linearMatrixODE n m P (y 0) x = 0 ∧
        ∀ k ≥ 1, linearMatrixODE n m P (y k) x = adomianPoly N y (k - 1) x := by
  rw [PowerSeries.ext_iff]
  have hX : ∀ k : ℕ, PowerSeries.coeff k
      ((PowerSeries.X : PowerSeries (Fin m → ℝ)) *
        PowerSeries.mk (fun j ↦ adomianPoly N y j x)) =
      if 1 ≤ k then adomianPoly N y (k - 1) x else 0 := by
    intro k
    rw [← pow_one (PowerSeries.X : PowerSeries (Fin m → ℝ)), PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  simp_rw [coeff_seriesLinearMatrixODE, hX]
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun k hk ↦ by simpa [hk] using h k⟩, ?_⟩
  rintro ⟨h0, hsucc⟩ (_ | k)
  · simpa using h0
  · simpa using hsucc (k + 1) (Nat.succ_pos k)

/-- Formal power series reduction `\eqref{eq1p8}` ($p = 1$ in `\eqref{eq1p6}`). -/
theorem seriesLinearMatrixODE_eq_X_sq_mul_iff {n m : ℕ}
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (N : (Fin m → ℝ) → (Fin m → ℝ)) (y : ℕ → ℝ → Fin m → ℝ) (x : ℝ) :
    seriesLinearMatrixODE n m P y x =
        PowerSeries.X ^ 2 * PowerSeries.mk (fun k ↦ adomianPoly N y k x) ↔
      linearMatrixODE n m P (y 0) x = 0 ∧ linearMatrixODE n m P (y 1) x = 0 ∧
        ∀ k ≥ 2, linearMatrixODE n m P (y k) x = adomianPoly N y (k - 2) x := by
  rw [PowerSeries.ext_iff]
  have hX2 : ∀ k : ℕ, PowerSeries.coeff k
      ((PowerSeries.X : PowerSeries (Fin m → ℝ)) ^ 2 *
        PowerSeries.mk (fun j ↦ adomianPoly N y j x)) =
      if 2 ≤ k then adomianPoly N y (k - 2) x else 0 := by
    intro k; rw [PowerSeries.coeff_X_pow_mul']; split_ifs <;> simp
  simp_rw [coeff_seriesLinearMatrixODE, hX2]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1,
    fun k hk ↦ by simpa [hk] using h k⟩, ?_⟩
  rintro ⟨h0, h1, hsucc⟩ (_ | _ | k)
  · simpa using h0
  · simpa using h1
  · have hk2 : 2 ≤ k + 2 := by omega
    simpa [hk2] using hsucc (k + 2) hk2

/-! ### Subsection 2.2: Modified Method of Variation of Parameters
(`\eqref{eq2p3}`–`\eqref{eq2p12}`) -/

/-- Variation of parameters ansatz (`\eqref{eq2p3}`):
$\mathbf{y}^p(x) = \sum_{l=0}^{n-1} \tilde{\mathbf{y}}_l(x)\,\mathbf{u}_l(x)$. -/
@[expose] def vpAnsatz (n m : ℕ)
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin n → ℝ → Fin m → ℝ) (x : ℝ) : Fin m → ℝ :=
  ∑ l : Fin n, (Y l x).mulVec (u l x)

theorem vpAnsatz_def (n m : ℕ) (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin n → ℝ → Fin m → ℝ) :
    vpAnsatz n m Y u = fun x ↦ ∑ l : Fin n, (Y l x).mulVec (u l x) := rfl

@[simp] theorem vpAnsatz_apply (n m : ℕ) (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin n → ℝ → Fin m → ℝ) (x : ℝ) :
    vpAnsatz n m Y u x = ∑ l : Fin n, (Y l x).mulVec (u l x) := rfl

private lemma deriv_matMulVec_of_hasDerivAt {m r n : ℕ} {Y : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y t i j)) (hrn : r + 1 ≤ n)
    {u u' : ℝ → Fin m → ℝ} (hu : ∀ t : ℝ, HasDerivAt u (u' t) t) (x : ℝ) :
    deriv (fun t ↦ (matIteratedDeriv m r Y t).mulVec (u t)) x =
      (matIteratedDeriv m (r + 1) Y x).mulVec (u x) +
        (matIteratedDeriv m r Y x).mulVec (u' x) :=
  (hasDerivAt_matMulVec_of_hasDerivAt hY hrn hu x).deriv

/-- Higher derivatives `\eqref{eq2p6}` of the variation of parameters ansatz for all orders
$0 \le r < n$ under the $(n - 1)$ vanishing conditions `\eqref{eq2p5}`. -/
theorem iteratedDeriv_vpAnsatz_lt {n m : ℕ}
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    {u u' : Fin n → ℝ → Fin m → ℝ}
    (hu : ∀ l : Fin n, ∀ t : ℝ, HasDerivAt (u l) (u' l t) t)
    (hvan : ∀ r : ℕ, r + 1 < n → ∀ t : ℝ,
      ∑ l : Fin n, (matIteratedDeriv m r (Y l) t).mulVec (u' l t) = 0)
    {r : ℕ} (hr : r < n) (x : ℝ) :
    iteratedDeriv r (vpAnsatz n m Y u) x =
      ∑ l : Fin n, (matIteratedDeriv m r (Y l) x).mulVec (u l x) := by
  induction r generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, vpAnsatz_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
  | succ r ih =>
    have hfun : iteratedDeriv r (vpAnsatz n m Y u) =
        fun t ↦ ∑ l : Fin n, (matIteratedDeriv m r (Y l) t).mulVec (u l t) :=
      funext fun t ↦ ih (Nat.lt_of_succ_lt hr) t
    rw [iteratedDeriv_succ, hfun, deriv_fun_sum fun l _ ↦
      differentiableAt_matMulVec_of_hasDerivAt (fun i j ↦ hY l i j) hr.le (hu l) x]
    simp_rw [deriv_matMulVec_of_hasDerivAt (fun i j ↦ hY _ i j) hr.le (hu _) x,
      Finset.sum_add_distrib]
    rw [hvan r hr x, add_zero]

/-- $n$-th derivative `\eqref{eq2p7}` of the variation of parameters ansatz under
`\eqref{eq2p5}`. -/
theorem iteratedDeriv_vpAnsatz_eq {n m : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    {u u' : Fin n → ℝ → Fin m → ℝ}
    (hu : ∀ l : Fin n, ∀ t : ℝ, HasDerivAt (u l) (u' l t) t)
    (hvan : ∀ r : ℕ, r + 1 < n → ∀ t : ℝ,
      ∑ l : Fin n, (matIteratedDeriv m r (Y l) t).mulVec (u' l t) = 0) (x : ℝ) :
    iteratedDeriv n (vpAnsatz n m Y u) x =
      (∑ l : Fin n, (matIteratedDeriv m n (Y l) x).mulVec (u l x)) +
        ∑ l : Fin n, (matIteratedDeriv m (n - 1) (Y l) x).mulVec (u' l x) := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hfun : iteratedDeriv (n - 1) (vpAnsatz n m Y u) =
      fun t ↦ ∑ l : Fin n, (matIteratedDeriv m (n - 1) (Y l) t).mulVec (u l t) :=
    funext fun t ↦ iteratedDeriv_vpAnsatz_lt hY hu hvan (by omega) t
  conv_lhs => arg 1; rw [← hn_eq]
  rw [iteratedDeriv_succ, hfun, deriv_fun_sum fun l _ ↦
    differentiableAt_matMulVec_of_hasDerivAt (fun i j ↦ hY l i j) (by omega) (hu l) x]
  have hterm : ∀ l : Fin n,
      deriv (fun t ↦ (matIteratedDeriv m (n - 1) (Y l) t).mulVec (u l t)) x =
        (matIteratedDeriv m n (Y l) x).mulVec (u l x) +
          (matIteratedDeriv m (n - 1) (Y l) x).mulVec (u' l x) := by
    intro l; rw [deriv_matMulVec_of_hasDerivAt (fun i j ↦ hY l i j) (by omega) (hu l) x, hn_eq]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Action of the linear matrix differential operator on `vpAnsatz` (`\eqref{eq2p8}`). -/
theorem linearMatrixODE_vpAnsatz {n m : ℕ} (hn : 1 ≤ n)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    {u u' : Fin n → ℝ → Fin m → ℝ}
    (hu : ∀ l : Fin n, ∀ t : ℝ, HasDerivAt (u l) (u' l t) t)
    (hvan : ∀ r : ℕ, r + 1 < n → ∀ t : ℝ,
      ∑ l : Fin n, (matIteratedDeriv m r (Y l) t).mulVec (u' l t) = 0) (x : ℝ) :
    linearMatrixODE n m P (vpAnsatz n m Y u) x =
      (∑ l : Fin n, (linearMatrixODEMat n m P (Y l) x).mulVec (u l x)) +
        (P 0 x).mulVec (∑ l : Fin n, (matIteratedDeriv m (n - 1) (Y l) x).mulVec (u' l x)) := by
  rw [linearMatrixODE_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  rw [iteratedDeriv_vpAnsatz_eq hn hY hu hvan x, Matrix.mulVec_add]
  have htail :
      (∑ i : Fin n, (P i.succ x).mulVec (iteratedDeriv (n - (i.val + 1)) (vpAnsatz n m Y u) x)) =
        ∑ i : Fin n, (P i.succ x).mulVec
          (∑ l : Fin n, (matIteratedDeriv m (n - (i.val + 1)) (Y l) x).mulVec (u l x)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_vpAnsatz_lt hY hu hvan (by omega) x]
  rw [htail, add_right_comm]
  congr 1
  have hcomb :
      (P 0 x).mulVec (∑ l : Fin n, (matIteratedDeriv m n (Y l) x).mulVec (u l x)) +
        ∑ i : Fin n, (P i.succ x).mulVec
          (∑ l : Fin n, (matIteratedDeriv m (n - (i.val + 1)) (Y l) x).mulVec (u l x)) =
      ∑ j : Fin (n + 1), (P j x).mulVec
        (∑ l : Fin n, (matIteratedDeriv m (n - j.val) (Y l) x).mulVec (u l x)) := by
    rw [Fin.sum_univ_succ]; simp
  rw [hcomb]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_mulVec, linearMatrixODEMat_apply, Matrix.sum_mulVec]
  rw [Finset.sum_comm]

/-- Reduced equation `\eqref{eq2p9}` when $\{\tilde{\mathbf{y}}_l\}$ are homogeneous solutions
$\hat{\mathcal{L}}[\tilde{\mathbf{y}}_l](x) = 0$. -/
theorem linearMatrixODE_vpAnsatz_of_hom {n m : ℕ} (hn : 1 ≤ n)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    {u u' : Fin n → ℝ → Fin m → ℝ}
    (hu : ∀ l : Fin n, ∀ t : ℝ, HasDerivAt (u l) (u' l t) t)
    (hvan : ∀ r : ℕ, r + 1 < n → ∀ t : ℝ,
      ∑ l : Fin n, (matIteratedDeriv m r (Y l) t).mulVec (u' l t) = 0)
    (x : ℝ) (hhom : ∀ l : Fin n, linearMatrixODEMat n m P (Y l) x = 0) :
    linearMatrixODE n m P (vpAnsatz n m Y u) x =
      (P 0 x).mulVec (∑ l : Fin n, (matIteratedDeriv m (n - 1) (Y l) x).mulVec (u' l x)) := by
  rw [linearMatrixODE_vpAnsatz hn P hY hu hvan x]
  simp only [hhom, Matrix.zero_mulVec, Finset.sum_const_zero, zero_add]

/-- Modified Cramer's rule formula (`\eqref{eq2p11}`) for the parameter derivatives
$\mathbf{u}_l'(x)$ using the last block column of the adjugate of the block Wronskian
$\mathcal{W}(x)$. -/
@[expose] noncomputable def mmvpParamDeriv (n m : ℕ)
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (x : ℝ) (l : Fin n) (j : Fin m) : ℝ :=
  ((blockWronskian n m Y x).det)⁻¹ *
    ∑ i : Fin m,
      (blockWronskian n m Y x).adjugate (l, j)
        (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.isLt) Nat.zero_lt_one⟩, i) *
        (((P 0 x)⁻¹).mulVec (F x) i)

theorem mmvpParamDeriv_def (n m : ℕ) (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (x : ℝ) (l : Fin n) (j : Fin m) :
    mmvpParamDeriv n m Y P F x l j =
      ((blockWronskian n m Y x).det)⁻¹ *
        ∑ i : Fin m,
          (blockWronskian n m Y x).adjugate (l, j)
            (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.isLt) Nat.zero_lt_one⟩, i) *
            (((P 0 x)⁻¹).mulVec (F x) i) := rfl

@[simp]
theorem mmvpParamDeriv_apply (n m : ℕ) (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (x : ℝ) (l : Fin n) (j : Fin m) :
    mmvpParamDeriv n m Y P F x l j =
      ((blockWronskian n m Y x).det)⁻¹ *
        ∑ i : Fin m,
          (blockWronskian n m Y x).adjugate (l, j)
            (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.isLt) Nat.zero_lt_one⟩, i) *
            (((P 0 x)⁻¹).mulVec (F x) i) := rfl

/-- Explicit signed cofactor-minor expansion (`\eqref{eq2p11}`) of `mmvpParamDeriv` obtained by
deleting the $((n - 1)m + i)$-th row and $(l m + j)$-th column of the $(m n) \times (m n)$
block Wronskian matrix via `Matrix.adjugate_apply`. -/
theorem mmvpParamDeriv_eq_cofactor_minor (n m : ℕ)
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (x : ℝ) (l : Fin n) (j : Fin m) :
    let hnm : n * m = (n * m - 1).succ :=
      (Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.zero_lt_of_lt l.isLt)
        (Nat.zero_lt_of_lt j.isLt))).symm
    let e : Fin (n * m - 1).succ ≃ Fin n × Fin m :=
      (finCongr hnm.symm).trans finProdFinEquiv.symm
    let col : Fin (n * m - 1).succ := e.symm (l, j)
    mmvpParamDeriv n m Y P F x l j =
      ((blockWronskian n m Y x).det)⁻¹ *
        ∑ i : Fin m,
          let row : Fin (n * m - 1).succ :=
            e.symm (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.isLt) Nat.zero_lt_one⟩, i)
          ((-1 : ℝ) ^ (((n - 1) * m + i.val) + (l.val * m + j.val))) *
            ((blockWronskian n m Y x).submatrix
              (fun a ↦ e (row.succAbove a)) (fun b ↦ e (col.succAbove b))).det *
            (((P 0 x)⁻¹).mulVec (F x) i) := by
  intro hnm e col
  rw [mmvpParamDeriv_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set W := blockWronskian n m Y x
  let rLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.isLt) Nat.zero_lt_one⟩
  let row : Fin (n * m - 1).succ := e.symm (rLast, i)
  have hadj : W.adjugate (l, j) (rLast, i) = (W.submatrix e e).adjugate col row := by
    rw [Matrix.adjugate_submatrix_equiv_self]; simp [col, row]
  have hminor : (W.submatrix e e).adjugate col row =
      (-1 : ℝ) ^ (row.val + col.val) *
        (W.submatrix (fun a ↦ e (row.succAbove a)) (fun b ↦ e (col.succAbove b))).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]; rfl
  have hexp : row.val + col.val = ((n - 1) * m + i.val) + (l.val * m + j.val) := by
    simp [row, col, rLast, e]; ring
  rw [hadj, hminor, hexp]

/-- Block Wronskian linear system `\eqref{eq2p10}` satisfied by `mmvpParamDeriv` whenever
$\det \mathcal{W}(x)$ is invertible. -/
theorem blockWronskian_mulVec_mmvpParamDeriv {n m : ℕ}
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (x : ℝ) (hW : IsUnit (blockWronskian n m Y x).det) :
    (blockWronskian n m Y x).mulVec
        (fun p : Fin n × Fin m ↦ mmvpParamDeriv n m Y P F x p.1 p.2) =
      fun p : Fin n × Fin m ↦
        if p.1.val = n - 1 then ((P 0 x)⁻¹).mulVec (F x) p.2 else 0 := by
  set W := blockWronskian n m Y x
  let rhs : Fin n × Fin m → ℝ := fun p ↦
    if p.1.val = n - 1 then ((P 0 x)⁻¹).mulVec (F x) p.2 else 0
  have hu : (fun p : Fin n × Fin m ↦ mmvpParamDeriv n m Y P F x p.1 p.2) =
      W.det⁻¹ • W.adjugate.mulVec rhs := by
    ext ⟨l, j⟩
    simp only [mmvpParamDeriv_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    change W.det⁻¹ * _ = W.det⁻¹ * _
    congr 1
    rw [Finset.sum_eq_single
      (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.isLt) Nat.zero_lt_one⟩ : Fin n)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [rhs, ↓reduceIte, Matrix.mulVec, dotProduct]; rfl
    · intro r _ hr
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hr' : r.val ≠ n - 1 := fun hval ↦ hr (Fin.ext hval)
      simp [rhs, hr']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hW.ne_zero, one_smul]

/-- The $(n - 1)$ vanishing conditions `\eqref{eq2p5}` hold automatically for
`mmvpParamDeriv`. -/
theorem mmvpParamDeriv_vanish {n m : ℕ}
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (x : ℝ) (hW : IsUnit (blockWronskian n m Y x).det)
    {r : ℕ} (hr : r + 1 < n) :
    ∑ l : Fin n, (matIteratedDeriv m r (Y l) x).mulVec (mmvpParamDeriv n m Y P F x l) = 0 := by
  ext i
  have hsys := congr_fun (blockWronskian_mulVec_mmvpParamDeriv Y P F x hW) (⟨r, by omega⟩, i)
  have hne : r ≠ n - 1 := by omega
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockWronskian_apply,
    hne, ↓reduceIte] at hsys
  simpa [Matrix.mulVec, dotProduct] using hsys

/-- Top block equation `\eqref{eq2p9}` satisfied by `mmvpParamDeriv` when $\det \mathcal{W}(x)$
and $\mathcal{P}_0(x)$ are invertible. -/
theorem mmvpParamDeriv_top {n m : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ → Fin m → ℝ) (x : ℝ)
    (hW : IsUnit (blockWronskian n m Y x).det) (hP0 : IsUnit (P 0 x)) :
    (P 0 x).mulVec
        (∑ l : Fin n, (matIteratedDeriv m (n - 1) (Y l) x).mulVec
          (mmvpParamDeriv n m Y P F x l)) = F x := by
  have hlast :
      (∑ l : Fin n, (matIteratedDeriv m (n - 1) (Y l) x).mulVec
        (mmvpParamDeriv n m Y P F x l)) = ((P 0 x)⁻¹).mulVec (F x) := by
    ext i
    have hsys := congr_fun (blockWronskian_mulVec_mmvpParamDeriv Y P F x hW)
      (⟨n - 1, by omega⟩, i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockWronskian_apply,
      ↓reduceIte] at hsys
    simpa [Matrix.mulVec, dotProduct] using hsys
  rw [hlast, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (P 0 x) ((Matrix.isUnit_iff_isUnit_det (P 0 x)).mp hP0),
    Matrix.one_mulVec]

/-- Particular solution theorem (`\eqref{eq2p12}`): any antiderivative $\mathbf{u}$ of
`mmvpParamDeriv` yields a particular solution $\hat{\mathcal{L}}[\mathbf{y}^p](x) = \mathcal{F}(x)$
via `vpAnsatz`. -/
theorem linearMatrixODE_vpAnsatz_mmvpParamDeriv {n m : ℕ} (hn : 1 ≤ n)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    (F : ℝ → Fin m → ℝ) (hW : ∀ t : ℝ, IsUnit (blockWronskian n m Y t).det)
    {u : Fin n → ℝ → Fin m → ℝ}
    (hu : ∀ l : Fin n, ∀ t : ℝ, HasDerivAt (u l) (mmvpParamDeriv n m Y P F t l) t)
    (x : ℝ) (hhom : ∀ l : Fin n, linearMatrixODEMat n m P (Y l) x = 0)
    (hP0 : IsUnit (P 0 x)) :
    linearMatrixODE n m P (vpAnsatz n m Y u) x = F x := by
  rw [linearMatrixODE_vpAnsatz_of_hom hn P hY hu
    (fun r hr t ↦ mmvpParamDeriv_vanish Y P F t (hW t) hr) x hhom,
    mmvpParamDeriv_top hn Y P F x (hW x) hP0]

/-! ### Subsection 2.3: Inductive soundness of recursive MMVP schemes
(`\eqref{eq2p13}`, `\eqref{eq2p15}`) -/

private lemma linearMatrixODE_fundComb_zero {n m : ℕ}
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    (hhom : ∀ l : Fin n, ∀ t : ℝ, linearMatrixODEMat n m P (Y l) t = 0)
    (c : Fin n → Fin m → ℝ) {z : ℝ → Fin m → ℝ}
    (hz : ∀ t : ℝ, z t = ∑ l : Fin n, (Y l t).mulVec (c l)) (t : ℝ) :
    linearMatrixODE n m P z t = 0 := by
  have hz_fun : z = ∑ l : Fin n, fun s ↦ (Y l s).mulVec (c l) := by ext s i; simp [hz]
  have hsmooth : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℝ n (fun s ↦ (Y l s).mulVec (c l)) t := by
    intro l _; refine contDiffAt_pi_of_coord fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ ↦
      ((hY l i j).contDiffAt).mul (contDiffAt_const : ContDiffAt ℝ n (fun _ : ℝ ↦ c l j) t)
  rw [hz_fun, linearMatrixODE_sum P Finset.univ _ hsmooth]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [linearMatrixODE_mulVec_const P (fun i j ↦ hY l i j) (c l) t, hhom l t, Matrix.zero_mulVec]

/-- Recursive MMVP scheme `\eqref{eq2p13}` ($p = 1/2$) solves the reduced linear ODE system
`\eqref{eq1p7}` for every $k \ge 0$, and hence satisfies the formal power series identity
`\eqref{eq1p7}`. -/
theorem mmvpRecursiveHalf_solves_reduced {n m : ℕ} (hn : 1 ≤ n)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ) (N : (Fin m → ℝ) → (Fin m → ℝ))
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    (hhom : ∀ l : Fin n, ∀ t : ℝ, linearMatrixODEMat n m P (Y l) t = 0)
    (hW : ∀ t : ℝ, IsUnit (blockWronskian n m Y t).det) (hP0 : ∀ t : ℝ, IsUnit (P 0 t))
    (c₀ : Fin n → Fin m → ℝ) (u : ℕ → Fin n → ℝ → Fin m → ℝ) (y : ℕ → ℝ → Fin m → ℝ)
    (hy₀ : ∀ t : ℝ, y 0 t = ∑ l : Fin n, (Y l t).mulVec (c₀ l))
    (hu : ∀ k : ℕ, ∀ l : Fin n, ∀ t : ℝ,
      HasDerivAt (u (k + 1) l)
        (mmvpParamDeriv n m Y P (fun s ↦ adomianPoly N y k s) t l) t)
    (hy_succ : ∀ k : ℕ, ∀ t : ℝ, y (k + 1) t = vpAnsatz n m Y (u (k + 1)) t) (x : ℝ) :
    (linearMatrixODE n m P (y 0) x = 0 ∧
      ∀ k ≥ 1, linearMatrixODE n m P (y k) x = adomianPoly N y (k - 1) x) ∧
    seriesLinearMatrixODE n m P y x =
      PowerSeries.X * PowerSeries.mk (fun k ↦ adomianPoly N y k x) := by
  have hrec : ∀ k : ℕ, ∀ t : ℝ,
      linearMatrixODE n m P (y k) t =
        if k = 0 then 0 else adomianPoly N y (k - 1) t := by
    intro k
    induction k with
    | zero =>
      intro t; rw [ite_eq_left_iff.mpr (fun nh ↦ (nh rfl).elim)]
      exact linearMatrixODE_fundComb_zero P hY hhom c₀ hy₀ t
    | succ k _ =>
      intro t; have hy_fun : y (k + 1) = vpAnsatz n m Y (u (k + 1)) := funext (hy_succ k)
      rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), hy_fun,
        linearMatrixODE_vpAnsatz_mmvpParamDeriv hn P hY
          (fun s ↦ adomianPoly N y k s) hW (hu k) t (fun l ↦ hhom l t) (hP0 t)]
      simp
  have hsys : linearMatrixODE n m P (y 0) x = 0 ∧
      ∀ k ≥ 1, linearMatrixODE n m P (y k) x = adomianPoly N y (k - 1) x := by
    refine ⟨by simpa using hrec 0 x, fun k hk ↦ ?_⟩
    have hne : k ≠ 0 := by omega
    simpa [hne] using hrec k x
  exact ⟨hsys, (seriesLinearMatrixODE_eq_X_mul_iff P N y x).mpr hsys⟩

/-- Recursive MMVP scheme `\eqref{eq2p15}` ($p = 1$) solves the reduced linear ODE system
`\eqref{eq1p8}` for every $k \ge 0$, and hence satisfies the formal power series identity
`\eqref{eq1p8}`. -/
theorem mmvpRecursiveOne_solves_reduced {n m : ℕ} (hn : 1 ≤ n)
    (P : Fin (n + 1) → ℝ → Matrix (Fin m) (Fin m) ℝ) (N : (Fin m → ℝ) → (Fin m → ℝ))
    {Y : Fin n → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY : ∀ l : Fin n, ∀ i j : Fin m, ContDiff ℝ n (fun t ↦ Y l t i j))
    (hhom : ∀ l : Fin n, ∀ t : ℝ, linearMatrixODEMat n m P (Y l) t = 0)
    (hW : ∀ t : ℝ, IsUnit (blockWronskian n m Y t).det) (hP0 : ∀ t : ℝ, IsUnit (P 0 t))
    (c₀ c₁ : Fin n → Fin m → ℝ) (u : ℕ → Fin n → ℝ → Fin m → ℝ) (y : ℕ → ℝ → Fin m → ℝ)
    (hy₀ : ∀ t : ℝ, y 0 t = ∑ l : Fin n, (Y l t).mulVec (c₀ l))
    (hy₁ : ∀ t : ℝ, y 1 t = ∑ l : Fin n, (Y l t).mulVec (c₁ l))
    (hu : ∀ k : ℕ, ∀ l : Fin n, ∀ t : ℝ,
      HasDerivAt (u (k + 2) l)
        (mmvpParamDeriv n m Y P (fun s ↦ adomianPoly N y k s) t l) t)
    (hy_succ : ∀ k : ℕ, ∀ t : ℝ, y (k + 2) t = vpAnsatz n m Y (u (k + 2)) t) (x : ℝ) :
    (linearMatrixODE n m P (y 0) x = 0 ∧ linearMatrixODE n m P (y 1) x = 0 ∧
      ∀ k ≥ 2, linearMatrixODE n m P (y k) x = adomianPoly N y (k - 2) x) ∧
    seriesLinearMatrixODE n m P y x =
      PowerSeries.X ^ 2 * PowerSeries.mk (fun k ↦ adomianPoly N y k x) := by
  have hrec : ∀ k : ℕ, ∀ t : ℝ,
      linearMatrixODE n m P (y k) t =
        if k < 2 then 0 else adomianPoly N y (k - 2) t := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k _ =>
      intro t
      rcases k with _ | _ | k
      · rw [ite_eq_left_iff.mpr (fun nh ↦ (nh (by omega)).elim)]
        exact linearMatrixODE_fundComb_zero P hY hhom c₀ hy₀ t
      · rw [ite_eq_left_iff.mpr (fun nh ↦ (nh (by omega)).elim)]
        exact linearMatrixODE_fundComb_zero P hY hhom c₁ hy₁ t
      · have hy_fun : y (k + 2) = vpAnsatz n m Y (u (k + 2)) := funext (hy_succ k)
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hy_fun,
          linearMatrixODE_vpAnsatz_mmvpParamDeriv hn P hY
            (fun s ↦ adomianPoly N y k s) hW (hu k) t (fun l ↦ hhom l t) (hP0 t)]
        simp
  have hsys : linearMatrixODE n m P (y 0) x = 0 ∧ linearMatrixODE n m P (y 1) x = 0 ∧
      ∀ k ≥ 2, linearMatrixODE n m P (y k) x = adomianPoly N y (k - 2) x := by
    refine ⟨by simpa using hrec 0 x, by simpa using hrec 1 x, fun k hk ↦ ?_⟩
    have hnot : ¬ k < 2 := by omega
    simpa [hnot] using hrec k x
  exact ⟨hsys, (seriesLinearMatrixODE_eq_X_sq_mul_iff P N y x).mpr hsys⟩

end Papers.arxiv_2508_16542
