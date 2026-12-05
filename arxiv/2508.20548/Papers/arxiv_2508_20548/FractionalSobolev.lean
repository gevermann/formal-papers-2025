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

public import Papers.arxiv_2508_20548.FractionalSobolevDefs
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hilbert Structure and Completeness of Nonarchimedean Fractional Sobolev Spaces

Formalization of Proposition 3.1 (`\label{prop1}`, first proposition in Section 3, including
`\eqref{3-3}` and `\eqref{3-4}`) of Alexandra V. Antoniouk and Anatoly N. Kochubei,
*Non-Archimedean Neumann problem: weak and strong solutions* (`arXiv:2508.20548v1`) under
standard Lean axioms.

Over a nonarchimedean local field $K$, this module equips the quotient space
`FractionalSobolevSpace K n α N ρ` ($H^\alpha_{B_N(K^n), \rho}$) with its real inner product,
normed group structure, continuous restriction map to $L^2(B_N(K^n))$, isometric embedding into
an ambient $L^2$ product Hilbert space, and completeness (`CompleteSpace`).

## Main declarations

* `Papers.arxiv_2508_20548.FractionalSobolevSpace.eq_zero_iff_sobolevNormSq_eq_zero`:
  definiteness of the weighted fractional Sobolev norm via cross-domain Fubini rigidity on
  $B_N(K^n) \times B_N(K^n)^c$.
* `Papers.arxiv_2508_20548.FractionalSobolevSpace.instNormedAddCommGroup`,
  `Papers.arxiv_2508_20548.FractionalSobolevSpace.instInnerProductSpace`: real inner product
  space structure on $H^\alpha_{B_N(K^n), \rho}$.
* `Papers.arxiv_2508_20548.FractionalSobolevSpace.toL2Ball`,
  `Papers.arxiv_2508_20548.FractionalSobolevSpace.toL2BallCLM`,
  `Papers.arxiv_2508_20548.FractionalSobolevSpace.interior_gagliardoEnergy_rep_le_norm_sq`:
  continuous restriction to $L^2(B_N(K^n))$ and interior Gagliardo energy bound.
* `Papers.arxiv_2508_20548.FractionalSobolevSpace.embedIsometry`,
  `Papers.arxiv_2508_20548.FractionalSobolevSpace.instCompleteSpace`: isometric linear
  embedding and completeness of $H^\alpha_{B_N(K^n), \rho}$ (Proposition 3.1).

## Source correspondence

* `Neumann_AK-10.tex`:
  - Proposition 3.1 (`\label{prop1}`, `\eqref{3-3}`, `\eqref{3-4}`):
    `FractionalSobolevSpace.eq_zero_iff_sobolevNormSq_eq_zero`,
    `FractionalSobolevSpace.instNormedAddCommGroup`,
    `FractionalSobolevSpace.instInnerProductSpace`,
    `FractionalSobolevSpace.instCompleteSpace`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2508_20548

section HilbertStructure

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Ambient product Hilbert space
$L^2(B_N(K^n)) \times_2 \bigl(L^2(K^n \setminus B_N(K^n)) \times_2
L^2((K^n \times K^n) \setminus (B_N(K^n)^c \times B_N(K^n)^c))\bigr)$
into which $H^\alpha_{B_N(K^n), \rho}$ embeds linearly and isometrically. -/
abbrev AmbientHilbert (n : ℕ) (N : ℤ) :=
  WithLp 2
    (Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) ×
      WithLp 2
        (Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ) ×
          Lp ℝ 2 (((localVecAddHaar K n).prod (localVecAddHaar K n)).restrict
            (offComplDomain n (localClosedBall K n N)))))

variable {K}

private noncomputable def embedRaw {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (u : FractionalSobolevSpace K n α N ρ) : AmbientHilbert K n N :=
  WithLp.toLp 2
    ((FractionalSobolevSpace.rep_mem u).memLp_ball.toLp (FractionalSobolevSpace.rep u),
      WithLp.toLp 2
        ((FractionalSobolevSpace.rep_mem u).memLp_compl.toLp _,
          (FractionalSobolevSpace.rep_mem u).memLp_offCompl.toLp _))

private lemma sq_rpow_half_eq {x a : ℝ} (hx : 0 ≤ x) :
    (x ^ (a / 2)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

private lemma embedRaw_inner {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (u v : FractionalSobolevSpace K n α N ρ) :
    ⟪embedRaw u, embedRaw v⟫_ℝ =
      sobolevInner K n α (localClosedBall K n N) ρ
        (FractionalSobolevSpace.rep u) (FractionalSobolevSpace.rep v) := by
  have h1 : ⟪(FractionalSobolevSpace.rep_mem u).memLp_ball.toLp (FractionalSobolevSpace.rep u),
      (FractionalSobolevSpace.rep_mem v).memLp_ball.toLp (FractionalSobolevSpace.rep v)⟫_ℝ =
      ∫ x in localClosedBall K n N,
        FractionalSobolevSpace.rep u x * FractionalSobolevSpace.rep v x
        ∂(localVecAddHaar K n) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_ball,
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem v).memLp_ball] with x hux hvx
    simp [hux, hvx, mul_comm]
  have h2 : ⟪(FractionalSobolevSpace.rep_mem u).memLp_compl.toLp _,
      (FractionalSobolevSpace.rep_mem v).memLp_compl.toLp _⟫_ℝ =
      ∫ x in (localClosedBall K n N)ᶜ,
        |ρ x| * (FractionalSobolevSpace.rep u x * FractionalSobolevSpace.rep v x)
        ∂(localVecAddHaar K n) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_compl,
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem v).memLp_compl] with x hux hvx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hux, hvx]
    calc (Real.sqrt |ρ x| * FractionalSobolevSpace.rep v x) *
          (Real.sqrt |ρ x| * FractionalSobolevSpace.rep u x)
      _ = (Real.sqrt |ρ x| ^ 2) *
            (FractionalSobolevSpace.rep u x * FractionalSobolevSpace.rep v x) := by ring
      _ = |ρ x| * (FractionalSobolevSpace.rep u x * FractionalSobolevSpace.rep v x) := by
            rw [Real.sq_sqrt (abs_nonneg _)]
  have h3 : ⟪(FractionalSobolevSpace.rep_mem u).memLp_offCompl.toLp _,
      (FractionalSobolevSpace.rep_mem v).memLp_offCompl.toLp _⟫_ℝ =
      gagliardoEnergy K n α (localClosedBall K n N)
        (FractionalSobolevSpace.rep u) (FractionalSobolevSpace.rep v) := by
    rw [L2.inner_def, gagliardoEnergy_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_offCompl,
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem v).memLp_offCompl] with p hup hvp
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hup, hvp]
    have hpow : (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2) *
        (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2) =
        (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) := by
      rw [← sq, sq_rpow_half_eq (localSupNorm_nonneg _)]
    calc ((FractionalSobolevSpace.rep v p.1 - FractionalSobolevSpace.rep v p.2) /
            (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) *
          ((FractionalSobolevSpace.rep u p.1 - FractionalSobolevSpace.rep u p.2) /
            (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2))
      _ = ((FractionalSobolevSpace.rep u p.1 - FractionalSobolevSpace.rep u p.2) *
            (FractionalSobolevSpace.rep v p.1 - FractionalSobolevSpace.rep v p.2)) /
          ((localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2) *
            (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) := by ring
      _ = (FractionalSobolevSpace.rep u p.1 - FractionalSobolevSpace.rep u p.2) *
            (FractionalSobolevSpace.rep v p.1 - FractionalSobolevSpace.rep v p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) := by rw [hpow]
  simp only [embedRaw, WithLp.prod_inner_apply, h1, h2, h3, sobolevInner_def, add_assoc]

private lemma embedRaw_norm_sq {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (u : FractionalSobolevSpace K n α N ρ) :
    ‖embedRaw u‖ ^ 2 =
      sobolevNormSq K n α (localClosedBall K n N) ρ (FractionalSobolevSpace.rep u) := by
  rw [← real_inner_self_eq_norm_sq, embedRaw_inner, sobolevInner_self]

private lemma ambientHilbert_ext {n : ℕ} {N : ℤ}
    {x y : AmbientHilbert K n N}
    (h1 : x.ofLp.1 = y.ofLp.1)
    (h2 : x.ofLp.2.ofLp.1 = y.ofLp.2.ofLp.1)
    (h3 : x.ofLp.2.ofLp.2 = y.ofLp.2.ofLp.2) : x = y :=
  (WithLp.equiv 2 _).injective
    (Prod.ext h1 ((WithLp.equiv 2 _).injective (Prod.ext h2 h3)))

private lemma embedRaw_zero {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ} :
    embedRaw (0 : FractionalSobolevSpace K n α N ρ) = 0 := by
  have e1 : (FractionalSobolevSpace.rep_mem
      (0 : FractionalSobolevSpace K n α N ρ)).memLp_ball.toLp _ = 0 := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem
      (0 : FractionalSobolevSpace K n α N ρ)).memLp_ball,
      Lp.coeFn_zero ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)),
      ae_restrict_of_ae (FractionalSobolevSpace.rep_zero_ae_eq (K := K))] with x h1 h2 h3
    rw [h1, h2, h3]
  have e2 : (FractionalSobolevSpace.rep_mem
      (0 : FractionalSobolevSpace K n α N ρ)).memLp_compl.toLp _ = 0 := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem
      (0 : FractionalSobolevSpace K n α N ρ)).memLp_compl,
      Lp.coeFn_zero ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ),
      ae_restrict_of_ae (FractionalSobolevSpace.rep_zero_ae_eq (K := K))] with x h1 h2 h3
    rw [h1, h2, h3]; simp
  have e3 : (FractionalSobolevSpace.rep_mem
      (0 : FractionalSobolevSpace K n α N ρ)).memLp_offCompl.toLp _ = 0 := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem
      (0 : FractionalSobolevSpace K n α N ρ)).memLp_offCompl,
      Lp.coeFn_zero ℝ 2 (((localVecAddHaar K n).prod (localVecAddHaar K n)).restrict
        (offComplDomain n (localClosedBall K n N))),
      ae_restrict_of_ae (gagliardoIntegrand_ae_eq (α := α)
        (FractionalSobolevSpace.rep_zero_ae_eq (K := K)))] with p h1 h2 h3
    rw [h1, h2, h3]; simp
  rw [embedRaw, e1, e2, e3]; rfl

private lemma embedRaw_add {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (u v : FractionalSobolevSpace K n α N ρ) :
    embedRaw (u + v) = embedRaw u + embedRaw v := by
  have e1 : (FractionalSobolevSpace.rep_mem (u + v)).memLp_ball.toLp _ =
      (FractionalSobolevSpace.rep_mem u).memLp_ball.toLp _ +
        (FractionalSobolevSpace.rep_mem v).memLp_ball.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem (u + v)).memLp_ball,
      Lp.coeFn_add ((FractionalSobolevSpace.rep_mem u).memLp_ball.toLp _)
        ((FractionalSobolevSpace.rep_mem v).memLp_ball.toLp _),
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_ball,
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem v).memLp_ball,
      ae_restrict_of_ae (FractionalSobolevSpace.rep_add_ae_eq u v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  have e2 : (FractionalSobolevSpace.rep_mem (u + v)).memLp_compl.toLp _ =
      (FractionalSobolevSpace.rep_mem u).memLp_compl.toLp _ +
        (FractionalSobolevSpace.rep_mem v).memLp_compl.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem (u + v)).memLp_compl,
      Lp.coeFn_add ((FractionalSobolevSpace.rep_mem u).memLp_compl.toLp _)
        ((FractionalSobolevSpace.rep_mem v).memLp_compl.toLp _),
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_compl,
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem v).memLp_compl,
      ae_restrict_of_ae (FractionalSobolevSpace.rep_add_ae_eq u v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
  have e3 : (FractionalSobolevSpace.rep_mem (u + v)).memLp_offCompl.toLp _ =
      (FractionalSobolevSpace.rep_mem u).memLp_offCompl.toLp _ +
        (FractionalSobolevSpace.rep_mem v).memLp_offCompl.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem (u + v)).memLp_offCompl,
      Lp.coeFn_add ((FractionalSobolevSpace.rep_mem u).memLp_offCompl.toLp _)
        ((FractionalSobolevSpace.rep_mem v).memLp_offCompl.toLp _),
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_offCompl,
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem v).memLp_offCompl,
      ae_restrict_of_ae (gagliardoIntegrand_ae_eq (α := α)
        (FractionalSobolevSpace.rep_add_ae_eq u v))] with p h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, Pi.add_apply]; ring
  rw [embedRaw, embedRaw, embedRaw, e1, e2, e3]; rfl

private lemma embedRaw_smul {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (c : ℝ) (u : FractionalSobolevSpace K n α N ρ) :
    embedRaw (c • u) = c • embedRaw u := by
  have e1 : (FractionalSobolevSpace.rep_mem (c • u)).memLp_ball.toLp _ =
      c • (FractionalSobolevSpace.rep_mem u).memLp_ball.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem (c • u)).memLp_ball,
      Lp.coeFn_smul c ((FractionalSobolevSpace.rep_mem u).memLp_ball.toLp _),
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_ball,
      ae_restrict_of_ae (FractionalSobolevSpace.rep_smul_ae_eq c u)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  have e2 : (FractionalSobolevSpace.rep_mem (c • u)).memLp_compl.toLp _ =
      c • (FractionalSobolevSpace.rep_mem u).memLp_compl.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem (c • u)).memLp_compl,
      Lp.coeFn_smul c ((FractionalSobolevSpace.rep_mem u).memLp_compl.toLp _),
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_compl,
      ae_restrict_of_ae (FractionalSobolevSpace.rep_smul_ae_eq c u)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have e3 : (FractionalSobolevSpace.rep_mem (c • u)).memLp_offCompl.toLp _ =
      c • (FractionalSobolevSpace.rep_mem u).memLp_offCompl.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem (c • u)).memLp_offCompl,
      Lp.coeFn_smul c ((FractionalSobolevSpace.rep_mem u).memLp_offCompl.toLp _),
      MemLp.coeFn_toLp (FractionalSobolevSpace.rep_mem u).memLp_offCompl,
      ae_restrict_of_ae (gagliardoIntegrand_ae_eq (α := α)
        (FractionalSobolevSpace.rep_smul_ae_eq c u))] with p h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [embedRaw, embedRaw, e1, e2, e3]; rfl

namespace FractionalSobolevSpace

variable {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}

/-- Restriction linear map $H^\alpha_{B_N(K^n), \rho} \to L^2(B_N(K^n))$ sending $u$ to
$u\rvert_{B_N(K^n)}$. -/
noncomputable def toL2Ball :
    FractionalSobolevSpace K n α N ρ →ₗ[ℝ]
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) where
  toFun u := (embedRaw u).ofLp.1
  map_add' u v := by simp [embedRaw_add]
  map_smul' c u := by simp [embedRaw_smul]

/-- `toL2Ball u` agrees with `rep u` almost everywhere on $B_N(K^n)$. -/
theorem toL2Ball_apply_ae_eq (u : FractionalSobolevSpace K n α N ρ) :
    (toL2Ball u : (Fin n → K) → ℝ) =ᵐ[
      (localVecAddHaar K n).restrict (localClosedBall K n N)]
      rep u :=
  MemLp.coeFn_toLp (rep_mem u).memLp_ball

private lemma restrict_localClosedBall_ne_zero :
    (localVecAddHaar K n).restrict (localClosedBall K n N) ≠ 0 := by
  intro hzero
  have hreal0 : (localVecAddHaar K n).real (localClosedBall K n N) = 0 := by
    have := congrArg (fun ν : Measure (Fin n → K) ↦ ν.real univ) hzero
    simpa [measureReal_def, Measure.restrict_apply_univ] using this
  rw [measureReal_localVecAddHaar_localClosedBall] at hreal0
  exact (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) ((n : ℤ) * N)).ne' hreal0

/-- **Definiteness of the fractional Sobolev norm:** $u = 0$ in $H^\alpha_{B_N(K^n), \rho}$ iff
$\lVert \mathrm{rep}(u) \rVert_{H^\alpha_{B_N(K^n), \rho}}^2 = 0$. -/
theorem eq_zero_iff_sobolevNormSq_eq_zero (u : FractionalSobolevSpace K n α N ρ) :
    u = 0 ↔ sobolevNormSq K n α (localClosedBall K n N) ρ (rep u) = 0 := by
  refine ⟨fun hu ↦ ?_, fun h0 ↦ ?_⟩
  · subst hu
    rw [← embedRaw_norm_sq, embedRaw_zero, norm_zero, sq, mul_zero]
  · set μ := localVecAddHaar K n
    set Ω := localClosedBall K n N
    have hΩ_meas : MeasurableSet Ω := measurableSet_localClosedBall n N
    have hf := rep_mem u
    let g : (Fin n → K) → ℝ := hf.aestronglyMeasurable.mk (rep u)
    have hg_meas : Measurable g := hf.aestronglyMeasurable.measurable_mk
    have hgf : g =ᵐ[μ] rep u := hf.aestronglyMeasurable.ae_eq_mk.symm
    have hnorm_g : sobolevNormSq K n α Ω ρ g = 0 := by
      rw [← h0, sobolevNormSq_def, sobolevNormSq_def,
        gagliardoEnergy_congr_ae α Ω hgf hgf]
      congr 2
      · exact integral_congr_ae ((ae_restrict_of_ae hgf).mono fun x hx ↦ by dsimp only; rw [hx])
      · exact integral_congr_ae ((ae_restrict_of_ae hgf).mono fun x hx ↦ by dsimp only; rw [hx])
    have h1_nonneg : 0 ≤ ∫ x in Ω, g x ^ 2 ∂μ :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h2_nonneg : 0 ≤ ∫ x in Ωᶜ, |ρ x| * g x ^ 2 ∂μ :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have h3_nonneg : 0 ≤ gagliardoEnergy K n α Ω g g := gagliardoEnergy_nonneg n α Ω g
    rw [sobolevNormSq_def] at hnorm_g
    have hint1 : ∫ x in Ω, g x ^ 2 ∂μ = 0 := by linarith
    have hint3 : gagliardoEnergy K n α Ω g g = 0 := by linarith
    have hg_mem := (rep_mem u).congr_ae hgf.symm
    have hg_Ω : ∀ᵐ x ∂(μ.restrict Ω), g x = 0 := by
      have hsq0 : (fun x ↦ g x ^ 2) =ᵐ[μ.restrict Ω] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          hg_mem.memLp_ball.integrable_sq).mp hint1
      filter_upwards [hsq0] with x hx
      exact sq_eq_zero_iff.mp hx
    have hker_int : IntegrableOn
        (fun p : (Fin n → K) × (Fin n → K) ↦
          (g p.1 - g p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
        (offComplDomain n Ω) (μ.prod μ) := by
      refine hg_mem.memLp_offCompl.integrable_sq.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [div_pow, sq_rpow_half_eq (localSupNorm_nonneg _)]
    have hker0 : (fun p : (Fin n → K) × (Fin n → K) ↦
        (g p.1 - g p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)) =ᵐ[
        (μ.prod μ).restrict (offComplDomain n Ω)] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (localSupNorm_nonneg _) _))
        hker_int).mp (by simpa [gagliardoEnergy_def, sq] using hint3)
    have hae_sub : ∀ᵐ p ∂((μ.prod μ).restrict (Ω ×ˢ Ωᶜ)),
        (g p.1 - g p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) = 0 :=
      ae_restrict_of_ae_restrict_of_subset (prod_subset_offComplDomain_left (S := Ωᶜ)) hker0
    have h_cross_prod : ∀ᵐ p ∂((μ.prod μ).restrict (Ω ×ˢ Ωᶜ)), g p.1 = g p.2 := by
      rw [ae_restrict_iff' (hΩ_meas.prod hΩ_meas.compl)] at hae_sub ⊢
      filter_upwards [hae_sub] with p hp hmem
      have hne : p.1 - p.2 ≠ 0 := fun hdiff ↦ hmem.2 (sub_eq_zero.mp hdiff ▸ hmem.1)
      have hden_pos : 0 < (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) :=
        Real.rpow_pos_of_pos (localSupNorm_pos_iff.mpr hne) _
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((div_eq_zero_iff.mp (hp hmem)).resolve_right hden_pos.ne'))
    have h_cross : ∀ᵐ p ∂((μ.restrict Ω).prod (μ.restrict Ωᶜ)), g p.1 = g p.2 := by
      rw [Measure.prod_restrict Ω Ωᶜ]; exact h_cross_prod
    have hmeas_eq : MeasurableSet {p : (Fin n → K) × (Fin n → K) | g p.1 = g p.2} :=
      measurableSet_eq_fun (hg_meas.comp measurable_fst) (hg_meas.comp measurable_snd)
    have hae_ae := (Measure.ae_prod_iff_ae_ae hmeas_eq).mp h_cross
    have hne : NeBot (ae (μ.restrict Ω)) := ae_neBot.mpr restrict_localClosedBall_ne_zero
    obtain ⟨x₀, hx₀_zero, hx₀_ae⟩ := (hg_Ω.and hae_ae).exists
    have hg_Ωc : ∀ᵐ y ∂(μ.restrict Ωᶜ), g y = 0 := by
      filter_upwards [hx₀_ae] with y hy; rw [← hy, hx₀_zero]
    have hg_univ : g =ᵐ[μ] 0 := by
      rw [ae_restrict_iff' hΩ_meas] at hg_Ω
      rw [ae_restrict_iff' hΩ_meas.compl] at hg_Ωc
      filter_upwards [hg_Ω, hg_Ωc] with z hz1 hz2
      by_cases hz : z ∈ Ω
      · exact hz1 hz
      · exact hz2 hz
    rw [← mk_rep u]
    exact mk_eq_mk_iff.mpr (hgf.symm.trans hg_univ)

/-- Inner product core structure on `FractionalSobolevSpace K n α N ρ`. -/
@[instance_reducible]
noncomputable def innerProductCore :
    InnerProductSpace.Core ℝ (FractionalSobolevSpace K n α N ρ) where
  inner u v := sobolevInner K n α (localClosedBall K n N) ρ (rep u) (rep v)
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]; exact sobolevInner_symm n α _ ρ _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, sobolevInner_self]; exact sobolevNormSq_nonneg n α _ ρ _
  definite u hu := (eq_zero_iff_sobolevNormSq_eq_zero u).mpr (by rwa [← sobolevInner_self])
  add_left u v w := by simp only [← embedRaw_inner, embedRaw_add, inner_add_left]
  smul_left c u v := by
    simp only [← embedRaw_inner, embedRaw_smul, inner_smul_left, RCLike.conj_to_real]

/-- Normed additive commutative group structure on `FractionalSobolevSpace K n α N ρ` induced
by the weighted fractional Sobolev inner product. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (FractionalSobolevSpace K n α N ρ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerProductCore)

/-- Real inner product space structure on `FractionalSobolevSpace K n α N ρ`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (FractionalSobolevSpace K n α N ρ) :=
  InnerProductSpace.ofCore innerProductCore.toCore

/-- Unfolding of the inner product on `FractionalSobolevSpace K n α N ρ` as `sobolevInner`. -/
theorem inner_def (u v : FractionalSobolevSpace K n α N ρ) :
    ⟪u, v⟫_ℝ = sobolevInner K n α (localClosedBall K n N) ρ (rep u) (rep v) := by
  rfl

/-- Inner product of two quotient classes constructed via `mk`. -/
theorem inner_mk_mk {u v : (Fin n → K) → ℝ}
    (hu : MemFractionalSobolev K n α N ρ u) (hv : MemFractionalSobolev K n α N ρ v) :
    ⟪mk u hu, mk v hv⟫_ℝ = sobolevInner K n α (localClosedBall K n N) ρ u v := by
  rw [inner_def, sobolevInner_def, sobolevInner_def,
    gagliardoEnergy_congr_ae α _ (coe_mk_ae_eq hu) (coe_mk_ae_eq hv)]
  congr 2
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coe_mk_ae_eq hu),
      ae_restrict_of_ae (coe_mk_ae_eq hv)] with x hux hvx
    rw [hux, hvx]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coe_mk_ae_eq hu),
      ae_restrict_of_ae (coe_mk_ae_eq hv)] with x hux hvx
    rw [hux, hvx]

/-- Squared norm identity
$\lVert u \rVert^2 = \lVert \mathrm{rep}(u) \rVert_{H^\alpha_{B_N, \rho}}^2$. -/
theorem norm_sq_def (u : FractionalSobolevSpace K n α N ρ) :
    ‖u‖ ^ 2 = sobolevNormSq K n α (localClosedBall K n N) ρ (rep u) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, sobolevInner_self]

/-- Dominance of the $L^2(B_N(K^n))$ norm by the fractional Sobolev norm:
$\lVert u\rvert_{B_N(K^n)} \rVert_{L^2(B_N(K^n))} \le \lVert u \rVert_{H^\alpha_{B_N, \rho}}$. -/
theorem norm_toL2Ball_le (u : FractionalSobolevSpace K n α N ρ) :
    ‖toL2Ball u‖ ≤ ‖u‖ := by
  have h0 : toL2Ball u = (embedRaw u).ofLp.1 := rfl
  have h1 : ‖toL2Ball u‖ ^ 2 ≤ ‖embedRaw u‖ ^ 2 := by
    rw [h0, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(embedRaw u).ofLp.1‖ ^ 2 ≤
      ‖(embedRaw u).ofLp.1‖ ^ 2 + ‖(embedRaw u).ofLp.2‖ ^ 2
    linarith [sq_nonneg ‖(embedRaw u).ofLp.2‖]
  have h2 : ‖embedRaw u‖ ^ 2 = ‖u‖ ^ 2 := by rw [embedRaw_norm_sq, norm_sq_def]
  nlinarith [norm_nonneg (toL2Ball u), norm_nonneg u]

/-- Continuous linear restriction map $H^\alpha_{B_N(K^n), \rho} \to_L L^2(B_N(K^n))$. -/
noncomputable def toL2BallCLM :
    FractionalSobolevSpace K n α N ρ →L[ℝ]
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) :=
  (toL2Ball (K := K)).mkContinuous 1 fun u ↦ by simpa using norm_toL2Ball_le u

@[simp] theorem toL2BallCLM_apply (u : FractionalSobolevSpace K n α N ρ) :
    toL2BallCLM u = toL2Ball u := by
  simp [toL2BallCLM]

/-- Dominance of the off-complement Gagliardo energy by the squared fractional Sobolev norm. -/
theorem gagliardoEnergy_rep_le_norm_sq (u : FractionalSobolevSpace K n α N ρ) :
    gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_def, sobolevNormSq_def]
  have h1 : 0 ≤ ∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n) :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∫ x in (localClosedBall K n N)ᶜ, |ρ x| * rep u x ^ 2
      ∂(localVecAddHaar K n) :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (abs_nonneg _) (sq_nonneg _))
  linarith

/-- Interior Gagliardo energy bound on $B_N(K^n) \times B_N(K^n)$:
$$\iint_{B_N(K^n) \times B_N(K^n)}
  \frac{\lvert u(x) - u(y) \rvert^2}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dx\, dy
  \le \lVert u \rVert_{H^\alpha_{B_N(K^n), \rho}}^2.$$ -/
theorem interior_gagliardoEnergy_rep_le_norm_sq (u : FractionalSobolevSpace K n α N ρ) :
    ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
      (rep u p.1 - rep u p.2) ^ 2 /
        (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
      ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) ≤ ‖u‖ ^ 2 := by
  set Ω := localClosedBall K n N
  set μ2 := (localVecAddHaar K n).prod (localVecAddHaar K n)
  have hint : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (rep u p.1 - rep u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (offComplDomain n Ω) μ2 := by
    refine (rep_mem u).memLp_offCompl.integrable_sq.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [div_pow, sq_rpow_half_eq (localSupNorm_nonneg _)]
  have hmono : ∫ p in Ω ×ˢ Ω,
      (rep u p.1 - rep u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) ∂μ2 ≤
      gagliardoEnergy K n α Ω (rep u) (rep u) := by
    rw [gagliardoEnergy_def]
    have hcongr : ∫ p in offComplDomain n Ω,
        (rep u p.1 - rep u p.2) * (rep u p.1 - rep u p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) ∂μ2 =
        ∫ p in offComplDomain n Ω,
          (rep u p.1 - rep u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) ∂μ2 := by
      congr 1 with p; rw [sq]
    rw [hcongr]
    exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun _ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (localSupNorm_nonneg _) _))
      (Filter.Eventually.of_forall fun _ hp ↦ prod_subset_offComplDomain_left hp)
  exact hmono.trans (gagliardoEnergy_rep_le_norm_sq u)

/-- Isometric linear embedding $H^\alpha_{B_N(K^n), \rho} \hookrightarrow_{\mathrm{li}}
L^2(B_N) \times_2 (L^2(B_N^c) \times_2 L^2((K^n \times K^n) \setminus (B_N^c \times B_N^c)))$. -/
noncomputable def embedIsometry :
    FractionalSobolevSpace K n α N ρ →ₗᵢ[ℝ] AmbientHilbert K n N where
  toFun := embedRaw
  map_add' := embedRaw_add
  map_smul' := embedRaw_smul
  norm_map' u := by
    change ‖embedRaw u‖ = ‖u‖
    have hsq : ‖embedRaw u‖ ^ 2 = ‖u‖ ^ 2 := by rw [embedRaw_norm_sq, norm_sq_def]
    nlinarith [norm_nonneg (embedRaw u), norm_nonneg u]

/-- **Completeness of the fractional Sobolev space:** $H^\alpha_{B_N(K^n), \rho}$ is a complete
real Hilbert space for all $n \in \mathbb{N}$, $\alpha \in \mathbb{R}$, $N \in \mathbb{Z}$, and
$\rho : K^n \to \mathbb{R}$. -/
instance instCompleteSpace : CompleteSpace (FractionalSobolevSpace K n α N ρ) := by
  rw [completeSpace_iff_isComplete_range embedIsometry.isometry.isUniformInducing]
  refine IsClosed.isComplete (isSeqClosed_iff_isClosed.mp fun u y hu hy ↦ ?_)
  choose f hf using hu
  have hu_eq : u = fun k ↦ embedIsometry (f k) := funext fun k ↦ (hf k).symm
  rw [hu_eq] at hy
  set μ := localVecAddHaar K n
  set Ω := localClosedBall K n N
  have hΩ_meas : MeasurableSet Ω := measurableSet_localClosedBall n N
  have hy1_tend : Tendsto (fun k ↦ (embedIsometry (f k)).ofLp.1) atTop (𝓝 y.ofLp.1) :=
    ((@WithLp.continuous_fst 2 _ _).tendsto y).comp hy
  have hy23_tend : Tendsto (fun k ↦ (embedIsometry (f k)).ofLp.2) atTop (𝓝 y.ofLp.2) :=
    ((@WithLp.continuous_snd 2 _ _).tendsto y).comp hy
  have hy2_tend : Tendsto (fun k ↦ (embedIsometry (f k)).ofLp.2.ofLp.1) atTop
      (𝓝 y.ofLp.2.ofLp.1) :=
    ((@WithLp.continuous_fst 2 _ _).tendsto y.ofLp.2).comp hy23_tend
  have hy3_tend : Tendsto (fun k ↦ (embedIsometry (f k)).ofLp.2.ofLp.2) atTop
      (𝓝 y.ofLp.2.ofLp.2) :=
    ((@WithLp.continuous_snd 2 _ _).tendsto y.ofLp.2).comp hy23_tend
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hy1_tend).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hy2_tend.comp hφ₁_mono.tendsto_atTop))
      |>.exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃_mono, hφ₃_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (hy3_tend.comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop))
      |>.exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  let uM : ℕ → (Fin n → K) → ℝ := fun k ↦
    (rep_mem (f (ψ k))).aestronglyMeasurable.mk (rep (f (ψ k)))
  have huM_meas : ∀ k, Measurable (uM k) := fun k ↦
    (rep_mem (f (ψ k))).aestronglyMeasurable.measurable_mk
  have huM_ae : ∀ k, uM k =ᵐ[μ] rep (f (ψ k)) := fun k ↦
    (rep_mem (f (ψ k))).aestronglyMeasurable.ae_eq_mk.symm
  let g₁ : (Fin n → K) → ℝ := (Lp.memLp y.ofLp.1).aestronglyMeasurable.mk y.ofLp.1
  have hg₁_meas : Measurable g₁ := (Lp.memLp y.ofLp.1).aestronglyMeasurable.measurable_mk
  have hg₁_ae : g₁ =ᵐ[μ.restrict Ω] y.ofLp.1 :=
    (Lp.memLp y.ofLp.1).aestronglyMeasurable.ae_eq_mk.symm
  let g₂ : (Fin n → K) → ℝ := (Lp.memLp y.ofLp.2.ofLp.1).aestronglyMeasurable.mk y.ofLp.2.ofLp.1
  have hg₂_ae : g₂ =ᵐ[μ.restrict Ωᶜ] y.ofLp.2.ofLp.1 :=
    (Lp.memLp y.ofLp.2.ofLp.1).aestronglyMeasurable.ae_eq_mk.symm
  let g₃ : (Fin n → K) × (Fin n → K) → ℝ :=
    (Lp.memLp y.ofLp.2.ofLp.2).aestronglyMeasurable.mk y.ofLp.2.ofLp.2
  have hg₃_meas : Measurable g₃ := (Lp.memLp y.ofLp.2.ofLp.2).aestronglyMeasurable.measurable_mk
  have hg₃_ae : g₃ =ᵐ[(μ.prod μ).restrict (offComplDomain n Ω)] y.ofLp.2.ofLp.2 :=
    (Lp.memLp y.ofLp.2.ofLp.2).aestronglyMeasurable.ae_eq_mk.symm
  have h_lim_Ω : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun k ↦ uM k x) atTop (𝓝 (g₁ x)) := by
    have hsub : ∀ᵐ x ∂(μ.restrict Ω), Tendsto
        (fun k ↦ ((embedIsometry (f (ψ k))).ofLp.1 : (Fin n → K) → ℝ) x) atTop
        (𝓝 ((y.ofLp.1 : (Fin n → K) → ℝ) x)) := by
      filter_upwards [hφ₁_ae] with x hx
      exact hx.comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
    have hae_rep : ∀ k, ((embedIsometry (f (ψ k))).ofLp.1 : (Fin n → K) → ℝ) =ᵐ[μ.restrict Ω]
        uM k := fun k ↦
      (MemLp.coeFn_toLp (rep_mem (f (ψ k))).memLp_ball).trans (ae_restrict_of_ae (huM_ae k).symm)
    filter_upwards [hsub, hg₁_ae, ae_all_iff.mpr hae_rep] with x hx1 hx2 hx3
    rw [hx2]; exact hx1.congr fun k ↦ hx3 k
  have h_lim_wt : ∀ᵐ x ∂(μ.restrict Ωᶜ),
      Tendsto (fun k ↦ Real.sqrt |ρ x| * uM k x) atTop (𝓝 (g₂ x)) := by
    have hsub : ∀ᵐ x ∂(μ.restrict Ωᶜ), Tendsto
        (fun k ↦ ((embedIsometry (f (ψ k))).ofLp.2.ofLp.1 : (Fin n → K) → ℝ) x) atTop
        (𝓝 ((y.ofLp.2.ofLp.1 : (Fin n → K) → ℝ) x)) := by
      filter_upwards [hφ₂_ae] with x hx
      exact hx.comp hφ₃_mono.tendsto_atTop
    have hae_rep : ∀ k, ((embedIsometry (f (ψ k))).ofLp.2.ofLp.1 : (Fin n → K) → ℝ) =ᵐ[
        μ.restrict Ωᶜ] (fun x ↦ Real.sqrt |ρ x| * uM k x) := fun k ↦
      (MemLp.coeFn_toLp (rep_mem (f (ψ k))).memLp_compl).trans
        ((ae_restrict_of_ae (huM_ae k).symm).mono fun x hx ↦ by dsimp only; rw [hx])
    filter_upwards [hsub, hg₂_ae, ae_all_iff.mpr hae_rep] with x hx1 hx2 hx3
    rw [hx2]; exact hx1.congr fun k ↦ hx3 k
  have h_lim_off : ∀ᵐ p ∂((μ.prod μ).restrict (offComplDomain n Ω)),
      Tendsto (fun k ↦ (uM k p.1 - uM k p.2) /
        (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) atTop (𝓝 (g₃ p)) := by
    have hae_rep : ∀ k, ((embedIsometry (f (ψ k))).ofLp.2.ofLp.2 :
        (Fin n → K) × (Fin n → K) → ℝ) =ᵐ[(μ.prod μ).restrict (offComplDomain n Ω)]
        (fun p ↦ (uM k p.1 - uM k p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) := fun k ↦
      (MemLp.coeFn_toLp (rep_mem (f (ψ k))).memLp_offCompl).trans
        (ae_restrict_of_ae (gagliardoIntegrand_ae_eq (α := α) (huM_ae k).symm))
    filter_upwards [hφ₃_ae, hg₃_ae, ae_all_iff.mpr hae_rep] with p hp1 hp2 hp3
    rw [hp2]; exact hp1.congr fun k ↦ hp3 k
  have h_lim_cross : ∀ᵐ p ∂((μ.restrict Ω).prod (μ.restrict Ωᶜ)),
      Tendsto (fun k ↦ (uM k p.1 - uM k p.2) /
        (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) atTop (𝓝 (g₃ p)) := by
    rw [Measure.prod_restrict Ω Ωᶜ]
    exact ae_restrict_of_ae_restrict_of_subset prod_subset_offComplDomain_left h_lim_off
  have hmeas_tend : MeasurableSet {p : (Fin n → K) × (Fin n → K) |
      Tendsto (fun k ↦ (uM k p.1 - uM k p.2) /
        (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) atTop (𝓝 (g₃ p))} := by
    have hset : {p : (Fin n → K) × (Fin n → K) |
        Tendsto (fun k ↦ (uM k p.1 - uM k p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) atTop (𝓝 (g₃ p))} =
        {p : (Fin n → K) × (Fin n → K) |
          Tendsto (fun k ↦ (uM k p.1 - uM k p.2) /
            (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2) - g₃ p) atTop (𝓝 0)} := by
      ext p
      exact ⟨fun h ↦ by simpa using h.sub (tendsto_const_nhds (x := g₃ p)),
        fun h ↦ by simpa using h.add (tendsto_const_nhds (x := g₃ p))⟩
    rw [hset]
    refine measurableSet_tendsto (𝓝 (0 : ℝ)) fun k ↦ ?_
    exact ((((huM_meas k).comp measurable_fst).sub ((huM_meas k).comp measurable_snd)).div
      (((continuous_localSupNorm n).comp
        (continuous_fst.sub continuous_snd)).measurable.pow_const _)).sub hg₃_meas
  have h_fubini := (Measure.ae_prod_iff_ae_ae hmeas_tend).mp h_lim_cross
  have hne : NeBot (ae (μ.restrict Ω)) := ae_neBot.mpr restrict_localClosedBall_ne_zero
  obtain ⟨x₀, hx₀_Ω, hx₀_lim, hx₀_cross⟩ :=
    ((ae_restrict_mem hΩ_meas).and (h_lim_Ω.and h_fubini)).exists
  classical
  let w : (Fin n → K) → ℝ := fun z ↦
    if z ∈ Ω then g₁ z
    else g₁ x₀ - (localSupNorm K n (x₀ - z)) ^ (((n : ℝ) + α) / 2) * g₃ (x₀, z)
  have hw_meas : Measurable w := by
    refine Measurable.ite hΩ_meas hg₁_meas ?_
    exact measurable_const.sub
      ((((continuous_localSupNorm n).comp
        (continuous_const.sub continuous_id)).measurable.pow_const _).mul
        (hg₃_meas.comp (measurable_const.prodMk measurable_id)))
  have hw_eq_g₁ : w =ᵐ[μ.restrict Ω] g₁ := by
    filter_upwards [ae_restrict_mem hΩ_meas] with z hz; simp [w, hz]
  have hw_lim_Ω : ∀ᵐ z ∂(μ.restrict Ω), Tendsto (fun k ↦ uM k z) atTop (𝓝 (w z)) := by
    filter_upwards [h_lim_Ω, hw_eq_g₁] with z hz hzg; rwa [hzg]
  have hw_lim_Ωc : ∀ᵐ z ∂(μ.restrict Ωᶜ), Tendsto (fun k ↦ uM k z) atTop (𝓝 (w z)) := by
    filter_upwards [ae_restrict_mem hΩ_meas.compl, hx₀_cross] with z hz_compl hz
    have hz_not : z ∉ Ω := hz_compl
    simp only [w, hz_not, ↓reduceIte]
    have hden_pos : 0 < (localSupNorm K n (x₀ - z)) ^ (((n : ℝ) + α) / 2) :=
      Real.rpow_pos_of_pos (localSupNorm_pos_iff.mpr fun (h0 : x₀ - z = 0) ↦
        hz_not (sub_eq_zero.mp h0 ▸ hx₀_Ω)) _
    refine (hx₀_lim.sub (hz.const_mul _)).congr fun k ↦ ?_
    rw [mul_div_cancel₀ _ hden_pos.ne']; ring
  have hw_lim : ∀ᵐ z ∂μ, Tendsto (fun k ↦ uM k z) atTop (𝓝 (w z)) := by
    rw [ae_restrict_iff' hΩ_meas] at hw_lim_Ω
    rw [ae_restrict_iff' hΩ_meas.compl] at hw_lim_Ωc
    filter_upwards [hw_lim_Ω, hw_lim_Ωc] with z hz1 hz2
    exact if hz : z ∈ Ω then hz1 hz else hz2 hz
  have hw1_ae : w =ᵐ[μ.restrict Ω] y.ofLp.1 := hw_eq_g₁.trans hg₁_ae
  have hw2_ae : (fun z ↦ Real.sqrt |ρ z| * w z) =ᵐ[μ.restrict Ωᶜ] y.ofLp.2.ofLp.1 := by
    refine (?_ : (fun z ↦ Real.sqrt |ρ z| * w z) =ᵐ[μ.restrict Ωᶜ] g₂).trans hg₂_ae
    filter_upwards [hw_lim_Ωc, h_lim_wt] with z hz1 hz2
    exact tendsto_nhds_unique (hz1.const_mul _) hz2
  have hw3_ae : (fun p : (Fin n → K) × (Fin n → K) ↦
      (w p.1 - w p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) =ᵐ[
      (μ.prod μ).restrict (offComplDomain n Ω)] y.ofLp.2.ofLp.2 := by
    have hprod_lim : ∀ᵐ p ∂((μ.prod μ).restrict (offComplDomain n Ω)),
        Tendsto (fun k ↦ (uM k p.1 - uM k p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) atTop
          (𝓝 ((w p.1 - w p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2))) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw_lim,
        Measure.quasiMeasurePreserving_snd.ae hw_lim] with p hp1 hp2
      exact (hp1.sub hp2).div_const _
    refine (?_ : _ =ᵐ[(μ.prod μ).restrict (offComplDomain n Ω)] g₃).trans hg₃_ae
    filter_upwards [hprod_lim, h_lim_off] with p hp1 hp2
    exact tendsto_nhds_unique hp1 hp2
  have hw : MemFractionalSobolev K n α N ρ w :=
    ⟨hw_meas.aestronglyMeasurable,
      (Lp.memLp y.ofLp.1).ae_eq hw1_ae.symm,
      (Lp.memLp y.ofLp.2.ofLp.1).ae_eq hw2_ae.symm,
      (Lp.memLp y.ofLp.2.ofLp.2).ae_eq hw3_ae.symm⟩
  refine ⟨mk w hw, ?_⟩
  change embedRaw (mk w hw) = y
  have hrep := coe_mk_ae_eq hw
  refine ambientHilbert_ext (Lp.ext ?_) (Lp.ext ?_) (Lp.ext ?_)
  · exact (MemLp.coeFn_toLp (rep_mem (mk w hw)).memLp_ball).trans
      (EventuallyEq.trans (ae_restrict_of_ae hrep) hw1_ae)
  · have hrep_wt : (fun z ↦ Real.sqrt |ρ z| * rep (mk w hw) z) =ᵐ[μ.restrict Ωᶜ]
        (fun z ↦ Real.sqrt |ρ z| * w z) :=
      (ae_restrict_of_ae hrep).mono fun z hz ↦ by dsimp only; rw [hz]
    exact (MemLp.coeFn_toLp (rep_mem (mk w hw)).memLp_compl).trans (hrep_wt.trans hw2_ae)
  · exact (MemLp.coeFn_toLp (rep_mem (mk w hw)).memLp_offCompl).trans
      (EventuallyEq.trans (ae_restrict_of_ae (gagliardoIntegrand_ae_eq (α := α) hrep)) hw3_ae)

end FractionalSobolevSpace

end HilbertStructure

end Papers.arxiv_2508_20548
