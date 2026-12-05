module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the transpositional
   relation for nonholonomic systems", arXiv:2506.15729 (v1), https://arxiv.org/abs/2506.15729.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15729.VariationalPrinciples
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2506.15729v1`)

This module constructs explicit, non-degenerate finite-dimensional counterexamples demonstrating the
mathematical falsity of seven typographical/index errors in the compiled source
`transp3arxive.tex` (`arXiv:2506.15729v1`), as catalogued in
`README.md#formalization-notes`:

1. `errata_item1_eqllibre2_counterexample`: `\label{eqllibre2}` (`transp3arxive.tex:512`)
   includes an extraneous `W_{j,i}` factor in the multiplier-derivative sum on the right-hand side.
2. `errata_item2_transpruleexpl_counterexample`: `\label{transpruleexpl}`
   (`transp3arxive.tex:375-376`) writes `\partial \alpha_\nu / \partial q_{m+\nu}` instead of
   `\partial \alpha_\nu / \partial q_{m+\mu}` inside the `\mu`-summation.
3. `errata_item3_remark1_free_index_counterexample`: Remark 1 (`transp3arxive.tex:458`) writes a
   free index `\delta q_j` instead of the summation index `\delta q_i`.
4. `errata_item4_gamma_index_counterexample`: `\label{gamma}` (`transp3arxive.tex:915`) writes
   `\eta_r` instead of `\eta_\mu` inside the `\mu`-summation.
5. `errata_item5_explicit_linear_B_counterexample`: condition `(B)` at `transp3arxive.tex:927`
   omits the generalized velocity factor `\dot q_r` in the coordinate-variation sum.
6. `errata_item6_quadratic_upper_limit_counterexample`: `transp3arxive.tex:1369` writes the upper
   summation limit `\sum_{\mu=1}^\nu` instead of `\sum_{\mu=1}^\kappa`.
7. `errata_item7_zero2noq_index_counterexample`: `\label{zero2noq}` (`transp3arxive.tex:1430`)
   writes `\partial g_\nu / \partial \dot q` instead of `\partial g_\mu / \partial \dot q` inside
   the `\mu`-summation.
-/

@[expose] public section

namespace Papers.arxiv_2506_15729

/-! ### Item 1: Extraneous `W_{j,i}` Factor in `\label{eqllibre2}` (`transp3arxive.tex:512`) -/

/-- Counterexample to the literal printed right-hand side of `\label{eqllibre2}`
(`transp3arxive.tex:512`): for `n = 2`, `κ = 1`, `L(t, q, v) = q_0 + (v_0^2 + v_1^2)/2`,
`g_0(t, q, v) = v_0`, `W = 0`, `q(t) = 0`, and `λ_0(t) = t`, all hypotheses of Llibre's reduction
hold (`rank B = 1 < 2`, `𝒟_i g_0 - ∑_j W_{j,i} (∂g_0/∂v_j) = 0`, `modifiedVakonomicLHS = 0`), yet
the true right-hand side `-∑_ν λ'_ν (∂g_ν/∂v_0) = -1` differs from the paper's printed
`-∑_j ∑_ν W_{j,0} λ'_ν (∂g_ν/∂v_j) = 0`. -/
theorem errata_item1_eqllibre2_counterexample :
    ∃ (L : StateFunc 2) (g : Fin 1 → StateFunc 2) (lam : ℝ → Fin 1 → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ → ConfigSpace 2),
      IsRegularConstraintSystem g 0 (q 0) (deriv q 0) ∧
      (∀ ν i, lagrangianDeriv (g ν) q 0 i -
        ∑ j : Fin 2, W j i * velDeriv (g ν) 0 (q 0) (deriv q 0) j = 0) ∧
      (∀ i : Fin 2, modifiedVakonomicLHS L g lam W q 0 i = 0) ∧
      (-∑ ν : Fin 1, deriv (fun s ↦ lam s ν) 0 * velDeriv (g ν) 0 (q 0) (deriv q 0) 0) ≠
        -∑ j : Fin 2, ∑ ν : Fin 1,
          W j 0 * deriv (fun s ↦ lam s ν) 0 * velDeriv (g ν) 0 (q 0) (deriv q 0) j := by
  let L : StateFunc 2 := fun _ p ↦ p.1 0 + (p.2 0 ^ 2 + p.2 1 ^ 2) * (1 / 2 : ℝ)
  let g : Fin 1 → StateFunc 2 := fun _ _ p ↦ p.2 0
  let lam : ℝ → Fin 1 → ℝ := fun s _ ↦ s
  let W : Matrix (Fin 2) (Fin 2) ℝ := 0
  let q : ℝ → ConfigSpace 2 := fun _ ↦ 0
  have hdq : deriv q = 0 := by
    ext s i
    simp [q]
  have hvel_g : ∀ (s : ℝ) (x u : ConfigSpace 2) (i : Fin 2),
      velDeriv (g 0) s x u i = if i = 0 then 1 else 0 :=
    fun s x u i ↦ velDeriv_proj 0 i s x u
  have hcoord_g : ∀ (s : ℝ) (x u : ConfigSpace 2) (i : Fin 2),
      coordDeriv (g 0) s x u i = 0 :=
    fun s x u i ↦ coordDeriv_proj_vel 0 i s x u
  have hreg : IsRegularConstraintSystem g 0 (q 0) (deriv q 0) := by
    refine ⟨by omega, ?_⟩
    let B0 : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0
    have hB : velJacobian g 0 (q 0) (deriv q 0) = B0 := by
      ext ν j
      fin_cases ν
      simp [B0, velJacobian_apply, hvel_g]
    rw [hB]
    refine le_antisymm (Matrix.rank_le_card_height B0) ?_
    have hcol0 : B0.col 0 = fun _ ↦ 1 := by
      ext ν
      simp [B0]
    have hli : LinearIndependent ℝ (fun _ : Unit ↦ B0.col 0) := by
      rw [hcol0, linearIndependent_unique_iff]
      intro h
      have h0 := congrFun h 0
      norm_num at h0
    have hrank_ge := finrank_span_eq_card hli
    rw [Fintype.card_unit] at hrank_ge
    calc
      1 = Module.finrank ℝ (Submodule.span ℝ (Set.range fun _ : Unit ↦ B0.col 0)) := hrank_ge.symm
      _ ≤ B0.rank := by
          rw [Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_mono ?_)
          rintro _ ⟨_, rfl⟩
          exact ⟨0, rfl⟩
  have hLlibre : ∀ ν i, lagrangianDeriv (g ν) q 0 i -
      ∑ j : Fin 2, W j i * velDeriv (g ν) 0 (q 0) (deriv q 0) j = 0 := by
    intro ν i
    fin_cases ν
    simp [W, lagrangianDeriv_def, hvel_g, hcoord_g]
  have hvel_L : ∀ (s : ℝ) (x u : ConfigSpace 2) (i : Fin 2),
      velDeriv L s x u i = u i := by
    intro s x u i
    let p0 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hfun : (fun w : ConfigSpace 2 ↦ L s (x, w)) =
        fun w ↦ x 0 + (p0 w * p0 w + p1 w * p1 w) * (1 / 2 : ℝ) := by
      ext w
      simp [L, p0, p1, sq]
    have hd0 : HasFDerivAt (fun w : ConfigSpace 2 ↦ p0 w * p0 w) ((2 * p0 u) • p0) u := by
      have h := (p0.hasFDerivAt (x := u)).fun_mul (p0.hasFDerivAt (x := u))
      convert h using 1
      ext z
      simp [two_mul]
      ring
    have hd1 : HasFDerivAt (fun w : ConfigSpace 2 ↦ p1 w * p1 w) ((2 * p1 u) • p1) u := by
      have h := (p1.hasFDerivAt (x := u)).fun_mul (p1.hasFDerivAt (x := u))
      convert h using 1
      ext z
      simp [two_mul]
      ring
    have hd : HasFDerivAt
        (fun w : ConfigSpace 2 ↦ x 0 + (p0 w * p0 w + p1 w * p1 w) * (1 / 2 : ℝ))
        ((1 / 2 : ℝ) • ((2 * p0 u) • p0 + (2 * p1 u) • p1)) u :=
      ((hd0.add hd1).mul_const (1 / 2 : ℝ)).const_add (x 0)
    rw [velDeriv_def, hfun, hd.fderiv]
    fin_cases i <;> simp [p0, p1]
  have hcoord_L : ∀ (s : ℝ) (x u : ConfigSpace 2) (i : Fin 2),
      coordDeriv L s x u i = if i = 0 then 1 else 0 := by
    intro s x u i
    let p0 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hfun : (fun y : ConfigSpace 2 ↦ L s (y, u)) =
        fun y ↦ p0 y + (u 0 ^ 2 + u 1 ^ 2) * (1 / 2 : ℝ) := rfl
    have hd : HasFDerivAt
        (fun y : ConfigSpace 2 ↦ p0 y + (u 0 ^ 2 + u 1 ^ 2) * (1 / 2 : ℝ)) p0 x :=
      p0.hasFDerivAt.add_const ((u 0 ^ 2 + u 1 ^ 2) * (1 / 2 : ℝ))
    rw [coordDeriv_def, hfun, hd.fderiv]
    fin_cases i <;> simp [p0]
  have hModLHS : ∀ i : Fin 2, modifiedVakonomicLHS L g lam W q 0 i = 0 := by
    intro i
    have hMomL : ∀ j, DifferentiableAt ℝ (fun s ↦ velDeriv L s (q s) (deriv q s) j) 0 := by
      intro j
      simp only [hvel_L, hdq, Pi.zero_apply]
      exact differentiableAt_const (0 : ℝ)
    have hMomG : ∀ ν j, DifferentiableAt ℝ (fun s ↦ velDeriv (g ν) s (q s) (deriv q s) j) 0 := by
      intro ν j
      fin_cases ν
      have heq : (fun s ↦ velDeriv (g 0) s (q s) (deriv q s) j) =
          fun _ ↦ if j = 0 then (1 : ℝ) else 0 := by
        ext s
        exact hvel_g s (q s) (deriv q s) j
      rw [heq]
      exact differentiableAt_const (if j = 0 then (1 : ℝ) else 0)
    have hLq : DifferentiableAt ℝ (fun x ↦ L 0 (x, deriv q 0)) (q 0) := by
      let p0 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
      exact p0.differentiableAt.add_const ((deriv q 0 0 ^ 2 + deriv q 0 1 ^ 2) * (1 / 2 : ℝ))
    have hgq : ∀ ν, DifferentiableAt ℝ (fun x ↦ g ν 0 (x, deriv q 0)) (q 0) := by
      intro ν
      exact differentiableAt_const (deriv q 0 0)
    have hLv : ∀ᶠ s in nhds (0 : ℝ),
        DifferentiableAt ℝ (fun u ↦ L s (q s, u)) (deriv q s) := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      let p0 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
      let p1 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hsub : DifferentiableAt ℝ
          (fun u : ConfigSpace 2 ↦ (p0 u ^ 2 + p1 u ^ 2) * (1 / 2 : ℝ)) (deriv q s) :=
        ((p0.differentiableAt.pow 2).add (p1.differentiableAt.pow 2)).mul_const (1 / 2 : ℝ)
      exact hsub.const_add (q s 0)
    have hgv : ∀ ν, ∀ᶠ s in nhds (0 : ℝ),
        DifferentiableAt ℝ (fun u ↦ g ν s (q s, u)) (deriv q s) := by
      intro ν
      refine Filter.Eventually.of_forall fun s ↦ ?_
      exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have hlam : ∀ ν, DifferentiableAt ℝ (fun s ↦ lam s ν) 0 := fun _ ↦ differentiableAt_id
    rw [modified_vakonomic_reduction hLq hgq hLv hgv hMomL hMomG hlam hLlibre i]
    have hDL : lagrangianDeriv L q 0 i = if i = 0 then -1 else 0 := by
      rw [lagrangianDeriv_def]
      have h0 : deriv (fun s ↦ velDeriv L s (q s) (deriv q s) i) 0 = 0 := by
        simp only [hvel_L, hdq, Pi.zero_apply, deriv_const]
      rw [h0, hcoord_L]
      split_ifs <;> ring
    have hdlam : deriv (fun s : ℝ ↦ lam s 0) 0 = 1 := deriv_id 0
    rw [hDL]
    fin_cases i <;> simp [W, hvel_g, hdlam]
  refine ⟨L, g, lam, W, q, hreg, hLlibre, hModLHS, ?_⟩
  have hdlam : deriv (fun s : ℝ ↦ lam s 0) 0 = 1 := deriv_id 0
  simp [W, hvel_g, hdlam]

/-! ### Item 2: Index `m + ν` vs `m + μ` in `\label{transpruleexpl}`
(`transp3arxive.tex:375-376`) -/

/-- Counterexample to the literal printed final sum of `\label{transpruleexpl}`
(`transp3arxive.tex:375-376`): for `m = 1`, `κ = 2`, `α_0(t, q, v_0) = q_2`, `α_1(t, q, v_0) = 0`,
`q(t) = 0`, and `δq(t) = (0, 0, 1)`, the true dependent-coordinate term
`∑_μ (∂α_0 / ∂q_{1+μ}) δq_{1+μ} = 1` differs from the paper's printed
`∑_μ (∂α_0 / ∂q_{1+0}) δq_{1+μ} = 0`. -/
theorem errata_item2_transpruleexpl_counterexample :
    ∃ (α : Fin 2 → ExplicitAlpha 1 2) (q δq : ℝ → ConfigSpace (1 + 2)),
      (∑ μ : Fin 2,
        alphaCoordDeriv (α 0) 0 (q 0) (indepVelProj 1 2 (deriv q 0)) (Fin.natAdd 1 μ) *
          δq 0 (Fin.natAdd 1 μ)) ≠
      (∑ μ : Fin 2,
        alphaCoordDeriv (α 0) 0 (q 0) (indepVelProj 1 2 (deriv q 0)) (Fin.natAdd 1 0) *
          δq 0 (Fin.natAdd 1 μ)) := by
  let α : Fin 2 → ExplicitAlpha 1 2 := fun ν _ p ↦ if ν = 0 then p.1 (Fin.natAdd 1 1) else 0
  let q : ℝ → ConfigSpace (1 + 2) := fun _ ↦ 0
  let δq : ℝ → ConfigSpace (1 + 2) := fun _ ↦ EuclideanSpace.single (Fin.natAdd 1 1) 1
  have hα0 : ∀ μ : Fin 2,
      alphaCoordDeriv (α 0) 0 (q 0) (indepVelProj 1 2 (deriv q 0)) (Fin.natAdd 1 μ) =
        if μ = 1 then 1 else 0 := by
    intro μ
    let p2 : ConfigSpace (1 + 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (1 + 2) ↦ ℝ) (Fin.natAdd 1 1)
    have hfun : (fun x : ConfigSpace (1 + 2) ↦ α 0 0 (x, indepVelProj 1 2 (deriv q 0))) = p2 := by
      ext x
      simp [α, p2]
    change fderiv ℝ (fun x : ConfigSpace (1 + 2) ↦ α 0 0 (x, indepVelProj 1 2 (deriv q 0))) (q 0)
      (EuclideanSpace.single (Fin.natAdd 1 μ) 1) = if μ = 1 then 1 else 0
    rw [hfun, p2.fderiv]
    fin_cases μ <;> simp [p2]
  refine ⟨α, q, δq, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hα0 0, hα0 1]
  simp [δq]

/-! ### Item 3: Free Index `\delta q_j` in Remark 1 (`transp3arxive.tex:458`) -/

/-- Counterexample to the literal displayed integrand in Remark 1 (`transp3arxive.tex:458`):
for `n = 2`, `L(t, q, v) = v_0`, `δq(t) = (t * (1 - t), 0)`, and `δv(t) = (1 - 2 * t, 0)`,
evaluating the printed sum `∑_i (∂L / ∂v_i) (d/dt (δq_j) - δv_i)` at `t = 0` with `j = 1` gives
`-1`, whereas the true sum with `δq_i` gives `0`. -/
theorem errata_item3_remark1_free_index_counterexample :
    ∃ (L : StateFunc 2) (q δq δv : ℝ → ConfigSpace 2) (j : Fin 2),
      δq 0 = 0 ∧ δq 1 = 0 ∧
      (∑ i : Fin 2, velDeriv L 0 (q 0) (deriv q 0) i *
        (deriv (fun s ↦ δq s i) 0 - δv 0 i)) ≠
      (∑ i : Fin 2, velDeriv L 0 (q 0) (deriv q 0) i *
        (deriv (fun s ↦ δq s j) 0 - δv 0 i)) := by
  let L : StateFunc 2 := fun _ p ↦ p.2 0
  let q : ℝ → ConfigSpace 2 := fun _ ↦ 0
  let δq : ℝ → ConfigSpace 2 := fun s ↦ WithLp.toLp 2 ![s * (1 - s), 0]
  let δv : ℝ → ConfigSpace 2 := fun s ↦ WithLp.toLp 2 ![1 - 2 * s, 0]
  have ht0 : δq 0 = 0 := by
    ext i
    fin_cases i <;> simp [δq]
  have ht1 : δq 1 = 0 := by
    ext i
    fin_cases i <;> simp [δq]
  have hvel : ∀ i : Fin 2, velDeriv L 0 (q 0) (deriv q 0) i = if i = 0 then 1 else 0 :=
    fun i ↦ velDeriv_proj 0 i 0 (q 0) (deriv q 0)
  have hd0 : deriv (fun s ↦ δq s 0) 0 = 1 := by
    have hfun : (fun s : ℝ ↦ δq s 0) = fun s ↦ s * (1 - s) := by
      ext s
      simp [δq]
    have hprod : (fun s : ℝ ↦ s * (1 - s)) = id * ((fun _ : ℝ ↦ (1 : ℝ)) - id) := rfl
    rw [hfun, hprod, deriv_mul differentiableAt_id
      ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id)]
    simp
  have hd1 : deriv (fun s ↦ δq s 1) 0 = 0 := by
    have hfun : (fun s : ℝ ↦ δq s 1) = fun _ ↦ 0 := by
      ext s
      simp [δq]
    rw [hfun, deriv_const]
  refine ⟨L, q, δq, δv, 1, ht0, ht1, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp [hvel, hd0, hd1, δv]

/-! ### Item 4: Index `\eta_r` vs `\eta_\mu` in `\label{gamma}` (`transp3arxive.tex:915`) -/

/-- Counterexample to the literal printed formula `\label{gamma}` (`transp3arxive.tex:915`):
for `m = 2`, `κ = 2`, `ξ_{0,1}(q, t) = q_2`, `η_0(q, t) = 1`, and `η_1(q, t) = 0`, at `ν = 0` and
`r = 1` the true sum `∑_μ (∂ξ_{0,1} / ∂q_{2+μ}) η_μ = 1` differs from the paper's printed
`∑_μ (∂ξ_{0,1} / ∂q_{2+μ}) η_r = 0`. -/
theorem errata_item4_gamma_index_counterexample :
    ∃ (ξ : Fin 2 → ℝ → ConfigSpace (2 + 2) → Fin 2 → ℝ)
      (η : Fin 2 → ConfigFunc (2 + 2)) (q : ConfigSpace (2 + 2)),
      (∑ μ : Fin 2,
        configCoordDeriv (fun s x ↦ ξ 0 s x 1) 0 q (Fin.natAdd 2 μ) * η μ 0 q) ≠
      (∑ μ : Fin 2,
        configCoordDeriv (fun s x ↦ ξ 0 s x 1) 0 q (Fin.natAdd 2 μ) * η 1 0 q) := by
  let ξ : Fin 2 → ℝ → ConfigSpace (2 + 2) → Fin 2 → ℝ := fun ν _ x r ↦
    if ν = 0 ∧ r = 1 then x (Fin.natAdd 2 0) else 0
  let η : Fin 2 → ConfigFunc (2 + 2) := fun μ _ _ ↦ if μ = 0 then 1 else 0
  let q : ConfigSpace (2 + 2) := 0
  have hderiv : ∀ μ : Fin 2,
      configCoordDeriv (fun s x ↦ ξ 0 s x 1) 0 q (Fin.natAdd 2 μ) =
        if μ = 0 then 1 else 0 := by
    intro μ
    let p2 : ConfigSpace (2 + 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (2 + 2) ↦ ℝ) (Fin.natAdd 2 0)
    have hfun : (fun x : ConfigSpace (2 + 2) ↦ ξ 0 0 x 1) = p2 := by
      ext x
      simp [ξ, p2]
    rw [configCoordDeriv_def, hfun, p2.fderiv]
    fin_cases μ <;> simp [p2]
  refine ⟨ξ, η, q, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hderiv 0, hderiv 1]
  simp [η]

/-! ### Item 5: Omitted `\dot q_r` Factor in `(B)` (`transp3arxive.tex:927`) -/

/-- Counterexample to the literal printed condition `(B)` at `transp3arxive.tex:927`:
for `m = 1`, `κ = 1`, `ξ_{0,0}(q, t) = q_0`, `η_0(q, t) = 0`, `q = 0`, `v = 0`, `δq = (1, 0)`, and
`δv = (0, 0)`, the true first variation `δ^(v) g_0 = 0` vanishes because `v_0 = 0`, whereas the
paper's formula omitting `v_0` evaluates to `(∂ξ_{0,0} / ∂q_0) δq_0 = 1 ≠ 0`. -/
theorem errata_item5_explicit_linear_B_counterexample :
    ∃ (ξ : Fin 1 → ℝ → ConfigSpace (1 + 1) → Fin 1 → ℝ)
      (η : Fin 1 → ConfigFunc (1 + 1)) (q v δq δv : ConfigSpace (1 + 1)),
      ((∑ i : Fin (1 + 1),
          (∑ r : Fin 1, configCoordDeriv (fun s x ↦ ξ 0 s x r) 0 q i * v (Fin.castAdd 1 r) +
            configCoordDeriv (η 0) 0 q i) * δq i) +
        ∑ r : Fin 1, ξ 0 0 q r * δv (Fin.castAdd 1 r)) ≠
      ((∑ i : Fin (1 + 1),
          (configCoordDeriv (fun s x ↦ ξ 0 s x 0) 0 q i +
            configCoordDeriv (η 0) 0 q i) * δq i) +
        ∑ r : Fin 1, ξ 0 0 q r * δv (Fin.castAdd 1 r)) := by
  let ξ : Fin 1 → ℝ → ConfigSpace (1 + 1) → Fin 1 → ℝ := fun _ _ x _ ↦ x 0
  let η : Fin 1 → ConfigFunc (1 + 1) := fun _ _ _ ↦ 0
  let q : ConfigSpace (1 + 1) := 0
  let v : ConfigSpace (1 + 1) := 0
  let δq : ConfigSpace (1 + 1) := EuclideanSpace.single 0 1
  let δv : ConfigSpace (1 + 1) := 0
  have hdξ : ∀ i : Fin (1 + 1),
      configCoordDeriv (fun s x ↦ ξ 0 s x 0) 0 q i = if i = 0 then 1 else 0 := by
    intro i
    let p0 : ConfigSpace (1 + 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (1 + 1) ↦ ℝ) 0
    have hfun : (fun x : ConfigSpace (1 + 1) ↦ ξ 0 0 x 0) = p0 := rfl
    rw [configCoordDeriv_def, hfun, p0.fderiv]
    fin_cases i <;> simp [p0]
  have hdη : ∀ i : Fin (1 + 1), configCoordDeriv (η 0) 0 q i = 0 := by
    intro i
    simp [configCoordDeriv_def, η]
  refine ⟨ξ, η, q, v, δq, δv, ?_⟩
  simp [hdξ, hdη, v, δq, δv]

/-! ### Item 6: Limit `\sum_{\mu=1}^\nu` vs `\sum_{\mu=1}^\kappa` (`transp3arxive.tex:1369`) -/

/-- Counterexample to the upper summation limit `\sum_{\mu=1}^\nu` at `transp3arxive.tex:1369`:
for `n = 2`, `κ = 2`, `g_0 = v_0^2`, `g_1 = v_1^2`, and `v = (0, 1)`, at `ν = 0` (1-indexed
`\nu = 1`) the truncated sum up to `ν` only spans `ℝ · (2 v_0, 0) = {0}` and cannot equal
`1 · (0, 2 v_1) = (0, 2)`, whereas the full sum over `μ : Fin κ` (`\sum_{\mu=1}^\kappa`) does. -/
theorem errata_item6_quadratic_upper_limit_counterexample :
    ∃ (γ : Fin 2 → ConfigSpace 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (v : ConfigSpace 2) (ρ : Fin 2 → ℝ),
      (∑ μ ∈ Finset.Iic (0 : Fin 2),
        ∑ i : Fin 2, ρ μ * (γ μ v 1 i + γ μ v i 1) * v i) ≠
      (∑ μ : Fin 2,
        ∑ i : Fin 2, ρ μ * (γ μ v 1 i + γ μ v i 1) * v i) := by
  let γ : Fin 2 → ConfigSpace 2 → Matrix (Fin 2) (Fin 2) ℝ := fun μ _ ↦
    Matrix.diagonal fun i : Fin 2 ↦ if i = μ then 1 else 0
  let v : ConfigSpace 2 := WithLp.toLp 2 ![0, 1]
  let ρ : Fin 2 → ℝ := ![0, 1]
  refine ⟨γ, v, ρ, ?_⟩
  have hIic : Finset.Iic (0 : Fin 2) = {0} := by
    ext x
    fin_cases x <;> simp
  rw [hIic, Finset.sum_singleton, Fin.sum_univ_two]
  simp [γ, v, ρ, Matrix.diagonal_apply]
  norm_num

/-! ### Item 7: Index `\partial g_\nu / \partial \dot q` vs `\partial g_\mu / \partial \dot q`
in `\label{zero2noq}` (`transp3arxive.tex:1430`) -/

/-- Counterexample to the literal printed right-hand side of `\label{zero2noq}`
(`transp3arxive.tex:1430`): for `n = 3`, `κ = 2`, `g_0(t, q, v) = v_0`,
`g_1(t, q, v) = t * v_0 + v_1`, and `q(t) = 0`, at `t = 0` and `ν = 1` we have
`d/dt (∂g_1 / ∂v) = (1, 0, 0) = 1 * (∂g_0 / ∂v) + 0 * (∂g_1 / ∂v)`, whereas the paper's printed
sum `∑_μ ϱ_μ (∂g_1 / ∂v) = (ϱ_0 + ϱ_1) (0, 1, 0)` cannot equal `(1, 0, 0)` for any
`ϱ : Fin 2 → ℝ`. -/
theorem errata_item7_zero2noq_index_counterexample :
    ∃ (g : Fin 2 → StateFunc 3) (q : ℝ → ConfigSpace 3),
      IsRegularConstraintSystem g 0 (q 0) (deriv q 0) ∧
      (∃ ϱ : Fin 2 → ℝ, ∀ i : Fin 3,
        deriv (fun s ↦ velDeriv (g 1) s (q s) (deriv q s) i) 0 =
          ∑ μ : Fin 2, ϱ μ * velDeriv (g μ) 0 (q 0) (deriv q 0) i) ∧
      ¬ ∃ ϱ : Fin 2 → ℝ, ∀ i : Fin 3,
        deriv (fun s ↦ velDeriv (g 1) s (q s) (deriv q s) i) 0 =
          ∑ μ : Fin 2, ϱ μ * velDeriv (g 1) 0 (q 0) (deriv q 0) i := by
  let g : Fin 2 → StateFunc 3 := fun ν s p ↦ if ν = 0 then p.2 0 else s * p.2 0 + p.2 1
  let q : ℝ → ConfigSpace 3 := fun _ ↦ 0
  let p0 : ConfigSpace 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : ConfigSpace 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hg0_vel : ∀ (s : ℝ) (x u : ConfigSpace 3) (i : Fin 3),
      velDeriv (g 0) s x u i = if i = 0 then 1 else 0 :=
    fun s x u i ↦ velDeriv_proj 0 i s x u
  have hg1_vel : ∀ (s : ℝ) (x u : ConfigSpace 3) (i : Fin 3),
      velDeriv (g 1) s x u i = if i = 0 then s else if i = 1 then 1 else 0 := by
    intro s x u i
    have hfun : (fun w : ConfigSpace 3 ↦ g 1 s (x, w)) = fun w ↦ s * p0 w + p1 w := rfl
    have hd : HasFDerivAt (fun w : ConfigSpace 3 ↦ s * p0 w + p1 w) (s • p0 + p1) u :=
      (p0.hasFDerivAt.const_mul s).add p1.hasFDerivAt
    rw [velDeriv_def, hfun, hd.fderiv]
    fin_cases i <;> simp [p0, p1]
  have hreg : IsRegularConstraintSystem g 0 (q 0) (deriv q 0) := by
    refine ⟨by omega, ?_⟩
    let B := velJacobian g 0 (q 0) (deriv q 0)
    refine le_antisymm (Matrix.rank_le_card_height B) ?_
    have hli : LinearIndependent ℝ B.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.row_apply, B, velJacobian_apply, hg0_vel, hg1_vel, Fin.isValue,
        ↓reduceIte, one_ne_zero] at h0 h1
      intro ν
      fin_cases ν <;> simp_all
    have hrank_ge := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hrank_ge
    calc
      2 = Module.finrank ℝ (Submodule.span ℝ (Set.range B.row)) := hrank_ge.symm
      _ ≤ B.rank := by
          rw [Matrix.rank_eq_finrank_span_row]
  have hd_g1 : ∀ i : Fin 3,
      deriv (fun s ↦ velDeriv (g 1) s (q s) (deriv q s) i) 0 = if i = 0 then 1 else 0 := by
    intro i
    have heq : (fun s ↦ velDeriv (g 1) s (q s) (deriv q s) i) =
        fun s ↦ if i = 0 then s else if i = 1 then 1 else 0 := by
      ext s
      exact hg1_vel s (q s) (deriv q s) i
    rw [heq]
    fin_cases i <;> simp
  refine ⟨g, q, hreg, ?_, ?_⟩
  · refine ⟨![1, 0], fun i ↦ ?_⟩
    rw [Fin.sum_univ_two, hd_g1 i]
    fin_cases i <;> simp [hg0_vel, hg1_vel]
  · rintro ⟨ϱ, hϱ⟩
    have h0 := hϱ 0
    rw [Fin.sum_univ_two, hd_g1 0] at h0
    simp [hg1_vel] at h0

end Papers.arxiv_2506_15729
