module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17484.Defs
public import Papers.arxiv_2507_17484.ErdosRenyiCLT
public import Papers.arxiv_2507_17484.FreeEnergy
public import Papers.arxiv_2507_17484.PartitionPoly
public import Papers.arxiv_2507_17484.PhaseDiagram
public import Papers.arxiv_2507_17484.PhaseDiagram3pAnalytic
public import Papers.arxiv_2507_17484.YangLee

import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Taylor

/-!
# Central Limit Theorems for Triangle Counts in Floor-Modified ERGMs

This module completes the central limit theorem proof chain of `arXiv:2507.17484v1`
(*A standard CLT for triangles in a class of ERGs*, by Elena Magnanini and Giacomo Passuello),
proved under standard Lean axioms:

1. **Yang–Lee free-energy derivative limits**: `HasComplexRootFreeBall`,
   `tendstoUniformlyOn_iteratedDeriv_modFreeEnergy` (Proposition 4.5),
   `tendsto_six_mul_deriv_modFreeEnergy` and `tendsto_six_mul_deriv_deriv_modFreeEnergy`
   (Corollary 4.4, `\label{cor:convergences}` / `\label{lim_secd}`), `tendsto_deriv_scaledCGF_zero`
   and `tendsto_deriv_deriv_scaledCGF_zero` (Remark 4.6), and
   `tendsto_deriv_deriv_scaledCGF_of_tendsto_zero` (Lemma 4.7).
2. **Two-parameter triangle CLT (Theorem 3.1)**:
   `tendsto_mgf_normFloorTriangleStat`, `tendstoInDistribution_normFloorTriangleStat`, and
   `tendstoInDistribution_normTriangleStat` across the entire analyticity region
   `analyticityRegion` ($\mathcal{U}^{rs}_{\alpha,h} \setminus \{(\alpha_c, h_c)\}$), together with
   the unconditional Erdős–Rényi specialization `tendstoInDistribution_normTriangleStat_of_zero` at
   $\alpha = 0$.
3. **Three-parameter triangle CLT (Theorem 3.2)**:
   `floorTriangle3pRV`, `normFloorTriangleStat3p`, `scaledCGF3p`,
   `tendstoInDistribution_normFloorTriangleStat3p`, `tendstoInDistribution_normTriangleStat3p`, and
   `tendstoInDistribution_normTriangleStat3p_of_mem_diff` on
   $\mathcal{D}^{rs}_{\beta_1,\beta_2,\beta_3} \setminus S$ with repaired variance
   `cltVariance3p q β₁ β₂ β₃ = (1 / 2) * u*² * ∂_{β₂} u*`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory SimpleGraph

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_17484

/-! ### Section 1: Yang–Lee root-freeness condition and partition-polynomial bridges -/

section PartitionBridges

/-- A sequence of complex polynomials `P n` has a complex root-free ball around `z₀ : ℂ` if there
exists `ρ > 0` such that eventually `(P n).eval z ≠ 0` for all `z ∈ Metric.ball z₀ ρ`. -/
def HasComplexRootFreeBall (P : ℕ → Polynomial ℂ) (z₀ : ℂ) : Prop :=
  ∃ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.ball z₀ ρ, (P n).eval z ≠ 0

theorem HasComplexRootFreeBall_def (P : ℕ → Polynomial ℂ) (z₀ : ℂ) :
    HasComplexRootFreeBall P z₀ ↔
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.ball z₀ ρ, (P n).eval z ≠ 0 := by
  rfl

@[simp, grind =]
theorem HasComplexRootFreeBall_iff (P : ℕ → Polynomial ℂ) (z₀ : ℂ) :
    HasComplexRootFreeBall P z₀ ↔
      ∃ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.ball z₀ ρ, (P n).eval z ≠ 0 := by
  rfl

private theorem natCast_div_eq_floor_natCast (a b : ℕ) :
    ((a / b : ℕ) : ℝ) = (⌊(a : ℝ) / (b : ℝ)⌋ : ℝ) := by
  have h : ⌊(a : ℝ) / (b : ℝ)⌋ = ((a / b : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast]; omega
  rw [h, Int.cast_natCast]

/-- Real part of `partitionPoly n h` evaluated at `e^α` equals `modPartitionFun n α h`. -/
theorem eval_partitionPoly_exp_re (n : ℕ) (α h : ℝ) :
    ((partitionPoly n h).eval ((Real.exp α : ℝ) : ℂ)).re = modPartitionFun n α h := by
  rw [eval_partitionPoly_exp, Complex.ofReal_re, modPartitionFun_def]
  refine Finset.sum_congr rfl fun G _ ↦ congrArg Real.exp ?_
  rw [modHamiltonian_def, triangleCount_def, edgeCount_def, natCast_div_eq_floor_natCast]

/-- Scaled log-evaluation of `partitionPoly n h` at `e^α` equals `modFreeEnergy n α h`. -/
theorem one_div_sq_log_eval_partitionPoly_exp (n : ℕ) (α h : ℝ) :
    (1 / (n : ℝ) ^ 2) * Real.log (((partitionPoly n h).eval ((Real.exp α : ℝ) : ℂ)).re) =
      modFreeEnergy n α h := by
  rw [eval_partitionPoly_exp_re, modFreeEnergy_def]

/-- Real part of `partitionPoly3p n H₃ β₁ β₃` evaluated at `e^{β₂}` equals
`modPartitionFun3p n H₃ β₁ β₂ β₃`. -/
theorem eval_partitionPoly3p_exp_re (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    ((partitionPoly3p n H₃ β₁ β₃).eval ((Real.exp β₂ : ℝ) : ℂ)).re =
      modPartitionFun3p n H₃ β₁ β₂ β₃ := by
  rw [eval_partitionPoly3p_exp, Complex.ofReal_re, modPartitionFun3p_def]
  refine Finset.sum_congr rfl fun G _ ↦ congrArg Real.exp ?_
  rw [modHamiltonian3p_eq_counts, triangleCount_def, edgeCount_def,
    natCast_div_eq_floor_natCast, Nat.cast_mul, Nat.cast_ofNat,
    TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin]

/-- Scaled log-evaluation of `partitionPoly3p n H₃ β₁ β₃` at `e^{β₂}` equals
`modFreeEnergy3p n H₃ β₁ β₂ β₃`. -/
theorem one_div_sq_log_eval_partitionPoly3p_exp (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly3p n H₃ β₁ β₃).eval ((Real.exp β₂ : ℝ) : ℂ)).re) =
      modFreeEnergy3p n H₃ β₁ β₂ β₃ := by
  rw [eval_partitionPoly3p_exp_re, modFreeEnergy3p_def]

private theorem maxFloorTriangles_le_one_sixth_sq (n : ℕ) :
    (maxFloorTriangles n : ℝ) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ 2 := by
  rw [maxFloorTriangles_def]
  have h1 : (((n - 1) * (n - 2) / 6 : ℕ) : ℝ) ≤ (((n - 1) * (n - 2) : ℕ) : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast Nat.div_mul_le_self ((n - 1) * (n - 2)) 6
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · have hn2 : 2 ≤ n := by omega
      have hcast : (((n - 1) * (n - 2) : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hn2]; norm_num
      rw [hcast] at h1
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hquad : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 2 := by
        have hring : ((n : ℝ) - 1) * ((n : ℝ) - 2) = (n : ℝ) ^ 2 - 3 * (n : ℝ) + 2 := by ring
        linarith
      linarith

private theorem six_mul_choose_three_div_le_sq (n : ℕ) :
    ((6 * n.choose 3 / n : ℕ) : ℝ) ≤ 1 * (n : ℝ) ^ 2 := by
  rw [one_mul, six_mul_choose_three]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn0)]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · have hn2 : 2 ≤ n := by omega
      have hcast : (((n - 1) * (n - 2) : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hn2]; norm_num
      rw [hcast]
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hring : ((n : ℝ) - 1) * ((n : ℝ) - 2) = (n : ℝ) ^ 2 - 3 * (n : ℝ) + 2 := by ring
      linarith

end PartitionBridges

/-! ### Section 2: Yang–Lee derivative convergence (Corollary 4.4, Prop. 4.5, Remark 4.6,
Lemma 4.7) -/

section YangLeeDerivatives

private theorem neg_two_lt_of_mem_analyticityRegion {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion) : -2 < α := by
  rw [analyticityRegion_def, uniquenessRegion_def, replicaSymmetricDomain_def] at hp
  exact hp.1.1

/-- **Proposition 4.5**: locally uniform convergence of all
`α`-derivatives of `modFreeEnergy n · h` to `variationalFreeEnergy · h` near any
`(α, h) ∈ analyticityRegion` under the Yang–Lee root-freeness condition. -/
theorem tendstoUniformlyOn_iteratedDeriv_modFreeEnergy {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) :
    ∃ η > 0, ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n a ↦ iteratedDeriv k (fun u ↦ modFreeEnergy n u h) a)
        (iteratedDeriv k (fun u ↦ variationalFreeEnergy u h))
        atTop (Set.Icc (α - η) (α + η)) := by
  obtain ⟨ρ, hρ, hroot'⟩ := hroot
  have hα : -2 < α := neg_two_lt_of_mem_analyticityRegion hp
  let δ : ℝ := (α + 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hV : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ 2 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by positivity
  have hdeg : ∀ᶠ n : ℕ in atTop,
      (((partitionPoly n h).natDegree : ℝ)) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ 2 :=
    Eventually.of_forall fun n ↦ by
      rw [natDegree_partitionPoly]; exact maxFloorTriangles_le_one_sixth_sq n
  have hpos : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Set.Ioo (α - δ) (α + δ),
      0 < ((partitionPoly n h).eval (Real.exp a : ℂ)).re ∧
        ((partitionPoly n h).eval (Real.exp a : ℂ)).im = 0 :=
    Eventually.of_forall fun n a _ ↦
      ⟨by rw [eval_partitionPoly_exp_re]; exact modPartitionFun_pos n a h,
        eval_partitionPoly_ofReal_im n h (Real.exp a)⟩
  have hlim : ∀ a ∈ Set.Ioo (α - δ) (α + δ),
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly n h).eval (Real.exp a : ℂ)).re))
        atTop (𝓝 (variationalFreeEnergy a h)) := by
    intro a ha
    have ha2 : -2 < a := by have := ha.1; dsimp [δ] at this; linarith
    have hcongr : (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly n h).eval (Real.exp a : ℂ)).re)) =
        fun n ↦ modFreeEnergy n a h :=
      funext fun n ↦ one_div_sq_log_eval_partitionPoly_exp n a h
    have hfn : (fun u : ℝ ↦ a / 6 * u ^ 3 + h / 2 * u -
        1 / 2 * (u * Real.log u + (1 - u) * Real.log (1 - u))) = scalarObj a h :=
      funext fun u ↦ by simp [scalarObj_def, binaryNegEntropy_def]
    rw [hcongr, variationalFreeEnergy_def, ← hfn]
    exact tendsto_modFreeEnergy a h ha2
  obtain ⟨η, hη, _, _, _, hunif⟩ :=
    yangLee_real_exp hδ hρ hV hdeg hpos hlim hroot'
  refine ⟨η, hη, fun k ↦ (hunif k).congr ?_⟩
  refine Eventually.of_forall fun n a _ ↦ ?_
  dsimp only
  congr 1; funext u; exact one_div_sq_log_eval_partitionPoly_exp n u h

/-- **Corollary 4.4, part 1**:
`6 * ∂_α \hat{f}_{n;α,h} → (uStar α h) ^ 3` on `analyticityRegion`. -/
theorem tendsto_six_mul_deriv_modFreeEnergy {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) :
    Tendsto (fun n ↦ 6 * deriv (fun a ↦ modFreeEnergy n a h) α)
      atTop (𝓝 ((uStar α h) ^ 3)) := by
  obtain ⟨η, hη, hunif⟩ := tendstoUniformlyOn_iteratedDeriv_modFreeEnergy hp hroot
  have hmem_α : α ∈ Set.Icc (α - η) (α + η) := ⟨by linarith, by linarith⟩
  have h1 := (hunif 1).tendsto_at hmem_α
  simp only [iteratedDeriv_one] at h1
  rw [← six_mul_deriv_variationalFreeEnergy hp]
  exact h1.const_mul 6

/-- **Corollary 4.4, part 2**:
`6 * ∂_{αα} \hat{f}_{n;α,h} → cltVariance α h` on `analyticityRegion`. -/
theorem tendsto_six_mul_deriv_deriv_modFreeEnergy {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) :
    Tendsto (fun n ↦ 6 * deriv (deriv (fun a ↦ modFreeEnergy n a h)) α)
      atTop (𝓝 (cltVariance α h)) := by
  obtain ⟨η, hη, hunif⟩ := tendstoUniformlyOn_iteratedDeriv_modFreeEnergy hp hroot
  have hmem_α : α ∈ Set.Icc (α - η) (α + η) := ⟨by linarith, by linarith⟩
  have h2 := (hunif 2).tendsto_at hmem_α
  have h2_eq : ∀ g : ℝ → ℝ, iteratedDeriv 2 g = deriv (deriv g) := fun g ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [h2_eq] at h2
  rw [← six_mul_deriv_deriv_variationalFreeEnergy hp]
  exact h2.const_mul 6

/-- **Remark 4.6**:
`c'_n(0) → (uStar α h) ^ 3` and `c''_n(0) → cltVariance α h`. -/
theorem tendsto_deriv_scaledCGF_zero {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) :
    Tendsto (fun n ↦ deriv (scaledCGF n α h) 0) atTop (𝓝 ((uStar α h) ^ 3)) := by
  simp_rw [deriv_scaledCGF_zero]
  exact tendsto_six_mul_deriv_modFreeEnergy hp hroot

theorem tendsto_deriv_deriv_scaledCGF_zero {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) :
    Tendsto (fun n ↦ deriv (deriv (scaledCGF n α h)) 0) atTop (𝓝 (cltVariance α h)) := by
  simp_rw [deriv_deriv_scaledCGF_zero]
  exact tendsto_six_mul_deriv_deriv_modFreeEnergy hp hroot

/-- **Lemma 4.7**: for any sequence `t n → 0`,
`c''_n(t n) → cltVariance α h` on `analyticityRegion`. -/
theorem tendsto_deriv_deriv_scaledCGF_of_tendsto_zero {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ deriv (deriv (scaledCGF n α h)) (t n))
      atTop (𝓝 (cltVariance α h)) := by
  obtain ⟨ρ, hρ, hroot'⟩ := hroot
  have hα : -2 < α := neg_two_lt_of_mem_analyticityRegion hp
  let δ : ℝ := (α + 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hV : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ 2 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by positivity
  have hdeg : ∀ᶠ n : ℕ in atTop,
      (((partitionPoly n h).natDegree : ℝ)) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ 2 :=
    Eventually.of_forall fun n ↦ by
      rw [natDegree_partitionPoly]; exact maxFloorTriangles_le_one_sixth_sq n
  have hpos : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Set.Ioo (α - δ) (α + δ),
      0 < ((partitionPoly n h).eval (Real.exp a : ℂ)).re ∧
        ((partitionPoly n h).eval (Real.exp a : ℂ)).im = 0 :=
    Eventually.of_forall fun n a _ ↦
      ⟨by rw [eval_partitionPoly_exp_re]; exact modPartitionFun_pos n a h,
        eval_partitionPoly_ofReal_im n h (Real.exp a)⟩
  have hlim : ∀ a ∈ Set.Ioo (α - δ) (α + δ),
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly n h).eval (Real.exp a : ℂ)).re))
        atTop (𝓝 (variationalFreeEnergy a h)) := by
    intro a ha
    have ha2 : -2 < a := by have := ha.1; dsimp [δ] at this; linarith
    have hcongr : (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly n h).eval (Real.exp a : ℂ)).re)) =
        fun n ↦ modFreeEnergy n a h :=
      funext fun n ↦ one_div_sq_log_eval_partitionPoly_exp n a h
    have hfn : (fun u : ℝ ↦ a / 6 * u ^ 3 + h / 2 * u -
        1 / 2 * (u * Real.log u + (1 - u) * Real.log (1 - u))) = scalarObj a h :=
      funext fun u ↦ by simp [scalarObj_def, binaryNegEntropy_def]
    rw [hcongr, variationalFreeEnergy_def, ← hfn]
    exact tendsto_modFreeEnergy a h ha2
  have h2 :=
    (yangLee_real_exp_secondDeriv_tendsto hδ hρ hV hdeg hpos hlim hroot' ht).const_mul 6
  rw [six_mul_deriv_deriv_variationalFreeEnergy hp] at h2
  refine h2.congr fun n ↦ ?_
  have hfn : (fun u : ℝ ↦ (1 / (n : ℝ) ^ 2) *
      Real.log (((partitionPoly n h).eval (Real.exp u : ℂ)).re)) =
      fun u ↦ modFreeEnergy n u h :=
    funext fun u ↦ one_div_sq_log_eval_partitionPoly_exp n u h
  rw [hfn, deriv_deriv_scaledCGF, deriv_deriv_modFreeEnergy, mul_div_assoc]

end YangLeeDerivatives

/-! ### Section 3: Taylor remainder and Theorem 3.1 -/

section TwoParameterCLT

private theorem exists_second_taylor_lagrange {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : g 0 = 0) (x : ℝ) :
    ∃ ξ : ℝ, |ξ| ≤ |x| ∧
      g x - x * deriv g 0 = deriv (deriv g) ξ * x ^ 2 / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, le_rfl, ?_⟩; simp [hg0]
  · obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx.symm (hg.of_le (by simp)).contDiffOn
    have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) x) := uniqueDiffOn_uIcc hx.symm
    have htw : taylorWithinEval g 1 (Set.uIcc 0 x) 0 x = x * deriv g 0 := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, hg0,
        iteratedDerivWithin_one,
        ((hg.differentiable (by decide)).differentiableAt).derivWithin (hu 0 Set.left_mem_uIcc)]
      simp [mul_comm]
    have hd2 : iteratedDeriv 2 g ξ = deriv (deriv g) ξ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [htw, hd2] at hrem
    refine ⟨ξ, ?_, ?_⟩
    · rw [Set.uIoo, Set.mem_Ioo] at hξ
      rcases le_total 0 x with hx0 | hx0
      · have h0 : 0 ≤ ξ := by simpa [min_eq_left hx0] using hξ.1.le
        have hx' : ξ ≤ x := by simpa [max_eq_right hx0] using hξ.2.le
        rw [abs_of_nonneg h0, abs_of_nonneg hx0]; exact hx'
      · have hx' : x ≤ ξ := by simpa [min_eq_right hx0] using hξ.1.le
        have h0 : ξ ≤ 0 := by simpa [max_eq_left hx0] using hξ.2.le
        rw [abs_of_nonpos h0, abs_of_nonpos hx0]; linarith
    · rw [sub_zero] at hrem
      linarith [show ((1 + 1).factorial : ℝ) = 2 by norm_num]

/-- Pointwise MGF convergence of the integer-part normalized triangle statistic
`normFloorTriangleStat n α h` to `exp ((1 / 2) * cltVariance α h * t ^ 2)`. -/
theorem tendsto_mgf_normFloorTriangleStat {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) (t : ℝ) :
    Tendsto (fun n ↦ mgf (normFloorTriangleStat n α h) (modMeasure n α h) t)
      atTop (𝓝 (Real.exp ((1 / 2) * cltVariance α h * t ^ 2))) := by
  have h_exists : ∀ n : ℕ, ∃ ξ : ℝ,
      |ξ| ≤ |Real.sqrt 6 * t / (n : ℝ)| ∧
      scaledCGF n α h (Real.sqrt 6 * t / (n : ℝ)) -
        (Real.sqrt 6 * t / (n : ℝ)) * deriv (scaledCGF n α h) 0 =
        deriv (deriv (scaledCGF n α h)) ξ * (Real.sqrt 6 * t / (n : ℝ)) ^ 2 / 2 := fun n ↦
    exists_second_taylor_lagrange (contDiff_scaledCGF n α h) (scaledCGF_zero n α h)
      (Real.sqrt 6 * t / (n : ℝ))
  let tStar : ℕ → ℝ := fun n ↦ (h_exists n).choose
  have htStar_bound : ∀ n, |tStar n| ≤ |Real.sqrt 6 * t / (n : ℝ)| := fun n ↦
    (h_exists n).choose_spec.1
  have htStar_eq : ∀ n,
      scaledCGF n α h (Real.sqrt 6 * t / (n : ℝ)) -
        (Real.sqrt 6 * t / (n : ℝ)) * deriv (scaledCGF n α h) 0 =
        deriv (deriv (scaledCGF n α h)) (tStar n) * (Real.sqrt 6 * t / (n : ℝ)) ^ 2 / 2 :=
    fun n ↦ (h_exists n).choose_spec.2
  have ht_lim : Tendsto (fun n : ℕ ↦ Real.sqrt 6 * t / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.sqrt 6 * t)).mul tendsto_one_div_atTop_nhds_zero_nat
  have htStar_lim : Tendsto tStar atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) htStar_bound
      ((tendsto_zero_iff_abs_tendsto_zero _).1 ht_lim)
  have hc2_lim : Tendsto (fun n ↦ deriv (deriv (scaledCGF n α h)) (tStar n))
      atTop (𝓝 (cltVariance α h)) :=
    tendsto_deriv_deriv_scaledCGF_of_tendsto_zero hp hroot htStar_lim
  have hlog_lim : Tendsto
      (fun n ↦ Real.log (mgf (normFloorTriangleStat n α h) (modMeasure n α h) t))
      atTop (𝓝 ((1 / 2) * cltVariance α h * t ^ 2)) := by
    have hmul := hc2_lim.mul_const (t ^ 2 / 2)
    rw [show cltVariance α h * (t ^ 2 / 2) = (1 / 2) * cltVariance α h * t ^ 2 by ring] at hmul
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    unfold mgf
    dsimp only
    rw [log_mgf_normFloorTriangleStat hn, htStar_eq n]
    field_simp [hn0]
    rw [Real.sq_sqrt (by positivity)]
  refine (Real.continuous_exp.tendsto _ |>.comp hlog_lim).congr'
    ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only [Function.comp_apply]
  refine Real.exp_log ?_
  unfold mgf
  exact integral_exp_pos Integrable.of_finite

/-- Central limit theorem for the integer-part normalized triangle statistic
`normFloorTriangleStat n α h` under `modMeasure n α h` on `analyticityRegion`. -/
theorem tendstoInDistribution_normFloorTriangleStat {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) :
    TendstoInDistribution (fun n ↦ normFloorTriangleStat n α h) atTop id
      (fun n ↦ modMeasure n α h)
      (gaussianReal 0 (NNReal.mk (cltVariance α h) (cltVariance_pos hp).le)) := by
  refine ProbabilityTheory.tendstoInDistribution_of_tendsto_mgf
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id zero_lt_one
    (fun t _ ↦ integrable_exp_mul_gaussianReal t)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun t _ ↦ ?_
  rw [mgf_id_gaussianReal]
  have hlim : (fun u ↦ Real.exp (0 * u +
      ((NNReal.mk (cltVariance α h) (cltVariance_pos hp).le : ℝ≥0) : ℝ) *
        u ^ 2 / 2)) t =
      Real.exp ((1 / 2) * cltVariance α h * t ^ 2) := by
    simp only [NNReal.coe_mk]; congr 1; ring
  rw [hlim]; exact tendsto_mgf_normFloorTriangleStat hp hroot t

/-- **Theorem 3.1**: Standard Central Limit Theorem for the normalized
triangle count `normTriangleStat n α h` under `modMeasure n α h` for all
$(\alpha, h) \in \mathcal{U}^{rs}_{\alpha,h} \setminus \{(\alpha_c, h_c)\}$
(`analyticityRegion`). -/
theorem tendstoInDistribution_normTriangleStat {α h : ℝ}
    (hp : (α, h) ∈ analyticityRegion)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly n h) (Real.exp α)) :
    TendstoInDistribution (fun n ↦ normTriangleStat n α h) atTop id
      (fun n ↦ modMeasure n α h)
      (gaussianReal 0 (NNReal.mk (cltVariance α h) (cltVariance_pos hp).le)) := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_normFloorTriangleStat hp hroot)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt 6 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.sqrt 6)
  refine tendsto_const_nhds.congr'
    (((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hε))).mono fun n ⟨hn, hlt⟩ ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hm0 : 0 ≤ ∫ G', fractTriangleRV n G' ∂modMeasure n α h :=
    integral_nonneg fun G' ↦ fractTriangleRV_nonneg n G'
  have hm1 : ∫ G', fractTriangleRV n G' ∂modMeasure n α h ≤ 1 :=
    (integral_mono Integrable.of_finite (integrable_const 1)
      fun G' ↦ (fractTriangleRV_lt_one n G').le).trans_eq (by simp)
  have hset : {G | ε ≤ dist (normTriangleStat n α h G) (normFloorTriangleStat n α h G)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun G hge ↦ ?_
    have habs : |fractTriangleRV n G - ∫ G', fractTriangleRV n G' ∂modMeasure n α h| ≤ 1 :=
      abs_le.2 ⟨by linarith [fractTriangleRV_nonneg n G], by linarith [fractTriangleRV_lt_one n G]⟩
    have hdist : dist (normTriangleStat n α h G) (normFloorTriangleStat n α h G) ≤
        Real.sqrt 6 * (1 / (n : ℝ)) := by
      rw [Real.dist_eq, normTriangleStat_eq_add_fract, add_sub_cancel_left, abs_div,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg 6), abs_of_pos hn_pos]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg 6)) hn_pos.le).trans_eq (by ring)
    exact not_lt_of_ge hge (hdist.trans_lt hlt)
  exact ((congrArg (modMeasure n α h).real hset).trans measureReal_empty).symm

/-- Unconditional specialization of Theorem 3.1 at $\alpha = 0$ (`G(n, p)` with
`p = exp h / (1 + exp h)`), requiring no Yang–Lee root-freeness hypothesis. -/
theorem tendstoInDistribution_normTriangleStat_of_zero (h : ℝ) :
    TendstoInDistribution (fun n ↦ normTriangleStat n 0 h) atTop id
      (fun n ↦ modMeasure n 0 h)
      (gaussianReal 0 (NNReal.mk (cltVariance 0 h)
        (cltVariance_pos (zero_mem_analyticityRegion h)).le)) := by
  have hvar : NNReal.mk (cltVariance 0 h) (cltVariance_pos (zero_mem_analyticityRegion h)).le =
      NNReal.mk (3 * erProb h ^ 5 * (1 - erProb h)) (erAsympVar_nonneg h) := by
    ext; rw [NNReal.coe_mk, NNReal.coe_mk, cltVariance_zero_left, erProb_def]
  rw [hvar]
  exact tendstoInDistribution_normTriangleStat_zero h

end TwoParameterCLT

/-! ### Section 4: Three-parameter triangle CLT (Theorem 3.2) -/

section ThreeParameterCLT

/-- Integer part $\lfloor 6 T_n(G) / n \rfloor$ appearing in the three-parameter floor-modified
Hamiltonian `\label{Ham_3p}`. -/
noncomputable def floorTriangle3pRV (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (⌊6 * (triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ)

theorem floorTriangle3pRV_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    floorTriangle3pRV n G = (⌊6 * (triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ) := by
  rfl

/-- Centered and rescaled integer-part triangle statistic under `modMeasure3p`. -/
noncomputable def normFloorTriangleStat3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  (1 / Real.sqrt 6) *
    (floorTriangle3pRV n G - ∫ G', floorTriangle3pRV n G' ∂modMeasure3p n H₃ β₁ β₂ β₃) /
    (n : ℝ)

theorem normFloorTriangleStat3p_def (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) (G : SimpleGraph (Fin n)) :
    normFloorTriangleStat3p n H₃ β₁ β₂ β₃ G =
      (1 / Real.sqrt 6) *
        (floorTriangle3pRV n G - ∫ G', floorTriangle3pRV n G' ∂modMeasure3p n H₃ β₁ β₂ β₃) /
        (n : ℝ) := by
  rfl

/-- Scaled cumulant generating function in the coupling direction $\beta_2$ for the
three-parameter floor-modified ERGM. -/
noncomputable def scaledCGF3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ((n : ℝ) ^ 2)⁻¹ *
    Real.log (∫ G, Real.exp (t * floorTriangle3pRV n G) ∂modMeasure3p n H₃ β₁ β₂ β₃)

theorem scaledCGF3p_def (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ t : ℝ) :
    scaledCGF3p n H₃ β₁ β₂ β₃ t =
      (1 / 6 : ℝ) * ((n : ℝ) ^ 2)⁻¹ *
        Real.log (∫ G, Real.exp (t * floorTriangle3pRV n G) ∂modMeasure3p n H₃ β₁ β₂ β₃) := by
  rfl

private theorem integral_exp_mul_floorTriangle3pRV (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ t : ℝ) :
    ∫ G, Real.exp (t * floorTriangle3pRV n G) ∂modMeasure3p n H₃ β₁ β₂ β₃ =
      modPartitionFun3p n H₃ β₁ (β₂ + t) β₃ / modPartitionFun3p n H₃ β₁ β₂ β₃ := by
  rw [integral_modMeasure3p, modPartitionFun3p_def]
  simp_rw [modDensity3p_def, div_mul_eq_mul_div, ← Finset.sum_div, ← Real.exp_add]
  congr 1; refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [modHamiltonian3p_eq_counts, modHamiltonian3p_eq_counts, ← floorTriangle3pRV_def]
  congr 1; ring

private theorem scaledCGF3p_eq_sub_modFreeEnergy3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ t : ℝ) :
    scaledCGF3p n H₃ β₁ β₂ β₃ t =
      (1 / 6 : ℝ) *
        (modFreeEnergy3p n H₃ β₁ (β₂ + t) β₃ - modFreeEnergy3p n H₃ β₁ β₂ β₃) := by
  rw [scaledCGF3p_def, integral_exp_mul_floorTriangle3pRV,
    Real.log_div (modPartitionFun3p_pos n H₃ β₁ (β₂ + t) β₃).ne'
      (modPartitionFun3p_pos n H₃ β₁ β₂ β₃).ne',
    modFreeEnergy3p_def, modFreeEnergy3p_def]
  ring

private theorem scaledCGF3p_zero (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    scaledCGF3p n H₃ β₁ β₂ β₃ 0 = 0 := by
  rw [scaledCGF3p_eq_sub_modFreeEnergy3p, add_zero, sub_self, mul_zero]

private theorem analyticAt_modFreeEnergy3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ β₂ : ℝ) :
    AnalyticAt ℝ (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) β₂ := by
  rw [show (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) =
      fun b ↦ (1 / (n : ℝ) ^ 2) * Real.log (modPartitionFun3p n H₃ β₁ b β₃) from
    funext fun b ↦ modFreeEnergy3p_def n H₃ β₁ b β₃]
  have hpart : AnalyticAt ℝ (fun b ↦ modPartitionFun3p n H₃ β₁ b β₃) β₂ := by
    rw [show (fun b ↦ modPartitionFun3p n H₃ β₁ b β₃) =
        fun b ↦ ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian3p n H₃ β₁ b β₃ G) from
      funext fun b ↦ modPartitionFun3p_def n H₃ β₁ b β₃]
    simp_rw [modHamiltonian3p_def]
    fun_prop
  exact analyticAt_const.mul (hpart.log (modPartitionFun3p_pos n H₃ β₁ β₂ β₃))

private theorem contDiff_scaledCGF3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledCGF3p n H₃ β₁ β₂ β₃) := by
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  have han : AnalyticAt ℝ (scaledCGF3p n H₃ β₁ β₂ β₃) t := by
    rw [show scaledCGF3p n H₃ β₁ β₂ β₃ =
        fun s ↦ (1 / 6 : ℝ) *
          (modFreeEnergy3p n H₃ β₁ (β₂ + s) β₃ - modFreeEnergy3p n H₃ β₁ β₂ β₃) from
      funext (scaledCGF3p_eq_sub_modFreeEnergy3p n H₃ β₁ β₂ β₃)]
    exact analyticAt_const.mul
      (((analyticAt_modFreeEnergy3p n H₃ β₁ β₃ (β₂ + t)).comp
        (analyticAt_const.add analyticAt_id)).sub analyticAt_const)
  exact han.contDiffAt

private theorem deriv_scaledCGF3p_eq (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ t : ℝ) :
    deriv (scaledCGF3p n H₃ β₁ β₂ β₃) t =
      (1 / 6 : ℝ) * deriv (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) (β₂ + t) := by
  rw [show scaledCGF3p n H₃ β₁ β₂ β₃ =
      fun s ↦ (1 / 6 : ℝ) *
        (modFreeEnergy3p n H₃ β₁ (β₂ + s) β₃ - modFreeEnergy3p n H₃ β₁ β₂ β₃) from
    funext (scaledCGF3p_eq_sub_modFreeEnergy3p n H₃ β₁ β₂ β₃)]
  have hd : HasDerivAt
      (fun s ↦ (1 / 6 : ℝ) *
        (modFreeEnergy3p n H₃ β₁ (β₂ + s) β₃ - modFreeEnergy3p n H₃ β₁ β₂ β₃))
      ((1 / 6 : ℝ) * (deriv (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) (β₂ + t) * 1)) t :=
    ((((analyticAt_modFreeEnergy3p n H₃ β₁ β₃ (β₂ + t)).differentiableAt.hasDerivAt).comp t
      ((hasDerivAt_id t).const_add β₂)).sub_const _).const_mul (1 / 6 : ℝ)
  rw [hd.deriv]; ring

private theorem deriv_deriv_scaledCGF3p_eq (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ t : ℝ) :
    deriv (deriv (scaledCGF3p n H₃ β₁ β₂ β₃)) t =
      (1 / 6 : ℝ) * deriv (deriv (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃)) (β₂ + t) := by
  rw [show deriv (scaledCGF3p n H₃ β₁ β₂ β₃) =
      fun s ↦ (1 / 6 : ℝ) * deriv (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) (β₂ + s) from
    funext (deriv_scaledCGF3p_eq n H₃ β₁ β₂ β₃)]
  have hdiff : DifferentiableAt ℝ (deriv (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃)) (β₂ + t) :=
    ((analyticAt_modFreeEnergy3p n H₃ β₁ β₃ (β₂ + t)).deriv).differentiableAt
  have hd : HasDerivAt
      (fun s ↦ (1 / 6 : ℝ) * deriv (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) (β₂ + s))
      ((1 / 6 : ℝ) * (deriv (deriv (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃)) (β₂ + t) * 1)) t :=
    (hdiff.hasDerivAt.comp t ((hasDerivAt_id t).const_add β₂)).const_mul (1 / 6 : ℝ)
  rw [hd.deriv]; ring

private theorem log_mgf_normFloorTriangleStat3p {n : ℕ} (hn : 0 < n) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ t : ℝ) :
    Real.log (∫ G, Real.exp (t * normFloorTriangleStat3p n H₃ β₁ β₂ β₃ G)
        ∂modMeasure3p n H₃ β₁ β₂ β₃) =
      6 * (n : ℝ) ^ 2 *
        (scaledCGF3p n H₃ β₁ β₂ β₃ ((1 / Real.sqrt 6) * t / (n : ℝ)) -
          ((1 / Real.sqrt 6) * t / (n : ℝ)) * deriv (scaledCGF3p n H₃ β₁ β₂ β₃) 0) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set tn := (1 / Real.sqrt 6) * t / (n : ℝ)
  set m := ∫ G', floorTriangle3pRV n G' ∂modMeasure3p n H₃ β₁ β₂ β₃
  have hfun : (fun G : SimpleGraph (Fin n) ↦
        Real.exp (t * normFloorTriangleStat3p n H₃ β₁ β₂ β₃ G)) =
      fun G ↦ Real.exp (-tn * m) * Real.exp (tn * floorTriangle3pRV n G) := by
    funext G; rw [← Real.exp_add, normFloorTriangleStat3p_def]
    congr 1; simp only [tn, m]; field_simp; ring
  have hpos : 0 < ∫ G, Real.exp (tn * floorTriangle3pRV n G) ∂modMeasure3p n H₃ β₁ β₂ β₃ := by
    rw [integral_exp_mul_floorTriangle3pRV]
    exact div_pos (modPartitionFun3p_pos n H₃ β₁ (β₂ + tn) β₃)
      (modPartitionFun3p_pos n H₃ β₁ β₂ β₃)
  have hderiv0 : deriv (scaledCGF3p n H₃ β₁ β₂ β₃) 0 =
      (1 / 6 : ℝ) * (m / (n : ℝ) ^ 2) := by
    rw [deriv_scaledCGF3p_eq, add_zero]
    have hd : HasDerivAt (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) (m / (n : ℝ) ^ 2) β₂ := by
      rw [show (fun b ↦ modFreeEnergy3p n H₃ β₁ b β₃) =
          fun b ↦ (1 / (n : ℝ) ^ 2) * Real.log (modPartitionFun3p n H₃ β₁ b β₃) from
        funext fun b ↦ modFreeEnergy3p_def n H₃ β₁ b β₃]
      have hpart : HasDerivAt (fun b ↦ modPartitionFun3p n H₃ β₁ b β₃)
          (∑ G : SimpleGraph (Fin n),
            floorTriangle3pRV n G * Real.exp (modHamiltonian3p n H₃ β₁ β₂ β₃ G)) β₂ := by
        rw [show (fun b ↦ modPartitionFun3p n H₃ β₁ b β₃) =
            fun b ↦ ∑ G : SimpleGraph (Fin n), Real.exp (modHamiltonian3p n H₃ β₁ b β₃ G) from
          funext fun b ↦ modPartitionFun3p_def n H₃ β₁ b β₃]
        refine HasDerivAt.fun_sum fun G _ ↦ ?_
        have hlin : HasDerivAt (fun b ↦ modHamiltonian3p n H₃ β₁ b β₃ G)
            (floorTriangle3pRV n G) β₂ := by
          simp_rw [modHamiltonian3p_eq_counts, floorTriangle3pRV_def]
          have h1 : HasDerivAt (fun b : ℝ ↦ b * (⌊6 * (triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ))
              (1 * (⌊6 * (triangleCount G : ℝ) / (n : ℝ)⌋ : ℝ)) β₂ :=
            (hasDerivAt_id' β₂).mul_const _
          have h2 := h1.const_add
            (β₃ * (n : ℝ) ^ 2 * TauCeti.DenseGraphLimits.homDensityFin H₃ G)
          have h3 := h2.add_const (2 * β₁ * (edgeCount G : ℝ))
          simpa using h3
        simpa [mul_comm] using hlin.exp
      have hlog := hpart.log (modPartitionFun3p_pos n H₃ β₁ β₂ β₃).ne'
      refine (hlog.const_mul (1 / (n : ℝ) ^ 2)).congr_deriv ?_
      dsimp only [m]
      rw [integral_modMeasure3p]
      simp_rw [modDensity3p_def, div_mul_eq_mul_div, ← Finset.sum_div]
      have hsum : (∑ G : SimpleGraph (Fin n),
            floorTriangle3pRV n G * Real.exp (modHamiltonian3p n H₃ β₁ β₂ β₃ G)) =
          ∑ G : SimpleGraph (Fin n),
            Real.exp (modHamiltonian3p n H₃ β₁ β₂ β₃ G) * floorTriangle3pRV n G :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum]; ring
    rw [hd.deriv]
  rw [hfun, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp,
    scaledCGF3p_def, hderiv0]
  field_simp [hn']; ring

/-- Central limit theorem for `normFloorTriangleStat3p n H₃ β₁ β₂ β₃` under
`modMeasure3p n H₃ β₁ β₂ β₃` on `regSet3p 3 q` (`2 ≤ q`, `0 ≤ β₂`, `0 ≤ β₃`) under Yang–Lee
root-freeness around `e^{β₂}`. -/
theorem tendstoInDistribution_normFloorTriangleStat3p {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) {q : ℕ} (hq : 2 ≤ q) (hH₃ : Nat.card H₃.edgeSet = q)
    {β₁ β₂ β₃ : ℝ} (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hreg : (β₁, β₂, β₃) ∈ regSet3p 3 q)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly3p n H₃ β₁ β₃) (Real.exp β₂)) :
    TendstoInDistribution (fun n ↦ normFloorTriangleStat3p n H₃ β₁ β₂ β₃) atTop id
      (fun n ↦ modMeasure3p n H₃ β₁ β₂ β₃)
      (gaussianReal 0 (NNReal.mk (cltVariance3p q β₁ β₂ β₃) (cltVariance3p_pos hq hreg).le)) := by
  obtain ⟨ρ, hρ, hroot'⟩ := hroot
  have hev_open : ∀ᶠ b in 𝓝 β₂, (β₁, b, β₃) ∈ regSet3p 3 q :=
    (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
      ((isOpen_regSet3p (by omega) hq).mem_nhds hreg)
  obtain ⟨δ, hδ, hball_reg⟩ := Metric.mem_nhds_iff.1 hev_open
  have hV : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ 2 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by positivity
  have hdeg : ∀ᶠ n : ℕ in atTop,
      (((partitionPoly3p n H₃ β₁ β₃).natDegree : ℝ)) ≤ 1 * (n : ℝ) ^ 2 :=
    Eventually.of_forall fun n ↦ by
      rw [natDegree_partitionPoly3p]; exact six_mul_choose_three_div_le_sq n
  have hpos : ∀ᶠ n : ℕ in atTop, ∀ b ∈ Set.Ioo (β₂ - δ) (β₂ + δ),
      0 < ((partitionPoly3p n H₃ β₁ β₃).eval (Real.exp b : ℂ)).re ∧
        ((partitionPoly3p n H₃ β₁ β₃).eval (Real.exp b : ℂ)).im = 0 :=
    Eventually.of_forall fun n b _ ↦
      ⟨by rw [eval_partitionPoly3p_exp_re]; exact modPartitionFun3p_pos n H₃ β₁ b β₃,
        eval_partitionPoly3p_ofReal_im n H₃ β₁ β₃ (Real.exp b)⟩
  have hf_ana : AnalyticOnNhd ℝ (fun b ↦ variationalFreeEnergy3p 3 q β₁ b β₃)
      (Set.Ioo (β₂ - δ) (β₂ + δ)) := fun b hb ↦
    analyticAt_variationalFreeEnergy3p_snd (by omega) hq (hball_reg <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  have hlim : ∀ b ∈ Set.Ioo β₂ (β₂ + δ),
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly3p n H₃ β₁ β₃).eval (Real.exp b : ℂ)).re))
        atTop (𝓝 (variationalFreeEnergy3p 3 q β₁ b β₃)) := by
    intro b hb
    have hb_nonneg : 0 ≤ b := by linarith [hb.1]
    have hcongr : (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly3p n H₃ β₁ β₃).eval (Real.exp b : ℂ)).re)) =
        fun n ↦ modFreeEnergy3p n H₃ β₁ b β₃ :=
      funext fun n ↦ one_div_sq_log_eval_partitionPoly3p_exp n H₃ β₁ b β₃
    have hfn : (fun u : ℝ ↦ β₃ * u ^ q + b * u ^ 3 + β₁ * u -
        1 / 2 * (u * Real.log u + (1 - u) * Real.log (1 - u))) = scalarObj3p 3 q β₁ b β₃ :=
      funext fun u ↦ by simp [scalarObj3p_def, binaryNegEntropy_def]
    rw [hcongr, variationalFreeEnergy3p_def, ← hfn]
    exact tendsto_modFreeEnergy3p H₃ hH₃ β₁ b β₃ hb_nonneg hβ₃
  refine ProbabilityTheory.tendstoInDistribution_of_tendsto_mgf
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id zero_lt_one
    (fun t _ ↦ integrable_exp_mul_gaussianReal t)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun t _ ↦ ?_
  rw [mgf_id_gaussianReal]
  have hlim_g : (fun u ↦ Real.exp (0 * u +
      ((NNReal.mk (cltVariance3p q β₁ β₂ β₃) (cltVariance3p_pos hq hreg).le : ℝ≥0) : ℝ) *
        u ^ 2 / 2)) t =
      Real.exp ((1 / 2) * cltVariance3p q β₁ β₂ β₃ * t ^ 2) := by
    simp only [NNReal.coe_mk]; congr 1; ring
  rw [hlim_g]
  have h_exists : ∀ n : ℕ, ∃ ξ : ℝ,
      |ξ| ≤ |(1 / Real.sqrt 6) * t / (n : ℝ)| ∧
      scaledCGF3p n H₃ β₁ β₂ β₃ ((1 / Real.sqrt 6) * t / (n : ℝ)) -
        ((1 / Real.sqrt 6) * t / (n : ℝ)) * deriv (scaledCGF3p n H₃ β₁ β₂ β₃) 0 =
        deriv (deriv (scaledCGF3p n H₃ β₁ β₂ β₃)) ξ *
          ((1 / Real.sqrt 6) * t / (n : ℝ)) ^ 2 / 2 := fun n ↦
    exists_second_taylor_lagrange (contDiff_scaledCGF3p n H₃ β₁ β₂ β₃)
      (scaledCGF3p_zero n H₃ β₁ β₂ β₃) ((1 / Real.sqrt 6) * t / (n : ℝ))
  let tStar : ℕ → ℝ := fun n ↦ (h_exists n).choose
  have htStar_bound : ∀ n, |tStar n| ≤ |(1 / Real.sqrt 6) * t / (n : ℝ)| := fun n ↦
    (h_exists n).choose_spec.1
  have htStar_eq : ∀ n,
      scaledCGF3p n H₃ β₁ β₂ β₃ ((1 / Real.sqrt 6) * t / (n : ℝ)) -
        ((1 / Real.sqrt 6) * t / (n : ℝ)) * deriv (scaledCGF3p n H₃ β₁ β₂ β₃) 0 =
        deriv (deriv (scaledCGF3p n H₃ β₁ β₂ β₃)) (tStar n) *
          ((1 / Real.sqrt 6) * t / (n : ℝ)) ^ 2 / 2 :=
    fun n ↦ (h_exists n).choose_spec.2
  have ht_lim : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt 6) * t / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 / Real.sqrt 6) * t)).mul tendsto_one_div_atTop_nhds_zero_nat
  have htStar_lim : Tendsto tStar atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) htStar_bound
      ((tendsto_zero_iff_abs_tendsto_zero _).1 ht_lim)
  have hc2_lim : Tendsto (fun n ↦ deriv (deriv (scaledCGF3p n H₃ β₁ β₂ β₃)) (tStar n))
      atTop (𝓝 (cltVariance3p q β₁ β₂ β₃)) := by
    have hyl :=
      (yangLee_real_exp_secondDeriv_tendsto_of_right_nhd hδ hρ hV hdeg hpos hf_ana hlim hroot'
        htStar_lim).const_mul (1 / 6 : ℝ)
    rw [one_sixth_deriv_deriv_variationalFreeEnergy3p_snd hq hreg] at hyl
    refine hyl.congr fun n ↦ ?_
    have hfn : (fun u : ℝ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (((partitionPoly3p n H₃ β₁ β₃).eval (Real.exp u : ℂ)).re)) =
        fun u ↦ modFreeEnergy3p n H₃ β₁ u β₃ :=
      funext fun u ↦ one_div_sq_log_eval_partitionPoly3p_exp n H₃ β₁ u β₃
    rw [hfn, deriv_deriv_scaledCGF3p_eq]
  have hlog_lim : Tendsto
      (fun n ↦ Real.log (mgf (normFloorTriangleStat3p n H₃ β₁ β₂ β₃)
        (modMeasure3p n H₃ β₁ β₂ β₃) t))
      atTop (𝓝 ((1 / 2) * cltVariance3p q β₁ β₂ β₃ * t ^ 2)) := by
    have hmul := hc2_lim.mul_const (t ^ 2 / 2)
    rw [show cltVariance3p q β₁ β₂ β₃ * (t ^ 2 / 2) =
      (1 / 2) * cltVariance3p q β₁ β₂ β₃ * t ^ 2 by ring] at hmul
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    unfold mgf
    dsimp only
    rw [log_mgf_normFloorTriangleStat3p hn, htStar_eq n]
    field_simp [hn0]
    rw [Real.sq_sqrt (by positivity)]
  refine (Real.continuous_exp.tendsto _ |>.comp hlog_lim).congr'
    ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only [Function.comp_apply]
  refine Real.exp_log ?_
  unfold mgf
  exact integral_exp_pos Integrable.of_finite

/-- **Theorem 3.2**: Standard Central Limit Theorem for the normalized
triangle count `normTriangleStat3p n H₃ β₁ β₂ β₃` under `modMeasure3p n H₃ β₁ β₂ β₃` on
`regSet3p 3 q` (`2 ≤ q`, `0 ≤ β₂`, `0 ≤ β₃`) with repaired limiting variance
`cltVariance3p q β₁ β₂ β₃ = (1 / 2) * u*² * ∂_{β₂} u*`. -/
theorem tendstoInDistribution_normTriangleStat3p {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) {q : ℕ} (hq : 2 ≤ q) (hH₃ : Nat.card H₃.edgeSet = q)
    {β₁ β₂ β₃ : ℝ} (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hreg : (β₁, β₂, β₃) ∈ regSet3p 3 q)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly3p n H₃ β₁ β₃) (Real.exp β₂)) :
    TendstoInDistribution (fun n ↦ normTriangleStat3p n H₃ β₁ β₂ β₃) atTop id
      (fun n ↦ modMeasure3p n H₃ β₁ β₂ β₃)
      (gaussianReal 0 (NNReal.mk (cltVariance3p q β₁ β₂ β₃) (cltVariance3p_pos hq hreg).le)) := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_normFloorTriangleStat3p H₃ hq hH₃ hβ₂ hβ₃ hreg hroot)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1 / Real.sqrt 6) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / Real.sqrt 6)
  refine tendsto_const_nhds.congr'
    (((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hε))).mono fun n ⟨hn, hlt⟩ ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  let fr : SimpleGraph (Fin n) → ℝ := fun G ↦ Int.fract (6 * (triangleCount G : ℝ) / (n : ℝ))
  have hm0 : 0 ≤ ∫ G', fr G' ∂modMeasure3p n H₃ β₁ β₂ β₃ :=
    integral_nonneg fun G' ↦ Int.fract_nonneg _
  have hm1 : ∫ G', fr G' ∂modMeasure3p n H₃ β₁ β₂ β₃ ≤ 1 :=
    (integral_mono Integrable.of_finite (integrable_const 1)
      fun G' ↦ (Int.fract_lt_one _).le).trans_eq (by simp)
  have hdiff_eq : ∀ G, normTriangleStat3p n H₃ β₁ β₂ β₃ G =
      normFloorTriangleStat3p n H₃ β₁ β₂ β₃ G +
        (1 / Real.sqrt 6) * (fr G - ∫ G', fr G' ∂modMeasure3p n H₃ β₁ β₂ β₃) / (n : ℝ) := by
    intro G
    rw [normTriangleStat3p_def, normFloorTriangleStat3p_def]
    have hfun : (fun G' : SimpleGraph (Fin n) ↦ (triangleCount G' : ℝ) / (n : ℝ)) =
        fun G' ↦ (1 / 6 : ℝ) * (floorTriangle3pRV n G' + fr G') := by
      ext G'; rw [floorTriangle3pRV_def]; dsimp [fr]; rw [Int.floor_add_fract]; ring
    rw [hfun, integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
    have hG : (triangleCount G : ℝ) / (n : ℝ) =
        (1 / 6 : ℝ) * (floorTriangle3pRV n G + fr G) := congrFun hfun G
    rw [hG]
    have hsq : Real.sqrt 6 * (1 / 6 : ℝ) = 1 / Real.sqrt 6 := by
      calc Real.sqrt 6 * (1 / 6 : ℝ)
          = Real.sqrt 6 / (Real.sqrt 6 * Real.sqrt 6) := by
            rw [Real.mul_self_sqrt (by positivity)]; ring
        _ = 1 / Real.sqrt 6 := by
            field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)).ne']
    calc Real.sqrt 6 *
          ((1 / 6 : ℝ) * (floorTriangle3pRV n G + fr G) -
            (1 / 6 : ℝ) * (∫ G', floorTriangle3pRV n G' ∂modMeasure3p n H₃ β₁ β₂ β₃ +
              ∫ G', fr G' ∂modMeasure3p n H₃ β₁ β₂ β₃)) / (n : ℝ)
        = (Real.sqrt 6 * (1 / 6 : ℝ)) *
            ((floorTriangle3pRV n G - ∫ G', floorTriangle3pRV n G' ∂modMeasure3p n H₃ β₁ β₂ β₃) +
              (fr G - ∫ G', fr G' ∂modMeasure3p n H₃ β₁ β₂ β₃)) / (n : ℝ) := by ring
      _ = (1 / Real.sqrt 6) *
            (floorTriangle3pRV n G - ∫ G', floorTriangle3pRV n G' ∂modMeasure3p n H₃ β₁ β₂ β₃) /
            (n : ℝ) +
          (1 / Real.sqrt 6) * (fr G - ∫ G', fr G' ∂modMeasure3p n H₃ β₁ β₂ β₃) / (n : ℝ) := by
          rw [hsq]; ring
  have hset : {G | ε ≤ dist (normTriangleStat3p n H₃ β₁ β₂ β₃ G)
      (normFloorTriangleStat3p n H₃ β₁ β₂ β₃ G)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun G hge ↦ ?_
    have habs : |fr G - ∫ G', fr G' ∂modMeasure3p n H₃ β₁ β₂ β₃| ≤ 1 :=
      abs_le.2 ⟨by linarith [Int.fract_nonneg (6 * (triangleCount G : ℝ) / (n : ℝ))],
        by linarith [Int.fract_lt_one (6 * (triangleCount G : ℝ) / (n : ℝ))]⟩
    have hdist : dist (normTriangleStat3p n H₃ β₁ β₂ β₃ G)
        (normFloorTriangleStat3p n H₃ β₁ β₂ β₃ G) ≤ (1 / Real.sqrt 6) * (1 / (n : ℝ)) := by
      rw [Real.dist_eq, hdiff_eq G, add_sub_cancel_left, abs_div, abs_mul,
        abs_of_nonneg (by positivity), abs_of_pos hn_pos]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs (by positivity)) hn_pos.le).trans_eq (by ring)
    exact not_lt_of_ge hge (hdist.trans_lt hlt)
  exact ((congrArg (modMeasure3p n H₃ β₁ β₂ β₃).real hset).trans measureReal_empty).symm

/-- **Theorem 3.2 stated across all of
$\mathcal{D}^{rs}_{\beta_1,\beta_2,\beta_3} \setminus S$** (including the boundary half-plane
$\{\beta_2 = 0, \beta_3 \ge 0\} \setminus C_2$) for $q \in [3, 14]$. -/
theorem tendstoInDistribution_normTriangleStat3p_of_mem_diff {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) {q : ℕ} (hq3 : 3 ≤ q) (hq14 : q ≤ 14)
    (hH₃ : Nat.card H₃.edgeSet = q)
    {β₁ β₂ β₃ : ℝ}
    (hmem : (β₁, β₂, β₃) ∈ replicaSymmetricDomain3p \ phaseSurface3p 3 q)
    (hroot : HasComplexRootFreeBall (fun n ↦ partitionPoly3p n H₃ β₁ β₃) (Real.exp β₂)) :
    TendstoInDistribution (fun n ↦ normTriangleStat3p n H₃ β₁ β₂ β₃) atTop id
      (fun n ↦ modMeasure3p n H₃ β₁ β₂ β₃)
      (gaussianReal 0 (NNReal.mk (cltVariance3p q β₁ β₂ β₃)
        (cltVariance3p_pos (by omega) (by
          have hmem' := hmem
          rw [phaseSurface3p_def, Set.mem_sdiff, Set.mem_sdiff, not_and_or, not_not] at hmem'
          exact hmem'.2.resolve_left (not_not.2 hmem'.1))).le)) := by
  have hmem' := hmem
  rw [phaseSurface3p_def, Set.mem_sdiff, Set.mem_sdiff, not_and_or, not_not] at hmem'
  have hreg : (β₁, β₂, β₃) ∈ regSet3p 3 q := hmem'.2.resolve_left (not_not.2 hmem'.1)
  obtain ⟨hβ₂, hβ₃⟩ := (mem_replicaSymmetricDomain3p_iff β₁ β₂ β₃).1 hmem'.1
  exact tendstoInDistribution_normTriangleStat3p H₃ (by omega) hH₃ hβ₂ hβ₃ hreg hroot

end ThreeParameterCLT

end Papers.arxiv_2507_17484
end
