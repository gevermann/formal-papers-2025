module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcilio Ferreira dos Santos,
   "Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian
   SIR Model", arXiv:2512.10331, https://arxiv.org/abs/2512.10331. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10331.Model

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2512_10331.Invariance
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Global Stability of the Endemic Equilibrium (`arXiv:2512.10331`)

Formalization of Section 2.8 (`lines 509–537`) of Marcílio Ferreira dos Santos, *Curvature-Weighted
Contact Networks: Spectral Reduction and Global Stability in a Markovian SIR Model*
(`arXiv:2512.10331`, `elsarticle-template-num.tex`), including:

1. **Volterra Lyapunov functionals and endemic balance matrix**: `volterraTerm`,
   `unweightedVolterraLyapunov`, `endemicBalanceMatrix`, and `weightedVolterraLyapunov`.
2. **Boundary and Volterra-weight counterexamples (`lines 511–536`)**:
   - `endemicEq_not_gas_on_sdiff_dfe`: the disease-free boundary `{(s, 0) ∈ Ω : s ≠ 1}` lies in
     `Ω \ {E₀}` and converges to `E₀ ≠ E†`, so the true basin of attraction is `{p ∈ Ω | p.2 ≠ 0}`.
   - `unweightedVolterra_deriv_pos_counterexample`: on heterogeneous networks, the unweighted
     Volterra functional can have strictly positive orbital derivative at interior points of `Ω`.
3. **Strict interior positivity and repaired global asymptotic stability theorem**:
   `sir_pos_of_pos_time_of_ne_zero` and `endemicEq_isGloballyAsymptoticallyStableOn_of_posEq`
   (proved via a Perron–Frobenius weighted Volterra Lyapunov function and LaSalle's invariance
   principle `ODE.tendsto_of_lasalle` under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2512_10331.volterraTerm`, `Papers.arxiv_2512_10331.volterraTerm_nonneg`,
  `Papers.arxiv_2512_10331.volterraTerm_eq_zero_iff`.
- `Papers.arxiv_2512_10331.unweightedVolterraLyapunov`,
  `Papers.arxiv_2512_10331.endemicBalanceMatrix`,
  `Papers.arxiv_2512_10331.weightedVolterraLyapunov`.
- `Papers.arxiv_2512_10331.endemicEq_not_gas_on_sdiff_dfe`,
  `Papers.arxiv_2512_10331.unweightedVolterra_deriv_pos_counterexample`.
- `Papers.arxiv_2512_10331.sir_pos_of_pos_time_of_ne_zero`,
  `Papers.arxiv_2512_10331.endemicEq_isGloballyAsymptoticallyStableOn_of_posEq`.

## Source correspondence

- Section 2.8 (`lines 511–521`): `volterraTerm`, `unweightedVolterraLyapunov`.
- Section 2.8 (`lines 523–536`, repaired): `endemicBalanceMatrix`, `weightedVolterraLyapunov`,
  `sir_pos_of_pos_time_of_ne_zero`, `endemicEq_isGloballyAsymptoticallyStableOn_of_posEq`.

## Formalization notes

- Theorem 3 (Section 2.8, `lines 523–525`): Trajectories starting on the disease-free face
  `{(s, 0) ∈ Ω : s ≠ 1} ⊆ Ω \ {E₀}` converge to `E₀ ≠ E†` (`endemicEq_not_gas_on_sdiff_dfe`);
  the basin in `Ω` is `{p ∈ Ω | p.2 ≠ 0}` (under `u ≤ γ`).
- Theorem 3 (Section 2.8, `lines 511–534`): On asymmetric contact matrices `M`, the unweighted
  Volterra Lyapunov function `W(s, y)` need not satisfy `W'(s, y) ≤ 0` on `Ω`
  (`unweightedVolterra_deriv_pos_counterexample`); Perron–Frobenius weights from
  `endemicBalanceMatrix` restore nonpositive orbital dissipation.
-/

public section

open Filter Metric Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_10331

/-! ### 1. Volterra Terms and Lyapunov Functionals -/

section VolterraDefs

/-- Elementary Volterra function `g(a, x) = x - a - a * log (x / a)`. -/
noncomputable def volterraTerm (a x : ℝ) : ℝ :=
  x - a - a * Real.log (x / a)

/-- Definitional formula for `volterraTerm`. -/
theorem volterraTerm_def (a x : ℝ) :
    volterraTerm a x = x - a - a * Real.log (x / a) := by unfold volterraTerm; rfl

/-- Evaluation lemma for `volterraTerm`. -/
@[simp, grind =]
theorem volterraTerm_apply (a x : ℝ) :
    volterraTerm a x = x - a - a * Real.log (x / a) := by unfold volterraTerm; rfl

/-- Nonnegativity of `volterraTerm a x` for `0 < a` and `0 < x`. -/
theorem volterraTerm_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 ≤ volterraTerm a x := by
  rw [volterraTerm_apply]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hdiv : a * (x / a - 1) = x - a := by field_simp [ha.ne']
  linarith

/-- For `0 < a` and `0 < x`, `volterraTerm a x = 0` if and only if `x = a`. -/
theorem volterraTerm_eq_zero_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    volterraTerm a x = 0 ↔ x = a := by
  rw [volterraTerm_apply]
  refine ⟨fun h0 ↦ ?_, fun hxa ↦ by rw [hxa, div_self ha.ne', Real.log_one]; ring⟩
  by_contra hne
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hx ha) fun h1 ↦
    hne ((div_eq_one_iff_eq ha.ne').mp h1)
  have hmul := mul_lt_mul_of_pos_left hlog ha
  have hdiv : a * (x / a - 1) = x - a := by field_simp [ha.ne']
  linarith

/-- Unweighted Volterra Lyapunov functional from Section 2.8 (`lines 514–520`). -/
noncomputable def unweightedVolterraLyapunov {ι : Type*} [Fintype ι] (sdag ydag : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ i, volterraTerm (sdag i) (p.1 i) + ∑ i, volterraTerm (ydag i) (p.2 i)

/-- Definitional formula for `unweightedVolterraLyapunov`. -/
theorem unweightedVolterraLyapunov_def {ι : Type*} [Fintype ι] (sdag ydag : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : unweightedVolterraLyapunov sdag ydag p =
      ∑ i, volterraTerm (sdag i) (p.1 i) + ∑ i, volterraTerm (ydag i) (p.2 i) := by
  unfold unweightedVolterraLyapunov; rfl

/-- Evaluation lemma for `unweightedVolterraLyapunov`. -/
@[simp, grind =]
theorem unweightedVolterraLyapunov_apply {ι : Type*} [Fintype ι] (sdag ydag : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : unweightedVolterraLyapunov sdag ydag p =
      ∑ i, volterraTerm (sdag i) (p.1 i) + ∑ i, volterraTerm (ydag i) (p.2 i) := by
  unfold unweightedVolterraLyapunov; rfl

/-- Endemic balance matrix `B_{ij} = (β M_{ij} s^\dagger_i) / (γ y^\dagger_i)`. -/
noncomputable def endemicBalanceMatrix {ι : Type*} (M : Matrix ι ι ℝ) (β γ : ℝ)
    (sdag ydag : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (β * M i j * sdag i) / (γ * ydag i)

/-- Definitional formula for `endemicBalanceMatrix`. -/
theorem endemicBalanceMatrix_def {ι : Type*} (M : Matrix ι ι ℝ) (β γ : ℝ)
    (sdag ydag : ι → ℝ) : endemicBalanceMatrix M β γ sdag ydag =
      Matrix.of fun i j ↦ (β * M i j * sdag i) / (γ * ydag i) := by
  unfold endemicBalanceMatrix; rfl

/-- Entrywise evaluation of `endemicBalanceMatrix`. -/
@[simp, grind =]
theorem endemicBalanceMatrix_apply {ι : Type*} (M : Matrix ι ι ℝ) (β γ : ℝ)
    (sdag ydag : ι → ℝ) (i j : ι) :
    endemicBalanceMatrix M β γ sdag ydag i j = (β * M i j * sdag i) / (γ * ydag i) := by
  unfold endemicBalanceMatrix; rfl

/-- Perron–Frobenius weighted Volterra Lyapunov functional for the endemic equilibrium. -/
noncomputable def weightedVolterraLyapunov {ι : Type*} [Fintype ι] (v sdag ydag : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ i, v i * volterraTerm (sdag i) (p.1 i) + ∑ i, v i * volterraTerm (ydag i) (p.2 i)

/-- Definitional formula for `weightedVolterraLyapunov`. -/
theorem weightedVolterraLyapunov_def {ι : Type*} [Fintype ι] (v sdag ydag : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : weightedVolterraLyapunov v sdag ydag p =
      ∑ i, v i * volterraTerm (sdag i) (p.1 i) + ∑ i, v i * volterraTerm (ydag i) (p.2 i) := by
  unfold weightedVolterraLyapunov; rfl

/-- Evaluation lemma for `weightedVolterraLyapunov`. -/
@[simp, grind =]
theorem weightedVolterraLyapunov_apply {ι : Type*} [Fintype ι] (v sdag ydag : ι → ℝ)
    (p : (ι → ℝ) × (ι → ℝ)) : weightedVolterraLyapunov v sdag ydag p =
      ∑ i, v i * volterraTerm (sdag i) (p.1 i) + ∑ i, v i * volterraTerm (ydag i) (p.2 i) := by
  unfold weightedVolterraLyapunov; rfl

end VolterraDefs

/-! ### 2. Source Discrepancy Counterexamples for Section 2.8 -/

section Counterexamples

private lemma hasDerivAt_volterraTerm_comp {a : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (ha : a ≠ 0) (hf0 : f t ≠ 0) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ volterraTerm a (f τ)) ((1 - a / f t) * f') t := by
  have hlog := (hf.div_const a).log (div_ne_zero hf0 ha)
  refine ((hf.sub_const a).sub (hlog.const_mul a)).congr_deriv ?_
  field_simp [ha, hf0]

/-- Source erratum counterexample 1 (§2.8, `lines 523–525`): on `K₂` (`Fin 2`) with `κ = 0`,
`β = 2`, `γ = 1`, `u = 1`, we have `R₀ = 2 > 1` and a positive endemic equilibrium
`(s†, y†) = (1/2, 1/2)`, yet the trajectory starting at `(0, 0) ∈ Ω \ {E₀}` stays in
`Ω \ {E₀}` and converges to `E₀ ≠ (s†, y†)`. Hence `(s†, y†)` is not globally asymptotically
stable on `Ω \ {E₀}`. -/
theorem endemicEq_not_gas_on_sdiff_dfe :
    let G : SimpleGraph (Fin 2) := ⊤
    let κ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := contactMatrix G (expWeightMatrix κ)
    let sdag : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ydag : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let sol : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun t ↦ (fun _ ↦ 1 - Real.exp (-t), fun _ ↦ 0)
    1 < reproductionNumber M 2 1 ∧ (∀ i, 0 < sdag i ∧ 0 < ydag i) ∧
    sirField M 2 1 1 (sdag, ydag) = 0 ∧
    sol 0 ∈ sirInvariantRegion (Fin 2) \ {diseaseFreeEq (Fin 2)} ∧
    (∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion (Fin 2) \ {diseaseFreeEq (Fin 2)} ∧
      HasDerivAt sol (sirField M 2 1 1 (sol t)) t) ∧
    Tendsto sol atTop (𝓝 (diseaseFreeEq (Fin 2))) ∧
    diseaseFreeEq (Fin 2) ≠ (sdag, ydag) ∧
    ¬ IsGloballyAsymptoticallyStableOn (sirField M 2 1 1)
        (sirInvariantRegion (Fin 2) \ {diseaseFreeEq (Fin 2)}) (sdag, ydag) := by
  intro G κ M sdag ydag sol
  have hM00 : M 0 0 = 0 := by simp [M, G]
  have hM01 : M 0 1 = 1 := by simp [M, G, κ]
  have hM10 : M 1 0 = 1 := by simp [M, G, κ]
  have hM11 : M 1 1 = 0 := by simp [M, G]
  have hM : M.IsIrreducible :=
    contactMatrix_isIrreducible SimpleGraph.connected_top fun i j _ ↦ expWeightMatrix_pos κ i j
  have hM_one : M *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01, hM10, hM11]
  have hR0 : 1 < reproductionNumber M 2 1 := by
    rw [reproductionNumber_def, Matrix.perronRoot_eq_of_isIrreducible_mulVec hM zero_le_one
      (fun _ ↦ zero_lt_one) hM_one]; norm_num
  have heq : sirField M 2 1 1 (sdag, ydag) = 0 := by
    ext i <;> fin_cases i <;>
      simp [sdag, ydag, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01, hM10, hM11] <;>
      norm_num
  have hsol0 : sol 0 ∈ sirInvariantRegion (Fin 2) \ {diseaseFreeEq (Fin 2)} := by
    refine ⟨mem_sirInvariantRegion_iff.mpr fun _ ↦ by dsimp [sol]; norm_num, fun h0 ↦ ?_⟩
    have h00 := congr_fun (congr_arg Prod.fst h0) 0
    simp only [sol, diseaseFreeEq_fst] at h00; norm_num at h00
  have hsol_inv : ∀ t ∈ Ici (0 : ℝ),
      sol t ∈ sirInvariantRegion (Fin 2) \ {diseaseFreeEq (Fin 2)} ∧
        HasDerivAt sol (sirField M 2 1 1 (sol t)) t := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    refine ⟨⟨mem_sirInvariantRegion_iff.mpr fun _ ↦
      ⟨by dsimp [sol]; linarith, le_rfl, by dsimp [sol]; linarith⟩, fun h0 ↦ ?_⟩, ?_⟩
    · have h00 := congr_fun (congr_arg Prod.fst h0) 0
      simp only [sol, diseaseFreeEq_fst] at h00; linarith
    · have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
      have hs : HasDerivAt (fun τ : ℝ ↦ (1 - Real.exp (-τ) : ℝ)) (Real.exp (-t)) t := by
        simpa using (hneg.exp.const_sub 1).congr_deriv (by ring)
      have hpi1 : HasDerivAt (fun τ : ℝ ↦ (fun _ : Fin 2 ↦ 1 - Real.exp (-τ)))
          (fun _ : Fin 2 ↦ Real.exp (-t)) t :=
        hasDerivAt_pi.mpr fun _ : Fin 2 ↦ hs
      have hpi2 : HasDerivAt (fun _ : ℝ ↦ (fun _ : Fin 2 ↦ (0 : ℝ)))
          (fun _ : Fin 2 ↦ (0 : ℝ)) t :=
        hasDerivAt_const t (fun _ : Fin 2 ↦ (0 : ℝ))
      refine (hpi1.prodMk hpi2).congr_deriv ?_
      ext i <;> fin_cases i <;>
        simp [sol, sirField_fst_apply, sirField_snd_apply, Matrix.mulVec, dotProduct]
  have htend : Tendsto sol atTop (𝓝 (diseaseFreeEq (Fin 2))) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hs1 : Tendsto (fun t : ℝ ↦ (fun _ : Fin 2 ↦ 1 - Real.exp (-t)))
        atTop (𝓝 (fun _ : Fin 2 ↦ (1 : ℝ))) :=
      tendsto_pi_nhds.mpr fun _ ↦ by simpa using tendsto_const_nhds.sub hexp0
    rw [diseaseFreeEq_def, nhds_prod_eq]; exact hs1.prodMk tendsto_const_nhds
  have hne_eq : diseaseFreeEq (Fin 2) ≠ (sdag, ydag) := by
    intro h0; have h00 := congr_fun (congr_arg Prod.fst h0) 0
    simp only [diseaseFreeEq_fst, sdag] at h00; norm_num at h00
  refine ⟨hR0, fun _ ↦ ⟨by norm_num, by norm_num⟩, heq, hsol0, hsol_inv, htend, hne_eq, ?_⟩
  intro hgas; rw [isGloballyAsymptoticallyStableOn_iff] at hgas
  exact hne_eq (tendsto_nhds_unique htend (hgas.2.2.2 (sol 0) hsol0 sol rfl hsol_inv))

/-- Source erratum counterexample 2 (§2.8, `lines 511–534`): for the asymmetric irreducible matrix
`M = !![0, 1 / 100; 1, 0]` with `β = 20`, `γ = 1`, `u = 1` (`R₀ = 2 > 1`) and exact endemic
equilibrium `(s†, y†) = ((7/8, 2/7), (1/8, 5/7))`, at the interior state
`p = (s†, (1/16, 1/2)) ∈ Ω`, the directional derivative of `unweightedVolterraLyapunov s† y†`
along `sirField M 20 1 1 p` is `71 / 1960 > 0`. -/
theorem unweightedVolterra_deriv_pos_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of !![(0 : ℝ), 1 / 100; 1, 0]
    let sdag : Fin 2 → ℝ := ![(7 / 8 : ℝ), 2 / 7]
    let ydag : Fin 2 → ℝ := ![(1 / 8 : ℝ), 5 / 7]
    let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (sdag, ![(1 / 16 : ℝ), 1 / 2])
    M.IsIrreducible ∧ 1 < reproductionNumber M 20 1 ∧
    (∀ i, 0 < sdag i ∧ 0 < ydag i) ∧ sirField M 20 1 1 (sdag, ydag) = 0 ∧
    (∀ i, 0 < p.1 i ∧ 0 < p.2 i ∧ p.1 i + p.2 i < 1) ∧
    HasDerivAt (fun t : ℝ ↦ unweightedVolterraLyapunov sdag ydag (p + t • sirField M 20 1 1 p))
      (71 / 1960) 0 := by
  intro M sdag ydag p
  have hM00 : M 0 0 = 0 := rfl; have hM01 : M 0 1 = 1 / 100 := rfl
  have hM10 : M 1 0 = 1 := rfl; have hM11 : M 1 1 = 0 := rfl
  have hM : M.IsIrreducible := by
    refine (Matrix.isIrreducible_iff_forall_transGen fun i j ↦ ?_).mpr fun i j ↦ ?_
    · fin_cases i <;> fin_cases j <;> simp [hM00, hM01, hM10, hM11]
    · fin_cases i <;> fin_cases j
      · exact Relation.TransGen.tail (b := 1)
          (Relation.TransGen.single (by simp [Matrix.supportDigraph_adj, hM01]))
          (by simp [Matrix.supportDigraph_adj, hM10])
      · exact Relation.TransGen.single (by simp [Matrix.supportDigraph_adj, hM01])
      · exact Relation.TransGen.single (by simp [Matrix.supportDigraph_adj, hM10])
      · exact Relation.TransGen.tail (b := 0)
          (Relation.TransGen.single (by simp [Matrix.supportDigraph_adj, hM10]))
          (by simp [Matrix.supportDigraph_adj, hM01])
  have hM_eig : M *ᵥ (![(1 : ℝ), 10]) = (1 / 10 : ℝ) • (![(1 : ℝ), 10]) := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01, hM10, hM11]; norm_num
  have hR0 : 1 < reproductionNumber M 20 1 := by
    rw [reproductionNumber_def, Matrix.perronRoot_eq_of_isIrreducible_mulVec hM (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) hM_eig]; norm_num
  have heq : sirField M 20 1 1 (sdag, ydag) = 0 := by
    ext i <;> fin_cases i <;>
      simp [sdag, ydag, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01, hM10, hM11] <;>
      norm_num
  have hf_val : sirField M 20 1 1 p = (![(3 / 80 : ℝ), 5 / 14], ![(1 / 40 : ℝ), -1 / 7]) := by
    ext i <;> fin_cases i <;>
      simp [p, sdag, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01, hM10, hM11] <;>
      norm_num
  refine ⟨hM, hR0, fun i ↦ by fin_cases i <;> simp [sdag, ydag], heq,
    fun i ↦ by fin_cases i <;> simp [p, sdag] <;> norm_num, ?_⟩
  simp_rw [hf_val]
  let v : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![(3 / 80 : ℝ), 5 / 14], ![(1 / 40 : ℝ), -1 / 7])
  have hlin_s0 : HasDerivAt (fun t : ℝ ↦ (p + t • v).1 0) (3 / 80) 0 := by
    simpa [p, sdag, v, add_comm] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (3 / 80 : ℝ)).const_add (7 / 8 : ℝ)
  have hlin_s1 : HasDerivAt (fun t : ℝ ↦ (p + t • v).1 1) (5 / 14) 0 := by
    simpa [p, sdag, v, add_comm] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (5 / 14 : ℝ)).const_add (2 / 7 : ℝ)
  have hlin_y0 : HasDerivAt (fun t : ℝ ↦ (p + t • v).2 0) (1 / 40) 0 := by
    simpa [p, v, add_comm] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (1 / 40 : ℝ)).const_add (1 / 16 : ℝ)
  have hlin_y1 : HasDerivAt (fun t : ℝ ↦ (p + t • v).2 1) (-1 / 7) 0 := by
    simpa [p, v, add_comm] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (-1 / 7 : ℝ)).const_add (1 / 2 : ℝ)
  have hd_s0 : HasDerivAt (fun t : ℝ ↦ volterraTerm (sdag 0) ((p + t • v).1 0)) 0 0 :=
    (hasDerivAt_volterraTerm_comp (a := sdag 0) (by simp [sdag])
      (by simp [p, sdag]) hlin_s0).congr_deriv (by simp [p, sdag])
  have hd_s1 : HasDerivAt (fun t : ℝ ↦ volterraTerm (sdag 1) ((p + t • v).1 1)) 0 0 :=
    (hasDerivAt_volterraTerm_comp (a := sdag 1) (by simp [sdag])
      (by simp [p, sdag]) hlin_s1).congr_deriv (by simp [p, sdag])
  have hd_y0 : HasDerivAt (fun t : ℝ ↦ volterraTerm (ydag 0) ((p + t • v).2 0))
      (-1 / 40) 0 :=
    (hasDerivAt_volterraTerm_comp (a := ydag 0) (by simp [ydag])
      (by simp [p]) hlin_y0).congr_deriv (by simp [p, ydag]; norm_num)
  have hd_y1 : HasDerivAt (fun t : ℝ ↦ volterraTerm (ydag 1) ((p + t • v).2 1))
      (3 / 49) 0 :=
    (hasDerivAt_volterraTerm_comp (a := ydag 1) (by simp [ydag])
      (by simp [p]) hlin_y1).congr_deriv (by simp [p, ydag]; norm_num)
  refine (((hd_s0.add hd_s1).add (hd_y0.add hd_y1)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by norm_num)
  simp only [unweightedVolterraLyapunov_apply, Fin.sum_univ_two, Pi.add_apply]; ring

end Counterexamples

/-! ### 3. Strict Interior Positivity on `(0, ∞)` -/

section InteriorPositivity

private lemma coord_fst_hasDerivAt {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {β γ u : ℝ}
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (h : HasDerivAt sol (sirField M β γ u (sol t)) t) (i : ι) :
    HasDerivAt (fun τ ↦ (sol τ).1 i) ((sirField M β γ u (sol t)).1 i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h)

private lemma coord_snd_hasDerivAt {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {β γ u : ℝ}
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (h : HasDerivAt sol (sirField M β γ u (sol t)) t) (i : ι) :
    HasDerivAt (fun τ ↦ (sol τ).2 i) ((sirField M β γ u (sol t)).2 i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h)

private lemma sir_fst_pos_of_pos_time {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {β γ u : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 < β) (hu : 0 < u)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hΩ : ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι)
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt sol (sirField M β γ u (sol t)) t)
    {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (sol t).1 i := by
  let C : ℝ := u + β * ∑ j, M i j
  have hC : 0 < C := add_pos_of_pos_of_nonneg hu
    (mul_nonneg hβ.le (Finset.sum_nonneg fun j _ ↦ hM i j))
  let g : ℝ → ℝ := fun τ ↦ (sol τ).1 i - (u / C) * (1 - Real.exp (-C * τ))
  have hg_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt g
      ((sirField M β γ u (sol τ)).1 i - u * Real.exp (-C * τ)) τ := fun τ hτ ↦ by
    have hd2 : HasDerivAt (fun r : ℝ ↦ (u / C) * (1 - Real.exp (-C * r)))
        (u * Real.exp (-C * τ)) τ := by
      refine ((((hasDerivAt_id τ).const_mul (-C)).exp.const_sub 1).const_mul (u / C)).congr_deriv ?_
      simp only [id_eq]; field_simp [hC.ne']
    exact (coord_fst_hasDerivAt (hderiv τ hτ) i).sub hd2
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.le (f := g)
    (f' := fun τ ↦ (sirField M β γ u (sol τ)).1 i - u * Real.exp (-C * τ)) (q := fun _ ↦ C)
    (fun τ hτ ↦ (hg_deriv τ hτ.1).continuousAt.continuousWithinAt)
    continuousOn_const intervalIntegrable_const (fun τ hτ ↦ hg_deriv τ hτ.1.le)
    (fun τ hτ ↦ by
      have hmem := mem_sirInvariantRegion_iff.mp (hΩ τ hτ.1.le)
      have hMy_le : (M *ᵥ (sol τ).2) i ≤ ∑ j, M i j := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa using mul_le_mul_of_nonneg_left
          (le_one_of_mem_sirInvariantRegion_snd (hΩ τ hτ.1.le) j) (hM i j)
      have hprod : β * (sol τ).1 i * (M *ᵥ (sol τ).2) i ≤ (β * ∑ j, M i j) * (sol τ).1 i := by
        calc β * (sol τ).1 i * (M *ᵥ (sol τ).2) i
            ≤ β * (sol τ).1 i * ∑ j, M i j :=
              mul_le_mul_of_nonneg_left hMy_le (mul_nonneg hβ.le (hmem i).1)
          _ = (β * ∑ j, M i j) * (sol τ).1 i := by ring
      have hC_mul : C * ((sol τ).1 i - (u / C) * (1 - Real.exp (-C * τ))) =
          C * (sol τ).1 i - u * (1 - Real.exp (-C * τ)) := by field_simp [hC.ne']
      dsimp only [g]; rw [sirField_fst_apply, hC_mul]; dsimp only [C]; linarith)
  have hg0 : 0 ≤ g 0 := by
    dsimp only [g]; simp only [mul_zero, Real.exp_zero, sub_self, sub_zero]
    exact (mem_sirInvariantRegion_iff.mp (hΩ 0 le_rfl) i).1
  have hgt : 0 ≤ g t := (mul_nonneg hg0 (Real.exp_pos _).le).trans hlow
  have hexp_lt : Real.exp (-C * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpos_term : 0 < (u / C) * (1 - Real.exp (-C * t)) := mul_pos (div_pos hu hC) (by linarith)
  dsimp only [g] at hgt; linarith

private lemma sir_snd_pos_of_pos_le {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {β γ u : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 < β) {sol : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hΩ : ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι)
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt sol (sirField M β γ u (sol t)) t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) {i : ι} (hy : 0 < (sol t₀).2 i) :
    0 < (sol t).2 i := by
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
    (f := fun τ ↦ (sol τ).2 i) (f' := fun τ ↦ (sirField M β γ u (sol τ)).2 i)
    (q := fun _ ↦ γ)
    (fun τ hτ ↦
      (coord_snd_hasDerivAt (hderiv τ (ht₀.trans hτ.1)) i).continuousAt.continuousWithinAt)
    continuousOn_const intervalIntegrable_const
    (fun τ hτ ↦ coord_snd_hasDerivAt (hderiv τ (ht₀.trans hτ.1.le)) i)
    (fun τ hτ ↦ by
      have hmem := mem_sirInvariantRegion_iff.mp (hΩ τ (ht₀.trans hτ.1.le))
      have hMy : 0 ≤ (M *ᵥ (sol τ).2) i := Matrix.mulVec_nonneg hM (fun j ↦ (hmem j).2.1) i
      rw [sirField_snd_apply]
      have hprod : 0 ≤ β * (sol τ).1 i * (M *ᵥ (sol τ).2) i :=
        mul_nonneg (mul_nonneg hβ.le (hmem i).1) hMy
      linarith)
  exact lt_of_lt_of_le (mul_pos hy (Real.exp_pos _)) hlow

private lemma sir_snd_pos_of_adj_of_pos_lt {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {β γ u : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hΩ : ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι)
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt sol (sirField M β γ u (sol t)) t)
    {i j : ι} (hMij : 0 < M i j) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ < t)
    (hyj : 0 < (sol t₀).2 j) : 0 < (sol t).2 i := by
  let t₁ : ℝ := (t₀ + t) / 2
  have ht₀1 : t₀ < t₁ := by dsimp [t₁]; linarith
  have ht1t : t₁ < t := by dsimp [t₁]; linarith
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt ht₀ ht₀1
  let h : ℝ → ℝ := fun τ ↦ β * M i j * (sol τ).1 i * (sol τ).2 j
  have hh_cont : ContinuousOn h (Icc t₁ t) :=
    (continuousOn_const.mul fun τ (hτ : τ ∈ Icc t₁ t) ↦
      (coord_fst_hasDerivAt
        (hderiv τ (ht₁_pos.le.trans hτ.1)) i).continuousAt.continuousWithinAt).mul
      fun τ (hτ : τ ∈ Icc t₁ t) ↦
        (coord_snd_hasDerivAt
          (hderiv τ (ht₁_pos.le.trans hτ.1)) j).continuousAt.continuousWithinAt
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht1t.le) hh_cont
  let η : ℝ := h τ₀
  have hη_pos : 0 < η := by
    have hs_pos := sir_fst_pos_of_pos_time hM hβ hu hΩ hderiv (lt_of_lt_of_le ht₁_pos hτ₀_mem.1) i
    have hy_pos := sir_snd_pos_of_pos_le hM hβ hΩ hderiv ht₀ (ht₀1.le.trans hτ₀_mem.1) hyj
    dsimp [η, h]; positivity
  let k : ℝ → ℝ := fun τ ↦ (sol τ).2 i - (η / γ) * (1 - Real.exp (-γ * (τ - t₁)))
  have hk_deriv : ∀ τ ∈ Ici t₁, HasDerivAt k
      ((sirField M β γ u (sol τ)).2 i - η * Real.exp (-γ * (τ - t₁))) τ := fun τ hτ ↦ by
    have hd2 : HasDerivAt (fun r : ℝ ↦ (η / γ) * (1 - Real.exp (-γ * (r - t₁))))
        (η * Real.exp (-γ * (τ - t₁))) τ := by
      refine (((((hasDerivAt_id τ).sub_const t₁).const_mul (-γ)).exp.const_sub 1).const_mul
        (η / γ)).congr_deriv ?_
      simp only [id_eq]; field_simp [hγ.ne']
    exact (coord_snd_hasDerivAt (hderiv τ (ht₁_pos.le.trans (mem_Ici.mp hτ))) i).sub hd2
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht1t.le (f := k)
    (f' := fun τ ↦ (sirField M β γ u (sol τ)).2 i - η * Real.exp (-γ * (τ - t₁)))
    (q := fun _ ↦ γ) (fun τ hτ ↦ (hk_deriv τ hτ.1).continuousAt.continuousWithinAt)
    continuousOn_const intervalIntegrable_const (fun τ hτ ↦ hk_deriv τ hτ.1.le)
    (fun τ hτ ↦ by
      have hτ_mem : τ ∈ Icc t₁ t := Ioo_subset_Icc_self hτ
      have hmem := mem_sirInvariantRegion_iff.mp (hΩ τ (ht₁_pos.le.trans hτ_mem.1))
      have hterm_le : h τ ≤ β * (sol τ).1 i * (M *ᵥ (sol τ).2) i := by
        have hsingle := Finset.single_le_sum (f := fun m ↦ M i m * (sol τ).2 m)
          (fun m _ ↦ mul_nonneg (hM i m) (hmem m).2.1) (Finset.mem_univ j)
        have hmul := mul_le_mul_of_nonneg_left hsingle (mul_nonneg hβ.le (hmem i).1)
        dsimp only [h, Matrix.mulVec, dotProduct]; linarith
      have hη_le : η ≤ h τ := hτ₀_min hτ_mem
      have hγ_mul : γ * ((sol τ).2 i - (η / γ) * (1 - Real.exp (-γ * (τ - t₁)))) =
          γ * (sol τ).2 i - η * (1 - Real.exp (-γ * (τ - t₁))) := by field_simp [hγ.ne']
      dsimp only [k]; rw [sirField_snd_apply, hγ_mul]; linarith)
  have hk1 : 0 ≤ k t₁ := by
    dsimp only [k]; simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    exact (mem_sirInvariantRegion_iff.mp (hΩ t₁ ht₁_pos.le) i).2.1
  have hkt : 0 ≤ k t := (mul_nonneg hk1 (Real.exp_pos _).le).trans hlow
  have hexp_lt : Real.exp (-γ * (t - t₁)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpos_term : 0 < (η / γ) * (1 - Real.exp (-γ * (t - t₁))) :=
    mul_pos (div_pos hη_pos hγ) (by linarith)
  dsimp only [k] at hkt; linarith

/-- Strict interior positivity on `(0, ∞)`: along any forward solution of `sirField M β γ u`
remaining in `sirInvariantRegion ι` with `M` irreducible, `0 < β`, `0 < γ`, `0 < u`, and
`y(0) ≠ 0`, every susceptible and infected coordinate is strictly positive for all `t > 0`. -/
theorem sir_pos_of_pos_time_of_ne_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    {β γ u : ℝ} (hM : M.IsIrreducible) (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hΩ : ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι)
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt sol (sirField M β γ u (sol t)) t)
    (hy0_ne : (sol 0).2 ≠ 0) : ∀ t > 0, ∀ i, 0 < (sol t).1 i ∧ 0 < (sol t).2 i := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, 0 < (sol 0).2 j₀ := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy0_ne
    exact ⟨j₀, lt_of_le_of_ne (mem_sirInvariantRegion_iff.mp (hΩ 0 le_rfl) j₀).2.1 (Ne.symm hj₀)⟩
  have htrans := (Matrix.isIrreducible_iff_forall_transGen hM.nonneg).mp hM
  have hprop : ∀ a b : ι, Relation.TransGen M.supportDigraph.Adj a b →
      ∀ t₀ ≥ 0, 0 < (sol t₀).2 b → ∀ t > t₀, 0 < (sol t).2 a := by
    intro a b hab; induction hab with
    | single hstep =>
        rw [Matrix.supportDigraph_adj] at hstep
        exact fun t₀ ht₀ hyb t ht ↦
          sir_snd_pos_of_adj_of_pos_lt hM.nonneg hβ hγ hu hΩ hderiv hstep ht₀ ht hyb
    | tail _ hstep ih =>
        rw [Matrix.supportDigraph_adj] at hstep; intro t₀ ht₀ hyb t ht
        let tm : ℝ := (t₀ + t) / 2
        have hyc : 0 < (sol tm).2 _ :=
          sir_snd_pos_of_adj_of_pos_lt hM.nonneg hβ hγ hu hΩ hderiv hstep ht₀
            (by dsimp [tm]; linarith) hyb
        exact ih tm (by dsimp [tm]; linarith) hyc t (by dsimp [tm]; linarith)
  intro t ht i
  exact ⟨sir_fst_pos_of_pos_time hM.nonneg hβ hu hΩ hderiv ht i,
    hprop i j₀ (htrans i j₀) 0 le_rfl hj₀ t ht⟩

end InteriorPositivity

/-! ### 4. Perron–Frobenius Weights, Dissipation Identity, and Repaired Global Stability -/

section EndemicGAS

private lemma exists_endemic_perron_weights {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {sdag ydag : ι → ℝ} (hpos : ∀ i, 0 < sdag i ∧ 0 < ydag i)
    (heq : sirField M β γ u (sdag, ydag) = 0) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (∀ i, ∑ j, (v i * γ * ydag i) *
        (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) = v i * γ * ydag i) ∧
      (∀ j, ∑ i, (v i * γ * ydag i) *
        (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) = v j * γ * ydag j) := by
  let C : Matrix ι ι ℝ := Matrix.of fun i j ↦ endemicBalanceMatrix M β γ sdag ydag i j * ydag j
  have hC_nn : ∀ i j, 0 ≤ C i j := fun i j ↦ by
    simp only [C, Matrix.of_apply, endemicBalanceMatrix_apply]
    have := hM.nonneg i j; have := (hpos i).1.le; have := (hpos i).2.le; have := (hpos j).2.le
    positivity
  have hC_irr : C.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_transGen hC_nn]
    have hM_tr := (Matrix.isIrreducible_iff_forall_transGen hM.nonneg).mp hM
    intro i j; refine Relation.TransGen.mono (fun a b hab ↦ ?_) i j (hM_tr i j)
    rw [Matrix.supportDigraph_adj] at hab ⊢
    simp only [C, Matrix.of_apply, endemicBalanceMatrix_apply]
    have := (hpos a).1; have := (hpos a).2; have := (hpos b).2; positivity
  have hCT_nn : ∀ i j, 0 ≤ Cᵀ i j := fun i j ↦ hC_nn j i
  have hCT_irr : Cᵀ.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_transGen hCT_nn]
    have hC_tr := (Matrix.isIrreducible_iff_forall_transGen hC_nn).mp hC_irr
    intro i j; induction hC_tr j i with
    | single hab =>
        rw [Matrix.supportDigraph_adj] at hab
        exact Relation.TransGen.single (by simpa [Matrix.supportDigraph_adj] using hab)
    | tail _ hab ih =>
        rw [Matrix.supportDigraph_adj] at hab
        exact ih.head (by simpa [Matrix.supportDigraph_adj] using hab)
  obtain ⟨r, _, w, hw_pos, hCTw⟩ := hCT_irr.exists_mulVec_eq_smul
  have hrow_one : ∀ i, ∑ j, C i j = 1 := fun i ↦ by
    have heq2 : β * sdag i * (M *ᵥ ydag) i - γ * ydag i = 0 := by
      simpa [sirField_snd_apply] using congr_fun (congr_arg Prod.snd heq) i
    have hsum : ∑ j, C i j = (β * sdag i * (M *ᵥ ydag) i) / (γ * ydag i) := by
      simp only [C, Matrix.of_apply, endemicBalanceMatrix_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, div_eq_one_iff_eq (mul_pos hγ (hpos i).2).ne']; linarith
  have hr_eq : r = 1 := by
    have hsum1 : ∑ j, (Cᵀ *ᵥ w) j = ∑ i, w i := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp_rw [mul_comm (C i _) (w i), ← Finset.mul_sum, hrow_one i, mul_one]
    have hsum2 : ∑ j, (Cᵀ *ᵥ w) j = r * ∑ i, w i := by
      simp only [hCTw, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hw_sum_pos : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
    exact mul_right_cancel₀ hw_sum_pos.ne' (by linarith)
  refine ⟨fun i ↦ w i / (γ * ydag i), fun i ↦ div_pos (hw_pos i) (mul_pos hγ (hpos i).2),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have hvw : w i / (γ * ydag i) * γ * ydag i = w i := by field_simp [hγ.ne', (hpos i).2.ne']
    simp only [hvw, ← Finset.mul_sum]
    rw [show (∑ j, endemicBalanceMatrix M β γ sdag ydag i j * ydag j) = ∑ j, C i j from rfl,
      hrow_one i, mul_one]
  · have hvw_j : w j / (γ * ydag j) * γ * ydag j = w j := by field_simp [hγ.ne', (hpos j).2.ne']
    simp only [hvw_j]
    have hcol : ∑ i, (w i / (γ * ydag i) * γ * ydag i) *
        (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) = (Cᵀ *ᵥ w) j := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, C, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvw_i : w i / (γ * ydag i) * γ * ydag i = w i := by field_simp [hγ.ne', (hpos i).2.ne']
      rw [hvw_i, mul_comm (w i)]
    rw [hcol, hCTw, hr_eq, one_smul]

private noncomputable def endemicDissipation {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (β γ u : ℝ) (v sdag ydag : ι → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ i, v i * u * ((p.1 i - sdag i) ^ 2 / p.1 i) +
    ∑ i, ∑ j, (v i * γ * ydag i) * (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) *
      (volterraTerm 1 (sdag i / p.1 i) +
        volterraTerm 1 ((p.1 i * p.2 j * ydag i) / (sdag i * p.2 i * ydag j)))

private lemma endemicDissipation_term_nonneg {ι : Type*} {M : Matrix ι ι ℝ} {β γ : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 < β) (hγ : 0 < γ)
    {v sdag ydag : ι → ℝ} (hv : ∀ i, 0 < v i) (heq_pos : ∀ i, 0 < sdag i ∧ 0 < ydag i)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : ∀ i, 0 < p.1 i ∧ 0 < p.2 i) (i j : ι) :
    0 ≤ (v i * γ * ydag i) * (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) *
      (volterraTerm 1 (sdag i / p.1 i) +
        volterraTerm 1 ((p.1 i * p.2 j * ydag i) / (sdag i * p.2 i * ydag j))) := by
  have := hM i j; have := (hv i).le; have := (heq_pos i).1.le
  have := (heq_pos i).2.le; have := (heq_pos j).2.le
  have hcoef : 0 ≤ (v i * γ * ydag i) *
      (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) := by
    rw [endemicBalanceMatrix_apply]; positivity
  exact mul_nonneg hcoef (add_nonneg
    (volterraTerm_nonneg zero_lt_one (div_pos (heq_pos i).1 (hp i).1))
    (volterraTerm_nonneg zero_lt_one
      (div_pos (mul_pos (mul_pos (hp i).1 (hp j).2) (heq_pos i).2)
        (mul_pos (mul_pos (heq_pos i).1 (hp i).2) (heq_pos j).2))))

private lemma endemicDissipation_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {β γ u : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {v sdag ydag : ι → ℝ} (hv : ∀ i, 0 < v i) (heq_pos : ∀ i, 0 < sdag i ∧ 0 < ydag i)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : ∀ i, 0 < p.1 i ∧ 0 < p.2 i) :
    0 ≤ endemicDissipation M β γ u v sdag ydag p :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hv i).le hu.le) (div_nonneg (sq_nonneg _) (hp i).1.le))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      endemicDissipation_term_nonneg hM hβ hγ hv heq_pos hp i j)

private lemma weightedVolterra_deriv_eq_neg_dissipation {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {v sdag ydag : ι → ℝ} (heq_pos : ∀ i, 0 < sdag i ∧ 0 < ydag i)
    (heq : sirField M β γ u (sdag, ydag) = 0)
    (hrow : ∀ i, ∑ j, (v i * γ * ydag i) *
      (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) = v i * γ * ydag i)
    (hcol : ∀ j, ∑ i, (v i * γ * ydag i) *
      (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) = v j * γ * ydag j)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (hderiv : HasDerivAt sol (sirField M β γ u (sol t)) t)
    (hpos : ∀ i, 0 < (sol t).1 i ∧ 0 < (sol t).2 i) :
    HasDerivAt (fun τ ↦ weightedVolterraLyapunov v sdag ydag (sol τ))
      (-endemicDissipation M β γ u v sdag ydag (sol t)) t := by
  have hd_i : ∀ i : ι, HasDerivAt
      (fun τ ↦ v i * volterraTerm (sdag i) ((sol τ).1 i) +
        v i * volterraTerm (ydag i) ((sol τ).2 i))
      (v i * ((1 - sdag i / (sol t).1 i) * (sirField M β γ u (sol t)).1 i +
        (1 - ydag i / (sol t).2 i) * (sirField M β γ u (sol t)).2 i)) t := fun i ↦
    (((hasDerivAt_volterraTerm_comp (heq_pos i).1.ne' (hpos i).1.ne'
      (coord_fst_hasDerivAt hderiv i)).const_mul (v i)).add
      ((hasDerivAt_volterraTerm_comp (heq_pos i).2.ne' (hpos i).2.ne'
        (coord_snd_hasDerivAt hderiv i)).const_mul (v i))).congr_deriv (by ring)
  have hd_sum : HasDerivAt (fun τ ↦ weightedVolterraLyapunov v sdag ydag (sol τ))
      (∑ i, v i * ((1 - sdag i / (sol t).1 i) * (sirField M β γ u (sol t)).1 i +
        (1 - ydag i / (sol t).2 i) * (sirField M β γ u (sol t)).2 i)) t := by
    refine (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hd_i i).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_)
    simp only [weightedVolterraLyapunov_apply, Finset.sum_apply, Finset.sum_add_distrib]
  refine hd_sum.congr_deriv ?_
  let wC : ι → ι → ℝ := fun i j ↦
    (v i * γ * ydag i) * (endemicBalanceMatrix M β γ sdag ydag i j * ydag j)
  have hlog_cancel : ∑ i, ∑ j, wC i j *
      (Real.log (sdag i / (sol t).1 i) +
        Real.log (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j))) = 0 := by
    have hterm : ∀ i j, wC i j *
        (Real.log (sdag i / (sol t).1 i) +
          Real.log (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j))) =
        wC i j * Real.log ((sol t).2 j / ydag j) - wC i j * Real.log ((sol t).2 i / ydag i) := by
      intro i j
      have hsi := (heq_pos i).1; have hyi := (heq_pos i).2; have hyj := (heq_pos j).2
      have hsti := (hpos i).1; have hyti := (hpos i).2; have hytj := (hpos j).2
      have ha_pos : 0 < sdag i / (sol t).1 i := div_pos hsi hsti
      have hb_pos : 0 < ((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j) :=
        div_pos (mul_pos (mul_pos hsti hytj) hyi) (mul_pos (mul_pos hsi hyti) hyj)
      have hprod_eq : (sdag i / (sol t).1 i) *
          (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j)) =
          ((sol t).2 j / ydag j) / ((sol t).2 i / ydag i) := by
        field_simp [hsi.ne', hyi.ne', hyj.ne', hsti.ne', hyti.ne']
      rw [← Real.log_mul ha_pos.ne' hb_pos.ne', hprod_eq,
        Real.log_div (div_pos hytj hyj).ne' (div_pos hyti hyi).ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hs1 : ∑ i, ∑ j, wC i j * Real.log ((sol t).2 j / ydag j) =
        ∑ j, (v j * γ * ydag j) * Real.log ((sol t).2 j / ydag j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j]
    have hs2 : ∑ i, ∑ j, wC i j * Real.log ((sol t).2 i / ydag i) =
        ∑ i, (v i * γ * ydag i) * Real.log ((sol t).2 i / ydag i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hrow i]
    rw [hs1, hs2, sub_self]
  have hdiss_eq : endemicDissipation M β γ u v sdag ydag (sol t) =
      ∑ i, v i * u * (((sol t).1 i - sdag i) ^ 2 / (sol t).1 i) +
      ∑ i, ∑ j, wC i j * ((sdag i / (sol t).1 i - 1) +
        (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j) - 1)) := by
    dsimp only [endemicDissipation, wC]
    have hsplit : ∀ i j, wC i j *
        (volterraTerm 1 (sdag i / (sol t).1 i) +
          volterraTerm 1 (((sol t).1 i * (sol t).2 j * ydag i) /
            (sdag i * (sol t).2 i * ydag j))) =
        wC i j * ((sdag i / (sol t).1 i - 1) +
          (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j) - 1)) -
        wC i j * (Real.log (sdag i / (sol t).1 i) +
          Real.log (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j))) := by
      intro i j; simp only [volterraTerm_apply, one_mul, div_one]; ring
    dsimp only [wC] at hsplit hlog_cancel
    simp_rw [hsplit, Finset.sum_sub_distrib]; rw [hlog_cancel, sub_zero]
  rw [hdiss_eq]
  have hy_cancel : ∑ i, (v i * γ * ydag i) * ((sol t).2 i / ydag i) =
      ∑ i, ∑ j, wC i j * ((sol t).2 j / ydag j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j]
  have hconst_expand : ∑ i, (v i * γ * ydag i) * (2 - sdag i / (sol t).1 i) =
      ∑ i, ∑ j, wC i j * (2 - sdag i / (sol t).1 i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hrow i]
  have hMy1 : ∀ i : ι, v i * (β * sdag i * (M *ᵥ (sol t).2) i) =
      ∑ j, wC i j * ((sol t).2 j / ydag j) := fun i ↦ by
    have hyi := (heq_pos i).2
    simp only [wC, endemicBalanceMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hyj := (heq_pos j).2; field_simp [hγ.ne', hyi.ne', hyj.ne']
  have hMy2 : ∀ i : ι, v i * (β * (sol t).1 i * (M *ᵥ (sol t).2) i * (ydag i / (sol t).2 i)) =
      ∑ j, wC i j * (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j)) := by
    intro i; have hsi := (heq_pos i).1; have hyi := (heq_pos i).2
    have hsti := (hpos i).1; have hyti := (hpos i).2
    simp only [wC, endemicBalanceMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hyj := (heq_pos j).2; field_simp [hγ.ne', hsi.ne', hyi.ne', hyj.ne', hsti.ne', hyti.ne']
  have hpointwise : ∀ i : ι,
      v i * ((1 - sdag i / (sol t).1 i) * (sirField M β γ u (sol t)).1 i +
        (1 - ydag i / (sol t).2 i) * (sirField M β γ u (sol t)).2 i) =
      (-(v i * u * (((sol t).1 i - sdag i) ^ 2 / (sol t).1 i)) +
        (v i * γ * ydag i) * (2 - sdag i / (sol t).1 i) -
        (v i * γ * ydag i) * ((sol t).2 i / ydag i)) +
      (∑ j, wC i j * ((sol t).2 j / ydag j) - ∑ j, wC i j *
        (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j))) := by
    intro i
    have heq1 : u * (1 - sdag i) - β * sdag i * (M *ᵥ ydag) i = 0 := by
      simpa [sirField_fst_apply] using congr_fun (congr_arg Prod.fst heq) i
    have heq2 : β * sdag i * (M *ᵥ ydag) i - γ * ydag i = 0 := by
      simpa [sirField_snd_apply] using congr_fun (congr_arg Prod.snd heq) i
    have hu_eq : u * (1 - (sol t).1 i) = u * (sdag i - (sol t).1 i) + γ * ydag i := by linarith
    have hyi := (heq_pos i).2; have hsti := (hpos i).1; have hyti := (hpos i).2
    rw [← hMy1 i, ← hMy2 i, sirField_fst_apply, sirField_snd_apply, hu_eq]
    field_simp [hsti.ne', hyti.ne', hyi.ne']; ring
  have hsum_pt : ∑ i, v i * ((1 - sdag i / (sol t).1 i) * (sirField M β γ u (sol t)).1 i +
      (1 - ydag i / (sol t).2 i) * (sirField M β γ u (sol t)).2 i) =
      -(∑ i, v i * u * (((sol t).1 i - sdag i) ^ 2 / (sol t).1 i)) +
      ∑ i, (v i * γ * ydag i) * (2 - sdag i / (sol t).1 i) -
      ∑ i, (v i * γ * ydag i) * ((sol t).2 i / ydag i) +
      ∑ i, ∑ j, wC i j * ((sol t).2 j / ydag j) -
      ∑ i, ∑ j, wC i j *
        (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j)) := by
    simp_rw [hpointwise]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  rw [hsum_pt, hy_cancel, hconst_expand]
  have h1 : (∑ i, v i * u * (((sol t).1 i - sdag i) ^ 2 / (sol t).1 i)) =
      ∑ i, u * v i * (((sol t).1 i - sdag i) ^ 2 / (sol t).1 i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i, ∑ j, wC i j * (2 - sdag i / (sol t).1 i)) -
      (∑ i, ∑ j, wC i j *
        (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j))) =
      -(∑ i, ∑ j, wC i j * ((sdag i / (sol t).1 i - 1) +
        (((sol t).1 i * (sol t).2 j * ydag i) / (sdag i * (sol t).2 i * ydag j) - 1))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [h1, h2]

private lemma fst_eq_of_endemicDissipation_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {β γ u : ℝ} (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {v sdag ydag : ι → ℝ} (hv : ∀ i, 0 < v i) (heq_pos : ∀ i, 0 < sdag i ∧ 0 < ydag i)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : ∀ i, 0 < p.1 i ∧ 0 < p.2 i)
    (hdiss : endemicDissipation M β γ u v sdag ydag p = 0) : p.1 = sdag := by
  have hsum1_nn : 0 ≤ ∑ i, v i * u * ((p.1 i - sdag i) ^ 2 / p.1 i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hv i).le hu.le) (div_nonneg (sq_nonneg _) (hp i).1.le)
  have hsum2_nn : 0 ≤ ∑ i, ∑ j, (v i * γ * ydag i) *
      (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) *
      (volterraTerm 1 (sdag i / p.1 i) +
        volterraTerm 1 ((p.1 i * p.2 j * ydag i) / (sdag i * p.2 i * ydag j))) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      endemicDissipation_term_nonneg hM hβ hγ hv heq_pos hp i j
  have hsum1_zero : ∑ i, v i * u * ((p.1 i - sdag i) ^ 2 / p.1 i) = 0 := by
    dsimp only [endemicDissipation] at hdiss; linarith
  ext i
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (hv k).le hu.le) (div_nonneg (sq_nonneg _) (hp k).1.le)).mp
    hsum1_zero i (Finset.mem_univ i)
  have hsq0 : (p.1 i - sdag i) ^ 2 = 0 :=
    (div_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (mul_pos (hv i) hu).ne')).resolve_right
      (hp i).1.ne'
  linarith [sq_eq_zero_iff.mp hsq0]

private lemma eq_endemic_of_endemicDissipation_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {v sdag ydag : ι → ℝ} (hv : ∀ i, 0 < v i) (heq_pos : ∀ i, 0 < sdag i ∧ 0 < ydag i)
    (heq : sirField M β γ u (sdag, ydag) = 0)
    {p : (ι → ℝ) × (ι → ℝ)} (hp : ∀ i, 0 < p.1 i ∧ 0 < p.2 i)
    (hp_fst0 : (sirField M β γ u p).1 = 0)
    (hdiss : endemicDissipation M β γ u v sdag ydag p = 0) : p = (sdag, ydag) := by
  have hs_eq : p.1 = sdag :=
    fst_eq_of_endemicDissipation_eq_zero hM.nonneg hβ hγ hu hv heq_pos hp hdiss
  have hsum1_nn : 0 ≤ ∑ i, v i * u * ((p.1 i - sdag i) ^ 2 / p.1 i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hv i).le hu.le) (div_nonneg (sq_nonneg _) (hp i).1.le)
  have hsum2_nn : 0 ≤ ∑ i, ∑ j, (v i * γ * ydag i) *
      (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) *
      (volterraTerm 1 (sdag i / p.1 i) +
        volterraTerm 1 ((p.1 i * p.2 j * ydag i) / (sdag i * p.2 i * ydag j))) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      endemicDissipation_term_nonneg hM.nonneg hβ hγ hv heq_pos hp i j
  have hsum2_zero : ∑ i, ∑ j, (v i * γ * ydag i) *
      (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) *
      (volterraTerm 1 (sdag i / p.1 i) +
        volterraTerm 1 ((p.1 i * p.2 j * ydag i) / (sdag i * p.2 i * ydag j))) = 0 := by
    dsimp only [endemicDissipation] at hdiss; linarith
  have hadj_ratio : ∀ i j : ι, 0 < M i j → p.2 j / ydag j = p.2 i / ydag i := fun i j hMij ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦
      endemicDissipation_term_nonneg hM.nonneg hβ hγ hv heq_pos hp k m).mp
      hsum2_zero i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      endemicDissipation_term_nonneg hM.nonneg hβ hγ hv heq_pos hp i m).mp
      hi0 j (Finset.mem_univ j)
    have hcoef_pos : 0 < (v i * γ * ydag i) *
        (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) := by
      have := hv i; have := (heq_pos i).1; have := (heq_pos i).2; have := (heq_pos j).2
      rw [endemicBalanceMatrix_apply]; positivity
    have hvol_sum0 : volterraTerm 1 (sdag i / p.1 i) +
        volterraTerm 1 ((p.1 i * p.2 j * ydag i) / (sdag i * p.2 i * ydag j)) = 0 :=
      (mul_eq_zero.mp hij0).resolve_left hcoef_pos.ne'
    have hvol2_nn := volterraTerm_nonneg zero_lt_one
      (div_pos (mul_pos (mul_pos (hp i).1 (hp j).2) (heq_pos i).2)
        (mul_pos (mul_pos (heq_pos i).1 (hp i).2) (heq_pos j).2))
    have hvol1_nn := volterraTerm_nonneg zero_lt_one (div_pos (heq_pos i).1 (hp i).1)
    have hratio1 : (p.1 i * p.2 j * ydag i) / (sdag i * p.2 i * ydag j) = 1 :=
      (volterraTerm_eq_zero_iff zero_lt_one
        (div_pos (mul_pos (mul_pos (hp i).1 (hp j).2) (heq_pos i).2)
          (mul_pos (mul_pos (heq_pos i).1 (hp i).2) (heq_pos j).2))).mp (by linarith)
    have hsi := (heq_pos i).1; have hyi := (heq_pos i).2
    have hyj := (heq_pos j).2; have hyti := (hp i).2
    rw [congr_fun hs_eq i] at hratio1
    have hcross : sdag i * p.2 j * ydag i = sdag i * p.2 i * ydag j :=
      (div_eq_one_iff_eq (mul_pos (mul_pos hsi hyti) hyj).ne').mp hratio1
    field_simp [hyj.ne', hyi.ne']; nlinarith
  have hall_ratio : ∀ i j : ι, p.2 j / ydag j = p.2 i / ydag i := by
    have htr := (Matrix.isIrreducible_iff_forall_transGen hM.nonneg).mp hM
    intro i j; induction htr i j with
    | single hab => rw [Matrix.supportDigraph_adj] at hab; exact hadj_ratio _ _ hab
    | tail _ hab ih =>
        rw [Matrix.supportDigraph_adj] at hab; exact (hadj_ratio _ _ hab).trans ih
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let c : ℝ := p.2 i₀ / ydag i₀
  have hy_scale : ∀ j : ι, p.2 j = c * ydag j := fun j ↦
    (div_eq_iff (heq_pos j).2.ne').mp (hall_ratio i₀ j)
  have hc_eq_one : c = 1 := by
    have heq1 : u * (1 - sdag i₀) - β * sdag i₀ * (M *ᵥ ydag) i₀ = 0 := by
      simpa [sirField_fst_apply] using congr_fun (congr_arg Prod.fst heq) i₀
    have heq2 : β * sdag i₀ * (M *ᵥ ydag) i₀ - γ * ydag i₀ = 0 := by
      simpa [sirField_snd_apply] using congr_fun (congr_arg Prod.snd heq) i₀
    have hp1 : u * (1 - sdag i₀) - β * sdag i₀ * (M *ᵥ (fun j ↦ c * ydag j)) i₀ = 0 := by
      have h0 : (sirField M β γ u p).1 i₀ = 0 := by rw [hp_fst0, Pi.zero_apply]
      rw [sirField_fst_apply, congr_fun hs_eq i₀] at h0
      have hy_eq : p.2 = fun j ↦ c * ydag j := funext hy_scale
      simpa only [hy_eq] using h0
    have hMc : (M *ᵥ (fun j ↦ c * ydag j)) i₀ = c * (M *ᵥ ydag) i₀ := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hMc] at hp1
    have hprod_pos : 0 < β * sdag i₀ * (M *ᵥ ydag) i₀ := by linarith [mul_pos hγ (heq_pos i₀).2]
    exact mul_right_cancel₀ hprod_pos.ne' (by linarith)
  ext i; · exact congr_fun hs_eq i
  · rw [hy_scale i, hc_eq_one, one_mul]

private lemma exists_volterra_threshold {ι : Type*} [Finite ι] [Nonempty ι]
    {v sdag ydag : ι → ℝ} (hv : ∀ i, 0 < v i) (heq_pos : ∀ i, 0 < sdag i ∧ 0 < ydag i)
    {L : ℝ} (hL : 0 < L) : ∃ m > 0, ∀ i : ι, m < sdag i ∧ m < ydag i ∧
      L < v i * (volterraTerm (sdag i) m - m) ∧ L < v i * (volterraTerm (ydag i) m - m) := by
  have _ := Fintype.ofFinite ι
  let ms : ι → ℝ := fun i ↦ sdag i * Real.exp (-(L / (v i * sdag i) + 2))
  let my : ι → ℝ := fun i ↦ ydag i * Real.exp (-(L / (v i * ydag i) + 2))
  let m : ℝ := min (Finset.univ.inf' Finset.univ_nonempty ms)
    (Finset.univ.inf' Finset.univ_nonempty my)
  have hm_pos : 0 < m := lt_min
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦ mul_pos (heq_pos i).1 (Real.exp_pos _))
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦ mul_pos (heq_pos i).2 (Real.exp_pos _))
  refine ⟨m, hm_pos, fun i ↦ ?_⟩
  have hmsi : m ≤ ms i := (min_le_left _ _).trans (Finset.inf'_le ms (Finset.mem_univ i))
  have hmyi : m ≤ my i := (min_le_right _ _).trans (Finset.inf'_le my (Finset.mem_univ i))
  have hsi := (heq_pos i).1; have hyi := (heq_pos i).2; have hvi := hv i
  have hKs : 0 < L / (v i * sdag i) + 2 := by positivity
  have hKy : 0 < L / (v i * ydag i) + 2 := by positivity
  have hms_lt : ms i < sdag i := by
    dsimp [ms]; nlinarith [Real.exp_lt_one_iff.mpr (by linarith : -(L / (v i * sdag i) + 2) < 0)]
  have hmy_lt : my i < ydag i := by
    dsimp [my]; nlinarith [Real.exp_lt_one_iff.mpr (by linarith : -(L / (v i * ydag i) + 2) < 0)]
  have hlog_s : Real.log (m / sdag i) ≤ -(L / (v i * sdag i) + 2) := by
    have hdiv : m / sdag i ≤ Real.exp (-(L / (v i * sdag i) + 2)) :=
      (div_le_iff₀ hsi).mpr (by dsimp [ms] at hmsi; rw [mul_comm]; exact hmsi)
    simpa [Real.log_exp] using Real.log_le_log (div_pos hm_pos hsi) hdiv
  have hlog_y : Real.log (m / ydag i) ≤ -(L / (v i * ydag i) + 2) := by
    have hdiv : m / ydag i ≤ Real.exp (-(L / (v i * ydag i) + 2)) :=
      (div_le_iff₀ hyi).mpr (by dsimp [my] at hmyi; rw [mul_comm]; exact hmyi)
    simpa [Real.log_exp] using Real.log_le_log (div_pos hm_pos hyi) hdiv
  refine ⟨lt_of_le_of_lt hmsi hms_lt, lt_of_le_of_lt hmyi hmy_lt, ?_, ?_⟩
  · rw [volterraTerm_apply]
    have h1 : sdag i * (L / (v i * sdag i) + 2) ≤ -sdag i * Real.log (m / sdag i) := by nlinarith
    have h2 : v i * (sdag i * (L / (v i * sdag i) + 2)) = L + 2 * (v i * sdag i) := by
      field_simp [hvi.ne', hsi.ne']
    nlinarith
  · rw [volterraTerm_apply]
    have h1 : ydag i * (L / (v i * ydag i) + 2) ≤ -ydag i * Real.log (m / ydag i) := by nlinarith
    have h2 : v i * (ydag i * (L / (v i * ydag i) + 2)) = L + 2 * (v i * ydag i) := by
      field_simp [hvi.ne', hyi.ne']
    nlinarith

private lemma volterraTerm_ge_of_le {a m r : ℝ} (ha : 0 < a) (hr : 0 < r) (hle : r ≤ m) :
    volterraTerm a m - m ≤ volterraTerm a r := by
  have hlog := Real.log_le_log (div_pos hr ha) (div_le_div_of_nonneg_right hle ha.le)
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  simp only [volterraTerm_apply]; linarith

private lemma volterraTerm_upper_bound {a r B : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hle : volterraTerm a r ≤ B) : r ≤ 2 * (a + B) := by
  rw [volterraTerm_apply] at hle
  have hlog1 := Real.log_le_sub_one_of_pos (div_pos hr (by positivity : (0 : ℝ) < 2 * a))
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog_eq : Real.log (r / a) = Real.log (r / (2 * a)) + Real.log 2 := by
    rw [← Real.log_mul (div_pos hr (by positivity)).ne' two_ne_zero]; congr 1; field_simp [ha.ne']
  have hmul : a * Real.log (r / a) ≤ r / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : Real.log (r / a) ≤ r / (2 * a)) ha.le
    have h3 : a * (r / (2 * a)) = r / 2 := by field_simp [ha.ne']
    linarith
  linarith

private lemma continuous_volterraTerm_of_pos {X : Type*} [TopologicalSpace X] {a : ℝ}
    {f : X → ℝ} (ha : 0 < a) (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    Continuous fun x ↦ volterraTerm a (f x) := by
  dsimp only [volterraTerm]
  exact (hf.sub continuous_const).sub
    (continuous_const.mul ((hf.div_const a).log fun x ↦ (div_pos (hf_pos x) ha).ne'))

private lemma antitoneOn_Ici_zero {f f' : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hle : ∀ t ≥ 0, f' t ≤ 0) : AntitoneOn f (Ici 0) := by
  have hint : interior (Ici (0 : ℝ)) = Ioi (0 : ℝ) := interior_Ici
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (hint ▸ ht).le).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := (hint ▸ ht).le; rw [(hd t ht0).deriv]; exact hle t ht0

/-- Repaired Theorem (§2.8, `lines 523–525`): when `M` is irreducible, `0 < β`, `0 < γ`,
`0 < u ≤ γ`, and `(s†, y†)` is a coordinatewise positive equilibrium of `sirField M β γ u`,
`(s†, y†)` is globally asymptotically stable on `{p ∈ sirInvariantRegion ι | p.2 ≠ 0}`. -/
theorem endemicEq_isGloballyAsymptoticallyStableOn_of_posEq {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u) (huy : u ≤ γ)
    {sdag ydag : ι → ℝ}
    (heq : (∀ i, 0 < sdag i ∧ 0 < ydag i) ∧ sirField M β γ u (sdag, ydag) = 0) :
    IsGloballyAsymptoticallyStableOn (sirField M β γ u)
      {p ∈ sirInvariantRegion ι | p.2 ≠ 0} (sdag, ydag) := by
  obtain ⟨heq_pos, heq_zero⟩ := heq
  obtain ⟨v, hv_pos, hrow, hcol⟩ := exists_endemic_perron_weights hM hβ hγ heq_pos heq_zero
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {p ∈ sirInvariantRegion ι | p.2 ≠ 0}
  have heq_in_S : (sdag, ydag) ∈ S := by
    refine ⟨mem_sirInvariantRegion_iff.mpr fun i ↦ ?_, ?_⟩
    · have heq1 : u * (1 - sdag i) - β * sdag i * (M *ᵥ ydag) i = 0 := by
        simpa [sirField_fst_apply] using congr_fun (congr_arg Prod.fst heq_zero) i
      have heq2 : β * sdag i * (M *ᵥ ydag) i - γ * ydag i = 0 := by
        simpa [sirField_snd_apply] using congr_fun (congr_arg Prod.snd heq_zero) i
      have hbal : u * (1 - sdag i) = γ * ydag i := by linarith
      have hy_le : u * ydag i ≤ u * (1 - sdag i) := by nlinarith [(heq_pos i).2]
      exact ⟨(heq_pos i).1.le, (heq_pos i).2.le, by nlinarith⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›; exact fun h0 ↦ (heq_pos i₀).2.ne' (congr_fun h0 i₀)
  have hlyap : ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ S, dist x₀ (sdag, ydag) < δ →
      ∀ sol : ℝ → (ι → ℝ) × (ι → ℝ), sol 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (sirField M β γ u (sol t)) t) →
        ∀ t ∈ Ici (0 : ℝ), dist (sol t) (sdag, ydag) < ε := by
    intro ε hε
    let r₀ : ℝ := (1 / 2 : ℝ) * min (Finset.univ.inf' Finset.univ_nonempty sdag)
      (Finset.univ.inf' Finset.univ_nonempty ydag)
    have hr₀ : 0 < r₀ := mul_pos (by norm_num) (lt_min
      ((Finset.lt_inf'_iff _).mpr fun i _ ↦ (heq_pos i).1)
      ((Finset.lt_inf'_iff _).mpr fun i _ ↦ (heq_pos i).2))
    let ε' : ℝ := min ε r₀
    have hε' : 0 < ε' := lt_min hε hr₀
    have hball_pos : ∀ p ∈ Metric.closedBall (sdag, ydag) r₀, ∀ i, r₀ ≤ p.1 i ∧ r₀ ≤ p.2 i := by
      intro p hp i
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hp
      have h1 : |p.1 i - sdag i| ≤ r₀ :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (p.1 - sdag) i).trans hp.1
      have h2 : |p.2 i - ydag i| ≤ r₀ :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (p.2 - ydag) i).trans hp.2
      have hle1 : min (Finset.univ.inf' Finset.univ_nonempty sdag)
          (Finset.univ.inf' Finset.univ_nonempty ydag) ≤ sdag i :=
        (min_le_left _ _).trans (Finset.inf'_le sdag (Finset.mem_univ i))
      have hle2 : min (Finset.univ.inf' Finset.univ_nonempty sdag)
          (Finset.univ.inf' Finset.univ_nonempty ydag) ≤ ydag i :=
        (min_le_right _ _).trans (Finset.inf'_le ydag (Finset.mem_univ i))
      have hsi : 2 * r₀ ≤ sdag i := by dsimp [r₀]; linarith
      have hyi : 2 * r₀ ≤ ydag i := by dsimp [r₀]; linarith
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1]⟩
    let K : Set ((ι → ℝ) × (ι → ℝ)) := {p | dist p (sdag, ydag) = ε'}
    have hK_compact : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_eq (continuous_id.dist continuous_const) continuous_const) ?_
      rw [Metric.isBounded_iff_subset_closedBall (sdag, ydag)]
      exact ⟨ε', fun p hp ↦ by rw [Metric.mem_closedBall]; exact le_of_eq hp⟩
    have hK_ne : K.Nonempty := by
      refine ⟨(fun i ↦ sdag i + ε', ydag), ?_⟩
      change dist (fun i ↦ sdag i + ε', ydag) (sdag, ydag) = ε'
      rw [dist_eq_norm, Prod.norm_def]
      have hfst : ‖((fun i ↦ sdag i + ε', ydag) - (sdag, ydag)).1‖ = ε' := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg hε'.le).mpr fun i ↦ ?_) ?_
        · simp [Real.norm_eq_abs, abs_of_pos hε']
        · obtain ⟨i₀⟩ := ‹Nonempty ι›
          calc ε' = ‖((fun i ↦ sdag i + ε', ydag) - (sdag, ydag)).1 i₀‖ := by
                simp [Real.norm_eq_abs, abs_of_pos hε']
            _ ≤ _ := norm_le_pi_norm _ i₀
      have hsnd : ‖((fun i ↦ sdag i + ε', ydag) - (sdag, ydag)).2‖ = 0 := by simp
      rw [hfst, hsnd, max_eq_left hε'.le]
    have hV_cont_ball : ContinuousOn (weightedVolterraLyapunov v sdag ydag)
        (Metric.closedBall (sdag, ydag) r₀) := by
      refine (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul ?_).add
        (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul ?_)
      · intro p hp
        have h1 : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) ↦ q.1 i) p :=
          ((continuous_apply i).comp continuous_fst).continuousAt
        exact ((h1.sub continuousAt_const).sub (continuousAt_const.mul ((h1.div_const (sdag i)).log
          (div_ne_zero (lt_of_lt_of_le hr₀ (hball_pos p hp i).1).ne'
            (heq_pos i).1.ne')))).continuousWithinAt
      · intro p hp
        have h2 : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) ↦ q.2 i) p :=
          ((continuous_apply i).comp continuous_snd).continuousAt
        exact ((h2.sub continuousAt_const).sub (continuousAt_const.mul ((h2.div_const (ydag i)).log
          (div_ne_zero (lt_of_lt_of_le hr₀ (hball_pos p hp i).2).ne'
            (heq_pos i).2.ne')))).continuousWithinAt
    have hK_sub : K ⊆ Metric.closedBall (sdag, ydag) r₀ := fun p hp ↦ by
      rw [Metric.mem_closedBall]; exact (le_of_eq hp).trans (min_le_right _ _)
    obtain ⟨pmin, hpmin_mem, hpmin_isMin⟩ :=
      hK_compact.exists_isMinOn hK_ne (hV_cont_ball.mono hK_sub)
    let η : ℝ := weightedVolterraLyapunov v sdag ydag pmin
    have hη_pos : 0 < η := by
      have hpmin_pos := hball_pos pmin (hK_sub hpmin_mem)
      have hne : pmin ≠ (sdag, ydag) := fun h0 ↦ by
        have hdist0 : dist pmin (sdag, ydag) = 0 := dist_eq_zero.mpr h0
        change dist pmin (sdag, ydag) = ε' at hpmin_mem; linarith
      have hnn1 : 0 ≤ ∑ i, v i * volterraTerm (sdag i) (pmin.1 i) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv_pos i).le
          (volterraTerm_nonneg (heq_pos i).1 (lt_of_lt_of_le hr₀ (hpmin_pos i).1))
      have hnn2 : 0 ≤ ∑ i, v i * volterraTerm (ydag i) (pmin.2 i) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv_pos i).le
          (volterraTerm_nonneg (heq_pos i).2 (lt_of_lt_of_le hr₀ (hpmin_pos i).2))
      refine lt_of_le_of_ne (add_nonneg hnn1 hnn2) (Ne.symm fun h0 ↦ hne ?_)
      have h0' : ∑ i, v i * volterraTerm (sdag i) (pmin.1 i) +
          ∑ i, v i * volterraTerm (ydag i) (pmin.2 i) = 0 := h0
      have hsum1 : ∑ i, v i * volterraTerm (sdag i) (pmin.1 i) = 0 := by linarith
      have hsum2 : ∑ i, v i * volterraTerm (ydag i) (pmin.2 i) = 0 := by linarith
      ext i
      · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
          (volterraTerm_nonneg (heq_pos k).1 (lt_of_lt_of_le hr₀ (hpmin_pos k).1))).mp
          hsum1 i (Finset.mem_univ i)
        exact (volterraTerm_eq_zero_iff (heq_pos i).1 (lt_of_lt_of_le hr₀ (hpmin_pos i).1)).mp
          ((mul_eq_zero.mp hi0).resolve_left (hv_pos i).ne')
      · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
          (volterraTerm_nonneg (heq_pos k).2 (lt_of_lt_of_le hr₀ (hpmin_pos k).2))).mp
          hsum2 i (Finset.mem_univ i)
        exact (volterraTerm_eq_zero_iff (heq_pos i).2 (lt_of_lt_of_le hr₀ (hpmin_pos i).2)).mp
          ((mul_eq_zero.mp hi0).resolve_left (hv_pos i).ne')
    have hV_eq_zero : weightedVolterraLyapunov v sdag ydag (sdag, ydag) = 0 := by
      simp [weightedVolterraLyapunov, volterraTerm_apply]
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hV_cont_ball
      (sdag, ydag) (Metric.mem_closedBall_self hr₀.le) η hη_pos
    refine ⟨min δ₀ ε', lt_min hδ₀_pos hε', fun x₀ hx₀S hdist0 sol hsol0 hsol t ht ↦ ?_⟩
    have hdist0_lt : dist x₀ (sdag, ydag) < ε' := lt_of_lt_of_le hdist0 (min_le_right _ _)
    have hx₀_ball : x₀ ∈ Metric.closedBall (sdag, ydag) r₀ := by
      rw [Metric.mem_closedBall]; exact hdist0_lt.le.trans (min_le_right _ _)
    have hVx0 : weightedVolterraLyapunov v sdag ydag x₀ < η := by
      have hcl := hδ₀ x₀ hx₀_ball (lt_of_lt_of_le hdist0 (min_le_left _ _))
      rw [hV_eq_zero, Real.dist_eq, sub_zero] at hcl; exact lt_of_le_of_lt (le_abs_self _) hcl
    have hsol_pos_all : ∀ τ ≥ 0, ∀ i, 0 < (sol τ).1 i ∧ 0 < (sol τ).2 i := by
      intro τ hτ; rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · rw [hsol0]; intro i
        exact ⟨lt_of_lt_of_le hr₀ (hball_pos x₀ hx₀_ball i).1,
          lt_of_lt_of_le hr₀ (hball_pos x₀ hx₀_ball i).2⟩
      · exact sir_pos_of_pos_time_of_ne_zero hM hβ hγ hu
          (fun s hs ↦ (hsol s hs).1.1) (fun s hs ↦ (hsol s hs).2) (hsol0 ▸ hx₀S.2) τ hτ_pos
    have hV_anti : AntitoneOn (fun τ ↦ weightedVolterraLyapunov v sdag ydag (sol τ)) (Ici 0) :=
      antitoneOn_Ici_zero
        (fun τ hτ ↦ weightedVolterra_deriv_eq_neg_dissipation hβ hγ heq_pos heq_zero hrow hcol
          (hsol τ hτ).2 (hsol_pos_all τ hτ))
        (fun τ hτ ↦ neg_nonpos.mpr (endemicDissipation_nonneg hM.nonneg hβ hγ hu hv_pos heq_pos
          (hsol_pos_all τ hτ)))
    by_contra hfar
    have hdist_at : ∀ τ ∈ Icc 0 t, ContinuousAt (fun r ↦ dist (sol r) (sdag, ydag)) τ :=
      fun τ hτ ↦ (hsol τ hτ.1).2.continuousAt.dist continuousAt_const
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc ht
      (fun τ hτ ↦ (hdist_at τ hτ).continuousWithinAt)
      ⟨by rw [hsol0]; exact hdist0_lt.le, (min_le_left _ _).trans (not_lt.mp hfar)⟩
    have hη_le : η ≤ weightedVolterraLyapunov v sdag ydag (sol t₁) := hpmin_isMin ht₁_eq
    have hV_le : weightedVolterraLyapunov v sdag ydag (sol t₁) ≤
        weightedVolterraLyapunov v sdag ydag x₀ := by
      simpa [hsol0] using hV_anti le_rfl ht₁_mem.1 ht₁_mem.1
    linarith
  have hattr : ∀ x₀ ∈ S, ∀ sol : ℝ → (ι → ℝ) × (ι → ℝ), sol 0 = x₀ →
      (∀ t ∈ Ici (0 : ℝ), sol t ∈ S ∧ HasDerivAt sol (sirField M β γ u (sol t)) t) →
      Tendsto sol atTop (𝓝 (sdag, ydag)) := by
    intro x₀ hx₀S sol hsol0 hsol
    let x : ℝ → (ι → ℝ) × (ι → ℝ) := fun t ↦ sol (t + 1)
    have hx_deriv : ∀ t ≥ 0, HasDerivAt x (sirField M β γ u (x t)) t := fun t ht ↦ by
      have ht1 : 0 ≤ t + 1 := by linarith [zero_lt_one (α := ℝ)]
      have hshift : HasDerivAt (fun r : ℝ ↦ r + 1) 1 t := by
        simpa using (hasDerivAt_id t).add_const (1 : ℝ)
      have hc := (hsol (t + 1) ht1).2.hasFDerivAt.comp_hasDerivAt t hshift
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hc
      exact hc
    have hx_pos : ∀ t ≥ 0, ∀ i, 0 < (x t).1 i ∧ 0 < (x t).2 i := fun t ht i ↦
      sir_pos_of_pos_time_of_ne_zero hM hβ hγ hu
        (fun s hs ↦ (hsol s hs).1.1) (fun s hs ↦ (hsol s hs).2) (hsol0 ▸ hx₀S.2)
        (t + 1) (by linarith [zero_lt_one (α := ℝ)]) i
    let V0 : ℝ := weightedVolterraLyapunov v sdag ydag (x 0)
    have hV0_nn : 0 ≤ V0 := add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv_pos i).le
        (volterraTerm_nonneg (heq_pos i).1 (hx_pos 0 le_rfl i).1))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv_pos i).le
        (volterraTerm_nonneg (heq_pos i).2 (hx_pos 0 le_rfl i).2))
    obtain ⟨m, hm_pos, hm_prop⟩ := exists_volterra_threshold hv_pos heq_pos
      (show 0 < V0 + 1 by linarith)
    let gtilde : ℝ → ℝ → ℝ := fun a r ↦ volterraTerm a (max r m) + (max (m - r) 0) ^ 2
    let Vtilde : (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦
      ∑ i, v i * gtilde (sdag i) (p.1 i) + ∑ i, v i * gtilde (ydag i) (p.2 i)
    let Wtilde : (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦
      ∑ i, v i * u * ((p.1 i - sdag i) ^ 2 / max (p.1 i) m) +
        ∑ i, ∑ j, (v i * γ * ydag i) * (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) *
          (volterraTerm 1 (sdag i / max (p.1 i) m) +
            volterraTerm 1 ((max (p.1 i) m * max (p.2 j) m * ydag i) /
              (sdag i * max (p.2 i) m * ydag j)))
    have hgtilde_cont : ∀ a > 0, Continuous (gtilde a) := fun a ha ↦
      (continuous_volterraTerm_of_pos ha (continuous_id.max continuous_const)
        fun r ↦ lt_of_lt_of_le hm_pos (le_max_right r m)).add
        (((continuous_const.sub continuous_id).max continuous_const).pow 2)
    have hVtilde_cont : Continuous Vtilde :=
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        ((hgtilde_cont (sdag i) (heq_pos i).1).comp ((continuous_apply i).comp continuous_fst))).add
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        ((hgtilde_cont (ydag i) (heq_pos i).2).comp ((continuous_apply i).comp continuous_snd)))
    have hgtilde_nn : ∀ a > 0, ∀ r : ℝ, 0 ≤ gtilde a r := fun a ha r ↦
      add_nonneg (volterraTerm_nonneg ha (lt_of_lt_of_le hm_pos (le_max_right r m))) (sq_nonneg _)
    have hgtilde_eq_of_ge : ∀ a r : ℝ, m ≤ r → gtilde a r = volterraTerm a r := fun a r hr ↦ by
      dsimp only [gtilde]
      rw [max_eq_left hr, max_eq_right (by linarith), zero_pow two_ne_zero, add_zero]
    have hsublevel_interior : ∀ p : (ι → ℝ) × (ι → ℝ), Vtilde p ≤ V0 →
        ∀ i : ι, m < p.1 i ∧ m < p.2 i := by
      intro p hpV i; refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        have hge : v i * volterraTerm (sdag i) m ≤ v i * gtilde (sdag i) (p.1 i) := by
          dsimp only [gtilde]; rw [max_eq_right hle]
          nlinarith [hv_pos i, sq_nonneg (max (m - p.1 i) 0)]
        have hs1 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hv_pos k).le
          (hgtilde_nn (sdag k) (heq_pos k).1 (p.1 k))) (Finset.mem_univ i)
        have hs2 : 0 ≤ ∑ k, v k * gtilde (ydag k) (p.2 k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
            (hgtilde_nn (ydag k) (heq_pos k).2 (p.2 k))
        have hvm : 0 ≤ v i * m := mul_nonneg (hv_pos i).le hm_pos.le
        dsimp only [Vtilde] at hpV; linarith [(hm_prop i).2.2.1]
      · by_contra hle; push Not at hle
        have hge : v i * volterraTerm (ydag i) m ≤ v i * gtilde (ydag i) (p.2 i) := by
          dsimp only [gtilde]; rw [max_eq_right hle]
          nlinarith [hv_pos i, sq_nonneg (max (m - p.2 i) 0)]
        have hs2 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hv_pos k).le
          (hgtilde_nn (ydag k) (heq_pos k).2 (p.2 k))) (Finset.mem_univ i)
        have hs1 : 0 ≤ ∑ k, v k * gtilde (sdag k) (p.1 k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
            (hgtilde_nn (sdag k) (heq_pos k).1 (p.1 k))
        have hvm : 0 ≤ v i * m := mul_nonneg (hv_pos i).le hm_pos.le
        dsimp only [Vtilde] at hpV; linarith [(hm_prop i).2.2.2]
    have hVtilde_eq_of_gt : ∀ p : (ι → ℝ) × (ι → ℝ), (∀ i, m < p.1 i ∧ m < p.2 i) →
        Vtilde p = weightedVolterraLyapunov v sdag ydag p := fun p hp ↦ by
      dsimp only [Vtilde, weightedVolterraLyapunov]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hgtilde_eq_of_ge _ _ (hp i).1.le]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hgtilde_eq_of_ge _ _ (hp i).2.le]
    have hWtilde_eq_of_gt : ∀ p : (ι → ℝ) × (ι → ℝ), (∀ i, m < p.1 i ∧ m < p.2 i) →
        Wtilde p = endemicDissipation M β γ u v sdag ydag p := fun p hp ↦ by
      dsimp only [Wtilde, endemicDissipation]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_left (hp i).1.le]
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [max_eq_left (hp i).1.le, max_eq_left (hp i).2.le, max_eq_left (hp j).2.le]
    have hV_interior : ∀ p : (ι → ℝ) × (ι → ℝ), (∀ i, 0 < p.1 i ∧ 0 < p.2 i) →
        weightedVolterraLyapunov v sdag ydag p ≤ V0 → ∀ i, m < p.1 i ∧ m < p.2 i := by
      intro p hp_pos hpV i; refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        have hge := mul_le_mul_of_nonneg_left
          (volterraTerm_ge_of_le (heq_pos i).1 (hp_pos i).1 hle) (hv_pos i).le
        have hs1 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hv_pos k).le
          (volterraTerm_nonneg (heq_pos k).1 (hp_pos k).1)) (Finset.mem_univ i)
        have hnn2 : 0 ≤ ∑ k, v k * volterraTerm (ydag k) (p.2 k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
            (volterraTerm_nonneg (heq_pos k).2 (hp_pos k).2)
        dsimp only [weightedVolterraLyapunov] at hpV; linarith [(hm_prop i).2.2.1]
      · by_contra hle; push Not at hle
        have hge := mul_le_mul_of_nonneg_left
          (volterraTerm_ge_of_le (heq_pos i).2 (hp_pos i).2 hle) (hv_pos i).le
        have hs2 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hv_pos k).le
          (volterraTerm_nonneg (heq_pos k).2 (hp_pos k).2)) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ∑ k, v k * volterraTerm (sdag k) (p.1 k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
            (volterraTerm_nonneg (heq_pos k).1 (hp_pos k).1)
        dsimp only [weightedVolterraLyapunov] at hpV; linarith [(hm_prop i).2.2.2]
    have hVtilde_x0 : Vtilde (x 0) = V0 :=
      hVtilde_eq_of_gt (x 0) (hV_interior (x 0) (hx_pos 0 le_rfl) le_rfl)
    have hK_compact : IsCompact {y : (ι → ℝ) × (ι → ℝ) | Vtilde y ≤ Vtilde (x 0)} := by
      rw [hVtilde_x0]
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hVtilde_cont continuous_const) ?_
      rw [Metric.isBounded_iff_subset_closedBall 0]
      let fB : ι → ℝ := fun i ↦ max (2 * (sdag i + V0 / v i)) (2 * (ydag i + V0 / v i))
      let B : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fB
      have hB_nn : 0 ≤ B := by
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have h0 : 0 ≤ fB i₀ := le_trans (mul_nonneg zero_le_two
          (add_nonneg (heq_pos i₀).1.le (div_nonneg hV0_nn (hv_pos i₀).le))) (le_max_left _ _)
        have hsup := Finset.le_sup' fB (Finset.mem_univ i₀); dsimp [B]; linarith
      refine ⟨B, fun p hp ↦ ?_⟩
      have hp_gt := hsublevel_interior p hp
      have hp_V : weightedVolterraLyapunov v sdag ydag p ≤ V0 := hVtilde_eq_of_gt p hp_gt ▸ hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
        pi_norm_le_iff_of_nonneg hB_nn, pi_norm_le_iff_of_nonneg hB_nn]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [Real.norm_of_nonneg (hm_pos.trans (hp_gt i).1).le]
        have h1 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hv_pos k).le
          (volterraTerm_nonneg (heq_pos k).1 (hm_pos.trans (hp_gt k).1))) (Finset.mem_univ i)
        have h2 : 0 ≤ ∑ k, v k * volterraTerm (ydag k) (p.2 k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
            (volterraTerm_nonneg (heq_pos k).2 (hm_pos.trans (hp_gt k).2))
        dsimp only [weightedVolterraLyapunov] at hp_V
        have hub := volterraTerm_upper_bound (B := V0 / v i)
          (heq_pos i).1 (hm_pos.trans (hp_gt i).1)
          ((le_div_iff₀' (hv_pos i)).mpr (by linarith))
        have hsup := Finset.le_sup' fB (Finset.mem_univ i)
        have hle_f := le_max_left (2 * (sdag i + V0 / v i)) (2 * (ydag i + V0 / v i))
        dsimp [B, fB] at *; linarith
      · rw [Real.norm_of_nonneg (hm_pos.trans (hp_gt i).2).le]
        have h2 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hv_pos k).le
          (volterraTerm_nonneg (heq_pos k).2 (hm_pos.trans (hp_gt k).2))) (Finset.mem_univ i)
        have h1 : 0 ≤ ∑ k, v k * volterraTerm (sdag k) (p.1 k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv_pos k).le
            (volterraTerm_nonneg (heq_pos k).1 (hm_pos.trans (hp_gt k).1))
        dsimp only [weightedVolterraLyapunov] at hp_V
        have hub := volterraTerm_upper_bound (B := V0 / v i)
          (heq_pos i).2 (hm_pos.trans (hp_gt i).2)
          ((le_div_iff₀' (hv_pos i)).mpr (by linarith))
        have hsup := Finset.le_sup' fB (Finset.mem_univ i)
        have hle_f := le_max_right (2 * (sdag i + V0 / v i)) (2 * (ydag i + V0 / v i))
        dsimp [B, fB] at *; linarith
    have hWtilde_cont : Continuous Wtilde := by
      have hmax1 : ∀ i, Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ max (p.1 i) m := fun i ↦
        ((continuous_apply i).comp continuous_fst).max continuous_const
      have hmax2 : ∀ i, Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ max (p.2 i) m := fun i ↦
        ((continuous_apply i).comp continuous_snd).max continuous_const
      refine (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        ((((continuous_apply i).comp continuous_fst).sub continuous_const).pow 2 |>.div (hmax1 i)
          fun p ↦ (lt_of_lt_of_le hm_pos (le_max_right _ _)).ne')).add
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ?_)
      have hq1_pos : ∀ p : (ι → ℝ) × (ι → ℝ), 0 < sdag i / max (p.1 i) m := fun p ↦
        div_pos (heq_pos i).1 (lt_of_lt_of_le hm_pos (le_max_right _ _))
      have hq2_pos : ∀ p : (ι → ℝ) × (ι → ℝ),
          0 < (max (p.1 i) m * max (p.2 j) m * ydag i) / (sdag i * max (p.2 i) m * ydag j) :=
        fun p ↦ div_pos (mul_pos (mul_pos (lt_of_lt_of_le hm_pos (le_max_right _ _))
          (lt_of_lt_of_le hm_pos (le_max_right _ _))) (heq_pos i).2)
          (mul_pos (mul_pos (heq_pos i).1 (lt_of_lt_of_le hm_pos (le_max_right _ _)))
            (heq_pos j).2)
      exact (continuous_volterraTerm_of_pos zero_lt_one
        (continuous_const.div (hmax1 i) fun p ↦ (lt_of_lt_of_le hm_pos (le_max_right _ _)).ne')
        hq1_pos).add (continuous_volterraTerm_of_pos zero_lt_one
          ((((hmax1 i).mul (hmax2 j)).mul continuous_const).div
            ((continuous_const.mul (hmax2 i)).mul continuous_const)
            fun p ↦ (mul_pos (mul_pos (heq_pos i).1 (lt_of_lt_of_le hm_pos (le_max_right _ _)))
              (heq_pos j).2).ne') hq2_pos)
    have hWtilde_nn : ∀ p, 0 ≤ Wtilde p := fun p ↦ by
      dsimp only [Wtilde]
      refine add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hv_pos i).le hu.le)
        (div_nonneg (sq_nonneg _) (hm_pos.trans_le (le_max_right _ _)).le))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      have := hM.nonneg i j; have := (hv_pos i).le; have := (heq_pos i).1.le
      have := (heq_pos i).2.le; have := (heq_pos j).2.le
      have hcoef : 0 ≤ (v i * γ * ydag i) *
          (endemicBalanceMatrix M β γ sdag ydag i j * ydag j) := by
        rw [endemicBalanceMatrix_apply]; positivity
      exact mul_nonneg hcoef (add_nonneg
        (volterraTerm_nonneg zero_lt_one
          (div_pos (heq_pos i).1 (hm_pos.trans_le (le_max_right _ _))))
        (volterraTerm_nonneg zero_lt_one (div_pos
          (mul_pos (mul_pos (hm_pos.trans_le (le_max_right _ _))
            (hm_pos.trans_le (le_max_right _ _))) (heq_pos i).2)
          (mul_pos (mul_pos (heq_pos i).1 (hm_pos.trans_le (le_max_right _ _)))
            (heq_pos j).2))))
    have hV_x_anti : AntitoneOn (fun t ↦ weightedVolterraLyapunov v sdag ydag (x t)) (Ici 0) :=
      antitoneOn_Ici_zero
        (fun t ht ↦ weightedVolterra_deriv_eq_neg_dissipation hβ hγ heq_pos heq_zero hrow hcol
          (hx_deriv t ht) (hx_pos t ht))
        (fun t ht ↦ neg_nonpos.mpr (endemicDissipation_nonneg hM.nonneg hβ hγ hu hv_pos heq_pos
          (hx_pos t ht)))
    have hx_gt : ∀ t ≥ 0, ∀ i, m < (x t).1 i ∧ m < (x t).2 i := fun t ht ↦
      hV_interior (x t) (hx_pos t ht) (hV_x_anti le_rfl ht ht)
    have hVd : ∀ t ≥ 0, HasDerivWithinAt (Vtilde ∘ x) (-Wtilde (x t)) (Ici t) t := by
      intro t ht
      have hU_open : IsOpen {q : (ι → ℝ) × (ι → ℝ) | ∀ i, m < q.1 i ∧ m < q.2 i} := by
        rw [show {q : (ι → ℝ) × (ι → ℝ) | ∀ i, m < q.1 i ∧ m < q.2 i} =
            ⋂ i : ι, (((fun q : (ι → ℝ) × (ι → ℝ) ↦ q.1 i) ⁻¹' Ioi m) ∩
              ((fun q : (ι → ℝ) × (ι → ℝ) ↦ q.2 i) ⁻¹' Ioi m)) by ext q; simp]
        exact isOpen_iInter_of_finite fun i ↦
          (isOpen_Ioi.preimage ((continuous_apply i).comp continuous_fst)).inter
            (isOpen_Ioi.preimage ((continuous_apply i).comp continuous_snd))
      have hev : (Vtilde ∘ x) =ᶠ[𝓝 t] (fun τ ↦ weightedVolterraLyapunov v sdag ydag (x τ)) := by
        filter_upwards [(hx_deriv t ht).continuousAt (hU_open.mem_nhds (hx_gt t ht))] with τ hτ
        exact hVtilde_eq_of_gt (x τ) hτ
      have hd0 := (weightedVolterra_deriv_eq_neg_dissipation hβ hγ heq_pos heq_zero hrow hcol
        (hx_deriv t ht) (hx_pos t ht)).congr_of_eventuallyEq hev
      rw [hWtilde_eq_of_gt (x t) (hx_gt t ht)]; exact hd0.hasDerivWithinAt
    have htend_x : Tendsto x atTop (𝓝 (sdag, ydag)) := by
      refine ODE.tendsto_of_lasalle (sirField_continuous M β γ u) hx_deriv hVtilde_cont
        hK_compact hWtilde_cont hWtilde_nn hVd (fun _ _ ↦ le_rfl) fun z hz_deriv hz_in ↦ ?_
      have hz_gt : ∀ t ≥ 0, ∀ i, m < (z t).1 i ∧ m < (z t).2 i := fun t ht ↦
        hsublevel_interior (z t) (hVtilde_x0 ▸ (hz_in t ht).1)
      have hz_pos : ∀ t ≥ 0, ∀ i, 0 < (z t).1 i ∧ 0 < (z t).2 i := fun t ht i ↦
        ⟨hm_pos.trans (hz_gt t ht i).1, hm_pos.trans (hz_gt t ht i).2⟩
      have hz_diss : ∀ t ≥ 0, endemicDissipation M β γ u v sdag ydag (z t) = 0 := fun t ht ↦ by
        rw [← hWtilde_eq_of_gt (z t) (hz_gt t ht)]; exact (hz_in t ht).2
      have hz_fst : ∀ t ≥ 0, (z t).1 = sdag := fun t ht ↦
        fst_eq_of_endemicDissipation_eq_zero hM.nonneg hβ hγ hu hv_pos heq_pos
          (hz_pos t ht) (hz_diss t ht)
      intro t ht
      have hz_fst_deriv : HasDerivWithinAt (fun τ ↦ (z τ).1)
          ((sirField M β γ u (z t)).1) (Ici t) t :=
        ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t
          (hz_deriv t ht)).hasDerivWithinAt
      have hz_const_deriv : HasDerivAt (fun _ : ℝ ↦ sdag) 0 t := hasDerivAt_const t sdag
      have hz_const_w : HasDerivWithinAt (fun τ ↦ (z τ).1) 0 (Ici t) t :=
        hz_const_deriv.hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun τ hτ ↦ hz_fst τ (ht.trans hτ)) (hz_fst t ht)
      have hfst0 : (sirField M β γ u (z t)).1 = 0 :=
        (uniqueDiffWithinAt_Ici t).eq_deriv _ hz_fst_deriv hz_const_w
      exact eq_endemic_of_endemicDissipation_eq_zero hM hβ hγ hu hv_pos heq_pos heq_zero
        (hz_pos t ht) hfst0 (hz_diss t ht)
    exact (htend_x.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).congr
      fun s ↦ by dsimp [x]; ring_nf
  rw [isGloballyAsymptoticallyStableOn_iff]
  exact ⟨heq_in_S, heq_zero, hlyap, hattr⟩

end EndemicGAS

end Papers.arxiv_2512_10331
