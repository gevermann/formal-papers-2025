module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory Idowu, "A Topological Proof of the
   Archimedean Axiom for Archimedean Copulas", arXiv:2501.01769,
   https://arxiv.org/abs/2501.01769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.Families
public import Papers.arxiv_2501_01769.ArchimedeanGenerator
public import Papers.arxiv_2501_01769.Defs

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Topological Proof of the Archimedean Axiom for Archimedean Copulas

This module formalizes the Section 2 Remark on idempotents, Section 3 Lemmas 3.1–3.2, and
Section 4's box-partition, mesh-refinement, and monotone-convergence proof of Theorem 2.1 (the
Archimedean axiom) from Victory Idowu, *A Topological Proof of the Archimedean Axiom for
Archimedean Copulas* (`arXiv:2501.01769v1`), together with concrete specializations to
non-continuous marginal distribution functions (`bernoulliHalfUnit` via `sklarCdf`), canonical
`PaperLib` copula families (`Copula.ofFiniteArchimedean`, `Copula.ofStrictLaplace`,
`Copula.indep`, `Copula.frechetLower`, `Copula.clayton`), and the `Copula.frechetUpper` sharpness
obstruction.

## Main declarations

* `Papers.arxiv_2501_01769.copulaPower_at_one`,
  `Papers.arxiv_2501_01769.copulaPower_succ_eq_self_at_one`,
  `Papers.arxiv_2501_01769.not_tendsto_copulaPower_at_one_zero`,
  `Papers.arxiv_2501_01769.not_archimedeanAxiom_at_one`,
  `Papers.arxiv_2501_01769.copulaPower_at_zero`,
  `Papers.arxiv_2501_01769.copulaPower_succ_eq_self_at_zero`,
  `Papers.arxiv_2501_01769.not_strictAnti_copulaPower_at_zero`,
  `Papers.arxiv_2501_01769.not_archimedeanAxiom_at_v_zero`:
  idempotent stabilization and failure of the Archimedean axiom at `{0, 1}`.
* `Papers.arxiv_2501_01769.isArchimedeanCopula_lt_right`,
  `Papers.arxiv_2501_01769.hVolume_archimedeanCopula_lt_right`,
  `Papers.arxiv_2501_01769.isArchimedeanCopula_lt_left`,
  `Papers.arxiv_2501_01769.hVolume_archimedeanCopula_lt_left`:
  repaired sharp form of Lemma 3.1.
* `Papers.arxiv_2501_01769.copulaPower_succ_le`,
  `Papers.arxiv_2501_01769.antitone_copulaPower`:
  Lemma 3.2.
* `Papers.arxiv_2501_01769.hVolume_partition_sum`,
  `Papers.arxiv_2501_01769.uniformPartition`,
  `Papers.arxiv_2501_01769.tendsto_uniformPartition_mesh_zero`,
  `Papers.arxiv_2501_01769.tendsto_hVolume_uniformPartition_prod`,
  `Papers.arxiv_2501_01769.tendsto_hVolume_partition_sum`,
  `Papers.arxiv_2501_01769.recursiveVolume`,
  `Papers.arxiv_2501_01769.recursiveVolume_antitone`:
  box-partition telescoping $H$-volume identity, strictly increasing uniform grid partitions with
  vanishing mesh, two-parameter mesh-refinement limit, and monotone recursive volume sequence
  `V_C^n(u)`.
* `Papers.arxiv_2501_01769.tendsto_copulaPower_zero`,
  `Papers.arxiv_2501_01769.tendsto_recursiveVolume_zero`,
  `Papers.arxiv_2501_01769.archimedeanAxiom_Ioo`,
  `Papers.arxiv_2501_01769.archimedeanAxiom`:
  convergence `f_n(u) → 0` and Theorem 2.1.
* `Papers.arxiv_2501_01769.bernoulliHalfUnit`,
  `Papers.arxiv_2501_01769.archimedeanAxiom_sklar_discontinuous`,
  `Papers.arxiv_2501_01769.archimedeanAxiom_ofFiniteArchimedean`,
  `Papers.arxiv_2501_01769.archimedeanAxiom_ofStrictLaplace`,
  `Papers.arxiv_2501_01769.archimedeanAxiom_clayton`,
  `Papers.arxiv_2501_01769.not_isArchimedeanCopula_frechetUpper`:
  instantiations on non-continuous marginal distributions and canonical Archimedean families, plus
  sharpness obstruction.

## Source correspondence

* Section 2, Theorem 2.1 (`main.tex:106-108, 179`):
  `archimedeanAxiom_Ioo`, `archimedeanAxiom`, `archimedeanAxiom_sklar_discontinuous`.
* Section 2, Remark (`main.tex:111-113`): `copulaPower_at_one`, `copulaPower_succ_eq_self_at_one`,
  `not_tendsto_copulaPower_at_one_zero`, `not_archimedeanAxiom_at_one`, `copulaPower_at_zero`,
  `copulaPower_succ_eq_self_at_zero`, `not_strictAnti_copulaPower_at_zero`,
  `not_archimedeanAxiom_at_v_zero`.
* Section 3, Lemma 3.1 (`main.tex:118-124`):
  `isArchimedeanCopula_lt_right`, `hVolume_archimedeanCopula_lt_right`,
  `isArchimedeanCopula_lt_left`, `hVolume_archimedeanCopula_lt_left`.
* Section 3, Lemma 3.2 (`main.tex:126-137`):
  `copulaPower_succ_le`, `antitone_copulaPower`.
* Section 4 (`main.tex:139-180`): `not_exists_discontinuous_copula`, `hVolume_partition_sum`,
  `uniformPartition`, `uniformPartition_strictMonoOn`, `tendsto_uniformPartition_mesh_zero`,
  `tendsto_hVolume_uniformPartition_prod`, `tendsto_hVolume_partition_sum`, `recursiveVolume`,
  `recursiveVolume_antitone`, `tendsto_copulaPower_zero`, `tendsto_recursiveVolume_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_01769

open Filter Function ProbabilityTheory Set Topology

/-! ### 1. Behavior at Idempotents `{0, 1}` -/

/-- At `u = 1`, every $C$-power stabilizes at `1`: `f_n(1) = 1` for all `n : ℕ`. -/
@[simp, grind =] theorem copulaPower_at_one (C : Copula) (n : ℕ) :
    copulaPower C n 1 = 1 := by
  induction n with
  | zero => exact copulaPower_zero C 1
  | succ k ih =>
    ext
    rw [coe_copulaPower_succ, ih, C.one_one]
    rfl

/-- At `u = 1`, consecutive $C$-powers satisfy `f_{n+1}(1) = f_n(1)` for all `n : ℕ`. -/
theorem copulaPower_succ_eq_self_at_one (C : Copula) (n : ℕ) :
    copulaPower C (n + 1) 1 = copulaPower C n 1 := by
  simp

/-- At `u = 1`, the $C$-power sequence `(f_n(1))` does not converge to `0`. -/
theorem not_tendsto_copulaPower_at_one_zero (C : Copula) :
    ¬ Tendsto (fun n : ℕ ↦ (copulaPower C n 1 : ℝ)) atTop (𝓝 0) := by
  intro hlim
  have h1 : Tendsto (fun n : ℕ ↦ (copulaPower C n 1 : ℝ)) atTop (𝓝 1) := by
    simp only [copulaPower_at_one, Set.Icc.coe_one]
    exact tendsto_const_nhds
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hlim
  norm_num at heq

/-- At `u = 1`, no positive $C$-power drops strictly below any `v < 1`. -/
theorem not_archimedeanAxiom_at_one (C : Copula) {v : unitInterval} (hv : (v : ℝ) < 1) :
    ¬ ∃ n : ℕ, 0 < n ∧ (copulaPower C n 1 : ℝ) < v := by
  rintro ⟨n, -, hn⟩
  rw [copulaPower_at_one, Set.Icc.coe_one] at hn
  linarith

/-- At `u = 0`, every positive $C$-power stabilizes immediately at `0`: `f_n(0) = 0` for `n ≥ 1`. -/
theorem copulaPower_at_zero (C : Copula) {n : ℕ} (hn : 0 < n) :
    copulaPower C n 0 = 0 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
    ext
    rw [coe_copulaPower_succ, C.zero_left]
    rfl

/-- At `u = 0`, consecutive positive $C$-powers satisfy `f_{n+1}(0) = f_n(0) = 0`. -/
theorem copulaPower_succ_eq_self_at_zero (C : Copula) {n : ℕ} (hn : 0 < n) :
    copulaPower C (n + 1) 0 = copulaPower C n 0 := by
  rw [copulaPower_at_zero C (Nat.succ_pos n), copulaPower_at_zero C hn]

/-- At `u = 0`, the positive $C$-power sequence `n ↦ f_{n+1}(0)` is constant `0` and not strictly
decreasing. -/
theorem not_strictAnti_copulaPower_at_zero (C : Copula) :
    ¬ StrictAnti (fun n : ℕ ↦ copulaPower C (n + 1) 0) := by
  intro hstrict
  have hlt : copulaPower C 2 0 < copulaPower C 1 0 := hstrict Nat.zero_lt_one
  rw [copulaPower_at_zero C (by omega), copulaPower_at_zero C (by omega)] at hlt
  exact lt_irrefl _ hlt

/-- At the lower idempotent `v = 0`, no $C$-power satisfies `f_n(u) < 0`. -/
theorem not_archimedeanAxiom_at_v_zero (C : Copula) (u : unitInterval) :
    ¬ ∃ n : ℕ, 0 < n ∧ (copulaPower C n u : ℝ) < (0 : unitInterval) := by
  rintro ⟨n, -, hn⟩
  exact not_lt_of_ge (unitInterval.nonneg (copulaPower C n u)) hn

/-! ### 2. Strict Contraction and Monotone Decrease -/

/-- For any Archimedean copula `C`, `C(u, v) < v` whenever `u < 1` and `0 < v`. -/
theorem isArchimedeanCopula_lt_right {C : Copula} (hC : IsArchimedeanCopula C)
    {u v : unitInterval} (hu : (u : ℝ) < 1) (hv : 0 < (v : ℝ)) : C u v < v := by
  obtain ⟨φ, hφ, hrep⟩ := isArchimedeanCopula_iff.mp hC
  rw [hrep u v, archimedeanGenOp_def]
  exact genPseudoInv_add_lt_right hφ hu hv

/-- Strict $H$-volume contraction on `[0, u] × [0, v]`: for any Archimedean copula `C`,
`V_C([0, u] × [0, v]) < v` whenever `u < 1` and `0 < v`. -/
theorem hVolume_archimedeanCopula_lt_right {C : Copula} (hC : IsArchimedeanCopula C)
    {u v : unitInterval} (hu : (u : ℝ) < 1) (hv : 0 < (v : ℝ)) :
    hVolume (copulaERealExtend C) ![0, 0] ![unitToEReal u, unitToEReal v] < v := by
  rw [hVolume_copulaERealExtend_origin]
  exact isArchimedeanCopula_lt_right hC hu hv

/-- Symmetric strict contraction: for any Archimedean copula `C`, `C(u, v) < u` whenever `0 < u`
and `v < 1`. -/
theorem isArchimedeanCopula_lt_left {C : Copula} (hC : IsArchimedeanCopula C)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : (v : ℝ) < 1) : C u v < u := by
  obtain ⟨φ, hφ, hrep⟩ := isArchimedeanCopula_iff.mp hC
  rw [hrep u v, archimedeanGenOp_def]
  exact genPseudoInv_add_lt_left hφ hu hv

/-- Symmetric strict $H$-volume contraction: for any Archimedean copula `C`,
`V_C([0, u] × [0, v]) < u` whenever `0 < u` and `v < 1`. -/
theorem hVolume_archimedeanCopula_lt_left {C : Copula} (hC : IsArchimedeanCopula C)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : (v : ℝ) < 1) :
    hVolume (copulaERealExtend C) ![0, 0] ![unitToEReal u, unitToEReal v] < u := by
  rw [hVolume_copulaERealExtend_origin]
  exact isArchimedeanCopula_lt_left hC hu hv

/-- For every copula `C`, `n : ℕ`, and `u : unitInterval`, `f_{n+1}(u) ≤ f_n(u)`. -/
theorem copulaPower_succ_le (C : Copula) (n : ℕ) (u : unitInterval) :
    copulaPower C (n + 1) u ≤ copulaPower C n u := by
  induction n with
  | zero =>
    rw [copulaPower_one, copulaPower_zero]
    exact unitInterval.le_one'
  | succ k ih =>
    exact Subtype.coe_le_coe.mp (by
      rw [coe_copulaPower_succ, coe_copulaPower_succ]
      exact C.mono_right u ih)

/-- Antitonicity of the $C$-power sequence `n ↦ copulaPower C n u`. -/
theorem antitone_copulaPower (C : Copula) (u : unitInterval) :
    Antitone (fun n : ℕ ↦ copulaPower C n u) :=
  antitone_nat_of_succ_le fun n ↦ copulaPower_succ_le C n u

/-! ### 3. Topological Volume Partitions, Mesh Refinement, and Convergence Proof -/

/-- Every bivariate copula is jointly continuous on `[0, 1]²`, so no copula has discontinuities. -/
theorem not_exists_discontinuous_copula :
    ¬ ∃ C : Copula, ¬ Continuous (Function.uncurry C) := by
  rintro ⟨C, hC⟩
  exact hC C.continuous_uncurry

/-- Exact telescoping box-partition identity: for any `H : (Fin 2 → EReal) → ℝ` and any grid
`us vs : ℕ → unitInterval` with `us 0 = 0`, `us m = u`, `vs 0 = 0`, `vs p = v`, the sum of
subrectangle $H$-volumes equals `V_H([0, u] × [0, v])`. -/
theorem hVolume_partition_sum (H : (Fin 2 → EReal) → ℝ)
    {u v : unitInterval} {m p : ℕ} (us vs : ℕ → unitInterval)
    (hu0 : us 0 = 0) (hum : us m = u) (hv0 : vs 0 = 0) (hvp : vs p = v) :
    ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range p,
        hVolume H ![unitToEReal (us k), unitToEReal (vs j)]
          ![unitToEReal (us (k + 1)), unitToEReal (vs (j + 1))] =
      hVolume H ![0, 0] ![unitToEReal u, unitToEReal v] := by
  have hinner (k : ℕ) :
      ∑ j ∈ Finset.range p,
          hVolume H ![unitToEReal (us k), unitToEReal (vs j)]
            ![unitToEReal (us (k + 1)), unitToEReal (vs (j + 1))] =
        (H ![unitToEReal (us (k + 1)), unitToEReal v] -
            H ![unitToEReal (us (k + 1)), 0]) -
          (H ![unitToEReal (us k), unitToEReal v] -
            H ![unitToEReal (us k), 0]) := by
    have hterm (j : ℕ) :
        hVolume H ![unitToEReal (us k), unitToEReal (vs j)]
            ![unitToEReal (us (k + 1)), unitToEReal (vs (j + 1))] =
          (H ![unitToEReal (us (k + 1)), unitToEReal (vs (j + 1))] -
              H ![unitToEReal (us k), unitToEReal (vs (j + 1))]) -
            (H ![unitToEReal (us (k + 1)), unitToEReal (vs j)] -
              H ![unitToEReal (us k), unitToEReal (vs j)]) := by
      rw [hVolume_two_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j ↦
      H ![unitToEReal (us (k + 1)), unitToEReal (vs j)] -
        H ![unitToEReal (us k), unitToEReal (vs j)]) p, hv0, hvp, unitToEReal_zero]
    ring
  simp_rw [hinner]
  rw [Finset.sum_range_sub (fun k ↦
    H ![unitToEReal (us k), unitToEReal v] - H ![unitToEReal (us k), 0]) m,
    hu0, hum, unitToEReal_zero, hVolume_two_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Canonical `m`-step uniform partition `u_k = (min(k, m) / m) * u` of `[0, u] ⊆ [0, 1]`. -/
@[nolint defsWithUnderscore]
def uniformPartition (u : unitInterval) (m k : ℕ) : unitInterval :=
  ⟨((min k m : ℕ) : ℝ) / m * u,
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (unitInterval.nonneg u),
    by
      have hdiv : ((min k m : ℕ) : ℝ) / m ≤ 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
        · simp
        · exact (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr (min_le_right k m))
      exact (mul_le_mul hdiv (unitInterval.le_one u) (unitInterval.nonneg u)
        zero_le_one).trans_eq (one_mul 1)⟩

/-- Real coercion of `uniformPartition u m k`. -/
theorem coe_uniformPartition_def (u : unitInterval) (m k : ℕ) :
    (uniformPartition u m k : ℝ) = ((min k m : ℕ) : ℝ) / m * u := (rfl)

@[simp, grind =] theorem uniformPartition_zero (u : unitInterval) (m : ℕ) :
    uniformPartition u m 0 = 0 := by
  ext; simp [coe_uniformPartition_def]

/-- Upper endpoint `uniformPartition u m m = u` for `m ≥ 1`. -/
theorem uniformPartition_self (u : unitInterval) {m : ℕ} (hm : 0 < m) :
    uniformPartition u m m = u := by
  ext
  rw [coe_uniformPartition_def, min_self, div_self (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

/-- Strict monotonicity `0 = u_0 < u_1 < ... < u_m = u` of `uniformPartition u m` on `{0, ..., m}`
whenever `0 < u` and `0 < m`. -/
theorem uniformPartition_strictMonoOn {u : unitInterval} (hu : 0 < (u : ℝ))
    {m : ℕ} (hm : 0 < m) : StrictMonoOn (uniformPartition u m) (Set.Iic m) := by
  intro k₁ hk₁ k₂ hk₂ hk
  change ((min k₁ m : ℕ) : ℝ) / m * u < ((min k₂ m : ℕ) : ℝ) / m * u
  rw [min_eq_left hk₁, min_eq_left hk₂]
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hk) (Nat.cast_pos.mpr hm)) hu

/-- Subinterval width `u_{k+1} - u_k = u / m` for `k < m`. -/
theorem uniformPartition_sub (u : unitInterval) {m k : ℕ} (hk : k < m) :
    (uniformPartition u m (k + 1) : ℝ) - uniformPartition u m k = (u : ℝ) / m := by
  rw [coe_uniformPartition_def, coe_uniformPartition_def, min_eq_left (Nat.succ_le_of_lt hk),
    min_eq_left hk.le, Nat.cast_add_one]
  ring

private lemma tendsto_div_nat_atTop_zero (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun m : ℕ ↦ c / m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hc hm_pos.le), div_lt_iff₀ hm_pos]
  have hlt : c / ε < m := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hm))
  have hmul : c < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
  linarith

/-- Vanishing mesh `max(u / m, v / p) → 0` as `(m, p) → ∞` for `uniformPartition`. -/
theorem tendsto_uniformPartition_mesh_zero (u v : unitInterval) :
    Tendsto (fun mp : ℕ × ℕ ↦ max ((u : ℝ) / mp.1) ((v : ℝ) / mp.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have h1 : Tendsto (fun mp : ℕ × ℕ ↦ (u : ℝ) / mp.1) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_div_nat_atTop_zero u (unitInterval.nonneg u)).comp tendsto_fst
  have h2 : Tendsto (fun mp : ℕ × ℕ ↦ (v : ℝ) / mp.2) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_div_nat_atTop_zero v (unitInterval.nonneg v)).comp tendsto_snd
  simpa using h1.max h2

/-- Two-parameter mesh-refinement limit `lim_{m, p → ∞} ∑_{k=0}^{m-1} ∑_{j=0}^{p-1} V_H(B_{k,j})
= V_H([0, u] × [0, v])` along `uniformPartition`. -/
theorem tendsto_hVolume_uniformPartition_prod (H : (Fin 2 → EReal) → ℝ) (u v : unitInterval) :
    Tendsto (fun mp : ℕ × ℕ ↦
        ∑ k ∈ Finset.range mp.1, ∑ j ∈ Finset.range mp.2,
          hVolume H ![unitToEReal (uniformPartition u mp.1 k),
              unitToEReal (uniformPartition v mp.2 j)]
            ![unitToEReal (uniformPartition u mp.1 (k + 1)),
              unitToEReal (uniformPartition v mp.2 (j + 1))])
      (atTop ×ˢ atTop) (𝓝 (hVolume H ![0, 0] ![unitToEReal u, unitToEReal v])) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0)] with mp ⟨hm, hp⟩
  exact (hVolume_partition_sum H (uniformPartition u mp.1) (uniformPartition v mp.2)
    (uniformPartition_zero u mp.1) (uniformPartition_self u hm)
    (uniformPartition_zero v mp.2) (uniformPartition_self v hp)).symm

/-- General partition-sequence convergence: for any sequence of grid partitions of
`[0, u] × [0, v]`, the subrectangle $H$-volume sum converges to `V_H([0, u] × [0, v])`. -/
theorem tendsto_hVolume_partition_sum (H : (Fin 2 → EReal) → ℝ)
    (u v : unitInterval) (m p : ℕ → ℕ) (us vs : ℕ → ℕ → unitInterval)
    (hu0 : ∀ N, us N 0 = 0) (hum : ∀ N, us N (m N) = u)
    (hv0 : ∀ N, vs N 0 = 0) (hvp : ∀ N, vs N (p N) = v) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range (m N), ∑ j ∈ Finset.range (p N),
        hVolume H ![unitToEReal (us N k), unitToEReal (vs N j)]
          ![unitToEReal (us N (k + 1)), unitToEReal (vs N (j + 1))])
      atTop (𝓝 (hVolume H ![0, 0] ![unitToEReal u, unitToEReal v])) := by
  have hconst : (fun N ↦ ∑ k ∈ Finset.range (m N), ∑ j ∈ Finset.range (p N),
      hVolume H ![unitToEReal (us N k), unitToEReal (vs N j)]
        ![unitToEReal (us N (k + 1)), unitToEReal (vs N (j + 1))]) =
      fun _ ↦ hVolume H ![0, 0] ![unitToEReal u, unitToEReal v] := by
    ext N
    exact hVolume_partition_sum H (us N) (vs N) (hu0 N) (hum N) (hv0 N) (hvp N)
  rw [hconst]
  exact tendsto_const_nhds

/-- Recursive volume function `V_C^n(u) := V_C([0, u] × [0, f_n(u)])`. -/
@[nolint defsWithUnderscore]
def recursiveVolume (C : Copula) (n : ℕ) (u : unitInterval) : ℝ :=
  hVolume (copulaERealExtend C) ![0, 0] ![unitToEReal u, unitToEReal (copulaPower C n u)]

/-- Definitional unfolding of `recursiveVolume`. -/
theorem recursiveVolume_def (C : Copula) (n : ℕ) (u : unitInterval) :
    recursiveVolume C n u =
      hVolume (copulaERealExtend C) ![0, 0] ![unitToEReal u, unitToEReal (copulaPower C n u)] :=
  (rfl)

@[simp, grind =] theorem recursiveVolume_eq (C : Copula) (n : ℕ) (u : unitInterval) :
    recursiveVolume C n u = (copulaPower C (n + 1) u : ℝ) := by
  rw [recursiveVolume_def, hVolume_copulaERealExtend_origin, coe_copulaPower_succ]

/-- Antitonicity `V_C^{n+1}(u) ≤ V_C^n(u)` of the recursive volume sequence `n ↦ V_C^n(u)`. -/
theorem recursiveVolume_antitone (C : Copula) (u : unitInterval) :
    Antitone (fun n : ℕ ↦ recursiveVolume C n u) := fun _ _ hmn ↦ by
  simp only [recursiveVolume_eq]
  exact antitone_copulaPower C u (Nat.add_le_add_right hmn 1)

/-- Convergence `lim_{n → ∞} f_n(u) = 0` for any Archimedean copula `C` and `u < 1`. -/
theorem tendsto_copulaPower_zero {C : Copula} (hC : IsArchimedeanCopula C)
    {u : unitInterval} (hu1 : (u : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (copulaPower C n u : ℝ)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ (copulaPower C n u : ℝ)
  have ha_anti : Antitone a := fun _ _ hmn ↦ antitone_copulaPower C u hmn
  rcases tendsto_atTop_of_antitone ha_anti with hbot | ⟨L, hL⟩
  · exfalso
    have hle : a 0 < 0 := by
      have hev := (tendsto_atBot.mp hbot) (-1 : ℝ)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      linarith [hN N le_rfl, unitInterval.nonneg (copulaPower C N u)]
    have hnn : 0 ≤ a 0 := unitInterval.nonneg _
    linarith
  · have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun n ↦ unitInterval.nonneg _)
    have hL_le_u : L ≤ u := by
      have h1 : a 1 = u := by simp [a]
      exact (le_of_tendsto hL (eventually_atTop.mpr ⟨1, fun n hn ↦ ha_anti hn⟩)).trans_eq h1
    have hL1 : L ≤ 1 := hL_le_u.trans hu1.le
    let Lu : unitInterval := ⟨L, hL0, hL1⟩
    have hL_unit : Tendsto (fun n : ℕ ↦ copulaPower C n u) atTop (𝓝 Lu) :=
      tendsto_subtype_rng.mpr hL
    have hcont_C : Continuous (fun v : unitInterval ↦ C u v) :=
      C.continuous_uncurry.comp (continuous_const.prodMk continuous_id)
    have hlim_C : Tendsto (fun n : ℕ ↦ C u (copulaPower C n u)) atTop (𝓝 (C u Lu)) :=
      (hcont_C.tendsto Lu).comp hL_unit
    have hlim_shift : Tendsto (fun n : ℕ ↦ C u (copulaPower C n u)) atTop (𝓝 L) := by
      have hshift : (fun n : ℕ ↦ C u (copulaPower C n u)) = fun n ↦ a (n + 1) := by
        ext n
        exact (coe_copulaPower_succ C n u).symm
      rw [hshift]
      exact (tendsto_add_atTop_iff_nat 1).mpr hL
    have hfixed : L = C u Lu := tendsto_nhds_unique hlim_shift hlim_C
    have hL_not_pos : ¬ 0 < L := fun hL_pos ↦ by
      have hlt := isArchimedeanCopula_lt_right hC hu1 (v := Lu) hL_pos
      change C u Lu < L at hlt
      linarith
    have hL_zero : L = 0 := le_antisymm (not_lt.mp hL_not_pos) hL0
    simpa [hL_zero] using hL

/-- Convergence of recursive volumes `lim_{n → ∞} V_C^n(u) = V_C([0, u] × [0, 0]) = 0` for any
Archimedean copula `C` and `u < 1`. -/
theorem tendsto_recursiveVolume_zero {C : Copula} (hC : IsArchimedeanCopula C)
    {u : unitInterval} (hu1 : (u : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ recursiveVolume C n u) atTop
      (𝓝 (hVolume (copulaERealExtend C) ![0, 0] ![unitToEReal u, 0])) := by
  have h0 : hVolume (copulaERealExtend C) ![0, 0] ![unitToEReal u, 0] = 0 := by
    simpa [unitToEReal_zero] using hVolume_copulaERealExtend_origin C u 0
  rw [h0]
  simp_rw [recursiveVolume_eq]
  exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_copulaPower_zero hC hu1)

/-- Sharp `[0, 1) × (0, 1]` Archimedean axiom for Archimedean copulas: for any Archimedean copula
`C`, any `u ∈ [0, 1)`, and any `v ∈ (0, 1]`, there exists `n : ℕ` with `0 < n` such that
`f_n(u) < v`. -/
theorem archimedeanAxiom {C : Copula} (hC : IsArchimedeanCopula C)
    {u v : unitInterval} (hu1 : (u : ℝ) < 1) (hv0 : 0 < (v : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (copulaPower C n u : ℝ) < v := by
  have hlim := tendsto_copulaPower_zero hC hu1
  have hev := eventually_atTop.mp (hlim (Iio_mem_nhds hv0))
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, by omega, hN (max N 1) (le_max_left N 1)⟩

/-- Interior `(0, 1) × (0, 1)` Archimedean axiom for Archimedean copulas: for any Archimedean
copula `C` and any `u, v ∈ (0, 1)`, there exists `n : ℕ` with `0 < n` such that `f_n(u) < v`. -/
theorem archimedeanAxiom_Ioo {C : Copula} (hC : IsArchimedeanCopula C)
    {u v : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo 0 1) (hv : (v : ℝ) ∈ Set.Ioo 0 1) :
    ∃ n : ℕ, 0 < n ∧ (copulaPower C n u : ℝ) < v :=
  archimedeanAxiom hC hu.2 hv.1

/-! ### 4. Discontinuous Marginal CDFs, Canonical Archimedean Families, and Sharpness -/

/-- Discrete Bernoulli`(1/2)` univariate cumulative distribution function on `EReal`:
`0` on `[-∞, 0)`, `1/2` on `[0, 1)`, and `1` on `[1, +∞]`. -/
@[nolint defsWithUnderscore]
def bernoulliHalfUnit (x : EReal) : unitInterval :=
  if x < 0 then 0 else if x < 1 then ⟨1 / 2, by norm_num, by norm_num⟩ else 1

/-- Definitional unfolding of `bernoulliHalfUnit`. -/
theorem bernoulliHalfUnit_def (x : EReal) :
    bernoulliHalfUnit x =
      if x < 0 then 0 else if x < 1 then ⟨1 / 2, by norm_num, by norm_num⟩ else 1 := (rfl)

/-- `bernoulliHalfUnit` satisfies `IsUnivariateCdf` while having jump discontinuities at `0` and
`1`. -/
theorem isUnivariateCdf_bernoulliHalfUnit :
    IsUnivariateCdf bernoulliHalfUnit ∧
      ¬ Continuous (fun t : ℝ ↦ (bernoulliHalfUnit (t : EReal) : ℝ)) := by
  refine ⟨isUnivariateCdf_iff.mpr ⟨?_, ?_, fun x y hxy ↦ ?_, fun t ↦ ?_⟩, fun hcont ↦ ?_⟩
  · rw [bernoulliHalfUnit_def, ite_eq_left (by decide : (⊥ : EReal) < 0)]
  · rw [bernoulliHalfUnit_def, ite_eq_right (by decide : ¬ (⊤ : EReal) < 0),
      ite_eq_right (by decide : ¬ (⊤ : EReal) < 1)]
  · change (bernoulliHalfUnit x : ℝ) ≤ bernoulliHalfUnit y
    rw [bernoulliHalfUnit_def, bernoulliHalfUnit_def]
    by_cases hy0 : y < 0
    · rw [ite_eq_left hy0, ite_eq_left (hxy.trans_lt hy0)]
    · rw [ite_eq_right hy0]
      by_cases hx0 : x < 0
      · rw [ite_eq_left hx0]
        by_cases hy1 : y < 1
        · rw [ite_eq_left hy1]; norm_num
        · rw [ite_eq_right hy1]; norm_num
      · rw [ite_eq_right hx0]
        by_cases hy1 : y < 1
        · rw [ite_eq_left hy1, ite_eq_left (hxy.trans_lt hy1)]
        · rw [ite_eq_right hy1]
          by_cases hx1 : x < 1
          · rw [ite_eq_left hx1]; norm_num
          · rw [ite_eq_right hx1]
  · rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hev : ∀ᶠ s : ℝ in 𝓝 t, (bernoulliHalfUnit (s : EReal) : ℝ) = 0 := by
        filter_upwards [isOpen_Iio.mem_nhds ht0] with s hs
        have hsE : (s : EReal) < 0 := by simpa using EReal.coe_lt_coe_iff.mpr hs
        rw [bernoulliHalfUnit_def, ite_eq_left hsE, Set.Icc.coe_zero]
      exact ((continuousAt_const (y := (0 : ℝ))).congr
        (hev.mono fun _ hs ↦ hs.symm)).continuousWithinAt
    · have hev : ∀ᶠ s : ℝ in 𝓝[≥] (0 : ℝ), (bernoulliHalfUnit (s : EReal) : ℝ) = 1 / 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)] with s hs0 hs1
        have hs0E : ¬ (s : EReal) < 0 := not_lt.mpr (by simpa using EReal.coe_le_coe_iff.mpr hs0)
        have hs1E : (s : EReal) < 1 := by simpa using EReal.coe_lt_coe_iff.mpr hs1
        rw [bernoulliHalfUnit_def, ite_eq_right hs0E, ite_eq_left hs1E]
      have hval : (bernoulliHalfUnit ((0 : ℝ) : EReal) : ℝ) = 1 / 2 := by
        rw [EReal.coe_zero, bernoulliHalfUnit_def, ite_eq_right (lt_irrefl _),
          ite_eq_left (by norm_num : (0 : EReal) < 1)]
      exact (continuousWithinAt_const (b := (1 / 2 : ℝ))).congr_of_eventuallyEq hev hval
    · rcases lt_or_ge t 1 with ht1 | ht1
      · have hev : ∀ᶠ s : ℝ in 𝓝[≥] t, (bernoulliHalfUnit (s : EReal) : ℝ) = 1 / 2 := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht1)] with s hst hs1
          have hs0E : ¬ (s : EReal) < 0 :=
            not_lt.mpr (by simpa using EReal.coe_le_coe_iff.mpr (ht0.le.trans hst))
          have hs1E : (s : EReal) < 1 := by simpa using EReal.coe_lt_coe_iff.mpr hs1
          rw [bernoulliHalfUnit_def, ite_eq_right hs0E, ite_eq_left hs1E]
        have hval : (bernoulliHalfUnit (t : EReal) : ℝ) = 1 / 2 := by
          have ht0E : ¬ (t : EReal) < 0 :=
            not_lt.mpr (by simpa using EReal.coe_le_coe_iff.mpr ht0.le)
          have ht1E : (t : EReal) < 1 := by simpa using EReal.coe_lt_coe_iff.mpr ht1
          rw [bernoulliHalfUnit_def, ite_eq_right ht0E, ite_eq_left ht1E]
        exact (continuousWithinAt_const (b := (1 / 2 : ℝ))).congr_of_eventuallyEq hev hval
      · have hev : ∀ s ∈ Set.Ici t,
            (bernoulliHalfUnit (s : EReal) : ℝ) = 1 := fun s hs ↦ by
          have hs1 : (1 : ℝ) ≤ s := ht1.trans hs
          have hs0E : ¬ (s : EReal) < 0 :=
            not_lt.mpr (by simpa using EReal.coe_le_coe_iff.mpr (zero_le_one.trans hs1))
          have hs1E : ¬ (s : EReal) < 1 :=
            not_lt.mpr (by simpa using EReal.coe_le_coe_iff.mpr hs1)
          rw [bernoulliHalfUnit_def, ite_eq_right hs0E, ite_eq_right hs1E, Set.Icc.coe_one]
        exact (continuousWithinAt_const (b := (1 : ℝ))).congr hev (hev t le_rfl)
  · have hopen :
        IsOpen ((fun t : ℝ ↦ (bernoulliHalfUnit (t : EReal) : ℝ)) ⁻¹' Set.Ioi (1 / 4)) :=
      isOpen_Ioi.preimage hcont
    have h0mem :
        (0 : ℝ) ∈ (fun t : ℝ ↦ (bernoulliHalfUnit (t : EReal) : ℝ)) ⁻¹' Set.Ioi (1 / 4) := by
      simp only [Set.mem_preimage, Set.mem_Ioi, EReal.coe_zero, bernoulliHalfUnit_def, lt_irrefl,
        ↓reduceIte, show (0 : EReal) < 1 by norm_num]
      norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    have hneg_mem : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith
    have hgt : (1 / 4 : ℝ) < (bernoulliHalfUnit ((-ε / 2 : ℝ) : EReal) : ℝ) := hball hneg_mem
    have hlt0 : ((-ε / 2 : ℝ) : EReal) < 0 := by
      simpa using EReal.coe_lt_coe_iff.mpr (by linarith : -ε / 2 < (0 : ℝ))
    rw [bernoulliHalfUnit_def, ite_eq_left hlt0, Set.Icc.coe_zero] at hgt
    linarith

/-- Discontinuous joint-CDF instantiation: for any Archimedean copula `C`, the bivariate Sklar
distribution `F(x, y) = C(G(x), G(y))` built from the discontinuous Bernoulli`(1/2)` marginal
`G = bernoulliHalfUnit` is a valid `2`-dimensional CDF (`IsMultivariateCdf 2 F`), is discontinuous
on `ℝ × ℝ`, and satisfies the Archimedean axiom whenever `x < 1` and `0 ≤ y` in `EReal`
(`x ∈ [-∞, 1)`, `y ∈ [0, +∞]`). -/
theorem archimedeanAxiom_sklar_discontinuous {C : Copula} (hC : IsArchimedeanCopula C) :
    IsMultivariateCdf 2
        (sklarCdf (MultivariateCopula.equivBivariate.symm C) (fun _ ↦ bernoulliHalfUnit)) ∧
      ¬ Continuous (fun p : ℝ × ℝ ↦
        sklarCdf (MultivariateCopula.equivBivariate.symm C) (fun _ ↦ bernoulliHalfUnit)
          ![(p.1 : EReal), (p.2 : EReal)]) ∧
      ∀ ⦃x y : EReal⦄, x < 1 → 0 ≤ y →
        ∃ n : ℕ, 0 < n ∧ (copulaPower C n (bernoulliHalfUnit x) : ℝ) < bernoulliHalfUnit y := by
  have hber := isUnivariateCdf_bernoulliHalfUnit
  refine ⟨isMultivariateCdf_sklarCdf _ fun _ ↦ hber.1, fun hcont ↦ hber.2 ?_,
    fun x y hx1 hy0 ↦ ?_⟩
  · have h1 : bernoulliHalfUnit (1 : EReal) = 1 := by
      rw [bernoulliHalfUnit_def, ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
    have hslice : (fun t : ℝ ↦ (bernoulliHalfUnit (t : EReal) : ℝ)) =
        fun t : ℝ ↦
          sklarCdf (MultivariateCopula.equivBivariate.symm C) (fun _ ↦ bernoulliHalfUnit)
            ![(t : EReal), ((1 : ℝ) : EReal)] := by
      ext t
      simp [sklarCdf_def, MultivariateCopula.equivBivariate_symm_apply, h1]
    rw [hslice]
    exact hcont.comp (continuous_id.prodMk continuous_const)
  · have hu1 : (bernoulliHalfUnit x : ℝ) < 1 := by
      rw [bernoulliHalfUnit_def]
      by_cases hx0 : x < 0
      · rw [ite_eq_left hx0]; norm_num
      · rw [ite_eq_right hx0, ite_eq_left hx1]; norm_num
    have hv0 : 0 < (bernoulliHalfUnit y : ℝ) := by
      rw [bernoulliHalfUnit_def, ite_eq_right (not_lt.mpr hy0)]
      by_cases hy1 : y < 1
      · rw [ite_eq_left hy1]; norm_num
      · rw [ite_eq_right hy1]; norm_num
    exact archimedeanAxiom hC hu1 hv0

/-- The Archimedean axiom holds for every finite Archimedean copula
`Copula.ofFiniteArchimedean φ hφ`. -/
theorem archimedeanAxiom_ofFiniteArchimedean (φ : ℝ → ℝ)
    (hφ : IsFiniteArchimedeanGenerator φ)
    {u v : unitInterval} (hu1 : (u : ℝ) < 1) (hv0 : 0 < (v : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (copulaPower (Copula.ofFiniteArchimedean φ hφ) n u : ℝ) < v :=
  archimedeanAxiom (isArchimedeanCopula_ofFiniteArchimedean φ hφ) hu1 hv0

/-- The Archimedean axiom holds for every strict Archimedean copula
`Copula.ofStrictLaplace ψ hψ`. -/
theorem archimedeanAxiom_ofStrictLaplace (ψ : ℝ → ℝ)
    (hψ : IsStrictLaplaceGenerator ψ)
    {u v : unitInterval} (hu1 : (u : ℝ) < 1) (hv0 : 0 < (v : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (copulaPower (Copula.ofStrictLaplace ψ hψ) n u : ℝ) < v :=
  archimedeanAxiom (isArchimedeanCopula_ofStrictLaplace ψ hψ) hu1 hv0

/-- Joint intended-domain instantiation on the independence copula `Copula.indep`. -/
theorem archimedeanAxiom_indep {u v : unitInterval} (hu1 : (u : ℝ) < 1) (hv0 : 0 < (v : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (copulaPower Copula.indep n u : ℝ) < v := by
  rw [← Copula.ofStrictLaplace_expLaplaceGen]
  exact archimedeanAxiom_ofStrictLaplace expLaplaceGen isStrictLaplaceGenerator_expLaplaceGen
    hu1 hv0

/-- Joint intended-domain instantiation on the Fréchet–Hoeffding lower bound
`Copula.frechetLower`. -/
theorem archimedeanAxiom_frechetLower {u v : unitInterval}
    (hu1 : (u : ℝ) < 1) (hv0 : 0 < (v : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (copulaPower Copula.frechetLower n u : ℝ) < v := by
  rw [← Copula.ofFiniteArchimedean_lukasiewiczGen]
  exact archimedeanAxiom_ofFiniteArchimedean lukasiewiczGen
    isFiniteArchimedeanGenerator_lukasiewiczGen hu1 hv0

/-- Joint intended-domain instantiation on the Clayton copula family `Copula.clayton θ hθ`
(`θ > 0`). -/
theorem archimedeanAxiom_clayton {θ : ℝ} (hθ : 0 < θ) {u v : unitInterval}
    (hu1 : (u : ℝ) < 1) (hv0 : 0 < (v : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (copulaPower (Copula.clayton θ hθ) n u : ℝ) < v := by
  have hclay : Copula.clayton θ hθ =
      Copula.ofStrictLaplace (claytonGen θ) (isStrictLaplaceGenerator_claytonGen hθ) := by
    ext x y
    rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx_pos
    · have hx : x = 0 := Subtype.ext hx0.symm
      subst hx; simp
    · rcases eq_or_lt_of_le (unitInterval.nonneg y) with hy0 | hy_pos
      · have hy : y = 0 := Subtype.ext hy0.symm
        subst hy; simp
      · rw [Copula.clayton_apply_of_pos hθ hx_pos hy_pos,
          Copula.ofStrictLaplace_apply_of_pos (isStrictLaplaceGenerator_claytonGen hθ)
            hx_pos hy_pos,
          strictLaplaceInv_claytonGen hθ ⟨hx_pos, x.2.2⟩,
          strictLaplaceInv_claytonGen hθ ⟨hy_pos, y.2.2⟩, claytonGen_apply]
        congr 1
        field_simp [hθ.ne']
        ring
  rw [hclay]
  exact archimedeanAxiom_ofStrictLaplace (claytonGen θ) (isStrictLaplaceGenerator_claytonGen hθ)
    hu1 hv0

/-- Non-Archimedean sharpness obstruction: `Copula.frechetUpper` fixes every point under
`copulaPower` and hence fails `IsArchimedeanCopula`. -/
theorem not_isArchimedeanCopula_frechetUpper : ¬ IsArchimedeanCopula Copula.frechetUpper := by
  intro harch
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hpow : ∀ n : ℕ, 0 < n → copulaPower Copula.frechetUpper n half = half := by
    intro n hn
    induction n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ k ih =>
      cases k with
      | zero => exact copulaPower_one Copula.frechetUpper half
      | succ m =>
        ext
        rw [coe_copulaPower_succ, ih (Nat.succ_pos m), Copula.frechetUpper_apply, min_self]
  obtain ⟨n, hn, hlt⟩ := archimedeanAxiom harch (u := half) (v := half) (by norm_num [half])
    (by norm_num [half])
  rw [hpow n hn] at hlt
  exact lt_irrefl _ hlt

end Papers.arxiv_2501_01769
