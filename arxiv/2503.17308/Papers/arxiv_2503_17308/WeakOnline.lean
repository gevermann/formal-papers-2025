module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Sun, Mathieu Roget, Giuseppe Di
   Molfetta, Hachem Kadri, "On Quantum Perceptron Learning via Quantum Search",
   arXiv:2503.17308, https://arxiv.org/abs/2503.17308, DOI:
   https://doi.org/10.1007/s42484-026-00406-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Perceptron
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2503_17308.VersionSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantum Oracles and Weak Online Learning (Algorithms 1 & 2)

Formalization of the quantum perceptron query models (Section 2.2, `main.tex:71-95`, Eqns. (2)–(3))
and the weak online learning algorithms (Section 4, `main.tex:199-273`, Algorithms 1 & 2, Eqn. (6))
in Xiaoyu Sun, Mathieu Roget, Giuseppe Di Molfetta, and Hachem Kadri, *On Quantum Perceptron
Learning via Quantum Search* (`arXiv:2503.17308`).

## Main definitions

* `Papers.arxiv_2503_17308.misclassificationOracle` and
  `Papers.arxiv_2503_17308.misclassificationBitOracle`: phase and bit quantum misclassification
  oracles `F_w` (`main.tex:81-87`, Eqn. (2)).
* `Papers.arxiv_2503_17308.versionSpaceIndicator` and
  `Papers.arxiv_2503_17308.versionSpaceOracle`: version-space quantum oracle `G_𝒮`
  (`main.tex:90-92`, Eqn. (3)).
* `Papers.arxiv_2503_17308.ellipsoidStep` and `Papers.arxiv_2503_17308.ellipsoidTrace`:
  Online Quantum Ellipsoid updates (`main.tex:211-229`, Algorithm 1).
* `Papers.arxiv_2503_17308.cuttingPlaneBody` and `Papers.arxiv_2503_17308.cuttingPlaneOracle`:
  convex feasible body `𝒫_t` and Boolean membership oracle `𝒪_{𝒫_t}` (`main.tex:238-240`, Eqn. (6),
  Algorithm 2).

## Main results

* `Papers.arxiv_2503_17308.grover_unique_misclassified`,
  `Papers.arxiv_2503_17308.grover_multi_misclassified_prob`, and
  `Papers.arxiv_2503_17308.grover_multi_misclassified_avg_ge_quarter`: Grover search guarantees
  for single and unknown-count misclassified examples (`main.tex:73, 204, 220`).
* `Papers.arxiv_2503_17308.classical_online_perceptron_mistake_bound`: Novikoff mistake bound
  `≤ 1 / γ²` via `Cslib`'s `mistakes_perceptron_le` (`main.tex:57, 73`).
* `Papers.arxiv_2503_17308.weakOnline_union_bound`: repetition and union bound
  `r * (3/4)^m ≤ ε` (`main.tex:204, 218, 259`).
* `Papers.arxiv_2503_17308.volume_ellipsoid_centralCut_lt_exp_neg_inv_two_D`: sharper volume
  contraction `V(ℰ') < exp(-1 / (2D)) * V(ℰ)` for `D ≥ 2` (`main.tex:207`).
* `Papers.arxiv_2503_17308.algorithm_1_ellipsoid_termination`: stopping criterion
  `r = ⌈2 D² ln(D / γ)⌉` for Algorithm 1 (`main.tex:206-229`).
* `Papers.arxiv_2503_17308.cuttingPlaneOracle_eq_false_iff` and
  `Papers.arxiv_2503_17308.algorithm_2_cutting_plane_termination`: Eqn. (6) equivalence and
  stopping criterion `r = ⌈D log_{3/2}(D / γ)⌉` for Algorithm 2 (`main.tex:231-273`).
-/

public section

namespace Papers.arxiv_2503_17308

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Matrix

/-! ### Quantum Query Oracles (Section 2.2, Eqns. (2)–(3), `main.tex:80-95`) -/

/-- The online quantum perceptron phase oracle `F_w` (`main.tex:81-85`, Eqn. (2)), built directly
on `Cslib.Quantum.phaseOracle` for the Boolean misclassification predicate `misclassified ds w`. -/
noncomputable def misclassificationOracle {D N : ℕ} {W : Type*}
    (ds : PerceptronDataset D N) (w : EuclideanSpace ℝ (Fin D)) :
    Cslib.Quantum.State N W →ₗ[ℂ] Cslib.Quantum.State N W :=
  Cslib.Quantum.phaseOracle (misclassified ds w)

/-- Action of `misclassificationOracle` on a control-`1` computational basis state (`main.tex:83`,
Eqn. (2)): `F_w |i, 1, anc⟩ = (-1)^{f_w(x_i, y_i)} |i, 1, anc⟩`. -/
theorem misclassificationOracle_ket {D N : ℕ} {W : Type*} [DecidableEq W]
    (ds : PerceptronDataset D N) (w : EuclideanSpace ℝ (Fin D)) (i : Fin N) (anc : W) :
    misclassificationOracle ds w (Cslib.Quantum.ket (i, true, anc)) =
      (if misclassified ds w i then (-1 : ℂ) else 1) • Cslib.Quantum.ket (i, true, anc) := by
  ext ⟨j, b, a⟩
  simp only [misclassificationOracle, Cslib.Quantum.phaseOracle_apply, Cslib.Quantum.ket_apply,
    PiLp.smul_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : j = i ∧ b = true ∧ a = anc
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp
  · simp [h]

/-- The equivalent bit-oracle unitary `|i, b⟩ ↦ |i, b ⊕ f_w(x_i, y_i)⟩` (`main.tex:87`). -/
noncomputable def misclassificationBitOracle {D N : ℕ}
    (ds : PerceptronDataset D N) (w : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℂ (Fin N × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Bool) where
  toFun ψ := WithLp.toLp 2 fun p ↦ ψ.ofLp (p.1, xor p.2 (misclassified ds w p.1))
  invFun ψ := WithLp.toLp 2 fun p ↦ ψ.ofLp (p.1, xor p.2 (misclassified ds w p.1))
  left_inv ψ := by
    ext ⟨i, b⟩
    dsimp only [PiLp.toLp_apply]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv ψ := by
    ext ⟨i, b⟩
    dsimp only [PiLp.toLp_apply]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  map_add' ψ φ := by
    ext p
    rfl
  map_smul' c ψ := by
    ext p
    rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin N × Bool ↦
        ψ.ofLp (p.1, xor p.2 (misclassified ds w p.1)))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_equiv
        { toFun := fun p : Fin N × Bool ↦ (p.1, xor p.2 (misclassified ds w p.1))
          invFun := fun p : Fin N × Bool ↦ (p.1, xor p.2 (misclassified ds w p.1))
          left_inv := fun ⟨i, b⟩ ↦ by
            simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          right_inv := fun ⟨i, b⟩ ↦ by
            simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] }
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- On `|i, false⟩`, `misclassificationBitOracle` writes `f_w(x_i, y_i)` into the target qubit
(`main.tex:87`). -/
theorem misclassificationBitOracle_ket_false {D N : ℕ}
    (ds : PerceptronDataset D N) (w : EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    misclassificationBitOracle ds w (Cslib.Quantum.ket (i, false)) =
      Cslib.Quantum.ket (i, misclassified ds w i) := by
  ext ⟨j, b⟩
  simp only [misclassificationBitOracle, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    Cslib.Quantum.ket_apply, Prod.mk.injEq]
  by_cases hji : j = i
  · subst hji
    cases h : misclassified ds w j <;> cases b <;> simp [h]
  · simp [hji]

/-- Phase-kickback equivalence (`main.tex:83, 87`): applying `misclassificationBitOracle` to
`|i⟩ ⊗ (|0⟩ - |1⟩)` induces the phase `(-1)^{f_w(x_i, y_i)}`. -/
theorem misclassificationBitOracle_phase_kickback {D N : ℕ}
    (ds : PerceptronDataset D N) (w : EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    misclassificationBitOracle ds w
        (Cslib.Quantum.ket (i, false) - Cslib.Quantum.ket (i, true)) =
      (if misclassified ds w i then (-1 : ℂ) else 1) •
        (Cslib.Quantum.ket (i, false) - Cslib.Quantum.ket (i, true)) := by
  ext ⟨j, b⟩
  simp only [misclassificationBitOracle, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply, Prod.mk.injEq]
  by_cases hji : j = i
  · subst hji
    cases h : misclassified ds w j <;> cases b <;> simp [h]
  · simp [hji]

/-- Boolean indicator of version-space membership over a finite candidate set `W : Fin M → ℝ^D`
(`main.tex:90-92`, Eqn. (3)): `true` iff `W j ∈ versionSpace ds`. -/
noncomputable def versionSpaceIndicator {D N M : ℕ} (ds : PerceptronDataset D N)
    (W : Fin M → EuclideanSpace ℝ (Fin D)) (j : Fin M) : Bool :=
  by classical exact decide (W j ∈ versionSpace ds)

/-- Equivalence with the negated disjunction `¬(f_w(x_1, y_1) ∨ … ∨ f_w(x_N, y_N))` (`main.tex:91`,
Eqn. (3)). -/
theorem versionSpaceIndicator_eq_not_any {D N M : ℕ} (ds : PerceptronDataset D N)
    (W : Fin M → EuclideanSpace ℝ (Fin D)) (j : Fin M) :
    versionSpaceIndicator ds W j = !((List.finRange N).any (misclassified ds (W j))) := by
  classical
  cases h : versionSpaceIndicator ds W j
  · simp only [versionSpaceIndicator, decide_eq_false_iff_not,
      mem_versionSpace_iff_forall_misclassified_false, not_forall] at h
    rcases h with ⟨i, hi⟩
    have htrue : misclassified ds (W j) i = true := Bool.eq_true_of_not_eq_false hi
    have hany : (List.finRange N).any (misclassified ds (W j)) = true :=
      List.any_eq_true.mpr ⟨i, List.mem_finRange i, htrue⟩
    simp [hany]
  · simp only [versionSpaceIndicator, decide_eq_true_eq,
      mem_versionSpace_iff_forall_misclassified_false] at h
    have hany : (List.finRange N).any (misclassified ds (W j)) = false := by
      rw [List.any_eq_false]
      intro i _
      simp [h i]
    simp [hany]

/-- The quantum version-space perceptron oracle `G_𝒮` (`main.tex:90-92`, Eqn. (3)): adds a `-1`
phase to `|w_j⟩` iff `w_j ∈ 𝒱𝒮`. -/
noncomputable def versionSpaceOracle {D N M : ℕ} {Anc : Type*}
    (ds : PerceptronDataset D N) (W : Fin M → EuclideanSpace ℝ (Fin D)) :
    Cslib.Quantum.State M Anc →ₗ[ℂ] Cslib.Quantum.State M Anc :=
  Cslib.Quantum.phaseOracle (versionSpaceIndicator ds W)

/-- Action of `versionSpaceOracle` on a control-`1` basis state (`main.tex:91`, Eqn. (3)):
applies phase `(-1)` iff `versionSpaceIndicator ds W j = true` (i.e. `W j ∈ versionSpace ds`). -/
theorem versionSpaceOracle_ket {D N M : ℕ} {Anc : Type*} [DecidableEq Anc]
    (ds : PerceptronDataset D N) (W : Fin M → EuclideanSpace ℝ (Fin D)) (j : Fin M) (anc : Anc) :
    versionSpaceOracle ds W (Cslib.Quantum.ket (j, true, anc)) =
      (if versionSpaceIndicator ds W j then (-1 : ℂ) else 1) •
        Cslib.Quantum.ket (j, true, anc) := by
  ext ⟨k, b, a⟩
  simp only [versionSpaceOracle, Cslib.Quantum.phaseOracle_apply, Cslib.Quantum.ket_apply,
    PiLp.smul_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : k = j ∧ b = true ∧ a = anc
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp
  · simp [h]

/-- `versionSpaceOracle` flips the phase on `|j, true, anc⟩` when `W j ∈ versionSpace ds`
(`main.tex:91`, Eqn. (3)). -/
theorem versionSpaceOracle_ket_mem {D N M : ℕ} {Anc : Type*} [DecidableEq Anc]
    (ds : PerceptronDataset D N) (W : Fin M → EuclideanSpace ℝ (Fin D)) (j : Fin M) (anc : Anc)
    (hmem : W j ∈ versionSpace ds) :
    versionSpaceOracle ds W (Cslib.Quantum.ket (j, true, anc)) =
      (-1 : ℂ) • Cslib.Quantum.ket (j, true, anc) := by
  rw [versionSpaceOracle_ket]
  have hind : versionSpaceIndicator ds W j = true := by
    classical simp [versionSpaceIndicator, hmem]
  simp [hind]

/-- `versionSpaceOracle` acts as the identity on `|j, true, anc⟩` when `W j ∉ versionSpace ds`
(`main.tex:91`, Eqn. (3)). -/
theorem versionSpaceOracle_ket_notMem {D N M : ℕ} {Anc : Type*} [DecidableEq Anc]
    (ds : PerceptronDataset D N) (W : Fin M → EuclideanSpace ℝ (Fin D)) (j : Fin M) (anc : Anc)
    (hmem : W j ∉ versionSpace ds) :
    versionSpaceOracle ds W (Cslib.Quantum.ket (j, true, anc)) =
      Cslib.Quantum.ket (j, true, anc) := by
  rw [versionSpaceOracle_ket]
  have hind : versionSpaceIndicator ds W j = false := by
    classical simp [versionSpaceIndicator, hmem]
  simp [hind]

/-! ### Grover Search and Classical Online Perceptron Bridge (`main.tex:57, 73, 204, 220`) -/

/-- Single-marked Grover misclassification search (`main.tex:73, 204`), directly specializing
`Cslib.Quantum.grover_success`: for `N ≥ 2`, `⌊π / (4 θ)⌋ ≤ (π / 4) √N` queries find a unique
misclassified example `z` with probability at least `1 - 1 / N ≥ 1 / 2 ≥ 1 / 4`. -/
theorem grover_unique_misclassified {D N : ℕ} (hN : 2 ≤ N) (ds : PerceptronDataset D N)
    (w : EuclideanSpace ℝ (Fin D)) (z : Fin N)
    (huniq : misclassified ds w = Cslib.Quantum.marked z) :
    (1 / 4 : ℝ) ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
            (misclassified ds w) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 := by
  rw [huniq]
  obtain ⟨hprob, hq⟩ := Cslib.Quantum.grover_success hN z
  refine ⟨?_, hq⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Total probability of measuring a misclassified example after `k` Grover queries for an
arbitrary positive number `t = weight (misclassified ds w)` of misclassified examples
(`main.tex:204, 220`), via `Cslib.Quantum.run_grover_of_weight`. -/
theorem grover_multi_misclassified_prob {D N : ℕ} (hN : 0 < N) (ds : PerceptronDataset D N)
    (w : EuclideanSpace ℝ (Fin D)) (k : ℕ)
    (ht : 0 < Cslib.BitString.weight (misclassified ds w)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ misclassified ds w i = true),
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
            (misclassified ds w) k) i =
      Real.sin ((2 * (k : ℝ) + 1) *
        Cslib.Quantum.searchAngle N (Cslib.BitString.weight (misclassified ds w))) ^ 2 := by
  set x := misclassified ds w
  set t := Cslib.BitString.weight x with ht_def
  set θ := Cslib.Quantum.searchAngle N t with hθ_def
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i = true),
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N) x k) i =
      Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 / (t : ℝ) := by
    intro i hi
    have hxi : x i = true := (Finset.mem_filter.mp hi).2
    rw [Cslib.Quantum.regProb_eq_sum]
    simp only [Cslib.Quantum.run_grover_of_weight hN x k, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.univ_unit, Finset.sum_singleton, Cslib.Quantum.groverControl_mk, ite_true,
      Bool.false_eq_true, ite_false, norm_zero, zero_pow two_ne_zero, add_zero, hxi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, ← ht_def, ← hθ_def,
      Real.sq_sqrt ht_pos.le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin N ↦ x i = true)).card = t := rfl
  rw [hcard, mul_div_cancel₀ _ ht_pos.ne']

/-- Exact Boyer–Brassard–Høyer–Tapp trigonometric average:
`(1 / m) ∑_{k < m} sin²((2k + 1) θ) = 1 / 2 - sin(4 m θ) / (4 m sin(2 θ))`. -/
theorem avg_sin_sq_odd_mul {m : ℕ} (hm : 0 < m) {θ : ℝ} (hsin : Real.sin (2 * θ) ≠ 0) :
    (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
      1 / 2 - Real.sin (4 * (m : ℝ) * θ) / (4 * (m : ℝ) * Real.sin (2 * θ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have htele :
      2 * Real.sin (2 * θ) * ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
        (m : ℝ) * Real.sin (2 * θ) - Real.sin (4 * (m : ℝ) * θ) / 2 := by
    rw [Finset.mul_sum]
    have hstep : ∀ k : ℕ,
        2 * Real.sin (2 * θ) * Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
          Real.sin (2 * θ) -
            (Real.sin (4 * ((k + 1 : ℕ) : ℝ) * θ) - Real.sin (4 * (k : ℝ) * θ)) / 2 := by
      intro k
      set a : ℝ := (2 * (k : ℝ) + 1) * θ
      have h1 : 4 * ((k + 1 : ℕ) : ℝ) * θ = 2 * a + 2 * θ := by push_cast; ring
      have h2 : 4 * (k : ℝ) * θ = 2 * a - 2 * θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub, Real.cos_two_mul' a]
      linear_combination Real.sin (2 * θ) * Real.sin_sq_add_cos_sq a
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sin (4 * (k : ℝ) * θ)) m]
    simp
  have h2s : 2 * Real.sin (2 * θ) ≠ 0 := mul_ne_zero two_ne_zero hsin
  have hsum : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
      ((m : ℝ) * Real.sin (2 * θ) - Real.sin (4 * (m : ℝ) * θ) / 2) / (2 * Real.sin (2 * θ)) :=
    (eq_div_iff h2s).mpr (by rw [mul_comm]; exact htele)
  rw [hsum]
  field_simp [hm_pos.ne', hsin]
  ring

/-- Randomized unknown-count Grover search (`main.tex:220, 260, 345`, `Qsearch` with success
probability `≥ 1 / 4`): whenever `m ≥ 1` satisfies `1 ≤ m * sin(2 θ)` (where `sin² θ = t / N`,
`0 < t < N`), choosing the Grover iteration count uniformly from `{0, …, m - 1}` yields average
success probability at least `1 / 4`. -/
theorem grover_multi_misclassified_avg_ge_quarter {D N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (ds : PerceptronDataset D N) (w : EuclideanSpace ℝ (Fin D))
    (ht0 : 0 < Cslib.BitString.weight (misclassified ds w))
    (hstep : 1 ≤ (m : ℝ) *
      Real.sin (2 * Cslib.Quantum.searchAngle N (Cslib.BitString.weight (misclassified ds w)))) :
    (1 / 4 : ℝ) ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ misclassified ds w i = true),
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
            (misclassified ds w) k) i := by
  set t := Cslib.BitString.weight (misclassified ds w)
  set θ := Cslib.Quantum.searchAngle N t
  have hsin_pos : 0 < Real.sin (2 * θ) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith
  have hsum :
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ misclassified ds w i = true),
            Cslib.Quantum.regProb
              (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
                (misclassified ds w) k) i =
        1 / 2 - Real.sin (4 * (m : ℝ) * θ) / (4 * (m : ℝ) * Real.sin (2 * θ)) := by
    simp_rw [grover_multi_misclassified_prob hN ds w _ ht0]
    exact avg_sin_sq_odd_mul hm hsin_pos.ne'
  rw [hsum]
  have hden_ge : (4 : ℝ) ≤ 4 * (m : ℝ) * Real.sin (2 * θ) := by linarith
  have hdiv_le : Real.sin (4 * (m : ℝ) * θ) / (4 * (m : ℝ) * Real.sin (2 * θ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [Real.sin_le_one (4 * (m : ℝ) * θ)]
  linarith

/-- Classical online perceptron mistake bound (`main.tex:57, 69, 73`), bridged directly to
`Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_perceptron_le`: on any finite
streaming sequence `S : List (Fin N)` from a normalized dataset with margin `γ > 0`, the classical
perceptron makes at most `1 / γ²` mistakes. -/
theorem classical_online_perceptron_mistake_bound {D N : ℕ} (ds : PerceptronDataset D N)
    {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ} (hsep : IsMarginSeparator ds u γ) (S : List (Fin N)) :
    (Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes
        Cslib.MachineLearning.OnlineLearning.MistakeBound.perceptron
        (S.map fun i ↦ (ds.x i, ds.toBoolLabel i)) : ℝ) ≤ 1 / γ ^ 2 := by
  have h := Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_perceptron_le
    u hsep.norm_eq_one.le hsep.margin_pos (R := 1)
    (S.map fun i ↦ (ds.x i, ds.toBoolLabel i))
    (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      rw [ds.signedLabel_toBoolLabel i]
      exact hsep.margin_le i)
    (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact (ds.norm_eq_one i).le)
  simpa [one_div] using h

/-! ### Weak Online Repetition & Union Bound (Section 4.1, `main.tex:204`) -/

/-- Per-round repetition bound (`main.tex:204, 218, 259`): repeating a search oracle with success
probability `≥ 1 / 4` (failure `≤ 3 / 4`) at least `⌈log_{3/4}(δ)⌉` times reduces the round
failure probability to at most `δ`. -/
theorem weakOnline_trial_failure_le {δ : ℝ} (hδ0 : 0 < δ) {m : ℕ}
    (hm : ⌈Real.logb (3 / 4) δ⌉₊ ≤ m) :
    (3 / 4 : ℝ) ^ m ≤ δ := by
  have hlog_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hm_real : Real.logb (3 / 4) δ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hmul : (m : ℝ) * Real.log (3 / 4 : ℝ) ≤ Real.log δ := by
    have h1 := mul_le_mul_of_nonpos_right hm_real hlog_neg.le
    rwa [Real.logb, div_mul_cancel₀ _ hlog_neg.ne] at h1
  calc (3 / 4 : ℝ) ^ m
      = Real.exp ((m : ℝ) * Real.log (3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hmul
    _ = δ := Real.exp_log hδ0

/-- Union bound over `r` weak online rounds (`main.tex:204, 218, 259, 343`): with
`m ≥ ⌈log_{3/4}(ε / r)⌉` calls per round, the total failure probability across `r` rounds is at
most `r * (3/4)^m ≤ ε`. -/
theorem weakOnline_union_bound {r m : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hm : ⌈Real.logb (3 / 4) (ε / (r : ℝ))⌉₊ ≤ m) :
    (r : ℝ) * (3 / 4 : ℝ) ^ m ≤ ε := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hper := weakOnline_trial_failure_le (div_pos hε hr_pos) hm
  calc (r : ℝ) * (3 / 4 : ℝ) ^ m
      ≤ (r : ℝ) * (ε / (r : ℝ)) := mul_le_mul_of_nonneg_left hper hr_pos.le
    _ = ε := mul_div_cancel₀ ε hr_pos.ne'

/-! ### Sharper Central-Cut Volume Contraction (`main.tex:207`) -/

/-- Elementary inequality `(1 - x) ln(1 - x) + (1 + x) ln(1 + x) > x²` for all `x ∈ (0, 1)`. -/
private lemma one_sub_mul_log_add_one_add_mul_log_gt_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ 2 < (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  let f : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) - t ^ 2
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1pt.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa [div_eq_mul_inv] using hsub.log h1mt.ne'
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    field_simp [h1pt.ne', h1mt.ne', (show (1 : ℝ) - t ^ 2 ≠ 0 by nlinarith [ht.1, ht.2])]
    ring
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) x) := by
    intro t ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    exact (((continuousAt_const.add continuousAt_id).log h1pt).sub
      ((continuousAt_const.sub continuousAt_id).log h1mt)).sub
      (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
  have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) x, 0 < g t := by
    intro t ht
    have hmono : StrictMonoOn g (Set.Icc (0 : ℝ) t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (hg_cont.mono (Set.Icc_subset_Icc_right ht.2.le)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hs1 : s < 1 := lt_trans hs.2 (lt_trans ht.2 hx1)
      rw [(hg_deriv s ⟨hs.1, hs1⟩).deriv]
      exact div_pos (mul_pos two_pos (sq_pos_of_pos hs.1)) (by nlinarith [hs.1, hs1])
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt f (g t) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hadd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hA := hsub.mul (hsub.log h1mt.ne')
    have hB := hadd.mul (hadd.log h1pt.ne')
    have hC : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert (hA.add hB).sub hC using 1
    dsimp only [g]
    field_simp [h1pt.ne', h1mt.ne']
    ring
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) x) := by
    intro t ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    exact (((continuousAt_const.sub continuousAt_id).mul
      ((continuousAt_const.sub continuousAt_id).log h1mt)).add
      ((continuousAt_const.add continuousAt_id).mul
      ((continuousAt_const.add continuousAt_id).log h1pt))).sub
      (continuousAt_id.pow 2) |>.continuousWithinAt
  have hf_mono : StrictMonoOn f (Set.Icc (0 : ℝ) x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hf_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hf_deriv t ht).deriv]
    exact hg_pos t ht
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 < f x := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  dsimp only [f] at hfx
  linarith

/-- Sharper determinant ratio for central-cut ellipsoids in dimension `D ≥ 2`:
`(D² / (D² - 1))^(D - 1) * (D / (D + 1))² < exp(-1 / D)`. -/
theorem centralCut_det_ratio_lt_exp_neg_inv {D : ℕ} (hD : 2 ≤ D) :
    ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ (D - 1) * ((D : ℝ) / ((D : ℝ) + 1)) ^ 2 <
      Real.exp (-1 / (D : ℝ)) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < D := by linarith
  set x : ℝ := (D : ℝ)⁻¹
  have hx0 : 0 < x := inv_pos.mpr hD_pos
  have hx1 : x < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hD2m1 : 0 < (D : ℝ) ^ 2 - 1 := by nlinarith
  have hlhs_pos :
      0 < ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ (D - 1) * ((D : ℝ) / ((D : ℝ) + 1)) ^ 2 := by
    positivity
  rw [← Real.log_lt_iff_lt_exp hlhs_pos]
  have hfac1 : (D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1) = ((1 - x) * (1 + x))⁻¹ := by
    simp only [x]
    have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
    have hDp1 : (D : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hD_pos.ne', hD2m1.ne', hDm1, hDp1]
    ring
  have hfac2 : (D : ℝ) / ((D : ℝ) + 1) = (1 + x)⁻¹ := by
    simp only [x]
    field_simp [hD_pos.ne']
  rw [hfac1, hfac2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_inv, Real.log_inv, Real.log_mul h1mx.ne' h1px.ne',
    Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one, Nat.cast_ofNat]
  have hineq := one_sub_mul_log_add_one_add_mul_log_gt_sq hx0 hx1
  have hmul := mul_lt_mul_of_pos_left hineq hD_pos
  have hDx : (D : ℝ) * x = 1 := mul_inv_cancel₀ hD_pos.ne'
  have hD_one_sub : (D : ℝ) * (1 - x) = (D : ℝ) - 1 := by
    rw [mul_sub, mul_one, hDx]
  have hD_one_add : (D : ℝ) * (1 + x) = (D : ℝ) + 1 := by
    rw [mul_add, mul_one, hDx]
  have hD_x2 : (D : ℝ) * x ^ 2 = 1 / (D : ℝ) := by
    rw [sq, ← mul_assoc, hDx, one_mul, one_div]
  have hrew : (D : ℝ) * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) =
      ((D : ℝ) - 1) * Real.log (1 - x) + ((D : ℝ) + 1) * Real.log (1 + x) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hD_one_sub, hD_one_add]
  rw [hD_x2, hrew] at hmul
  have hsum : ((D : ℝ) - 1) * -(Real.log (1 - x) + Real.log (1 + x)) + 2 * -Real.log (1 + x) =
      -(((D : ℝ) - 1) * Real.log (1 - x) + ((D : ℝ) + 1) * Real.log (1 + x)) := by ring
  rw [hsum, neg_div]
  linarith

/-- Sharper ellipsoid volume contraction (`main.tex:207`): for `2 ≤ Fintype.card ι`, positive
definite `A`, and `a ≠ 0`, `vol E(A', c') < exp(-1 / (2 * card ι)) * vol E(A, c)`. -/
theorem volume_ellipsoid_centralCut_lt_exp_neg_inv_two_D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hD : 2 ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0)
    (c : ι → ℝ) :
    volume (Matrix.ellipsoid (Matrix.centralCutShape A a) (Matrix.centralCutCenter A c a)) <
      ENNReal.ofReal (Real.exp (-1 / (2 * (Fintype.card ι : ℝ)))) *
        volume (Matrix.ellipsoid A c) := by
  rw [Matrix.volume_ellipsoid (hA.centralCutShape ha), Matrix.volume_ellipsoid hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.mul_lt_mul_left Matrix.volume_ellipsoid_one_zero_pos.ne'
    Matrix.volume_ellipsoid_one_zero_lt_top.ne ?_
  have hdet := hA.det_pos
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), Matrix.det_centralCutShape hA ha]
  have hD1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
  have hρ0 : 0 ≤ ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1)) ^
      (Fintype.card ι - 1) * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) ^ 2 :=
    mul_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_pow₀ hD1))) _)
      (by positivity)
  rw [Real.sqrt_mul hρ0]
  refine mul_lt_mul_of_pos_right ?_ (Real.sqrt_pos.mpr hdet)
  rw [Real.sqrt_lt' (Real.exp_pos _), ← Real.exp_nat_mul]
  convert centralCut_det_ratio_lt_exp_neg_inv hD using 2
  have hD0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hD0]

/-! ### Online Quantum Ellipsoid Algorithm (Algorithm 1, `main.tex:206-229`) -/

/-- State `(A, w)` of the Online Quantum Ellipsoid algorithm (`main.tex:216-224`). -/
abbrev EllipsoidState (D : ℕ) := Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ)

/-- Initial isotropic ellipsoid `ℰ_0 = B_1` (`A_0 = I`, `w_0 = 0`, `main.tex:216`). -/
noncomputable def ellipsoidInit (D : ℕ) : EllipsoidState D := (1, 0)

/-- One central-cut update of Algorithm 1 (`main.tex:221-224`) given a misclassified example
`(x', y')` encoded by `g = y' • x'`:
`b = (A g) / √(gᵀ A g)`, `w' = w + b / (D + 1)`, `A' = (D²/(D²-1))(A - (2/(D+1)) b bᵀ)`. -/
noncomputable def ellipsoidStep {D : ℕ} (st : EllipsoidState D) (g : Fin D → ℝ) :
    EllipsoidState D :=
  let b : Fin D → ℝ := (Real.sqrt (g ⬝ᵥ (st.1 *ᵥ g)))⁻¹ • (st.1 *ᵥ g)
  (((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) •
      (st.1 - (2 / ((D : ℝ) + 1)) • Matrix.vecMulVec b b),
    st.2 + ((D : ℝ) + 1)⁻¹ • b)

/-- Algorithm 1's direction `b = A g / √(gᵀ A g)` is the negation of
`Matrix.centralCutDir A (-g)`, and `gᵀ A g = x'ᵀ A x'` when `g = y' x'` with `y'² = 1`
(`main.tex:221`). -/
theorem ellipsoidStep_eq_centralCut {D : ℕ} (hD : 2 ≤ D) (st : EllipsoidState D) (g : Fin D → ℝ) :
    ellipsoidStep st g =
      (Matrix.centralCutShape st.1 (-g), Matrix.centralCutCenter st.1 st.2 (-g)) := by
  have hdir : Matrix.centralCutDir st.1 (-g) =
      -((Real.sqrt (g ⬝ᵥ (st.1 *ᵥ g)))⁻¹ • (st.1 *ᵥ g)) := by
    simp [Matrix.centralCutDir, Matrix.mulVec_neg]
  have hcard : 2 ≤ Fintype.card (Fin D) := by simpa using hD
  ext1
  · dsimp only [ellipsoidStep]
    rw [Matrix.centralCutShape_of_two_le_card st.1 (-g) hcard, hdir, Fintype.card_fin]
    have hvv : Matrix.vecMulVec (-((Real.sqrt (g ⬝ᵥ (st.1 *ᵥ g)))⁻¹ • (st.1 *ᵥ g)))
        (-((Real.sqrt (g ⬝ᵥ (st.1 *ᵥ g)))⁻¹ • (st.1 *ᵥ g))) =
        Matrix.vecMulVec ((Real.sqrt (g ⬝ᵥ (st.1 *ᵥ g)))⁻¹ • (st.1 *ᵥ g))
          ((Real.sqrt (g ⬝ᵥ (st.1 *ᵥ g)))⁻¹ • (st.1 *ᵥ g)) := by
      ext i j
      simp [Matrix.vecMulVec_apply]
    rw [hvv]
  · dsimp only [ellipsoidStep]
    rw [Matrix.centralCutCenter, hdir, Fintype.card_fin, smul_neg, sub_neg_eq_add]

/-- Quadratic-form invariance `gᵀ A g = x'ᵀ A x'` for `g = y' • x'` with `y' ∈ {+1, -1}`
(`main.tex:221`). -/
theorem quadForm_label_smul {D N : ℕ} (ds : PerceptronDataset D N) (A : Matrix (Fin D) (Fin D) ℝ)
    (i : Fin N) :
    (ds.y i • ds.x i).ofLp ⬝ᵥ (A *ᵥ (ds.y i • ds.x i).ofLp) =
      (ds.x i).ofLp ⬝ᵥ (A *ᵥ (ds.x i).ofLp) := by
  change (ds.y i • (ds.x i).ofLp) ⬝ᵥ (A *ᵥ (ds.y i • (ds.x i).ofLp)) = _
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, ds.label_sq i, one_mul]

/-- The sequence of ellipsoid states obtained by applying Algorithm 1's update on cuts `cuts`. -/
noncomputable def ellipsoidTrace {D N : ℕ} (ds : PerceptronDataset D N) :
    List (Fin N) → EllipsoidState D
  | [] => ellipsoidInit D
  | i :: rest => ellipsoidStep (ellipsoidTrace ds rest) (ds.y i • ds.x i).ofLp

/-- Base value of `ellipsoidTrace` on the empty cut list. -/
theorem ellipsoidTrace_nil {D N : ℕ} (ds : PerceptronDataset D N) :
    ellipsoidTrace ds [] = (1, 0) := by
  rfl

/-- Recursive step of `ellipsoidTrace`. -/
theorem ellipsoidTrace_cons {D N : ℕ} (ds : PerceptronDataset D N) (i : Fin N)
    (rest : List (Fin N)) :
    ellipsoidTrace ds (i :: rest) =
      ellipsoidStep (ellipsoidTrace ds rest) (ds.y i • ds.x i).ofLp := by
  rfl

/-- Validity predicate for a cut sequence (stored newest-first): each step cuts on a training
example misclassified by the preceding ellipsoid center (`main.tex:222`). -/
def ValidEllipsoidCuts {D N : ℕ} (ds : PerceptronDataset D N) : List (Fin N) → Prop
  | [] => True
  | i :: rest =>
      ValidEllipsoidCuts ds rest ∧
        misclassified ds (WithLp.toLp 2 (ellipsoidTrace ds rest).2) i = true

/-- The empty cut sequence is vacuously valid. -/
theorem validEllipsoidCuts_nil {D N : ℕ} (ds : PerceptronDataset D N) :
    ValidEllipsoidCuts ds [] := by
  trivial

/-- Recursive characterization of `ValidEllipsoidCuts`. -/
theorem validEllipsoidCuts_cons_iff {D N : ℕ} (ds : PerceptronDataset D N) (i : Fin N)
    (rest : List (Fin N)) :
    ValidEllipsoidCuts ds (i :: rest) ↔
      ValidEllipsoidCuts ds rest ∧
        misclassified ds (WithLp.toLp 2 (ellipsoidTrace ds rest).2) i = true := by
  rfl

/-- Key geometric invariant of Algorithm 1 (`main.tex:206-207`): along any valid sequence of
`r` central cuts in dimension `D ≥ 2`, the shape matrix stays positive definite, the ellipsoid
contains the bounded version space `𝒱𝒮 ∩ B_1`, and its volume satisfies
`V(ℰ_r) ≤ exp(-r / (2D)) * V(B_1)` (strictly `<` for `r ≥ 1`). -/
theorem ellipsoidTrace_invariant {D N : ℕ} (hD : 2 ≤ D) (ds : PerceptronDataset D N)
    (cuts : List (Fin N)) (hvalid : ValidEllipsoidCuts ds cuts) :
    (ellipsoidTrace ds cuts).1.PosDef ∧
      WithLp.toLp 2 ⁻¹' boundedVersionSpace ds ⊆
        Matrix.ellipsoid (ellipsoidTrace ds cuts).1 (ellipsoidTrace ds cuts).2 ∧
      volume (Matrix.ellipsoid (ellipsoidTrace ds cuts).1 (ellipsoidTrace ds cuts).2) ≤
        ENNReal.ofReal (Real.exp (-(cuts.length : ℝ) / (2 * (D : ℝ)))) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  induction cuts with
  | nil =>
    refine ⟨Matrix.PosDef.one, ?_, ?_⟩
    · intro v hv
      rw [ellipsoidTrace, ellipsoidInit, Matrix.ellipsoid_one_zero]
      simpa [Metric.mem_closedBall, dist_zero_right] using (mem_boundedVersionSpace_iff.mp hv).2
    · simp only [ellipsoidTrace, ellipsoidInit, List.length_nil, Nat.cast_zero, neg_zero, zero_div,
        Real.exp_zero, ENNReal.ofReal_one, one_mul, Matrix.volume_ellipsoid_one_zero, le_rfl]
  | cons i rest ih =>
    rcases hvalid with ⟨hvalid_rest, hmis⟩
    obtain ⟨hpd, hsub, hvol⟩ := ih hvalid_rest
    set st := ellipsoidTrace ds rest
    set g : Fin D → ℝ := (ds.y i • ds.x i).ofLp
    have hg_ne : -g ≠ 0 := by
      intro h0
      have hg0 : g = 0 := neg_eq_zero.mp h0
      have hvec : ds.y i • ds.x i = 0 := by
        ext j
        exact congrFun hg0 j
      exact ds.label_smul_x_ne_zero i hvec
    have hstep_eq : ellipsoidTrace ds (i :: rest) =
        (Matrix.centralCutShape st.1 (-g), Matrix.centralCutCenter st.1 st.2 (-g)) := by
      simpa [ellipsoidTrace, st, g] using ellipsoidStep_eq_centralCut hD st g
    rw [hstep_eq]
    refine ⟨hpd.centralCutShape hg_ne, ?_, ?_⟩
    · intro v hv
      refine Matrix.ellipsoid_inter_halfspace_subset hpd hg_ne st.2 ⟨hsub hv, ?_⟩
      rw [Set.mem_ofPred_eq]
      have hv_pos : 0 < ds.y i * ⟪WithLp.toLp 2 v, ds.x i⟫ :=
        (mem_boundedVersionSpace_iff.mp hv).1 i
      have hw_nonpos : ds.y i * ⟪WithLp.toLp 2 st.2, ds.x i⟫ ≤ 0 :=
        (misclassified_eq_true_iff ds _ i).mp hmis
      have hdot_eq : ∀ u : Fin D → ℝ,
          (-g) ⬝ᵥ u = -(ds.y i * ⟪WithLp.toLp 2 u, ds.x i⟫) := by
        intro u
        rw [EuclideanSpace.inner_eq_star_dotProduct, neg_dotProduct]
        congr 1
        simp only [g, dotProduct, star_trivial, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot_eq v, hdot_eq st.2]
      linarith
    · have hlt := volume_ellipsoid_centralCut_lt_exp_neg_inv_two_D
        (by simpa using hD) hpd hg_ne st.2
      rw [Fintype.card_fin] at hlt
      calc volume (Matrix.ellipsoid (Matrix.centralCutShape st.1 (-g))
              (Matrix.centralCutCenter st.1 st.2 (-g)))
          ≤ ENNReal.ofReal (Real.exp (-1 / (2 * (D : ℝ)))) * volume (Matrix.ellipsoid st.1 st.2) :=
            hlt.le
        _ ≤ ENNReal.ofReal (Real.exp (-1 / (2 * (D : ℝ)))) *
              (ENNReal.ofReal (Real.exp (-(rest.length : ℝ) / (2 * (D : ℝ)))) *
                volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1)) := by
            gcongr
        _ = ENNReal.ofReal (Real.exp (-((i :: rest).length : ℝ) / (2 * (D : ℝ)))) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            ring

/-- Elementary comparison `π * (D - 1) < D ^ D` for all `D ≥ 2`. -/
private lemma pi_mul_sub_one_lt_pow {D : ℕ} (hD : 2 ≤ D) :
    Real.pi * ((D : ℝ) - 1) < (D : ℝ) ^ D := by
  have hpow : ∀ n : ℕ, 2 ≤ n → 4 * ((n : ℝ) - 1) ≤ (n : ℝ) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hstep : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (by linarith) (by push_cast; linarith) k
      have hk1 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc 4 * (((k + 1 : ℕ) : ℝ) - 1)
          = 4 * (k : ℝ) := by push_cast; ring
        _ ≤ 3 * (4 * ((k : ℝ) - 1)) := by linarith
        _ ≤ 3 * (k : ℝ) ^ k := by linarith
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k :=
            mul_le_mul hk1 hstep (by positivity) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by rw [pow_succ']
  have hDm1 : 0 < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  calc Real.pi * ((D : ℝ) - 1)
      < 4 * ((D : ℝ) - 1) := mul_lt_mul_of_pos_right hpi4 hDm1
    _ ≤ (D : ℝ) ^ D := hpow D hD

/-- Stopping-criterion inequality for Algorithm 1 (`main.tex:207, 217`):
for `D ≥ 2`, `0 < γ ≤ 1`, and `r ≥ ⌈2 D² ln(D / γ)⌉`,
`exp(-r / (2D)) < γ^(D - 1) / (π * (D - 1))`. -/
theorem ellipsoid_stop_exp_lt {D r : ℕ} (hD : 2 ≤ D) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : ⌈2 * (D : ℝ) ^ 2 * Real.log ((D : ℝ) / γ)⌉₊ ≤ r) :
    Real.exp (-(r : ℝ) / (2 * (D : ℝ))) < γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1)) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < D := by linarith
  have hDm1_pos : 0 < (D : ℝ) - 1 := by linarith
  have hr_ge : 2 * (D : ℝ) ^ 2 * Real.log ((D : ℝ) / γ) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hexp_le : -(r : ℝ) / (2 * (D : ℝ)) ≤ (D : ℝ) * Real.log (γ / (D : ℝ)) := by
    rw [Real.log_div hD_pos.ne' hγ0.ne'] at hr_ge
    rw [Real.log_div hγ0.ne' hD_pos.ne', div_le_iff₀ (by positivity)]
    nlinarith
  have hpow_le : γ ^ D ≤ γ ^ (D - 1) := by
    have hD_eq : D = (D - 1) + 1 := by omega
    conv_lhs => rw [hD_eq, pow_succ]
    nlinarith [pow_nonneg hγ0.le (D - 1)]
  calc Real.exp (-(r : ℝ) / (2 * (D : ℝ)))
      ≤ Real.exp ((D : ℝ) * Real.log (γ / (D : ℝ))) := Real.exp_le_exp.mpr hexp_le
    _ = (γ / (D : ℝ)) ^ D := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hγ0 hD_pos), mul_comm]
    _ = γ ^ D / (D : ℝ) ^ D := div_pow γ (D : ℝ) D
    _ ≤ γ ^ (D - 1) / (D : ℝ) ^ D := div_le_div_of_nonneg_right hpow_le (by positivity)
    _ < γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1)) :=
        div_lt_div_of_pos_left (pow_pos hγ0 _) (mul_pos Real.pi_pos hDm1_pos)
          (pi_mul_sub_one_lt_pow hD)

/-- **Algorithm 1 termination theorem** (`main.tex:206-229`):
for any normalized dataset in `ℝ^D` (`D ≥ 2`, `N ≥ 1`) with margin `γ > 0`, no valid sequence of
misclassified central cuts can reach length `r ≥ ⌈2 D² ln(D / γ)⌉` — because the ellipsoid volume
`V(ℰ_r)` would drop strictly below `V(𝒱𝒮 ∩ B_1)`, contradicting `𝒱𝒮 ∩ B_1 ⊆ ℰ_r`. -/
theorem algorithm_1_ellipsoid_termination {D N : ℕ} (hD : 2 ≤ D) (hN : 0 < N)
    {ds : PerceptronDataset D N} {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ}
    (hsep : IsMarginSeparator ds u γ) (cuts : List (Fin N))
    (hvalid : ValidEllipsoidCuts ds cuts) :
    cuts.length < ⌈2 * (D : ℝ) ^ 2 * Real.log ((D : ℝ) / γ)⌉₊ := by
  by_contra hge
  push Not at hge
  obtain ⟨_, hsub, hvol⟩ := ellipsoidTrace_invariant hD ds cuts hvalid
  have hball_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  have hvs_vol :
      γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1)) *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
        volume.real (boundedVersionSpace ds) := by
    have hlb := (theorem_1 hD hN hsep).2.1
    rw [theorem_1_volume_eq (by omega) ds, le_div_iff₀ hball_pos] at hlb
    exact hlb
  have hpre_vol : volume (WithLp.toLp 2 ⁻¹' boundedVersionSpace ds) =
      volume (boundedVersionSpace ds) :=
    (PiLp.volume_preserving_toLp (Fin D)).measure_preimage
      (measurableSet_boundedVersionSpace ds).nullMeasurableSet
  have hmono : volume (boundedVersionSpace ds) ≤
      volume (Matrix.ellipsoid (ellipsoidTrace ds cuts).1 (ellipsoidTrace ds cuts).2) := by
    rw [← hpre_vol]
    exact measure_mono hsub
  have hle_enn : volume (boundedVersionSpace ds) ≤
      ENNReal.ofReal (Real.exp (-(cuts.length : ℝ) / (2 * (D : ℝ)))) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) :=
    hmono.trans hvol
  have hle_real : volume.real (boundedVersionSpace ds) ≤
      Real.exp (-(cuts.length : ℝ) / (2 * (D : ℝ))) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    have hfin : ENNReal.ofReal (Real.exp (-(cuts.length : ℝ) / (2 * (D : ℝ)))) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
    have hto := ENNReal.toReal_mono hfin hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    simpa [measureReal_def] using hto
  have hstrict := ellipsoid_stop_exp_lt hD hsep.margin_pos (hsep.le_one hN) hge
  have hmul_lt := mul_lt_mul_of_pos_right hstrict hball_pos
  linarith

/-! ### Online Quantum Cutting Plane Algorithm (Algorithm 2 & Eqn. (6), `main.tex:231-273`) -/

/-- The open cutting halfspace `{w | (w - z)ᵀ x_i y_i > 0}` created by a misclassified cut `(i, z)`
(`main.tex:232, 240`). -/
def cuttingPlaneHalfspace {D N : ℕ} (ds : PerceptronDataset D N) (i : Fin N)
    (z : EuclideanSpace ℝ (Fin D)) : Set (EuclideanSpace ℝ (Fin D)) :=
  {w | 0 < ds.y i * ⟪w - z, ds.x i⟫}

/-- The ball-violation Boolean function `g(w)` (`main.tex:240`): `false` (0) iff `‖w‖ ≤ 1`. -/
noncomputable def ballMembershipQuery {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) : Bool :=
  by classical exact decide (¬ ‖w‖ ≤ 1)

/-- The cutting-plane halfspace Boolean function `f_w(x'_j y'_j, z_{j-1})` (`main.tex:240`):
`false` (0) iff `(w - z)ᵀ x_i y_i > 0`. -/
noncomputable def cuttingPlaneHalfspaceQuery {D N : ℕ} (ds : PerceptronDataset D N) (i : Fin N)
    (z w : EuclideanSpace ℝ (Fin D)) : Bool :=
  by classical exact decide (ds.y i * ⟪w - z, ds.x i⟫ ≤ 0)

/-- The current feasible convex body `𝒫_t = B_1 ∩ ⋂_{j=1}^t {w | (w - z_{j-1})ᵀ x'_j y'_j > 0}`
(`main.tex:238-240`). -/
noncomputable def cuttingPlaneBody {D N : ℕ} (ds : PerceptronDataset D N)
    (cuts : List (Fin N × EuclideanSpace ℝ (Fin D))) : Set (EuclideanSpace ℝ (Fin D)) :=
  Metric.closedBall 0 1 ∩ {w | ∀ c ∈ cuts, w ∈ cuttingPlaneHalfspace ds c.1 c.2}

/-- The Boolean membership oracle `𝒪_{𝒫_t}(w) = g(w) ∨ f_w(x'_1 y'_1, z_0) ∨ … ∨
f_w(x'_t y'_t, z_{t-1})` (`main.tex:238`, Eqn. (6)). -/
noncomputable def cuttingPlaneOracle {D N : ℕ} (ds : PerceptronDataset D N)
    (cuts : List (Fin N × EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) : Bool :=
  ballMembershipQuery w || cuts.any fun c ↦ cuttingPlaneHalfspaceQuery ds c.1 c.2 w

/-- **Equation (6) characterization** (`main.tex:238-240`):
`𝒪_{𝒫_t}(w) = false` (0) iff `w ∈ 𝒫_t`. -/
theorem cuttingPlaneOracle_eq_false_iff {D N : ℕ} (ds : PerceptronDataset D N)
    (cuts : List (Fin N × EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) :
    cuttingPlaneOracle ds cuts w = false ↔ w ∈ cuttingPlaneBody ds cuts := by
  classical
  simp only [cuttingPlaneOracle, Bool.or_eq_false_iff, ballMembershipQuery,
    decide_eq_false_iff_not, List.any_eq_false, cuttingPlaneHalfspaceQuery, not_le, not_lt,
    cuttingPlaneBody, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
    Set.mem_ofPred_eq, cuttingPlaneHalfspace, Bool.not_eq_true]

/-- Version-space preservation under misclassified cutting planes (`main.tex:232`): if every cut
`(i, z) ∈ cuts` satisfies `misclassified ds z i = true`, then `𝒱𝒮 ∩ B_1 ⊆ 𝒫_t`. -/
theorem boundedVersionSpace_subset_cuttingPlaneBody {D N : ℕ} (ds : PerceptronDataset D N)
    (cuts : List (Fin N × EuclideanSpace ℝ (Fin D)))
    (hmis : ∀ c ∈ cuts, misclassified ds c.2 c.1 = true) :
    boundedVersionSpace ds ⊆ cuttingPlaneBody ds cuts := by
  intro w hw
  rcases mem_boundedVersionSpace_iff.mp hw with ⟨hvs, hball⟩
  refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hball, fun c hc ↦ ?_⟩
  have hz : ds.y c.1 * ⟪c.2, ds.x c.1⟫ ≤ 0 := (misclassified_eq_true_iff ds c.2 c.1).mp (hmis c hc)
  have hw_pos : 0 < ds.y c.1 * ⟪w, ds.x c.1⟫ := hvs c.1
  change 0 < ds.y c.1 * ⟪w - c.2, ds.x c.1⟫
  rw [inner_sub_left, mul_sub]
  linarith

/-- Stopping-criterion inequality for Algorithm 2 (`main.tex:232, 258`):
for `D ≥ 2`, `0 < γ ≤ 1`, and `r ≥ ⌈D log_{3/2}(D / γ)⌉`,
`(2 / 3)^r < γ^(D - 1) / (π * (D - 1))`. -/
theorem cuttingPlane_stop_pow_lt {D r : ℕ} (hD : 2 ≤ D) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : ⌈(D : ℝ) * Real.logb (3 / 2) ((D : ℝ) / γ)⌉₊ ≤ r) :
    (2 / 3 : ℝ) ^ r < γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1)) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < D := by linarith
  have hDm1_pos : 0 < (D : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hr_ge : (D : ℝ) * Real.logb (3 / 2) ((D : ℝ) / γ) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have h32_ge : ((D : ℝ) / γ) ^ D ≤ (3 / 2 : ℝ) ^ r := by
    have hmul : (D : ℝ) * Real.log ((D : ℝ) / γ) ≤ (r : ℝ) * Real.log (3 / 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hr_ge hlog_pos.le
      rwa [mul_assoc, Real.logb, div_mul_cancel₀ _ hlog_pos.ne'] at h1
    calc ((D : ℝ) / γ) ^ D
        = Real.exp ((D : ℝ) * Real.log ((D : ℝ) / γ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hD_pos hγ0), mul_comm]
      _ ≤ Real.exp ((r : ℝ) * Real.log (3 / 2 : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (3 / 2 : ℝ) ^ r := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have h23_le : (2 / 3 : ℝ) ^ r ≤ (γ / (D : ℝ)) ^ D := by
    have hinv_eq : (2 / 3 : ℝ) ^ r = ((3 / 2 : ℝ) ^ r)⁻¹ := by
      rw [← inv_pow]; norm_num
    have hinv_rhs : (γ / (D : ℝ)) ^ D = (((D : ℝ) / γ) ^ D)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv_eq, hinv_rhs]
    exact inv_anti₀ (pow_pos (div_pos hD_pos hγ0) D) h32_ge
  have hpow_le : γ ^ D ≤ γ ^ (D - 1) := by
    have hD_eq : D = (D - 1) + 1 := by omega
    conv_lhs => rw [hD_eq, pow_succ]
    nlinarith [pow_nonneg hγ0.le (D - 1)]
  calc (2 / 3 : ℝ) ^ r
      ≤ (γ / (D : ℝ)) ^ D := h23_le
    _ = γ ^ D / (D : ℝ) ^ D := div_pow γ (D : ℝ) D
    _ ≤ γ ^ (D - 1) / (D : ℝ) ^ D := div_le_div_of_nonneg_right hpow_le (by positivity)
    _ < γ ^ (D - 1) / (Real.pi * ((D : ℝ) - 1)) :=
        div_lt_div_of_pos_left (pow_pos hγ0 _) (mul_pos Real.pi_pos hDm1_pos)
          (pi_mul_sub_one_lt_pow hD)

/-- Measurability of `cuttingPlaneBody ds cuts`. -/
@[measurability]
theorem measurableSet_cuttingPlaneBody {D N : ℕ} (ds : PerceptronDataset D N)
    (cuts : List (Fin N × EuclideanSpace ℝ (Fin D))) :
    MeasurableSet (cuttingPlaneBody ds cuts) := by
  classical
  have hEq : cuttingPlaneBody ds cuts =
      Metric.closedBall 0 1 ∩ ⋂ c ∈ cuts.toFinset, cuttingPlaneHalfspace ds c.1 c.2 := by
    ext w
    simp [cuttingPlaneBody]
  rw [hEq]
  refine measurableSet_closedBall.inter
    (Finset.measurableSet_biInter cuts.toFinset fun c _ ↦ ?_)
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin D) ↦ ds.y c.1 * ⟪w - c.2, ds.x c.1⟫) :=
    continuous_const.mul ((continuous_id.sub continuous_const).inner continuous_const)
  exact (isOpen_lt continuous_const hcont).measurableSet

/-- **Algorithm 2 termination theorem** (`main.tex:231-273`):
for any normalized dataset in `ℝ^D` (`D ≥ 2`, `N ≥ 1`) with margin `γ > 0`, any sequence of
misclassified cutting planes reducing the feasible volume by at least `1 / 3` per round
(`V(𝒫_r) / V(B_1) ≤ (2 / 3)^r`) has strictly fewer than `⌈D log_{3/2}(D / γ)⌉` rounds. -/
theorem algorithm_2_cutting_plane_termination {D N : ℕ} (hD : 2 ≤ D) (hN : 0 < N)
    {ds : PerceptronDataset D N} {u : EuclideanSpace ℝ (Fin D)} {γ : ℝ}
    (hsep : IsMarginSeparator ds u γ)
    (cuts : List (Fin N × EuclideanSpace ℝ (Fin D)))
    (hmis : ∀ c ∈ cuts, misclassified ds c.2 c.1 = true)
    (hshrink : volume.real (cuttingPlaneBody ds cuts) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
      (2 / 3 : ℝ) ^ cuts.length) :
    cuts.length < ⌈(D : ℝ) * Real.logb (3 / 2) ((D : ℝ) / γ)⌉₊ := by
  by_contra hge
  push Not at hge
  have hball_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  have hsub := boundedVersionSpace_subset_cuttingPlaneBody ds cuts hmis
  have hfin : volume (cuttingPlaneBody ds cuts) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.inter_subset_left)
  have hmono : volume.real (boundedVersionSpace ds) ≤ volume.real (cuttingPlaneBody ds cuts) :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  have hlb := (theorem_1 hD hN hsep).2.1
  rw [theorem_1_volume_eq (by omega) ds] at hlb
  have hvs_le : volume.real (boundedVersionSpace ds) /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
      (2 / 3 : ℝ) ^ cuts.length :=
    (div_le_div_of_nonneg_right hmono hball_pos.le).trans hshrink
  have hstrict := cuttingPlane_stop_pow_lt hD hsep.margin_pos (hsep.le_one hN) hge
  linarith

end Papers.arxiv_2503_17308
