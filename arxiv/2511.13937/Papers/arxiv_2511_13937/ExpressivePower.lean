module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina López Amado, Tassilo Schwarz, Yu
   Tian, Renaud Lambiotte, "Complex-Weighted Convolutional Networks: Provable Expressiveness via
   Complex Diffusion", arXiv:2511.13937 (v1), https://arxiv.org/abs/2511.13937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13937.BalancedGraphs
public import Papers.arxiv_2511_13937.RandomWalkConvergence

/-!
# Expressive Power of Complex-Weighted Diffusion

Formalization of Section 3 (`main.tex:161-176`) and Appendix A.2 (`main.tex:727-734`), establishing
Theorem 1: on any connected unweighted undirected graph with an arbitrary
vertex partition `{V_i}_{i=1}^{l_p}`, there exists a structurally balanced complex-weighted graph
whose complex random walk converges to a steady state in which nodes in the same class share the
same phase, nodes in different classes have pairwise distinct phases, and every class is strictly
linearly separable in `ℂ ≅ ℝ²`.

## Main declarations

* `exists_complexWeightedGraph_steadyState_phase_separation`: Theorem 1, proving discrete and
  continuous convergence to a phase-separating
  steady state whenever `∑_k x₀(k) exp(i θ_{1,σ(k)}) q_k ≠ 0`.
* `Papers.arxiv_2511_13937.exists_complexWeightedGraph_linear_separability`: geometric linear
  separability in `ℂ ≅ ℝ²` of every partition class in the steady state (`main.tex:175-176`).
* `Papers.arxiv_2511_13937.counterexample_zero_initial_not_phase_separated`: compiling witness on
  `Fin 2` showing that `x₀ = 0` collapses all steady-state features to `0`, requiring the
  non-orthogonality guard in Theorem 1.
* `Papers.arxiv_2511_13937.counterexample_row_vs_col_steadystate`: compiling witness on `Fin 2`
  distinguishing the column-vector steady state from the printed degree factor in `main.tex:477`.

## Source correspondence

* Section 3 (`main.tex:164-176`, Theorem `cor:linearSep`) and Appendix A.2 (`main.tex:727-734`):
  `exists_complexWeightedGraph_steadyState_phase_separation`,
  `exists_complexWeightedGraph_linear_separability`.

## Formalization Notes

* `main.tex:164-166` (Theorem `cor:linearSep`) states phase separation for "any initial features
  `x(0)`"; when `∑_k x₀(k) exp(i θ_{1,σ(k)}) q_k = 0` (e.g. `x(0) = 0`), every steady-state entry
  vanishes (`xHat j = 0`). `counterexample_zero_initial_not_phase_separated` exhibits this case and
  `exists_complexWeightedGraph_steadyState_phase_separation` imposes the sharp non-vanishing
  condition.
* `main.tex:477` writes `d_j` outside the inner product instead of
  inside the `k`-sum for column-vector walks `X(t+1) = P X(t)`;
  `counterexample_row_vs_col_steadystate` witnesses the discrepancy on a 2-node graph with
  degrees `d₀ = 2`, `d₁ = 1`.
-/

public section

namespace Papers.arxiv_2511_13937

open Complex Matrix SimpleGraph Filter Topology

/-! ### 1. Phase Equality and Linear Functional Helpers on `ℂ` -/

private lemma edgePhase_eq_iff_unit_eq (z₁ z₂ : ℂ) :
    edgePhase z₁ = edgePhase z₂ ↔
      Complex.exp (Complex.I * (edgePhase z₁ : ℂ)) =
        Complex.exp (Complex.I * (edgePhase z₂ : ℂ)) := by
  constructor
  · intro h; rw [h]
  · intro hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    have h2piC : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      simp [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    have him := congrArg Complex.im hk
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, h2piC] at him
    have h0₁ : 0 ≤ edgePhase z₁ := edgePhase_nonneg z₁
    have hlt₁ : edgePhase z₁ < 2 * Real.pi := edgePhase_lt_two_pi z₁
    have h0₂ : 0 ≤ edgePhase z₂ := edgePhase_nonneg z₂
    have hlt₂ : edgePhase z₂ < 2 * Real.pi := edgePhase_lt_two_pi z₂
    have hk_lt_one : k < 1 := by
      by_contra hge
      push Not at hge
      have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    have hk_gt_neg_one : -1 < k := by
      by_contra hle
      push Not at hle
      have hk_neg : (k : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    exact him

private lemma exp_I_mul_edgePhase_smul_exp {c : ℂ} (hc : c ≠ 0) (θ : ℝ) :
    Complex.exp (Complex.I * (edgePhase (Complex.exp (-Complex.I * (θ : ℂ)) * c) : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) * (c / (‖c‖ : ℂ)) := by
  have hexp_ne : Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hprod_ne : Complex.exp (-Complex.I * (θ : ℂ)) * c ≠ 0 := mul_ne_zero hexp_ne hc
  rw [exp_I_mul_edgePhase_eq_div hprod_ne, norm_mul]
  have hnorm_exp : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  rw [hnorm_exp, one_mul, mul_div_assoc]

private lemma partitionBalancedGraph_gauge_relation
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {l_p : ℕ} (hl : 0 < l_p)
    {σ : V → Fin l_p} (hsurj : Function.Surjective σ) (u v : V)
    (hw : (partitionBalancedGraph H σ true).W u v ≠ 0) :
    (partitionBalancedGraph H σ true).W u v =
      (‖(partitionBalancedGraph H σ true).W u v‖ : ℂ) *
        Complex.exp (Complex.I *
          ((superGraphEdgePhase ⟨0, hl⟩ (σ v) - superGraphEdgePhase ⟨0, hl⟩ (σ u) : ℝ) : ℂ)) := by
  have hsupp := (partitionBalancedGraph_selfLoops_spec H hl hsurj).1
  by_cases huv : u = v
  · subst huv
    simp [partitionBalancedGraph_apply, superGraphEdgePhase_def]
  · have hadj : H.Adj u v := (hsupp u v huv).mp hw
    by_cases hσ : σ u = σ v
    · simp [partitionBalancedGraph_apply, huv, hadj, hσ]
    · have hphase : superGraphEdgePhase (σ u) (σ v) =
          superGraphEdgePhase ⟨0, hl⟩ (σ v) - superGraphEdgePhase ⟨0, hl⟩ (σ u) := by
        simp only [superGraphEdgePhase_def, CharP.cast_eq_zero, sub_zero]
        ring
      have hnorm : ‖superGraphWeight (σ u) (σ v)‖ = 1 := by
        rw [superGraphWeight_def, mul_comm Complex.I]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [partitionBalancedGraph_apply]
      simp only [huv, ↓reduceIte, hadj, hσ]
      rw [hnorm, Complex.ofReal_one, one_mul, superGraphWeight_def, hphase]

private lemma partitionBalancedGraph_isConnected
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    {l_p : ℕ} (hl : 0 < l_p) {σ : V → Fin l_p} (hsurj : Function.Surjective σ) :
    (partitionBalancedGraph H σ true).IsConnected := by
  have hsupp_spec := (partitionBalancedGraph_selfLoops_spec H hl hsurj).1
  rw [ComplexWeightedGraph.isConnected_iff]
  have hsupp : (partitionBalancedGraph H σ true).supportGraph = H := by
    ext u v
    rw [ComplexWeightedGraph.supportGraph_adj]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [huv, hsupp_spec u v huv]
  rwa [hsupp]

/-! ### 2. Main Expressiveness Theorem -/

/-- Let `H = (V, E)` be a connected unweighted undirected graph and `σ : V → Fin l_p` (`l_p > 0`) a
surjective partition of `V` into `l_p` subsets `V_i = σ⁻¹({i})`. Equipping `H` with the
structurally balanced complex weights of `partitionBalancedGraph H σ true` (with unit self-loops
`W_{vv} = 1`), for every initial feature vector `x₀ : V → ℂ` having non-zero steady-state
projection `∑ k, x₀ k * exp(i θ_{1,σ(k)}) * q_k ≠ 0`:
1. Both the discrete-time complex random walk `(P^t *ᵥ x₀)` (`t → ∞`) and the continuous-time
   complex random walk `(exp(-t L_rw) *ᵥ x₀)` (`t → +∞`) converge to the steady state `xHat`.
2. Every steady-state node feature `xHat j` is nonzero.
3. Two nodes `j, k ∈ V` have the same steady-state phase if and only if they belong to the same
   partition subset (`σ j = σ k`). -/
theorem exists_complexWeightedGraph_steadyState_phase_separation
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {l_p : ℕ} (hl : 0 < l_p) {σ : V → Fin l_p} (hsurj : Function.Surjective σ) :
    ∃ (G' : ComplexWeightedGraph V) (θ₁ : Fin l_p → ℝ),
      G'.StrictlySupportedOn H ∧
      G'.IsConnected ∧
      G'.IsNonBipartite ∧
      G'.IsStructurallyBalanced ∧
      G'.IsBalancedPartition σ ∧
      (∀ x₀ : V → ℂ,
        (∑ k : V, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) *
          (G'.complexDegree k : ℂ)) ≠ 0 →
        let xHat := G'.balancedSteadyState hl σ θ₁ x₀
        (∀ j : V, Filter.Tendsto (fun t : ℕ ↦ ((G'.transitionMatrix ^ t) *ᵥ x₀) j)
          Filter.atTop (nhds (xHat j))) ∧
        (∀ j : V, Filter.Tendsto
          (fun t : ℝ ↦ ((NormedSpace.exp ((-t : ℂ) • G'.rwLaplacian)) *ᵥ x₀) j)
          Filter.atTop (nhds (xHat j))) ∧
        (∀ j : V, xHat j ≠ 0) ∧
        (∀ j k : V, edgePhase (xHat j) = edgePhase (xHat k) ↔ σ j = σ k)) := by
  classical
  let G' := partitionBalancedGraph H σ true
  let θ₁ : Fin l_p → ℝ := fun a ↦ superGraphEdgePhase ⟨0, hl⟩ a
  obtain ⟨hsupp, hpart, hbal, hnb, _, hinj⟩ :=
    partitionBalancedGraph_selfLoops_spec H hl hsurj
  have hGconn : G'.IsConnected := partitionBalancedGraph_isConnected hconn hl hsurj
  have hgauge : ∀ u v : V, G'.W u v ≠ 0 →
      G'.W u v = (‖G'.W u v‖ : ℂ) *
        Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ)) :=
    partitionBalancedGraph_gauge_relation H hl hsurj
  refine ⟨G', θ₁, hsupp, hGconn, hnb, hbal, hpart, fun x₀ hproj ↦ ?_⟩
  dsimp only
  have htot_pos : 0 < G'.totalDegree := by
    rw [ComplexWeightedGraph.totalDegree_def]
    have hpos_all : ∀ v : V, 0 < G'.complexDegree v :=
      fun v ↦ G'.complexDegree_pos_of_isConnected_of_isNonBipartite hGconn hnb v
    exact Finset.sum_pos (fun v _ ↦ hpos_all v) Finset.univ_nonempty
  have htot_ne : (G'.totalDegree : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htot_pos.ne'
  set c : ℂ :=
    (∑ k : V, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) * (G'.complexDegree k : ℂ)) /
      (G'.totalDegree : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero hproj htot_ne
  have hxhat_eq : ∀ j : V,
      G'.balancedSteadyState hl σ θ₁ x₀ j = Complex.exp (-Complex.I * (θ₁ (σ j) : ℂ)) * c := by
    intro j
    rw [ComplexWeightedGraph.balancedSteadyState_apply]
  have hxhat_ne : ∀ j : V, G'.balancedSteadyState hl σ θ₁ x₀ j ≠ 0 := by
    intro j
    rw [hxhat_eq j]
    exact mul_ne_zero (Complex.exp_ne_zero _) hc_ne
  refine ⟨fun j ↦ G'.tendsto_complexRandomWalk_discrete hGconn hnb hl hgauge x₀ j,
    fun j ↦ G'.tendsto_complexRandomWalk_continuous hGconn hnb hl hgauge x₀ j,
    hxhat_ne, fun j k ↦ ?_⟩
  rw [edgePhase_eq_iff_unit_eq, hxhat_eq j, hxhat_eq k,
    exp_I_mul_edgePhase_smul_exp hc_ne, exp_I_mul_edgePhase_smul_exp hc_ne]
  have hcdiv_ne : c / (‖c‖ : ℂ) ≠ 0 :=
    div_ne_zero hc_ne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc_ne))
  rw [mul_left_inj' hcdiv_ne]
  constructor
  · intro hexp
    have hconj := congrArg (starRingEnd ℂ) hexp
    have hstar : ∀ a : Fin l_p,
        starRingEnd ℂ (Complex.exp (-Complex.I * (θ₁ a : ℂ))) =
          superGraphWeight ⟨0, hl⟩ a := by
      intro a
      rw [superGraphWeight_def, ← Complex.exp_conj]
      congr 1
      simp [θ₁]
    rw [hstar, hstar] at hconj
    exact hinj hconj
  · intro hσ
    rw [hσ]

/-- In the steady state `xHat` of a phase-separating balanced complex-weighted graph, every
partition class `a : Fin l_p` is strictly linearly separable in `ℂ ≅ ℝ²` from all other classes via
the `ℝ`-linear functional `L_a(z) = Re(conj(u_a) * z)`, where `u_a = xHat va / ‖xHat va‖` is the
unit steady-state direction of class `a`. -/
theorem exists_complexWeightedGraph_linear_separability
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {l_p : ℕ} (hl : 0 < l_p) {σ : V → Fin l_p} (hsurj : Function.Surjective σ) :
    ∃ (G' : ComplexWeightedGraph V) (θ₁ : Fin l_p → ℝ),
      G'.IsStructurallyBalanced ∧
      ∀ x₀ : V → ℂ,
        (∑ k : V, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) *
          (G'.complexDegree k : ℂ)) ≠ 0 →
        let xHat := G'.balancedSteadyState hl σ θ₁ x₀
        ∀ a : Fin l_p, ∃ (L : ℂ →ₗ[ℝ] ℝ) (τ : ℝ),
          0 < τ ∧
          (∀ j : V, σ j = a → L (xHat j) = τ) ∧
          (∀ k : V, σ k ≠ a → L (xHat k) < τ) := by
  obtain ⟨G', θ₁, _, _, _, hbal, _, hsep⟩ :=
    exists_complexWeightedGraph_steadyState_phase_separation H hconn hl hsurj
  refine ⟨G', θ₁, hbal, fun x₀ hproj ↦ ?_⟩
  dsimp only
  obtain ⟨_, _, hxhat_ne, hphase_iff⟩ := hsep x₀ hproj
  set xHat := G'.balancedSteadyState hl σ θ₁ x₀
  intro a
  obtain ⟨va, hva⟩ := hsurj a
  have hnorm_pos : 0 < ‖xHat va‖ := norm_pos_iff.mpr (hxhat_ne va)
  set u : ℂ := xHat va / (‖xHat va‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  let L : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (starRingEnd ℂ u * z).re
      map_add' := fun z₁ z₂ ↦ by simp [mul_add]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, mul_comm (starRingEnd ℂ u) (r : ℂ), mul_assoc, Complex.re_ofReal_mul] }
  have hnorm_eq : ∀ j : V, ‖xHat j‖ = ‖xHat va‖ := by
    intro j
    dsimp [xHat]
    rw [ComplexWeightedGraph.balancedSteadyState_apply,
      ComplexWeightedGraph.balancedSteadyState_apply, norm_mul, norm_mul]
    have hunit : ∀ b : Fin l_p, ‖Complex.exp (-Complex.I * (θ₁ b : ℂ))‖ = 1 := by
      intro b
      rw [show -Complex.I * (θ₁ b : ℂ) = ((-θ₁ b : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ₁ b)
    rw [hunit, hunit]
  have hx_polar : ∀ j : V,
      xHat j = (‖xHat va‖ : ℂ) * Complex.exp (Complex.I * (edgePhase (xHat j) : ℂ)) := by
    intro j
    calc
      xHat j = (‖xHat j‖ : ℂ) * Complex.exp (Complex.I * (edgePhase (xHat j) : ℂ)) :=
        (norm_mul_exp_edgePhase (xHat j)).symm
      _ = (‖xHat va‖ : ℂ) * Complex.exp (Complex.I * (edgePhase (xHat j) : ℂ)) := by
        rw [hnorm_eq j]
  have hu_eq : u = Complex.exp (Complex.I * (edgePhase (xHat va) : ℂ)) := by
    dsimp [u]
    rw [exp_I_mul_edgePhase_eq_div (hxhat_ne va)]
  refine ⟨L, ‖xHat va‖, hnorm_pos, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · have hph : edgePhase (xHat j) = edgePhase (xHat va) :=
      (hphase_iff j va).mpr (hj.trans hva.symm)
    have hxj : xHat j = xHat va := by
      calc
        xHat j = (‖xHat va‖ : ℂ) * Complex.exp (Complex.I * (edgePhase (xHat j) : ℂ)) :=
          hx_polar j
        _ = (‖xHat va‖ : ℂ) * Complex.exp (Complex.I * (edgePhase (xHat va) : ℂ)) := by
          rw [hph]
        _ = xHat va := (hx_polar va).symm
    change (starRingEnd ℂ u * xHat j).re = ‖xHat va‖
    rw [hxj]
    dsimp [u]
    rw [div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal,
      show (starRingEnd ℂ (xHat va) * ((‖xHat va‖ : ℂ))⁻¹) * xHat va =
        (starRingEnd ℂ (xHat va) * xHat va) * ((‖xHat va‖ : ℂ))⁻¹ by ring,
      mul_comm (starRingEnd ℂ (xHat va)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'),
      mul_one, Complex.ofReal_re]
  · have hph_ne : edgePhase (xHat k) ≠ edgePhase (xHat va) := by
      intro heq
      exact hk (((hphase_iff k va).mp heq).trans hva)
    have hdir_ne : xHat k / (‖xHat k‖ : ℂ) ≠ u := by
      rw [← exp_I_mul_edgePhase_eq_div (hxhat_ne k), hu_eq]
      intro hexp
      exact hph_ne ((edgePhase_eq_iff_unit_eq (xHat k) (xHat va)).mpr hexp)
    have hre_lt : (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))).re < 1 := by
      have hprod_norm : ‖starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, hu_norm, one_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr (hxhat_ne k))]
      have hle : (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))).re ≤ 1 := by
        calc
          (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))).re
              ≤ ‖starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))‖ := Complex.re_le_norm _
          _ = 1 := hprod_norm
      refine lt_of_le_of_ne hle fun hre1 ↦ hdir_ne ?_
      have him0 : (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))).im = 0 := by
        have hsq := Complex.normSq_apply (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ)))
        rw [Complex.normSq_eq_norm_sq, hprod_norm, hre1] at hsq
        nlinarith
      have hprod1 : starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ)) = 1 :=
        Complex.ext hre1 him0
      calc
        xHat k / (‖xHat k‖ : ℂ) = (u * starRingEnd ℂ u) * (xHat k / (‖xHat k‖ : ℂ)) := by
          have huu : u * starRingEnd ℂ u = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
            norm_num
          rw [huu, one_mul]
        _ = u * (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))) := mul_assoc _ _ _
        _ = u := by rw [hprod1, mul_one]
    change (starRingEnd ℂ u * xHat k).re < ‖xHat va‖
    have hnk_pos : 0 < ‖xHat k‖ := norm_pos_iff.mpr (hxhat_ne k)
    have hrewrite : starRingEnd ℂ u * xHat k =
        (‖xHat k‖ : ℂ) * (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))) := by
      rw [← mul_assoc, mul_comm (‖xHat k‖ : ℂ) (starRingEnd ℂ u), mul_assoc,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnk_pos.ne')]
    rw [hrewrite, Complex.re_ofReal_mul]
    nlinarith [hnorm_eq k]

/-! ### 3. Compiling Counterexamples for `README.md#formalization-notes` -/

/-- Counterexample showing that starting from `x₀ = 0` on `Fin 2` with two singleton classes
(`σ = id`, `l_p = 2`) yields `xHat 0 = xHat 1 = 0`, so distinct classes have identical phase
`0 = 0` when the non-orthogonality guard is omitted. -/
theorem counterexample_zero_initial_not_phase_separated
    (G' : ComplexWeightedGraph (Fin 2)) (θ₁ : Fin 2 → ℝ) :
    let xHat := G'.balancedSteadyState (by decide : 0 < 2) id θ₁ 0
    xHat 0 = 0 ∧ xHat 1 = 0 ∧ edgePhase (xHat 0) = edgePhase (xHat 1) := by
  dsimp only
  simp [ComplexWeightedGraph.balancedSteadyState_apply]

/-- Counterexample on `Fin 2` with `W = !![1, 1; 1, 0]` (`d₀ = 2`, `d₁ = 1`, `2m = 3`, `l_p = 1`,
`θ₁ = 0`) and `x₀ = ![3, 0]`: the column-vector steady state is `xHat 0 = xHat 1 = 2`, whereas
placing `d_j` outside the inner product yields `2` at node `0` and `1` at node `1`. -/
theorem counterexample_row_vs_col_steadystate :
    ∃ (G : ComplexWeightedGraph (Fin 2)) (x₀ : Fin 2 → ℂ),
      G.IsConnected ∧
      G.IsNonBipartite ∧
      G.IsStructurallyBalanced ∧
      G.balancedSteadyState (by decide : 0 < 1) (fun _ ↦ 0) (fun _ ↦ 0) x₀ 1 = 2 ∧
      ((∑ k : Fin 2, x₀ k * Complex.exp (-Complex.I * 0)) * (G.complexDegree 1 : ℂ)) /
        (G.totalDegree : ℂ) = 1 := by
  let G : ComplexWeightedGraph (Fin 2) :=
    { W := Matrix.of ![![(1 : ℂ), 1], ![1, 0]]
      isHermitian := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  let x₀ : Fin 2 → ℂ := ![3, 0]
  have hd0 : G.complexDegree 0 = 2 := by
    simp [G, ComplexWeightedGraph.complexDegree_def, Fin.sum_univ_two]
    norm_num
  have hd1 : G.complexDegree 1 = 1 := by
    simp [G, ComplexWeightedGraph.complexDegree_def, Fin.sum_univ_two]
  have htot : G.totalDegree = 3 := by
    simp [ComplexWeightedGraph.totalDegree_def, Fin.sum_univ_two, hd0, hd1]
    norm_num
  have hconn : G.IsConnected := by
    rw [ComplexWeightedGraph.isConnected_iff]
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons (by simp [G]) .nil⟩
    · exact ⟨.cons (by simp [G]) .nil⟩
    · exact ⟨.nil⟩
  have hnb : G.IsNonBipartite := by
    rw [ComplexWeightedGraph.isNonBipartite_iff]
    exact Or.inl ⟨0, by simp [G]⟩
  have hbal : G.IsStructurallyBalanced := by
    rw [G.isStructurallyBalanced_iff_exists_balancedPartition]
    refine ⟨1, fun _ ↦ 0, ?_⟩
    rw [G.isBalancedPartition_iff]
    refine ⟨fun a ↦ ⟨0, Subsingleton.elim _ _⟩, ?_, ⟨fun _ _ ↦ 0, ?_⟩⟩
    · intro u v hw _
      fin_cases u <;> fin_cases v <;> simp [G] at hw ⊢
    · refine ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, ?_, ?_⟩
      · intro u v hw
        fin_cases u <;> fin_cases v <;> simp [G] at hw ⊢
      · intro a c
        simp
  refine ⟨G, x₀, hconn, hnb, hbal, ?_, ?_⟩
  · simp [ComplexWeightedGraph.balancedSteadyState_apply, Fin.sum_univ_two, hd0, hd1, htot, x₀]
  · simp [Fin.sum_univ_two, hd1, htot, x₀]

/-! ### 4. Joint-Hypothesis Non-Degeneracy and Connected Zero-Initial Witnesses -/

/-- Non-degenerate joint-hypothesis witness on `Fin 3` (`H = ⊤`, `l_p = 3`, `σ = id`,
`x₀ = ![1, 0, 0]`) verifying that all hypotheses of Theorem 1 and
linear separability hold simultaneously. -/
theorem witness_steadyState_phase_separation_and_linear_separability :
    let H : SimpleGraph (Fin 3) := ⊤
    let σ : Fin 3 → Fin 3 := id
    let x₀ : Fin 3 → ℂ := ![1, 0, 0]
    H.Connected ∧
    Function.Surjective σ ∧
    ∃ (G' : ComplexWeightedGraph (Fin 3)) (θ₁ : Fin 3 → ℝ),
      G'.StrictlySupportedOn H ∧
      G'.IsConnected ∧
      G'.IsNonBipartite ∧
      G'.IsStructurallyBalanced ∧
      G'.IsBalancedPartition σ ∧
      (∑ k : Fin 3, x₀ k * Complex.exp (Complex.I * (θ₁ (σ k) : ℂ)) *
        (G'.complexDegree k : ℂ)) ≠ 0 ∧
      (let xHat := G'.balancedSteadyState (by decide : 0 < 3) σ θ₁ x₀
       (∀ j k : Fin 3, edgePhase (xHat j) = edgePhase (xHat k) ↔ σ j = σ k) ∧
       (∀ a : Fin 3, ∃ (L : ℂ →ₗ[ℝ] ℝ) (τ : ℝ),
         0 < τ ∧
         (∀ j : Fin 3, σ j = a → L (xHat j) = τ) ∧
         (∀ k : Fin 3, σ k ≠ a → L (xHat k) < τ))) := by
  dsimp only
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  let G' := partitionBalancedGraph (⊤ : SimpleGraph (Fin 3)) id true
  let θ₁ : Fin 3 → ℝ := fun a ↦ superGraphEdgePhase ⟨0, by decide⟩ a
  obtain ⟨hsupp, hpart, hbal, hnb, _, hinj⟩ :=
    partitionBalancedGraph_selfLoops_spec (⊤ : SimpleGraph (Fin 3)) (by decide : 0 < 3)
      Function.surjective_id
  have hGconn : G'.IsConnected :=
    partitionBalancedGraph_isConnected hconn (by decide : 0 < 3) Function.surjective_id
  have hproj :
      (∑ k : Fin 3, (![1, 0, 0] : Fin 3 → ℂ) k *
        Complex.exp (Complex.I * (θ₁ (id k) : ℂ)) * (G'.complexDegree k : ℂ)) ≠ 0 := by
    have hsum :
        (∑ k : Fin 3, (![1, 0, 0] : Fin 3 → ℂ) k *
          Complex.exp (Complex.I * (θ₁ (id k) : ℂ)) * (G'.complexDegree k : ℂ)) =
          (G'.complexDegree 0 : ℂ) := by
      simp [θ₁, superGraphEdgePhase_def, Fin.sum_univ_three]
    rw [hsum]
    exact Complex.ofReal_ne_zero.mpr
      (G'.complexDegree_pos_of_isConnected_of_isNonBipartite hGconn hnb 0).ne'
  refine ⟨hconn, Function.surjective_id, G', θ₁, hsupp, hGconn, hnb, hbal, hpart, hproj, ?_⟩
  have htot_pos : 0 < G'.totalDegree := by
    rw [ComplexWeightedGraph.totalDegree_def]
    exact Finset.sum_pos
      (fun v _ ↦ G'.complexDegree_pos_of_isConnected_of_isNonBipartite hGconn hnb v)
      Finset.univ_nonempty
  set c : ℂ :=
    (∑ k : Fin 3, (![1, 0, 0] : Fin 3 → ℂ) k *
      Complex.exp (Complex.I * (θ₁ (id k) : ℂ)) * (G'.complexDegree k : ℂ)) /
      (G'.totalDegree : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero hproj (Complex.ofReal_ne_zero.mpr htot_pos.ne')
  set xHat := G'.balancedSteadyState (by decide : 0 < 3) id θ₁ ![1, 0, 0]
  have hxhat_eq : ∀ j : Fin 3, xHat j = Complex.exp (-Complex.I * (θ₁ j : ℂ)) * c := fun j ↦
    ComplexWeightedGraph.balancedSteadyState_apply G' (by decide : 0 < 3) id θ₁ ![1, 0, 0] j
  have hxhat_ne : ∀ j : Fin 3, xHat j ≠ 0 := fun j ↦ by
    rw [hxhat_eq j]
    exact mul_ne_zero (Complex.exp_ne_zero _) hc_ne
  have hphase_iff : ∀ j k : Fin 3, edgePhase (xHat j) = edgePhase (xHat k) ↔ id j = id k := by
    intro j k
    rw [edgePhase_eq_iff_unit_eq, hxhat_eq j, hxhat_eq k,
      exp_I_mul_edgePhase_smul_exp hc_ne, exp_I_mul_edgePhase_smul_exp hc_ne]
    have hcdiv_ne : c / (‖c‖ : ℂ) ≠ 0 :=
      div_ne_zero hc_ne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc_ne))
    rw [mul_left_inj' hcdiv_ne]
    refine ⟨fun hexp ↦ ?_, fun hσ ↦ by subst hσ; rfl⟩
    have hconj := congrArg (starRingEnd ℂ) hexp
    have hstar : ∀ a : Fin 3,
        starRingEnd ℂ (Complex.exp (-Complex.I * (θ₁ a : ℂ))) =
          superGraphWeight ⟨0, by decide⟩ a := fun a ↦ by
      rw [superGraphWeight_def, ← Complex.exp_conj]
      congr 1
      simp [θ₁]
    rw [hstar, hstar] at hconj
    exact hinj hconj
  refine ⟨hphase_iff, fun a ↦ ?_⟩
  have hnorm_pos : 0 < ‖xHat a‖ := norm_pos_iff.mpr (hxhat_ne a)
  set u : ℂ := xHat a / (‖xHat a‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  let L : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (starRingEnd ℂ u * z).re
      map_add' := fun z₁ z₂ ↦ by simp [mul_add]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, mul_comm (starRingEnd ℂ u) (r : ℂ), mul_assoc, Complex.re_ofReal_mul] }
  have hnorm_eq : ∀ j : Fin 3, ‖xHat j‖ = ‖xHat a‖ := fun j ↦ by
    rw [hxhat_eq j, hxhat_eq a, norm_mul, norm_mul]
    have hunit : ∀ b : Fin 3, ‖Complex.exp (-Complex.I * (θ₁ b : ℂ))‖ = 1 := fun b ↦ by
      rw [show -Complex.I * (θ₁ b : ℂ) = ((-θ₁ b : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ₁ b)
    rw [hunit, hunit]
  have hu_eq : u = Complex.exp (Complex.I * (edgePhase (xHat a) : ℂ)) := by
    dsimp [u]
    rw [exp_I_mul_edgePhase_eq_div (hxhat_ne a)]
  refine ⟨L, ‖xHat a‖, hnorm_pos, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · subst hj
    change (starRingEnd ℂ u * xHat j).re = ‖xHat j‖
    have hpos_j : 0 < ‖xHat j‖ := norm_pos_iff.mpr (hxhat_ne j)
    dsimp [u]
    rw [div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal,
      show (starRingEnd ℂ (xHat j) * ((‖xHat j‖ : ℂ))⁻¹) * xHat j =
        (starRingEnd ℂ (xHat j) * xHat j) * ((‖xHat j‖ : ℂ))⁻¹ by ring,
      mul_comm (starRingEnd ℂ (xHat j)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos_j.ne'), mul_one, Complex.ofReal_re]
  · have hph_ne : edgePhase (xHat k) ≠ edgePhase (xHat a) := fun heq ↦
      hk ((hphase_iff k a).mp heq)
    have hdir_ne : xHat k / (‖xHat k‖ : ℂ) ≠ u := by
      rw [← exp_I_mul_edgePhase_eq_div (hxhat_ne k), hu_eq]
      exact fun hexp ↦ hph_ne ((edgePhase_eq_iff_unit_eq (xHat k) (xHat a)).mpr hexp)
    have hre_lt : (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))).re < 1 := by
      have hprod_norm : ‖starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, hu_norm, one_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hxhat_ne k))]
      have hle : (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq hprod_norm
      refine lt_of_le_of_ne hle fun hre1 ↦ hdir_ne ?_
      have him0 : (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))).im = 0 := by
        have hsq := Complex.normSq_apply (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ)))
        rw [Complex.normSq_eq_norm_sq, hprod_norm, hre1] at hsq
        nlinarith
      have hprod1 : starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ)) = 1 := Complex.ext hre1 him0
      have huu : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
      calc
        xHat k / (‖xHat k‖ : ℂ) = (u * starRingEnd ℂ u) * (xHat k / (‖xHat k‖ : ℂ)) := by
          rw [huu, one_mul]
        _ = u * (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))) := mul_assoc _ _ _
        _ = u := by rw [hprod1, mul_one]
    change (starRingEnd ℂ u * xHat k).re < ‖xHat a‖
    have hnk_pos : 0 < ‖xHat k‖ := norm_pos_iff.mpr (hxhat_ne k)
    have hrewrite : starRingEnd ℂ u * xHat k =
        (‖xHat k‖ : ℂ) * (starRingEnd ℂ u * (xHat k / (‖xHat k‖ : ℂ))) := by
      rw [← mul_assoc, mul_comm (‖xHat k‖ : ℂ) (starRingEnd ℂ u), mul_assoc,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnk_pos.ne')]
    rw [hrewrite, Complex.re_ofReal_mul]
    nlinarith [hnorm_eq k]

/-- Connected, non-bipartite, structurally balanced 2-node witness on `⊤ : SimpleGraph (Fin 2)`
confirming that `x₀ = 0` satisfies every standing graph hypothesis of Theorem 1 yet collapses
all steady-state node features to `0`. -/
theorem counterexample_zero_initial_not_phase_separated_connected :
    let H : SimpleGraph (Fin 2) := ⊤
    let G' := partitionBalancedGraph H id true
    let θ₁ : Fin 2 → ℝ := fun a ↦ superGraphEdgePhase ⟨0, by decide⟩ a
    let xHat := G'.balancedSteadyState (by decide : 0 < 2) id θ₁ 0
    G'.IsConnected ∧
    G'.IsNonBipartite ∧
    G'.IsStructurallyBalanced ∧
    G'.IsBalancedPartition id ∧
    xHat 0 = 0 ∧ xHat 1 = 0 ∧ edgePhase (xHat 0) = edgePhase (xHat 1) := by
  dsimp only
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  obtain ⟨_, hpart, hbal, hnb, _, _⟩ :=
    partitionBalancedGraph_selfLoops_spec (⊤ : SimpleGraph (Fin 2)) (by decide : 0 < 2)
      Function.surjective_id
  have hGconn : (partitionBalancedGraph (⊤ : SimpleGraph (Fin 2)) id true).IsConnected :=
    partitionBalancedGraph_isConnected hconn (by decide : 0 < 2) Function.surjective_id
  exact ⟨hGconn, hnb, hbal, hpart, counterexample_zero_initial_not_phase_separated _ _⟩

end Papers.arxiv_2511_13937
