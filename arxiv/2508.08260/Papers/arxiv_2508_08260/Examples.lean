module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points for Weakly Compatible Mappings via Bivariate Auxiliary
   Functions", arXiv:2508.08260, https://arxiv.org/abs/2508.08260. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08260.Corollaries

/-!
# Cited Literature Theorems, Linear Specializations, and Witnesses (`arXiv:2508.08260`)

This module completes the formalization of Babu, Negash, and Bogale (`arXiv:2508.08260`) with:

1. **Choudhury–Dutta's theorem (`theorem_1_6`, Theorem 1.6)**: proved directly by Picard
   iteration under standard Lean axioms.
2. **Sastry–Krishna Murthy's theorem (`theorem_1_9`)**: proved directly from
   `IsSeqWeakCompatible` (`PaperLib.Topology.FixedPoint.SeqWeakCompatible`) and
   `sastryMaxTerm` (`Papers.arxiv_2508_08260.Defs`), providing the baseline benchmark compared in
   Remark 2.4.
3. **Linear weightless specialization (`remark_2_6_jungck_linear`, `\label{rem:2.6}` (ii)–(iii))**:
   specializing Theorem 2.5 to $p = \lambda = 1$, weight $r = q = 0$, and $\varphi(t) = c t$
   ($c \in [0, 1)$) to recover the Jungck/Al-Thagafi–Shahzad linear contraction form.
4. **Non-degenerate concrete witness (`theorem_2_1_concrete_example`)**: explicit instantiation of
   Theorem 2.1 on $K = [0, 1] \subseteq \mathbb{R}$ with four distinct self-maps
   $A(x) = x$, $B(x) = x / 2$, $S(x) = x / 4$, and $T(x) = x / 8$.
5. **Source erratum counterexample and repair (`erratum_example_1_4_ii_counterexample`,
   `example_1_4_ii_repair`)**: compiling disproof of Example 1.4(ii)
   ($\psi(s, t) = s^p t^q + t^r$ for $p > 0, q \ge 0, r > 0$) when $q > 0$, together with the
   sharp repair for $q = 0$.

## Main declarations

- `Papers.arxiv_2508_08260.theorem_1_6`.
- `Papers.arxiv_2508_08260.theorem_1_9`.
- `Papers.arxiv_2508_08260.remark_2_6_jungck_linear`.
- `Papers.arxiv_2508_08260.theorem_2_1_concrete_example`.
- `Papers.arxiv_2508_08260.erratum_example_1_4_ii_counterexample`,
  `Papers.arxiv_2508_08260.example_1_4_ii_repair`.

## Source correspondence

- `main.tex`, Example 1.4(ii) (line 104):
  `erratum_example_1_4_ii_counterexample`, `example_1_4_ii_repair`.
- `main.tex`, Theorem 1.6 (lines 121–128): `theorem_1_6`.
- `main.tex`, `\label{thm:1.9}` (lines 172–182): `theorem_1_9`.
- `main.tex`, `\label{thm:main}` (lines 201–213):
  `theorem_2_1_concrete_example`.
- `main.tex`, `\label{rem:2.6}` (ii)–(iii) (lines 523–525):
  `remark_2_6_jungck_linear`.

## Formalization Notes

- In `main.tex` line 104 (Example 1.4(ii)), the family
  $\psi(s, t) = s^p t^q + t^r$ is claimed to belong to $\Psi$ for all $p > 0$, $q \ge 0$, $r > 0$.
  Whenever $q > 0$, $\psi(1, 0) = 1^p \cdot 0^q + 0^r = 0$ with $1 \ne 0$, violating
  Condition-A(iii). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2508_08260

@[expose] public section

open Filter Set
open scoped NNReal Topology

section ChoudhuryDutta

/-- **Choudhury–Dutta Theorem (`arXiv:2508.08260`, Theorem 1.6, lines 121–128)**: let `T : X → X`
be a self-map of a nonempty complete metric space `(X, d)` satisfying the Choudhury–Dutta
bivariate contractive inequality for some `ψ ∈ Ψ`, `r < 1`, and `s ≤ 1`. Then `T` has a unique
fixed point in `X`. -/
theorem theorem_1_6 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {r s : ℝ≥0} (hr : r < 1) (hs : s ≤ 1)
    (hcontr : ∀ x y : X,
      ψ (nndist (T x) (T y), nndist x (T x)) + ψ (nndist y (T y), nndist y (T (T x))) ≤
        r * ψ (nndist x y, nndist x (T x)) + s * ψ (nndist y (T y), nndist y (T x))) :
    ∃! z : X, T z = z := by
  have eq_zero_of_le_mul : ∀ {a : ℝ≥0}, a ≤ r * a → a = 0 := by
    intro a ha
    by_contra hne
    have ha_pos : 0 < a := pos_iff_ne_zero.mpr hne
    have hlt : r * a < a := by simpa using mul_lt_mul_of_pos_right hr ha_pos
    exact not_lt_of_ge ha hlt
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let x : ℕ → X := fun n ↦ T^[n] x₀
  have hx_succ : ∀ n, T (x n) = x (n + 1) :=
    fun n ↦ (Function.iterate_succ_apply' T n x₀).symm
  let d : ℕ → ℝ≥0 := fun n ↦ nndist (x n) (x (n + 1))
  have hstep_biv : ∀ n, ψ (d (n + 1), d n) ≤ r * ψ (d n, d n) := by
    intro n
    have hle := hcontr (x n) (x (n + 1))
    simp only [hx_succ, nndist_self] at hle
    change ψ (d (n + 1), d n) + ψ (d (n + 1), d (n + 1)) ≤
      r * ψ (d n, d n) + s * ψ (d (n + 1), 0) at hle
    have hs_le : s * ψ (d (n + 1), 0) ≤ ψ (d (n + 1), d (n + 1)) :=
      ((mul_le_mul_of_nonneg_right hs zero_le).trans_eq (one_mul _)).trans
        (hψ.monotone_right _ zero_le)
    have hsum : ψ (d (n + 1), d n) + ψ (d (n + 1), d (n + 1)) ≤
        r * ψ (d n, d n) + ψ (d (n + 1), d (n + 1)) :=
      hle.trans (add_le_add_right hs_le _)
    exact add_le_add_iff_right _ |>.mp hsum
  have hd_ant : Antitone d := by
    refine antitone_nat_of_succ_le fun n ↦ le_of_not_gt fun hgt ↦ ?_
    have h1 : ψ (d n, d n) ≤ ψ (d (n + 1), d n) := hψ.monotone ⟨hgt.le, le_rfl⟩
    have hdn0 : d n = 0 :=
      hψ.fst_eq_zero_of_eq_zero (eq_zero_of_le_mul (h1.trans (hstep_biv n)))
    have h2 : ψ (d (n + 1), 0) ≤ 0 := by
      have h := hstep_biv n
      rwa [hdn0, hψ.map_zero_zero, mul_zero] at h
    have hdn1_0 : d (n + 1) = 0 :=
      hψ.fst_eq_zero_of_map_zero_right (nonpos_iff_eq_zero.mp h2)
    rw [hdn1_0] at hgt
    exact not_lt_of_ge zero_le hgt
  have hstep_diag : ∀ n, ψ (d (n + 1), d (n + 1)) ≤ r * ψ (d n, d n) := fun n ↦
    (hψ.monotone (a := (d (n + 1), d (n + 1))) (b := (d (n + 1), d n))
      ⟨le_rfl, hd_ant (Nat.le_succ n)⟩).trans (hstep_biv n)
  have hd_lim : Tendsto d atTop (nhds (⨅ n, d n)) :=
    tendsto_atTop_ciInf hd_ant (OrderBot.bddBelow _)
  set d₀ : ℝ≥0 := ⨅ n, d n
  have hψ_lim : Tendsto (fun n ↦ ψ (d n, d n)) atTop (nhds (ψ (d₀, d₀))) :=
    (hψ.continuous.tendsto (d₀, d₀)).comp (hd_lim.prodMk_nhds hd_lim)
  have hd₀_le : ψ (d₀, d₀) ≤ r * ψ (d₀, d₀) :=
    le_of_tendsto_of_tendsto (hψ_lim.comp (tendsto_add_atTop_nat 1))
      ((continuous_const.mul continuous_id).continuousAt.tendsto.comp hψ_lim)
      (Eventually.of_forall hstep_diag)
  have hd_zero : Tendsto d atTop (nhds 0) :=
    (hψ.fst_eq_zero_of_eq_zero (eq_zero_of_le_mul hd₀_le)) ▸ hd_lim
  have hd_real : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0) := by
    simpa [d, coe_nndist] using NNReal.tendsto_coe.mpr hd_zero
  have hcauchy : CauchySeq x := by
    by_contra hnot
    obtain ⟨ε, hε, m, n, hm_mono, hn_mono, _, h_mn, _, _, _, h_m1_n1⟩ :=
      exists_subseq_five_dist_tendsto_of_not_cauchySeq hd_real hnot
    have hε_nn : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε
    have h_mn' : Tendsto (fun k ↦ nndist (x (m k)) (x (n k))) atTop (nhds (Real.toNNReal ε)) := by
      rw [← NNReal.tendsto_coe]; simpa [coe_nndist, Real.coe_toNNReal _ hε.le] using h_mn
    have h_m1_n1' : Tendsto (fun k ↦ nndist (x (m k + 1)) (x (n k + 1))) atTop
        (nhds (Real.toNNReal ε)) := by
      rw [← NNReal.tendsto_coe]; simpa [coe_nndist, Real.coe_toNNReal _ hε.le] using h_m1_n1
    have hdm : Tendsto (fun k ↦ d (m k)) atTop (nhds 0) := hd_zero.comp hm_mono.tendsto_atTop
    have hdn : Tendsto (fun k ↦ d (n k)) atTop (nhds 0) := hd_zero.comp hn_mono.tendsto_atTop
    have h_n_m1 : Tendsto (fun k ↦ nndist (x (n k)) (x (m k + 1))) atTop
        (nhds (Real.toNNReal ε)) := by
      have hstep_m : Tendsto (fun k ↦ dist (x (m k)) (x (m k + 1))) atTop (nhds 0) :=
        hd_real.comp hm_mono.tendsto_atTop
      rw [← NNReal.tendsto_coe]
      simp only [coe_nndist, Real.coe_toNNReal _ hε.le]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using h_mn.sub hstep_m) (by simpa using h_mn.add hstep_m)
        (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [dist_comm (x (n k)) (x (m k + 1))]
        linarith [dist_triangle (x (m k)) (x (m k + 1)) (x (n k))]
      · rw [dist_comm (x (n k)) (x (m k + 1))]
        linarith [dist_triangle (x (m k + 1)) (x (m k)) (x (n k)),
          dist_comm (x (m k + 1)) (x (m k))]
    have h_n_m2 : Tendsto (fun k ↦ nndist (x (n k)) (x (m k + 2))) atTop
        (nhds (Real.toNNReal ε)) := by
      have hstep_m1 : Tendsto (fun k ↦ dist (x (m k + 1)) (x (m k + 2))) atTop (nhds 0) :=
        hd_real.comp (tendsto_add_atTop_nat 1 |>.comp hm_mono.tendsto_atTop)
      rw [← NNReal.tendsto_coe] at h_n_m1 ⊢
      simp only [coe_nndist, Real.coe_toNNReal _ hε.le] at h_n_m1 ⊢
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using h_n_m1.sub hstep_m1) (by simpa using h_n_m1.add hstep_m1)
        (fun k ↦ ?_) (fun k ↦ ?_)
      · linarith [dist_triangle (x (n k)) (x (m k + 2)) (x (m k + 1)),
          dist_comm (x (m k + 2)) (x (m k + 1))]
      · linarith [dist_triangle (x (n k)) (x (m k + 1)) (x (m k + 2))]
    have hc := hψ.continuous
    have hlhs : Tendsto (fun k ↦
        ψ (nndist (x (m k + 1)) (x (n k + 1)), d (m k)) +
        ψ (d (n k), nndist (x (n k)) (x (m k + 2)))) atTop
        (nhds (ψ (Real.toNNReal ε, 0) + ψ (0, Real.toNNReal ε))) :=
      ((hc.tendsto _).comp (h_m1_n1'.prodMk_nhds hdm)).add
        ((hc.tendsto _).comp (hdn.prodMk_nhds h_n_m2))
    have hrhs : Tendsto (fun k ↦
        r * ψ (nndist (x (m k)) (x (n k)), d (m k)) +
        s * ψ (d (n k), nndist (x (n k)) (x (m k + 1)))) atTop
        (nhds (r * ψ (Real.toNNReal ε, 0) + s * ψ (0, Real.toNNReal ε))) :=
      (((continuous_const.mul continuous_id).continuousAt.tendsto.comp
        ((hc.tendsto _).comp (h_mn'.prodMk_nhds hdm)))).add
        (((continuous_const.mul continuous_id).continuousAt.tendsto.comp
          ((hc.tendsto _).comp (hdn.prodMk_nhds h_n_m1))))
    have hlim_le : ψ (Real.toNNReal ε, 0) + ψ (0, Real.toNNReal ε) ≤
        r * ψ (Real.toNNReal ε, 0) + s * ψ (0, Real.toNNReal ε) := by
      refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
      have h := hcontr (x (m k)) (x (n k))
      simpa only [hx_succ, d] using h
    have hs_le : s * ψ (0, Real.toNNReal ε) ≤ ψ (0, Real.toNNReal ε) := by
      simpa using mul_le_mul_of_nonneg_right hs zero_le
    have h1_le : ψ (Real.toNNReal ε, 0) ≤ r * ψ (Real.toNNReal ε, 0) :=
      add_le_add_iff_right _ |>.mp (hlim_le.trans (add_le_add_right hs_le _))
    exact hε_nn.ne' (hψ.fst_eq_zero_of_map_zero_right (eq_zero_of_le_mul h1_le))
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz1 : Tendsto (fun n ↦ x (n + 1)) atTop (nhds z) :=
    hz_lim.comp (tendsto_add_atTop_nat 1)
  have hz2 : Tendsto (fun n ↦ x (n + 2)) atTop (nhds z) :=
    hz_lim.comp (tendsto_add_atTop_nat 2)
  set δ : ℝ≥0 := nndist z (T z)
  have hTz : T z = z := by
    have hc := hψ.continuous
    have hlhs : Tendsto (fun n ↦
        ψ (nndist (x (n + 1)) (T z), d n) + ψ (δ, nndist z (x (n + 2)))) atTop
        (nhds (ψ (δ, 0) + ψ (δ, 0))) := by
      have h1 : Tendsto (fun n ↦ nndist (x (n + 1)) (T z)) atTop (nhds δ) :=
        hz1.nndist (tendsto_const_nhds (x := T z))
      have h2 : Tendsto (fun n ↦ nndist z (x (n + 2))) atTop (nhds 0) := by
        simpa only [nndist_self] using (tendsto_const_nhds (x := z)).nndist hz2
      exact ((hc.tendsto _).comp (h1.prodMk_nhds hd_zero)).add
        ((hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h2))
    have hrhs : Tendsto (fun n ↦
        r * ψ (nndist (x n) z, d n) + s * ψ (δ, nndist z (x (n + 1)))) atTop
        (nhds (r * ψ (0, 0) + s * ψ (δ, 0))) := by
      have h1 : Tendsto (fun n ↦ nndist (x n) z) atTop (nhds 0) := by
        simpa only [nndist_self] using hz_lim.nndist (tendsto_const_nhds (x := z))
      have h2 : Tendsto (fun n ↦ nndist z (x (n + 1))) atTop (nhds 0) := by
        simpa only [nndist_self] using (tendsto_const_nhds (x := z)).nndist hz1
      exact (((continuous_const.mul continuous_id).continuousAt.tendsto.comp
        ((hc.tendsto _).comp (h1.prodMk_nhds hd_zero)))).add
        (((continuous_const.mul continuous_id).continuousAt.tendsto.comp
          ((hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h2))))
    have hlim_le : ψ (δ, 0) + ψ (δ, 0) ≤ r * ψ (0, 0) + s * ψ (δ, 0) := by
      refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ ?_)
      have h := hcontr (x n) z
      simpa only [hx_succ, d, δ] using h
    have hs_le : s * ψ (δ, 0) ≤ ψ (δ, 0) := by
      simpa using mul_le_mul_of_nonneg_right hs zero_le
    have h2_le : ψ (δ, 0) + ψ (δ, 0) ≤ ψ (δ, 0) := by
      have h := hlim_le.trans (add_le_add_right hs_le _)
      rwa [hψ.map_zero_zero, mul_zero, zero_add] at h
    have hψδ0 : ψ (δ, 0) = 0 := nonpos_iff_eq_zero.mp (add_le_iff_nonpos_left.mp h2_le)
    exact (nndist_eq_zero.mp (hψ.fst_eq_zero_of_map_zero_right hψδ0)).symm
  refine ⟨z, hTz, fun w hw ↦ ?_⟩
  have hle := hcontr z w
  simp only [hTz, hw, nndist_self] at hle
  have hs_le : s * ψ (0, nndist w z) ≤ ψ (0, nndist w z) := by
    simpa using mul_le_mul_of_nonneg_right hs zero_le
  have h1_le : ψ (nndist z w, 0) ≤ r * ψ (nndist z w, 0) :=
    add_le_add_iff_right _ |>.mp (hle.trans (add_le_add_right hs_le _))
  exact (nndist_eq_zero.mp (hψ.fst_eq_zero_of_map_zero_right (eq_zero_of_le_mul h1_le))).symm

end ChoudhuryDutta

section SastryKrishnaMurthy

private lemma sastryMaxTerm_le_diag_of_le {X : Type*} [PseudoMetricSpace X]
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {A T : X → X} {x y : X} {δ : ℝ≥0}
    (hAA : nndist (A x) (A y) ≤ δ) (hTAx : nndist (T x) (A x) ≤ δ)
    (hTAy : nndist (T y) (A y) ≤ δ) (hTAxy : nndist (T x) (A y) ≤ δ) :
    sastryMaxTerm ψ A T x y ≤ ψ (δ, δ) := by
  rw [sastryMaxTerm_def]
  exact max_le (hψ.monotone ⟨hAA, hTAx⟩)
    (max_le (hψ.monotone ⟨hAA, hTAy⟩)
      (max_le (hψ.monotone ⟨hTAx, hTAy⟩)
        (max_le (hψ.monotone ⟨hTAy, hTAx⟩)
          (max_le (hψ.monotone ⟨hTAxy, hTAx⟩) (hψ.monotone ⟨hTAxy, hTAy⟩)))))

private lemma sastry_nndist_zero_of_le {X : Type*} [MetricSpace X]
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    {A T : X → X} {x y a b : X}
    (hle : ψ (nndist a b, nndist a b) ≤ φ (sastryMaxTerm ψ A T x y))
    (hmax : sastryMaxTerm ψ A T x y ≤ ψ (nndist a b, nndist a b)) :
    a = b := by
  have hle' : ψ (nndist a b, nndist a b) ≤ φ (ψ (nndist a b, nndist a b)) :=
    hle.trans (hφ.monotone hmax)
  exact nndist_eq_zero.mp (hψ.fst_eq_zero_of_eq_zero (hφ.eq_zero_of_le_apply hle'))

/-- **Sastry–Krishna Murthy Theorem (`arXiv:2508.08260`)**: on a nonempty
complete metric space `(X, d)`, if `(T, A)` is sequentially weak compatible (`IsSeqWeakCompatible`),
`range T ⊆ range A`, `T` is continuous, and `(A, T)` satisfies the Sastry–Krishna Murthy
bivariate contraction inequality for `ψ ∈ Ψ` and `φ ∈ Φ`, then `A` and `T` possess a unique
common fixed point. -/
theorem theorem_1_9 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {A T : X → X} (hseq : IsSeqWeakCompatible T A)
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x y : X,
      ψ (nndist (T x) (T y), nndist (T x) (T y)) ≤ φ (sastryMaxTerm ψ A T x y))
    (hTA : range T ⊆ range A) (hTcont : Continuous T) :
    ∃! z : X, A z = z ∧ T z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hTK : T '' univ ⊆ A '' univ := by simpa using hTA
  obtain ⟨x, y, _, _, hy_even, hy_even_A, hy_odd, hy_odd_B⟩ :=
    exists_jungckIterSeq hTK hTK (mem_univ x₀)
  have hyT : ∀ m, y m = T (x m) := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]; exact hy_even k
    · exact hy_odd k
  have hyA : ∀ m, y m = A (x (m + 1)) := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]; exact hy_even_A k
    · have h := hy_odd_B k
      rwa [show 2 * k + 2 = 2 * k + 1 + 1 by ring] at h
  have hstep_all : ∀ m, nndist (y (m + 1)) (y (m + 2)) ≤ nndist (y m) (y (m + 1)) ∧
      ψ (nndist (y (m + 1)) (y (m + 2)), nndist (y (m + 1)) (y (m + 2))) ≤
        φ (ψ (nndist (y m) (y (m + 1)), nndist (y m) (y (m + 1)))) := by
    intro m
    have hyA2 : y (m + 1) = A (x (m + 2)) := by
      simpa only [Nat.add_assoc] using hyA (m + 1)
    have hle := hcontr (x (m + 1)) (x (m + 2))
    rw [← hyT (m + 1), ← hyT (m + 2)] at hle
    have hle_step : nndist (y (m + 1)) (y (m + 2)) ≤ nndist (y m) (y (m + 1)) := by
      refine le_of_not_gt fun hgt ↦ ?_
      have heq := sastry_nndist_zero_of_le hψ hφ hle
        (sastryMaxTerm_le_diag_of_le (A := A) (T := T) (x := x (m + 1)) (y := x (m + 2)) hψ
          (by rw [← hyA m, ← hyA2]; exact hgt.le)
          (by rw [← hyT (m + 1), ← hyA m, nndist_comm]; exact hgt.le)
          (by rw [← hyT (m + 2), ← hyA2, nndist_comm])
          (by rw [← hyT (m + 1), ← hyA2, nndist_self]; exact zero_le))
      rw [heq, nndist_self] at hgt
      exact not_lt_of_ge zero_le hgt
    have hmax0 := sastryMaxTerm_le_diag_of_le (A := A) (T := T)
      (x := x (m + 1)) (y := x (m + 2)) hψ
      (δ := nndist (y m) (y (m + 1)))
      (by rw [← hyA m, ← hyA2])
      (by rw [← hyT (m + 1), ← hyA m, nndist_comm])
      (by rw [← hyT (m + 2), ← hyA2, nndist_comm]; exact hle_step)
      (by rw [← hyT (m + 1), ← hyA2, nndist_self]; exact zero_le)
    exact ⟨hle_step, hle.trans (hφ.monotone hmax0)⟩
  have hant : Antitone (fun m ↦ nndist (y m) (y (m + 1))) :=
    antitone_nat_of_succ_le fun m ↦ (hstep_all m).1
  let α : ℕ → ℝ≥0 := fun m ↦ nndist (y m) (y (m + 1))
  have hα_lim : Tendsto α atTop (nhds (⨅ m, α m)) :=
    tendsto_atTop_ciInf hant (OrderBot.bddBelow _)
  set α₀ : ℝ≥0 := ⨅ m, α m
  have hψ_lim : Tendsto (fun m ↦ ψ (α m, α m)) atTop (nhds (ψ (α₀, α₀))) :=
    (hψ.continuous.tendsto (α₀, α₀)).comp (hα_lim.prodMk_nhds hα_lim)
  have hφ_lim : Tendsto (fun m ↦ φ (ψ (α m, α m))) atTop (nhds (φ (ψ (α₀, α₀)))) :=
    (hφ.continuous.tendsto _).comp hψ_lim
  have hα₀_le : ψ (α₀, α₀) ≤ φ (ψ (α₀, α₀)) :=
    le_of_tendsto_of_tendsto (hψ_lim.comp (tendsto_add_atTop_nat 1)) hφ_lim
      (Eventually.of_forall fun m ↦ (hstep_all m).2)
  have hstep_zero : Tendsto α atTop (nhds 0) :=
    (hψ.fst_eq_zero_of_eq_zero (hφ.eq_zero_of_le_apply hα₀_le)) ▸ hα_lim
  have hstep_real : Tendsto (fun m ↦ dist (y m) (y (m + 1))) atTop (nhds 0) := by
    simpa [α, coe_nndist] using NNReal.tendsto_coe.mpr hstep_zero
  have hcauchy : CauchySeq y := by
    by_contra hnot
    obtain ⟨ε, hε, m, n, hm_mono, hn_mono, _, h_mn, _, _, _, h_m1_n1⟩ :=
      exists_subseq_five_dist_tendsto_of_not_cauchySeq hstep_real hnot
    have hε_nn : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε
    have h_mn' : Tendsto (fun k ↦ nndist (y (m k)) (y (n k))) atTop (nhds (Real.toNNReal ε)) := by
      rw [← NNReal.tendsto_coe]; simpa [coe_nndist, Real.coe_toNNReal _ hε.le] using h_mn
    have h_m1_n1' : Tendsto (fun k ↦ nndist (y (m k + 1)) (y (n k + 1))) atTop
        (nhds (Real.toNNReal ε)) := by
      rw [← NNReal.tendsto_coe]; simpa [coe_nndist, Real.coe_toNNReal _ hε.le] using h_m1_n1
    have h_m1_m : Tendsto (fun k ↦ nndist (y (m k + 1)) (y (m k))) atTop (nhds 0) := by
      have hcomp := hstep_zero.comp hm_mono.tendsto_atTop
      dsimp only [Function.comp_def, α] at hcomp
      simpa only [nndist_comm] using hcomp
    have h_n1_n : Tendsto (fun k ↦ nndist (y (n k + 1)) (y (n k))) atTop (nhds 0) := by
      have hcomp := hstep_zero.comp hn_mono.tendsto_atTop
      dsimp only [Function.comp_def, α] at hcomp
      simpa only [nndist_comm] using hcomp
    have h_m1_n' : Tendsto (fun k ↦ nndist (y (m k + 1)) (y (n k))) atTop
        (nhds (Real.toNNReal ε)) := by
      have hstep_n : Tendsto (fun k ↦ dist (y (n k)) (y (n k + 1))) atTop (nhds 0) :=
        hstep_real.comp hn_mono.tendsto_atTop
      rw [← NNReal.tendsto_coe]
      simp only [coe_nndist, Real.coe_toNNReal _ hε.le]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using h_m1_n1.sub hstep_n) (by simpa using h_m1_n1.add hstep_n)
        (fun k ↦ ?_) (fun k ↦ ?_)
      · linarith [dist_triangle (y (m k + 1)) (y (n k)) (y (n k + 1))]
      · have htri := dist_triangle (y (m k + 1)) (y (n k + 1)) (y (n k))
        rw [dist_comm (y (n k + 1)) (y (n k))] at htri
        linarith
    have hmax_lim := tendsto_sastryMaxTerm_of_tendsto hψ (A := A) (T := T)
      (u := fun k ↦ x (m k + 1)) (v := fun k ↦ x (n k + 1))
      (by simpa only [← hyA (m _), ← hyA (n _)] using h_mn')
      (by simpa only [← hyT (m _ + 1), ← hyA (m _)] using h_m1_m)
      (by simpa only [← hyT (n _ + 1), ← hyA (n _)] using h_n1_n)
      (by simpa only [← hyT (m _ + 1), ← hyA (n _)] using h_m1_n')
    have hlhs_lim : Tendsto (fun k ↦ ψ (nndist (T (x (m k + 1))) (T (x (n k + 1))),
        nndist (T (x (m k + 1))) (T (x (n k + 1))))) atTop
        (nhds (ψ (Real.toNNReal ε, Real.toNNReal ε))) := by
      have hTT : Tendsto (fun k ↦ nndist (T (x (m k + 1))) (T (x (n k + 1)))) atTop
          (nhds (Real.toNNReal ε)) := by
        simpa only [← hyT] using h_m1_n1'
      exact (hψ.continuous.tendsto _).comp (hTT.prodMk_nhds hTT)
    have hcontra_le : ψ (Real.toNNReal ε, Real.toNNReal ε) ≤ φ (ψ (Real.toNNReal ε, 0)) :=
      le_of_tendsto_of_tendsto hlhs_lim ((hφ.continuous.tendsto _).comp hmax_lim)
        (Eventually.of_forall fun k ↦ hcontr _ _)
    have hcontra_le' : ψ (Real.toNNReal ε, Real.toNNReal ε) ≤
        φ (ψ (Real.toNNReal ε, Real.toNNReal ε)) :=
      hcontra_le.trans (hφ.monotone (hψ.monotone_right _ zero_le))
    exact hε_nn.ne' (hψ.fst_eq_zero_of_eq_zero (hφ.eq_zero_of_le_apply hcontra_le'))
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_shift : Tendsto (fun n ↦ y (n + 1)) atTop (nhds z) :=
    hz_lim.comp (tendsto_add_atTop_nat 1)
  have hAu_lim : Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds z) := by
    simpa only [← hyA] using hz_lim
  have hTu_lim : Tendsto (fun n ↦ T (x (n + 1))) atTop (nhds z) := by
    simpa only [← hyT] using hz_shift
  have hTA_lim : Tendsto (fun n ↦ T (A (x (n + 1)))) atTop (nhds (T z)) :=
    (hTcont.tendsto z).comp hAu_lim
  have hTT_lim : Tendsto (fun n ↦ T (T (x (n + 1)))) atTop (nhds (T z)) :=
    (hTcont.tendsto z).comp hTu_lim
  have hAT_lim : Tendsto (fun n ↦ A (T (x (n + 1)))) atTop (nhds (T z)) :=
    hseq (fun n ↦ x (n + 1)) z hAu_lim hTu_lim hTA_lim hTT_lim
  have hAy_lim : Tendsto (fun n ↦ A (y (n + 1))) atTop (nhds (T z)) := by
    simpa only [hyT] using hAT_lim
  have hTy_lim : Tendsto (fun n ↦ T (y (n + 1))) atTop (nhds (T z)) :=
    (hTcont.tendsto z).comp hz_shift
  set δ₁ : ℝ≥0 := nndist (T z) z
  have hTz : T z = z := by
    have h1 : Tendsto (fun n ↦ nndist (A (y (n + 1))) (A (x (n + 1)))) atTop (nhds δ₁) :=
      hAy_lim.nndist hAu_lim
    have h2 : Tendsto (fun n ↦ nndist (T (y (n + 1))) (A (y (n + 1)))) atTop (nhds 0) := by
      simpa only [nndist_self] using hTy_lim.nndist hAy_lim
    have h3 : Tendsto (fun n ↦ nndist (T (x (n + 1))) (A (x (n + 1)))) atTop (nhds 0) := by
      simpa only [nndist_self] using hTu_lim.nndist hAu_lim
    have h4 : Tendsto (fun n ↦ nndist (T (y (n + 1))) (A (x (n + 1)))) atTop (nhds δ₁) :=
      hTy_lim.nndist hAu_lim
    have hmax := tendsto_sastryMaxTerm_of_tendsto hψ
      (u := fun n ↦ y (n + 1)) (v := fun n ↦ x (n + 1)) h1 h2 h3 h4
    have hlhs : Tendsto (fun n ↦ ψ (nndist (T (y (n + 1))) (T (x (n + 1))),
        nndist (T (y (n + 1))) (T (x (n + 1))))) atTop (nhds (ψ (δ₁, δ₁))) :=
      (hψ.continuous.tendsto _).comp ((hTy_lim.nndist hTu_lim).prodMk_nhds (hTy_lim.nndist hTu_lim))
    have hle : ψ (δ₁, δ₁) ≤ φ (ψ (δ₁, 0)) :=
      le_of_tendsto_of_tendsto hlhs ((hφ.continuous.tendsto _).comp hmax)
        (Eventually.of_forall fun n ↦ hcontr _ _)
    exact nndist_eq_zero.mp (hψ.fst_eq_zero_of_eq_zero
      (hφ.eq_zero_of_le_apply (hle.trans (hφ.monotone (hψ.monotone_right _ zero_le)))))
  obtain ⟨u, hAu⟩ : z ∈ range A := hTA ⟨z, hTz⟩
  set δ₂ : ℝ≥0 := nndist (T u) z
  have hTu : T u = z := by
    have h1 : Tendsto (fun n ↦ nndist (A u) (A (x (n + 1)))) atTop (nhds 0) := by
      simpa only [hAu, nndist_self] using (tendsto_const_nhds (x := z)).nndist hAu_lim
    have h2 : Tendsto (fun n ↦ nndist (T (x (n + 1))) (A (x (n + 1)))) atTop (nhds 0) := by
      simpa only [nndist_self] using hTu_lim.nndist hAu_lim
    have h3 : Tendsto (fun n ↦ nndist (T u) (A (x (n + 1)))) atTop (nhds δ₂) :=
      (tendsto_const_nhds (x := T u)).nndist hAu_lim
    have hc := hψ.continuous
    have t1 := (hc.tendsto (0, δ₂)).comp (h1.prodMk_nhds tendsto_const_nhds)
    have t2 := (hc.tendsto (0, 0)).comp (h1.prodMk_nhds h2)
    have t3 := (hc.tendsto (δ₂, 0)).comp (tendsto_const_nhds.prodMk_nhds h2)
    have t4 := (hc.tendsto (0, δ₂)).comp (h2.prodMk_nhds tendsto_const_nhds)
    have t5 := (hc.tendsto (δ₂, δ₂)).comp (h3.prodMk_nhds tendsto_const_nhds)
    have t6 := (hc.tendsto (δ₂, 0)).comp (h3.prodMk_nhds h2)
    have hTAu : nndist (T u) (A u) = δ₂ := by rw [hAu]
    have hmax : Tendsto (fun n ↦ sastryMaxTerm ψ A T u (x (n + 1))) atTop
        (nhds (max (ψ (0, δ₂)) (max (ψ (0, 0)) (max (ψ (δ₂, 0))
          (max (ψ (0, δ₂)) (max (ψ (δ₂, δ₂)) (ψ (δ₂, 0)))))))) := by
      simpa only [sastryMaxTerm_def, Function.comp_def, hTAu] using
        t1.max (t2.max (t3.max (t4.max (t5.max t6))))
    have hlhs : Tendsto (fun n ↦ ψ (nndist (T u) (T (x (n + 1))),
        nndist (T u) (T (x (n + 1))))) atTop (nhds (ψ (δ₂, δ₂))) :=
      (hc.tendsto _).comp
        (((tendsto_const_nhds (x := T u)).nndist hTu_lim).prodMk_nhds
          ((tendsto_const_nhds (x := T u)).nndist hTu_lim))
    have hle := le_of_tendsto_of_tendsto hlhs ((hφ.continuous.tendsto _).comp hmax)
      (Eventually.of_forall fun n ↦ hcontr u (x (n + 1)))
    have hmax_le : max (ψ (0, δ₂)) (max (ψ (0, 0)) (max (ψ (δ₂, 0))
        (max (ψ (0, δ₂)) (max (ψ (δ₂, δ₂)) (ψ (δ₂, 0)))))) ≤ ψ (δ₂, δ₂) :=
      max_le (hψ.monotone ⟨zero_le, le_rfl⟩)
        (max_le (hψ.monotone ⟨zero_le, zero_le⟩)
          (max_le (hψ.monotone ⟨le_rfl, zero_le⟩)
            (max_le (hψ.monotone ⟨zero_le, le_rfl⟩)
              (max_le le_rfl (hψ.monotone ⟨le_rfl, zero_le⟩)))))
    exact nndist_eq_zero.mp (hψ.fst_eq_zero_of_eq_zero
      (hφ.eq_zero_of_le_apply (hle.trans (hφ.monotone hmax_le))))
  have hAz : A z = z := by
    have hc := hseq.weaklyCompatible u (hAu.trans hTu.symm)
    rw [hTu, hAu, hTz] at hc
    exact hc
  refine ⟨z, ⟨hAz, hTz⟩, fun w ⟨hAw, hTw⟩ ↦ ?_⟩
  have hle := hcontr z w
  rw [hTz, hTw] at hle
  refine (sastry_nndist_zero_of_le hψ hφ hle
    (sastryMaxTerm_le_diag_of_le (A := A) (T := T) hψ ?_ ?_ ?_ ?_)).symm
  · rw [hAz, hAw]
  · rw [hAz, hTz, nndist_self]; exact zero_le
  · rw [hAw, hTw, nndist_self]; exact zero_le
  · rw [hTz, hAw]

end SastryKrishnaMurthy

section LinearSpecializationAndWitnesses

/-- **Remark 2.6(ii)–(iii) (`arXiv:2508.08260`)**: specializing Theorem 2.5 to
$p = \lambda = 1$, weight $r = q = 0$, and linear contractive gauge $\varphi(t) = c t$
($0 \le c < 1$) yields unique common fixed points under Jungck/Al-Thagafi–Shahzad linear
contraction bounds. -/
theorem remark_2_6_jungck_linear {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A B S T : X → X}
    (hAK : MapsTo A K K) (hBK : MapsTo B K K) (hSK : MapsTo S K K) (hTK : MapsTo T K K)
    {c : ℝ≥0} (hc : c < 1)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      nndist (S x) (T y) ≤ c * bivariateMaxTerm Prod.fst A B S T x y)
    (hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K))
    (hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K))
    (hTA_sub : T '' K ⊆ A '' K) (hSB_sub : S '' K ⊆ B '' K)
    (hcomp : IsComplete (T '' K) ∨ IsComplete (S '' K) ∨
      IsComplete (A '' K) ∨ IsComplete (B '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  have hsolve : ∀ {c' : ℝ≥0}, 0 < c' → c' < 1 →
      (∀ x ∈ K, ∀ y ∈ K, nndist (S x) (T y) ≤ c' * bivariateMaxTerm Prod.fst A B S T x y) →
      ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
    intro c' hc0 hc1 hcontr'
    refine theorem_2_5 hKne hAK hBK hSK hTK (isContractiveGauge_const_mul hc0 hc1)
      (p := 1) (q := 0) (lam := 1) (r := 0)
      zero_lt_one le_rfl zero_lt_one (Or.inl rfl)
      (fun x hx y hy ↦ by
        have hbiv : bivariateMaxTerm
            (fun u : ℝ≥0 × ℝ≥0 ↦ (u.1 ^ (1 : ℝ) + 0 * u.2 ^ (0 : ℝ)) ^ (1 : ℝ))
            A B S T x y = bivariateMaxTerm Prod.fst A B S T x y := by
          simp [bivariateMaxTerm_def]
        simpa only [NNReal.rpow_one, zero_mul, add_zero, hbiv] using hcontr' x hx y hy)
      hwAS hwBT hTA_sub hSB_sub hcomp
  by_cases hc0 : 0 < c
  · exact hsolve hc0 hc hcontr
  · have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0) zero_le
    refine hsolve (c' := 1 / 2) (by norm_num) (by norm_num) fun x hx y hy ↦ ?_
    have h0 := hcontr x hx y hy
    rw [hc_eq, zero_mul, nonpos_iff_eq_zero] at h0
    rw [h0]
    exact zero_le

/-- Concrete non-degenerate instantiation of `main_theorem` on
$K = [0, 1] \subseteq \mathbb{R}$ with four distinct self-maps $A(x) = x$, $B(x) = x / 2$,
$S(x) = x / 4$, $T(x) = x / 8$, $\psi(s, t) = s + t$, and $\varphi(u) = \frac{1}{2} u$,
establishing the unique common fixed point $z = 0 \in [0, 1]$. -/
theorem theorem_2_1_concrete_example :
    ∃! z : ℝ, z ∈ Icc (0 : ℝ) 1 ∧
      (fun x : ℝ ↦ x) z = z ∧ (fun x : ℝ ↦ x / 2) z = z ∧
      (fun x : ℝ ↦ x / 4) z = z ∧ (fun x : ℝ ↦ x / 8) z = z := by
  let K : Set ℝ := Icc 0 1
  let A : ℝ → ℝ := fun x ↦ x
  let B : ℝ → ℝ := fun x ↦ x / 2
  let S : ℝ → ℝ := fun x ↦ x / 4
  let T : ℝ → ℝ := fun x ↦ x / 8
  have hKne : K.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hAK : MapsTo A K K := fun x hx ↦ hx
  have hBK : MapsTo B K K := fun x hx ↦ by
    dsimp only [B, K] at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hSK : MapsTo S K K := fun x hx ↦ by
    dsimp only [S, K] at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hTK : MapsTo T K K := fun x hx ↦ by
    dsimp only [T, K] at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hψ : IsBivariateAuxiliary (fun u : ℝ≥0 × ℝ≥0 ↦ u.1 ^ (1 : ℝ) + u.2 ^ (1 : ℝ)) :=
    isBivariateAuxiliary_rpow_add zero_lt_one zero_lt_one
  have hφ : IsContractiveGauge (fun u : ℝ≥0 ↦ (1 / 2 : ℝ≥0) * u) :=
    isContractiveGauge_const_mul (by norm_num) (by norm_num)
  have hcontr : ∀ x ∈ K, ∀ y ∈ K,
      (fun u : ℝ≥0 × ℝ≥0 ↦ u.1 ^ (1 : ℝ) + u.2 ^ (1 : ℝ))
        (nndist (S x) (T y), nndist (S x) (T y)) ≤
        ((1 / 2 : ℝ≥0) *
          bivariateMaxTerm (fun u : ℝ≥0 × ℝ≥0 ↦ u.1 ^ (1 : ℝ) + u.2 ^ (1 : ℝ)) A B S T x y) := by
    intro x _ y _
    rw [← NNReal.coe_le_coe]
    have hlhs : (((fun u : ℝ≥0 × ℝ≥0 ↦ u.1 ^ (1 : ℝ) + u.2 ^ (1 : ℝ))
        (nndist (S x) (T y), nndist (S x) (T y))) : ℝ) = 2 * |x / 4 - y / 8| := by
      simp [S, T, Real.dist_eq]; ring
    have hfirst : (((fun u : ℝ≥0 × ℝ≥0 ↦ u.1 ^ (1 : ℝ) + u.2 ^ (1 : ℝ))
        (nndist (A x) (B y), nndist (A x) (S x))) : ℝ) = |x - y / 2| + |x - x / 4| := by
      simp [A, B, S, Real.dist_eq]
    have hle_max : (|x - y / 2| + |x - x / 4| : ℝ) ≤
        (bivariateMaxTerm (fun u : ℝ≥0 × ℝ≥0 ↦ u.1 ^ (1 : ℝ) + u.2 ^ (1 : ℝ)) A B S T x y : ℝ) := by
      rw [← hfirst, NNReal.coe_le_coe, bivariateMaxTerm_def]
      exact le_max_left _ _
    have habs : 2 * |x / 4 - y / 8| ≤ (1 / 2 : ℝ) * (|x - y / 2| + |x - x / 4|) := by
      have h1 : x / 4 - y / 8 = (x - y / 2) / 4 := by ring
      rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_nonneg (x - y / 2), abs_nonneg (x - x / 4)]
    rw [hlhs]
    push_cast at hle_max ⊢
    linarith
  have hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K) := by
    intro ⟨x, hx⟩ _
    ext; simp [A, S]
  have hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K) := by
    intro ⟨x, hx⟩ _
    ext; simp [B, T]; ring
  have hTA_cl : closure (T '' K) ⊆ A '' K := by
    have hTimg : T '' K = Icc (0 : ℝ) (1 / 8) := by
      ext z; simp only [mem_image, K, T, mem_Icc]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hz0, hz1⟩; exact ⟨8 * z, ⟨by linarith, by linarith⟩, by ring⟩
    have hAimg : A '' K = Icc (0 : ℝ) 1 := by simp [A, K]
    rw [hTimg, isClosed_Icc.closure_eq, hAimg]
    exact Icc_subset_Icc_right (by norm_num)
  have hSB_cl : closure (S '' K) ⊆ B '' K := by
    have hSimg : S '' K = Icc (0 : ℝ) (1 / 4) := by
      ext z; simp only [mem_image, K, S, mem_Icc]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hz0, hz1⟩; exact ⟨4 * z, ⟨by linarith, by linarith⟩, by ring⟩
    have hBimg : B '' K = Icc (0 : ℝ) (1 / 2) := by
      ext z; simp only [mem_image, K, B, mem_Icc]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hz0, hz1⟩; exact ⟨2 * z, ⟨by linarith, by linarith⟩, by ring⟩
    rw [hSimg, isClosed_Icc.closure_eq, hBimg]
    exact Icc_subset_Icc_right (by norm_num)
  have hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (closure (S '' K)) ∨
      IsComplete (A '' K) ∨ IsComplete (B '' K) := by
    refine Or.inr (Or.inr (Or.inl ?_))
    have hAimg : A '' K = Icc (0 : ℝ) 1 := by simp [A, K]
    rw [hAimg]
    exact isCompact_Icc.isComplete
  exact main_theorem hKne hAK hBK hSK hTK hψ hφ hcontr hwAS hwBT hTA_cl hSB_cl hcomp

/-- **Source Erratum Counterexample (`arXiv:2508.08260`, Example 1.4(ii), line 104)**:
for $p = 1 > 0$, $q = 1 \ge 0$, and $r = 1 > 0$, the function $\psi(s, t) = s^p t^q + t^r$
fails Choudhury–Dutta's Condition-A (`IsBivariateAuxiliary`) because $\psi(1, 0) = 0$ with
$1 \ne 0$. -/
theorem erratum_example_1_4_ii_counterexample :
    ∃ (p q r : ℝ), 0 < p ∧ 0 ≤ q ∧ 0 < r ∧
      ¬ IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ x.1 ^ p * x.2 ^ q + x.2 ^ r) :=
  ⟨1, 1, 1, zero_lt_one, zero_le_one, zero_lt_one, by
    simpa only [NNReal.rpow_one] using not_isBivariateAuxiliary_mul_add_rpow⟩

/-- **Sharp Repair for Example 1.4(ii)**: for $p > 0$, $q = 0$, and $r > 0$,
$\psi(s, t) = s^p t^0 + t^r = s^p + t^r$ satisfies Condition-A (`IsBivariateAuxiliary`). -/
theorem example_1_4_ii_repair {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IsBivariateAuxiliary (fun x : ℝ≥0 × ℝ≥0 ↦ x.1 ^ p * x.2 ^ (0 : ℝ) + x.2 ^ r) := by
  simpa only [NNReal.rpow_zero, mul_one] using isBivariateAuxiliary_rpow_add hp hr

end LinearSpecializationAndWitnesses

end

end Papers.arxiv_2508_08260
