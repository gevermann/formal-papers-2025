module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10256.Defs
public import Papers.arxiv_2506_10256.SeriesConcentration

/-!
# Multivariate Operator-Series and Secondary-Sum Tail Negligibility

Almost-sure summability, coordinatewise reduction, and large-deviation tail negligibility for
doubly infinite series of continuous linear operators applied to i.i.d. centered multivariate
regularly varying innovations of index $\alpha > 1$, specialized to the moving-average secondary
remainder sum $D_n = \sum_{i \in \mathbb{Z}} \zeta_{i, n} Z_i$ from Section 4 of
`arXiv:2506.10256v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.10256».ae_summable_operator_tsum`: almost-sure unconditional summability of
  $\sum_{i \in \mathbb{Z}} \zeta_{i, n}(Z_i)$ under $\sum_{i \in \mathbb{Z}} \|\zeta_{i, n}\| <
  \infty$.
* `Papers.«arxiv-2506.10256».measureReal_operator_tsum_norm_gt_le_sum_coord`: finite-dimensional
  coordinate union bound reducing Euclidean norm tails at level $n \varepsilon$ to $d^2$ scalar
  weighted-series tails at level $n \varepsilon / d^{3 / 2}$.
* `Papers.«arxiv-2506.10256».tendsto_operator_tsum_norm_gt_div_norm_tail_zero`,
  `Papers.«arxiv-2506.10256».tendsto_operator_tsum_norm_gt_div_smul_zero`,
  `Papers.«arxiv-2506.10256».tendsto_operator_tsum_norm_gt_div_zero`: asymptotic negligibility of
  $P(\|\sum_i \zeta_{i, n}(Z_i)\| > n \varepsilon)$ relative to $n P(\|Z_0\| > n)$ and
  $n P(\mathcal{A} Z_0 \in n \Gamma)$ whenever $\sum_i \|\zeta_{i, n}\| = o(n)$.
* `Papers.«arxiv-2506.10256».ae_summable_secondarySum`,
  `Papers.«arxiv-2506.10256».tendsto_secondarySum_norm_gt_div_norm_tail_zero`,
  `Papers.«arxiv-2506.10256».tendsto_secondarySum_norm_gt_div_smul_zero`: direct specializations to
  `secondaryWeight` and `secondarySum` under `IsFailureSet`.

## Source correspondence

Corresponds to `ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`):
* `\label{sec:proof_prop}`, `\label{eq:reduce_1D}`, `\label{eq:coef_tot_bdd}`:
  `ae_summable_operator_tsum`, `measureReal_operator_tsum_norm_gt_le_sum_coord`,
  `tendsto_operator_tsum_norm_gt_div_norm_tail_zero`,
  `tendsto_operator_tsum_norm_gt_div_smul_zero`, `tendsto_operator_tsum_norm_gt_div_zero`.
* `\label{e:sec.p}`: `ae_summable_secondarySum`,
  `tendsto_secondarySum_norm_gt_div_norm_tail_zero`, `tendsto_secondarySum_norm_gt_div_smul_zero`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Multivariate $o(n)$-Operator-Series Tail Negligibility -/

section MultivariateOperatorSeries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

private lemma abs_clm_entry_le_norm
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (m k : Fin d) :
    |(T (EuclideanSpace.single k (1 : ℝ))).ofLp m| ≤ ‖T‖ := by
  have h1 : |(T (EuclideanSpace.single k (1 : ℝ))).ofLp m| ≤
      ‖T (EuclideanSpace.single k (1 : ℝ))‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (T (EuclideanSpace.single k (1 : ℝ))) m
  have h2 : ‖T (EuclideanSpace.single k (1 : ℝ))‖ ≤ ‖T‖ := by
    simpa [PiLp.norm_single] using T.le_opNorm (EuclideanSpace.single k (1 : ℝ))
  exact h1.trans h2

private lemma clm_apply_ofLp_eq_sum
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    (T z).ofLp m = ∑ k : Fin d, (T (EuclideanSpace.single k (1 : ℝ))).ofLp m * z.ofLp k := by
  have hz : z = ∑ k : Fin d, (z.ofLp k) • EuclideanSpace.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  let πm : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) m
  have hmap : πm (T z) = ∑ k : Fin d, z.ofLp k * πm (T (EuclideanSpace.single k (1 : ℝ))) := by
    conv_lhs => rw [hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul]
  simpa only [πm, PiLp.proj_apply, mul_comm] using hmap

private lemma exists_coord_gt_of_norm_tsum_gt [NeZero d]
    (T : ℤ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℤ → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 ≤ u)
    (hsum_vec : Summable fun i : ℤ ↦ T i (z i))
    (hsum_entry : ∀ m k : Fin d,
      Summable fun i : ℤ ↦ (T i (EuclideanSpace.single k (1 : ℝ))).ofLp m * (z i).ofLp k)
    (hnorm : u < ‖∑' i : ℤ, T i (z i)‖) :
    ∃ m k : Fin d,
      u / (d : ℝ) ^ (3 / 2 : ℝ) <
        |∑' i : ℤ, (T i (EuclideanSpace.single k (1 : ℝ))).ofLp m * (z i).ofLp k| := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let v : EuclideanSpace ℝ (Fin d) := ∑' i : ℤ, T i (z i)
  have hex_m : ∃ m : Fin d, u / (d : ℝ) ^ (1 / 2 : ℝ) < |v.ofLp m| := by
    by_contra h_all
    push Not at h_all
    have hsq_le : ∑ m : Fin d, (v.ofLp m) ^ 2 ≤ u ^ 2 := calc
      ∑ m : Fin d, (v.ofLp m) ^ 2
          ≤ ∑ _m : Fin d, (u / (d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg (div_nonneg hu (Real.rpow_nonneg hd_pos.le _))]
            exact h_all m)
      _ = (d : ℝ) * (u ^ 2 / ((d : ℝ) ^ (1 / 2 : ℝ)) ^ 2) := by simp [div_pow]
      _ = u ^ 2 := by
        have hd_half : ((d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (d : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]
          norm_num
        rw [hd_half, mul_div_cancel₀ _ hd_pos.ne']
    have hv_sq : ‖v‖ ^ 2 = ∑ m : Fin d, (v.ofLp m) ^ 2 := EuclideanSpace.real_norm_sq_eq v
    have hlt_sq : u ^ 2 < ‖v‖ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg hu, abs_of_nonneg (norm_nonneg v)]; exact hnorm)
    linarith
  obtain ⟨m, hm⟩ := hex_m
  let πm : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) m
  have hvm_eq : v.ofLp m =
      ∑ k : Fin d, ∑' i : ℤ, (T i (EuclideanSpace.single k (1 : ℝ))).ofLp m * (z i).ofLp k := by
    have h1 : v.ofLp m = ∑' i : ℤ, (T i (z i)).ofLp m :=
      (πm.hasSum hsum_vec.hasSum).tsum_eq.symm
    rw [h1, funext fun i ↦ clm_apply_ofLp_eq_sum (T i) (z i) m,
      Summable.tsum_finsetSum (fun k _ ↦ hsum_entry m k)]
  by_contra h_all_k
  push Not at h_all_k
  have htri : |v.ofLp m| ≤
      ∑ k : Fin d, |∑' i : ℤ, (T i (EuclideanSpace.single k (1 : ℝ))).ofLp m * (z i).ofLp k| := by
    rw [hvm_eq]; exact Finset.abs_sum_le_sum_abs _ _
  have hsum_k : (∑ k : Fin d,
      |∑' i : ℤ, (T i (EuclideanSpace.single k (1 : ℝ))).ofLp m * (z i).ofLp k|) ≤
      u / (d : ℝ) ^ (1 / 2 : ℝ) := calc
    (∑ k : Fin d, |∑' i : ℤ, (T i (EuclideanSpace.single k (1 : ℝ))).ofLp m * (z i).ofLp k|)
        ≤ ∑ _k : Fin d, u / (d : ℝ) ^ (3 / 2 : ℝ) := Finset.sum_le_sum fun k _ ↦ h_all_k m k
    _ = (d : ℝ) * (u / (d : ℝ) ^ (3 / 2 : ℝ)) := by simp
    _ = u / (d : ℝ) ^ (1 / 2 : ℝ) := by
      have hd32 : (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
        calc (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
          _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hd_pos 1 (1 / 2)
          _ = (d : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      rw [hd32]
      field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos (1 / 2 : ℝ)).ne']
  linarith

/-- Almost-sure unconditional summability of $\sum_{i \in \mathbb{Z}} \zeta_{i, n}(Z_i)$ for
identically distributed multivariate regularly varying innovations of index $\alpha > 1$ and
operator sequences with $\sum_{i \in \mathbb{Z}} \|\zeta_{i, n}\| < \infty$. -/
theorem ae_summable_operator_tsum [IsProbabilityMeasure P]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {ζ : ℤ → ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ ‖ζ i n‖) :
    ∀ n : ℕ, ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ ζ i n (Z i ω) := by
  have hint_norm : Integrable (fun ω ↦ ‖Z 0 ω‖) P :=
    (hRV.integrable (h_ident 0).aemeasurable_snd hα).norm
  have hident_norm : ∀ i : ℤ, IdentDistrib (fun ω ↦ ‖Z i ω‖) (fun ω ↦ ‖Z 0 ω‖) P P :=
    fun i ↦ (h_ident i).comp continuous_norm.measurable
  intro n
  have hw : Summable fun i : ℤ ↦ |‖ζ i n‖| :=
    (hζ_sum n).congr fun i ↦ (abs_of_nonneg (norm_nonneg _)).symm
  filter_upwards [ae_summable_abs_mul_of_identDistrib hident_norm hint_norm hw] with ω hω
  refine Summable.of_norm_bounded hω fun i ↦ ?_
  rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact (ζ i n).le_opNorm (Z i ω)

private lemma measureReal_biUnion_le_sum {ι : Type*} (s : Finset ι)
    (A : ι → Set Ω) : P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- **One-dimensional coordinate reduction for operator-weighted $\mathbb{Z}$-series**: for
identically distributed multivariate regularly varying innovations of index $\alpha > 1$ and
operator weights satisfying $\sum_i \|\zeta_{i, n}\| < \infty$, the Euclidean norm tail of
$\sum_i \zeta_{i, n}(Z_i)$ at level $n \varepsilon$ ($\varepsilon > 0$) is bounded by the sum over
$(m, k) \in \{1, \ldots, d\}^2$ of the scalar coordinate series tails at level
$n \varepsilon / d^{3 / 2}$. -/
theorem measureReal_operator_tsum_norm_gt_le_sum_coord [IsProbabilityMeasure P] [NeZero d]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {ζ : ℤ → ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ ‖ζ i n‖)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    P.real {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} ≤
      ∑ m : Fin d, ∑ k : Fin d,
        P.real {ω | (n : ℝ) * (ε / (d : ℝ) ^ (3 / 2 : ℝ)) <
          |∑' i : ℤ, (ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m * (Z i ω).ofLp k|} := by
  have hint_Z0 : Integrable (Z 0) P := hRV.integrable (h_ident 0).aemeasurable_snd hα
  have hae_vec := ae_summable_operator_tsum h_ident hRV hα hζ_sum n
  have hae_entry : ∀ m k : Fin d, ∀ᵐ ω ∂P,
      Summable fun i : ℤ ↦
        (ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m * (Z i ω).ofLp k := by
    intro m k
    have hident_k : ∀ i : ℤ, IdentDistrib (fun ω ↦ (Z i ω).ofLp k) (fun ω ↦ (Z 0 ω).ofLp k) P P :=
      fun i ↦ (h_ident i).comp (PiLp.continuous_apply 2 _ k).measurable
    let πk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) k
    have hint_k : Integrable (fun ω ↦ (Z 0 ω).ofLp k) P := by
      simpa [πk] using πk.integrable_comp hint_Z0
    have hw_mk : Summable fun i : ℤ ↦ |(ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun i ↦ abs_clm_entry_le_norm (ζ i n) m k) (hζ_sum n)
    exact (ae_summable_abs_mul_of_identDistrib hident_k hint_k hw_mk).mono fun _ hω ↦ hω.of_abs
  let G : Set Ω := {ω | Summable fun i : ℤ ↦ ζ i n (Z i ω)} ∩
    ⋂ (m : Fin d) (k : Fin d),
      {ω | Summable fun i : ℤ ↦
        (ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m * (Z i ω).ofLp k}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hae_vec, ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ hae_entry m k]
      with ω h1 h2
    simp only [G, Set.mem_inter_iff, Set.mem_iInter]; exact ⟨h1, h2⟩
  have hcongr : P {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} =
      P ({ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} ∩ G) :=
    measure_congr (by filter_upwards [hG_ae] with ω hω; simp [hω])
  have hsub : {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} ∩ G ⊆
      ⋃ m ∈ (Finset.univ : Finset (Fin d)), ⋃ k ∈ (Finset.univ : Finset (Fin d)),
        {ω | (n : ℝ) * (ε / (d : ℝ) ^ (3 / 2 : ℝ)) <
          |∑' i : ℤ, (ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m * (Z i ω).ofLp k|} := by
    rintro ω ⟨hnorm, hsum_v, hsum_e⟩
    simp only [Set.mem_iInter] at hsum_e
    obtain ⟨m, k, hmk⟩ := exists_coord_gt_of_norm_tsum_gt (fun i ↦ ζ i n) (fun i ↦ Z i ω)
      (mul_nonneg (Nat.cast_nonneg n) hε.le) hsum_v hsum_e hnorm
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_univ, exists_true_left]
    exact ⟨m, k, by rw [← mul_div_assoc]; exact hmk⟩
  rw [measureReal_def, hcongr, ← measureReal_def]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans <|
    (measureReal_biUnion_le_sum Finset.univ _).trans <|
      Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_le_sum Finset.univ _

private lemma exists_linear_l1_bound_of_tendsto_div_zero {β : ℤ → ℕ → ℝ}
    (hsum : ∀ n : ℕ, Summable fun i : ℤ ↦ |β i n|)
    (ho : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, |β i n|) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ L > 0, ∀ n : ℕ, 1 ≤ n →
      Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ho.eventually (gt_mem_nhds zero_lt_one))
  let L : ℝ := 1 + ∑ m ∈ Finset.range N, ∑' i : ℤ, |β i m|
  have hL_pos : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
  refine ⟨L, hL_pos, fun n hn ↦ ⟨hsum n, ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  by_cases hge : N ≤ n
  · have hlt := (div_lt_iff₀ (zero_lt_one.trans_le hn1)).mp (hN n hge)
    have h1L : (1 : ℝ) ≤ L := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
    nlinarith
  · have hle_sum := Finset.single_le_sum (f := fun m : ℕ ↦ ∑' i : ℤ, |β i m|)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hge))
    have hle_L : (∑' i : ℤ, |β i n|) ≤ L := by dsimp only [L]; linarith
    exact hle_L.trans ((one_mul L).symm.trans_le (mul_le_mul_of_nonneg_right hn1 hL_pos.le))

private lemma rpow_div_nh_le_inv {q C γ η α hn_val : ℝ} {n : ℕ}
    (hq0 : 0 ≤ q) (hC : 0 < C) (hη : 0 < η) (hn : 1 ≤ n)
    (hq : q ≤ C * (n : ℝ) ^ (-γ)) (hγη : -γ * η = -(α + 1)) (hnh : (n : ℝ) ^ (-α) ≤ hn_val) :
    q ^ η / hn_val ≤ C ^ η * (n : ℝ) ^ (-1 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hrpow : q ^ η ≤ C ^ η * (n : ℝ) ^ (-(α + 1)) := by
    refine (Real.rpow_le_rpow hq0 hq hη.le).trans_eq ?_
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le, hγη]
  calc q ^ η / hn_val ≤ (C ^ η * (n : ℝ) ^ (-(α + 1))) / (n : ℝ) ^ (-α) :=
        div_le_div₀ (by positivity) hrpow (Real.rpow_pos_of_pos hn_pos _) hnh
    _ = C ^ η * (n : ℝ) ^ (-1 : ℝ) := by rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; ring

private lemma tendsto_const_mul_inv_natCast (K : ℝ) :
    Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
  have h1 := ((tendsto_rpow_neg_atTop zero_lt_one).comp
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)).const_mul K
  rw [mul_zero] at h1
  exact h1.congr fun n ↦ rfl

private lemma tendsto_dominated_scalar_series_div_zero [IsProbabilityMeasure P]
    {Y : ℤ → Ω → ℝ} (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : P[Y 0] = 0) {h : ℝ → ℝ} {α : ℝ}
    (hdom : HasDominatedRegularlyVaryingTail (Y 0) P h α) (hα : 1 < α)
    {β : ℤ → ℕ → ℝ} {B δ' : ℝ} (hB : 0 < B) (hδ' : 0 < δ')
    (hβ_bdd : ∀ i n, |β i n| ≤ B) (hβ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ |β i n|)
    (hβ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, |β i n|) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * δ' < |∑' i : ℤ, β i n * Y i ω|} /
      ((n : ℝ) * h (n : ℝ))) atTop (𝓝 0) := by
  obtain ⟨L, hL, hβ_lin⟩ := exists_linear_l1_bound_of_tendsto_div_zero hβ_sum hβ_o
  obtain ⟨_, hrv_h, hmeas_h, _⟩ := hasDominatedRegularlyVaryingTail_iff.mp hdom
  let L_h : ℝ → ℝ := fun u ↦ u ^ α * h u
  have hL_h : IsSlowlyVarying L_h := by
    simpa only [L_h, neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv_h
  have h_nh_lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-α) ≤ (n : ℝ) * h (n : ℝ) := by
    have hgrow := (hL_h.tendsto_rpow_mul_atTop ((measurable_id.pow_const α).mul hmeas_h)
      zero_lt_one).comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
    filter_upwards [eventually_ge_atTop 1, hgrow.eventually_ge_atTop 1] with n hn hge1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    dsimp only [Function.comp_apply, L_h] at hge1
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + α) * h (n : ℝ) := by
      rwa [← mul_assoc, ← Real.rpow_add hn_pos] at hge1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (-α)).le
    rwa [mul_one, ← mul_assoc, ← Real.rpow_add hn_pos, show -α + (1 + α) = 1 by ring,
      Real.rpow_one] at hmul
  let θ : ℝ := min (1 / 2) ((α - 1) / 2)
  have hθ_pos : 0 < θ := lt_min (by positivity) (by linarith)
  have hθ_le1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hθ_lt_sub : θ < α - 1 := (min_le_right _ _).trans_lt (half_lt_self (by linarith))
  have hβ_θ_sum : ∀ n : ℕ, Summable (fun i : ℤ ↦ |β i n| ^ (α - θ)) ∧
      (∑' i : ℤ, |β i n| ^ (α - θ)) ≤ B ^ (α - θ - 1) * ∑' i : ℤ, |β i n| :=
    fun n ↦ summable_abs_rpow_bound (p := α - θ) (by linarith) (fun i ↦ hβ_bdd i n) (hβ_sum n)
  have hβ_θ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, |β i n| ^ (α - θ)) / (n : ℝ)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun n : ℕ ↦ B ^ (α - θ - 1) * ((∑' i : ℤ, |β i n|) / (n : ℝ)))
        atTop (𝓝 0) := by simpa only [mul_zero] using hβ_o.const_mul (B ^ (α - θ - 1))
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact (div_le_div_of_nonneg_right (hβ_θ_sum n).2 (Nat.cast_nonneg n)).trans_eq
        (mul_div_assoc _ _ _)
  have h_tail_term : ∀ {τ : ℝ}, 0 < τ →
      Tendsto (fun n : ℕ ↦ (2 * B ^ (-α + θ) * h ((n : ℝ) * τ / B) *
        ∑' i : ℤ, |β i n| ^ (α - θ)) / ((n : ℝ) * h (n : ℝ))) atTop (𝓝 0) := by
    intro τ hτ
    have hrat : Tendsto (fun n : ℕ ↦ h ((τ / B) * (n : ℝ)) / h (n : ℝ)) atTop
        (𝓝 ((τ / B) ^ (-α))) :=
      (hrv_h.tendsto_div (div_pos hτ hB)).comp tendsto_natCast_atTop_atTop
    have hprod := ((tendsto_const_nhds (x := 2 * B ^ (-α + θ))).mul hrat).mul hβ_θ_o
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).eventually
        hrv_h.eventually_pos] with n hn hhn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hhn' : 0 < h (n : ℝ) := hhn
    rw [show (τ / B) * (n : ℝ) = (n : ℝ) * τ / B by ring]
    field_simp [hn_pos.ne', hhn'.ne']
  have hev_hn : ∀ᶠ n : ℕ in atTop, 0 < h (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).eventually
      hrv_h.eventually_pos
  rcases lt_or_ge 2 α with hα2 | hα2
  · let τ : ℝ := δ' / (8 * (α + 1))
    have hτ : 0 < τ := div_pos hδ' (by linarith)
    let σ2 : ℝ := ∫ ω, (Y 0 ω) ^ 2 ∂P
    have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
    let C₁ : ℝ := σ2 * B * L / (τ * δ') + 1
    refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using
      (tendsto_const_mul_inv_natCast (C₁ ^ (δ' / (8 * τ)))).add (h_tail_term hτ))
    · filter_upwards [hev_hn] with n hhn
      exact div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg n) hhn.le)
    · filter_upwards [eventually_ge_atTop 1, h_nh_lower,
        hdom.measureReal_tsum_gt_le_of_two_lt h_indep h_ident hmean0 hα2 hL hB hδ' hτ hθ_pos
          hθ_lt_sub.le hβ_lin hβ_bdd] with n hn hnh hbound
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      have hnh_pos : 0 < (n : ℝ) * h (n : ℝ) := (Real.rpow_pos_of_pos hn_pos (-α)).trans_le hnh
      have htsum_sq : (∑' i : ℤ, (β i n) ^ 2) ≤ B * ((n : ℝ) * L) := by
        have heq : (∑' i : ℤ, (β i n) ^ 2) = ∑' i : ℤ, |β i n| ^ (2 : ℝ) :=
          tsum_congr fun i ↦ (sq_abs (β i n)).symm.trans (Real.rpow_two _).symm
        rw [heq]
        exact (summable_abs_rpow_bound one_le_two (fun i ↦ hβ_bdd i n) (hβ_lin n hn).1).2.trans
          (by rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
              exact mul_le_mul_of_nonneg_left (hβ_lin n hn).2 hB.le)
      have hbase_le : σ2 * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ') ≤
          C₁ * (n : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        have h1 : σ2 * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ') ≤
            (σ2 * B * L / (τ * δ')) * (n : ℝ)⁻¹ :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htsum_sq hσ2_nn)
            (by positivity)).trans_eq (by field_simp [hn_pos.ne', hτ.ne', hδ'.ne'])
        exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith)
          (inv_nonneg.mpr hn_pos.le))
      have hdiv1 := rpow_div_nh_le_inv
        (div_nonneg (mul_nonneg hσ2_nn (tsum_nonneg fun _ ↦ sq_nonneg _)) (by positivity))
        (by positivity : 0 < C₁) (by positivity : 0 < δ' / (8 * τ)) hn hbase_le
        (by dsimp only [τ]; field_simp [hδ'.ne', (by linarith : (α + 1 : ℝ) ≠ 0)]) hnh
      exact (div_le_div_of_nonneg_right hbound hnh_pos.le).trans
        (by rw [add_div]; exact add_le_add hdiv1 le_rfl)
  · obtain ⟨g, hg_meas, hg_rv, hg_spec⟩ :=
      hdom.exists_measureReal_tsum_gt_le_of_le_two h_indep h_ident hmean0 hα hα2
    let γ : ℝ := (α - 1) / 2
    have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
    let τ : ℝ := δ' * (α - 1) / (16 * (α + 1))
    have hτ : 0 < τ := div_pos (mul_pos hδ' (by linarith)) (by linarith)
    let η : ℝ := δ' / (8 * τ)
    let L_g : ℝ → ℝ := fun u ↦ u ^ (-(2 - α)) * g u
    have hL_g : IsSlowlyVarying L_g :=
      isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hg_rv
    have hg_upper : ∀ᶠ n : ℕ in atTop,
        0 < g ((n : ℝ) * τ / B) ∧
          g ((n : ℝ) * τ / B) ≤ ((τ / B) ^ (2 - α + γ)) * (n : ℝ) ^ (2 - α + γ) := by
      have hu_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ / B) atTop atTop :=
        ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ)
          |>.atTop_div_const hB
      have hdecay := (hL_g.tendsto_rpow_neg_mul_nhds_zero
        ((measurable_id.pow_const (-(2 - α))).mul hg_meas) hγ_pos).comp hu_top
      filter_upwards [eventually_ge_atTop 1, hu_top.eventually hg_rv.eventually_pos,
        hdecay.eventually (gt_mem_nhds zero_lt_one)] with n hn hg_pos hlt1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      let u : ℝ := (n : ℝ) * τ / B
      have hu_pos : 0 < u := div_pos (mul_pos hn_pos hτ) hB
      dsimp only [Function.comp_apply, L_g] at hlt1
      have hgu : g u ≤ u ^ (2 - α + γ) := by
        have hm := mul_le_mul_of_nonneg_left hlt1.le (Real.rpow_pos_of_pos hu_pos (2 - α + γ)).le
        rwa [mul_one, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos,
          show 2 - α + γ + -γ + -(2 - α) = 0 by ring, Real.rpow_zero, one_mul] at hm
      exact ⟨hg_pos, hgu.trans_eq (by
        dsimp only [u]; rw [show (n : ℝ) * τ / B = (τ / B) * (n : ℝ) by ring,
          Real.mul_rpow (div_pos hτ hB).le hn_pos.le])⟩
    let C₃ : ℝ := ((τ / B) ^ (2 - α + γ) * B ^ (α - θ - 1) * L) /
      (τ * δ' * B ^ (α - 2 - θ)) + 1
    have hC₃_pos : 0 < C₃ := add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hτ hB).le _)
        (Real.rpow_nonneg hB.le _)) hL.le)
        (mul_nonneg (mul_pos hτ hδ').le (Real.rpow_nonneg hB.le _))) zero_lt_one
    refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using
      (tendsto_const_mul_inv_natCast (C₃ ^ η)).add (h_tail_term hτ))
    · filter_upwards [hev_hn] with n hhn
      exact div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg n) hhn.le)
    · filter_upwards [eventually_ge_atTop 1, h_nh_lower, hg_upper,
        hg_spec hL hB hδ' hτ ⟨hθ_pos, hθ_le1⟩ hβ_lin hβ_bdd
          (fun n _ ↦ (hβ_θ_sum n).1)] with n hn hnh ⟨hg_pos, hg_le⟩ hbound
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      have hnh_pos : 0 < (n : ℝ) * h (n : ℝ) := (Real.rpow_pos_of_pos hn_pos (-α)).trans_le hnh
      have htsum_θ : (∑' i : ℤ, |β i n| ^ (α - θ)) ≤ B ^ (α - θ - 1) * ((n : ℝ) * L) :=
        (hβ_θ_sum n).2.trans (mul_le_mul_of_nonneg_left (hβ_lin n hn).2
          (Real.rpow_nonneg hB.le _))
      have hbase_le : g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - θ)) /
          ((n : ℝ) ^ 2 * τ * δ' * B ^ (α - 2 - θ)) ≤ C₃ * (n : ℝ) ^ (-γ) := by
        have hnum_le : g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - θ)) ≤
            ((τ / B) ^ (2 - α + γ) * B ^ (α - θ - 1) * L) *
              ((n : ℝ) ^ (2 - α + γ) * (n : ℝ)) :=
          (mul_le_mul hg_le htsum_θ (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (mul_nonneg (Real.rpow_nonneg (div_pos hτ hB).le _)
              (Real.rpow_nonneg hn_pos.le _))).trans_eq (by ring)
        have hpow_n : ((n : ℝ) ^ (2 - α + γ) * (n : ℝ)) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-γ) := by
          calc ((n : ℝ) ^ (2 - α + γ) * (n : ℝ)) / (n : ℝ) ^ 2
              = ((n : ℝ) ^ (2 - α + γ) * (n : ℝ) ^ (1 : ℝ)) / (n : ℝ) ^ (2 : ℝ) := by
                rw [Real.rpow_one, Real.rpow_two]
            _ = (n : ℝ) ^ (2 - α + γ + 1 - 2) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
            _ = (n : ℝ) ^ (-γ) := by congr 1; dsimp only [γ]; ring
        have h1 : g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - θ)) /
            ((n : ℝ) ^ 2 * τ * δ' * B ^ (α - 2 - θ)) ≤
            (((τ / B) ^ (2 - α + γ) * B ^ (α - θ - 1) * L) /
              (τ * δ' * B ^ (α - 2 - θ))) * (n : ℝ) ^ (-γ) := by
          refine (div_le_div_of_nonneg_right hnum_le
            (mul_nonneg (by positivity) (Real.rpow_nonneg hB.le _))).trans_eq ?_
          rw [show (n : ℝ) ^ 2 * τ * δ' * B ^ (α - 2 - θ) =
              (τ * δ' * B ^ (α - 2 - θ)) * (n : ℝ) ^ 2 by ring,
            mul_div_mul_comm, hpow_n]
        exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₃]; linarith)
          (Real.rpow_nonneg hn_pos.le _))
      have hdiv1 := rpow_div_nh_le_inv
        (div_nonneg (mul_nonneg hg_pos.le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
          (mul_nonneg (by positivity) (Real.rpow_nonneg hB.le _)))
        hC₃_pos (by positivity : 0 < η) hn hbase_le
        (by dsimp only [γ, η, τ]
            field_simp [hδ'.ne', (by linarith : (α - 1 : ℝ) ≠ 0), (by linarith : (α + 1 : ℝ) ≠ 0)]
            ring) hnh
      exact (div_le_div_of_nonneg_right hbound hnh_pos.le).trans
        (by rw [add_div]; exact add_le_add hdiv1 le_rfl)

private lemma tendsto_sum_nhds_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Multivariate $o(n)$-operator-series tail negligibility relative to $n P(\|Z_0\| > n)$**:
for i.i.d. centered multivariate regularly varying innovations $(Z_i)_{i \in \mathbb{Z}}$ of index
$\alpha > 1$ and uniformly bounded continuous linear operators $(\zeta_{i, n})$ satisfying
$\sum_i \|\zeta_{i, n}\| = o(n)$, for every $\varepsilon > 0$,
$P(\|\sum_i \zeta_{i, n}(Z_i)\| > n \varepsilon) / (n P(\|Z_0\| > n)) \to 0$ as $n \to \infty$. -/
theorem tendsto_operator_tsum_norm_gt_div_norm_tail_zero [IsProbabilityMeasure P] [NeZero d]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {ζ : ℤ → ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {B : ℝ} (hB : 0 < B) (hζ_bdd : ∀ i n, ‖ζ i n‖ ≤ B)
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ ‖ζ i n‖)
    (hζ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, ‖ζ i n‖) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} /
      ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Z 0 ω‖})) atTop (𝓝 0) := by
  have hZ0_ae : AEMeasurable (Z 0) P := (h_ident 0).aemeasurable_snd
  have hint_Z0 : Integrable (Z 0) P := hRV.integrable hZ0_ae hα
  let h : ℝ → ℝ := fun u ↦ P.real {ω | u < ‖Z 0 ω‖}
  have hrv_h : IsRegularlyVarying h (-α) := isRegularlyVarying_norm_tail hZ0_ae hRV
  have h_anti : Antitone h := fun _ _ hu ↦
    measureReal_mono fun _ (hω : _ < ‖Z 0 _‖) ↦ hu.trans_lt hω
  have hmeas_h : Measurable h := h_anti.measurable
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let δ' : ℝ := ε / (d : ℝ) ^ (3 / 2 : ℝ)
  have hδ' : 0 < δ' := div_pos hε (Real.rpow_pos_of_pos hd_pos _)
  have hcoord_lim : ∀ m k : Fin d,
      Tendsto (fun n : ℕ ↦
        P.real {ω | (n : ℝ) * δ' <
          |∑' i : ℤ, (ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m * (Z i ω).ofLp k|} /
          ((n : ℝ) * h (n : ℝ))) atTop (𝓝 0) := by
    intro m k
    let Y : ℤ → Ω → ℝ := fun i ω ↦ (Z i ω).ofLp k
    let β : ℤ → ℕ → ℝ := fun i n ↦ (ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m
    have hY_indep : iIndepFun Y P :=
      h_indep.comp (fun _ z ↦ z.ofLp k) fun _ ↦ (PiLp.continuous_apply 2 _ k).measurable
    have hY_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P :=
      fun i ↦ (h_ident i).comp (PiLp.continuous_apply 2 _ k).measurable
    have hY_mean : P[Y 0] = 0 := by
      let πk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) k
      have hcomm := πk.integral_comp_comm hint_Z0
      simpa only [Y, πk, PiLp.proj_apply, hmean0, map_zero] using hcomm
    have hY_dom : HasDominatedRegularlyVaryingTail (Y 0) P h α := by
      rw [hasDominatedRegularlyVaryingTail_iff]
      exact ⟨zero_lt_one.trans hα, hrv_h, hmeas_h,
        Filter.Eventually.of_forall fun z ↦ measureReal_abs_coord_gt_le_norm_gt (Z 0) P k z⟩
    have hβ_bdd : ∀ i n, |β i n| ≤ B :=
      fun i n ↦ (abs_clm_entry_le_norm (ζ i n) m k).trans (hζ_bdd i n)
    have hβ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ |β i n| := fun n ↦
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun i ↦ abs_clm_entry_le_norm (ζ i n) m k) (hζ_sum n)
    have hβ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, |β i n|) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hζ_o
      · filter_upwards [eventually_ge_atTop 1] with n _
        exact div_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (Nat.cast_nonneg n)
      · filter_upwards [eventually_ge_atTop 1] with n _
        exact div_le_div_of_nonneg_right
          ((hβ_sum n).tsum_le_tsum (fun i ↦ abs_clm_entry_le_norm (ζ i n) m k) (hζ_sum n))
          (Nat.cast_nonneg n)
    exact tendsto_dominated_scalar_series_div_zero hY_indep hY_ident hY_mean hY_dom hα
      hB hδ' hβ_bdd hβ_sum hβ_o
  have hsum_zero : Tendsto (fun n : ℕ ↦
      ∑ m : Fin d, ∑ k : Fin d,
        P.real {ω | (n : ℝ) * δ' <
          |∑' i : ℤ, (ζ i n (EuclideanSpace.single k (1 : ℝ))).ofLp m * (Z i ω).ofLp k|} /
          ((n : ℝ) * h (n : ℝ))) atTop (𝓝 0) :=
    tendsto_sum_nhds_zero Finset.univ fun m _ ↦
      tendsto_sum_nhds_zero Finset.univ fun k _ ↦ hcoord_lim m k
  refine squeeze_zero' ?_ ?_ hsum_zero
  · filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).eventually
        hrv_h.eventually_pos] with n _ hhn
    exact div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg n) hhn.le)
  · filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).eventually
        hrv_h.eventually_pos] with n _ hhn
    refine (div_le_div_of_nonneg_right
      (measureReal_operator_tsum_norm_gt_le_sum_coord h_ident hRV hα hζ_sum hε n)
      (mul_nonneg (Nat.cast_nonneg n) hhn.le)).trans_eq ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _

/-- **Multivariate $o(n)$-operator-series tail negligibility relative to
$n P(\mathcal{A} Z_0 \in n \Gamma)$**: under the hypotheses of
`tendsto_operator_tsum_norm_gt_div_norm_tail_zero`, for any invertible continuous linear operator
$\mathcal{A}$ and Borel set $\Gamma$ bounded away from $0$ with
$\nu_{\mathbb{R}^d}(\mathcal{A}^{-1} \Gamma) > 0$ and
$\nu_{\mathbb{R}^d}(\partial(\mathcal{A}^{-1} \Gamma)) = 0$,
$P(\|\sum_i \zeta_{i, n}(Z_i)\| > n \varepsilon) / (n P(\mathcal{A} Z_0 \in n \Gamma)) \to 0$. -/
theorem tendsto_operator_tsum_norm_gt_div_smul_zero [IsProbabilityMeasure P] [NeZero d]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {ζ : ℤ → ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {B : ℝ} (hB : 0 < B) (hζ_bdd : ∀ i n, ‖ζ i n‖ ≤ B)
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ ‖ζ i n‖)
    (hζ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, ‖ζ i n‖) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ))
    (hΓ_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  have hZ0_ae : AEMeasurable (Z 0) P := (h_ident 0).aemeasurable_snd
  have hnum := tendsto_operator_tsum_norm_gt_div_norm_tail_zero h_indep h_ident hmean0 hRV hα
    hB hζ_bdd hζ_sum hζ_o hε
  have hden := (hRV.tendsto_map_tail_ratio hZ0_ae 𝒜 hΓ_meas hΓ_bdd hΓ_front).comp
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
  have hquot := hnum.div hden hΓ_pos.ne'
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).eventually hRV.2.1,
    hden.eventually (lt_mem_nhds hΓ_pos)] with n hn hnorm_pos hrat_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  dsimp only [Function.comp_apply] at hnorm_pos hrat_pos
  have hA_pos : 0 < P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} :=
    (div_pos_iff_of_pos_right hnorm_pos).mp hrat_pos
  set num_n : ℝ := P.real {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖}
  set norm_n : ℝ := P.real {ω | (n : ℝ) < ‖Z 0 ω‖}
  set smul_n : ℝ := P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}
  change (num_n / ((n : ℝ) * norm_n)) / (smul_n / norm_n) = num_n / ((n : ℝ) * smul_n)
  field_simp [hn_pos.ne', hnorm_pos.ne', hA_pos.ne']

/-- **Combined multivariate $o(n)$-operator-series summability and tail negligibility**:
for i.i.d. centered multivariate regularly varying innovations $(Z_i)_{i \in \mathbb{Z}}$ of index
$\alpha > 1$ and uniformly bounded continuous linear operators $(\zeta_{i, n})$ satisfying
$\sum_i \|\zeta_{i, n}\| = o(n)$:
(a) $\sum_i \zeta_{i, n}(Z_i)$ is a.s. unconditionally summable for every $n$;
(b) for every $\varepsilon > 0$,
    $P(\|\sum_i \zeta_{i, n}(Z_i)\| > n \varepsilon) / (n P(\|Z_0\| > n)) \to 0$;
(c) for every $\varepsilon > 0$, invertible continuous linear operator $\mathcal{A}$, and failure
    set $\Gamma$ bounded away from $0$ with $\nu_{\mathbb{R}^d}(\mathcal{A}^{-1} \Gamma) > 0$ and
    $\nu_{\mathbb{R}^d}(\partial(\mathcal{A}^{-1} \Gamma)) = 0$, the ratio
    $P(\|\sum_i \zeta_{i, n}(Z_i)\| > n \varepsilon) / (n P(\mathcal{A} Z_0 \in n \Gamma)) \to 0$.
-/
theorem tendsto_operator_tsum_norm_gt_div_zero [IsProbabilityMeasure P] [NeZero d]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {ζ : ℤ → ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {B : ℝ} (hB : 0 < B) (hζ_bdd : ∀ i n, ‖ζ i n‖ ≤ B)
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ ‖ζ i n‖)
    (hζ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, ‖ζ i n‖) / (n : ℝ)) atTop (𝓝 0)) :
    (∀ n : ℕ, ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ ζ i n (Z i ω)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} /
          ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Z 0 ω‖})) atTop (𝓝 0)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
          {Γ : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet Γ →
          (∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) →
          0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) →
          tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0 →
          Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε < ‖∑' i : ℤ, ζ i n (Z i ω)‖} /
            ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0)) :=
  ⟨ae_summable_operator_tsum h_ident hRV hα hζ_sum,
    fun hε ↦ tendsto_operator_tsum_norm_gt_div_norm_tail_zero h_indep h_ident hmean0 hRV hα
      hB hζ_bdd hζ_sum hζ_o hε,
    fun hε 𝒜 _ hΓ_meas hΓ_bdd hΓ_pos hΓ_front ↦
      tendsto_operator_tsum_norm_gt_div_smul_zero h_indep h_ident hmean0 hRV hα
        hB hζ_bdd hζ_sum hζ_o hε 𝒜 hΓ_meas hΓ_bdd hΓ_pos hΓ_front⟩

end MultivariateOperatorSeries

/-! ### 2. Moving-Average Secondary-Sum Negligibility -/

section SecondarySumNegligibility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- Almost-sure unconditional summability of the secondary remainder series
$D_n(\omega) = \sum_{i \in \mathbb{Z}} \zeta_{i, n} Z_i(\omega)$ whenever
$\sum_{i \in \mathbb{Z}} \|\zeta_{i, n}\| < \infty$. -/
theorem ae_summable_secondarySum [IsProbabilityMeasure P]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ ‖secondaryWeight A 𝒜 n i‖) :
    ∀ n : ℕ, ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ secondaryWeight A 𝒜 n i (Z i ω) :=
  ae_summable_operator_tsum h_ident hRV hα (ζ := fun i n ↦ secondaryWeight A 𝒜 n i) hζ_sum

/-- Asymptotic negligibility of the secondary remainder norm tail
$P(\|D_n\| > n \varepsilon)$ relative to $n P(\|Z_0\| > n)$ under uniform boundedness and
$\sum_{i \in \mathbb{Z}} \|\zeta_{i, n}\| = o(n)$. -/
theorem tendsto_secondarySum_norm_gt_div_norm_tail_zero [IsProbabilityMeasure P] [NeZero d]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hB : 0 < B) (hζ_bdd : ∀ i n, ‖secondaryWeight A 𝒜 n i‖ ≤ B)
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦ ‖secondaryWeight A 𝒜 n i‖)
    (hζ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ, ‖secondaryWeight A 𝒜 n i‖) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε < ‖secondarySum A 𝒜 Z n ω‖} /
      ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Z 0 ω‖})) atTop (𝓝 0) := by
  simp_rw [secondarySum_apply]
  exact tendsto_operator_tsum_norm_gt_div_norm_tail_zero h_indep h_ident hmean0 hRV hα
    (ζ := fun i n ↦ secondaryWeight A 𝒜 n i) hB hζ_bdd hζ_sum hζ_o hε

/-- **Secondary-sum large-deviation negligibility**: for an invertible total operator $\mathcal{A}$
and admissible failure set $\Gamma$ (`IsFailureSet ν 𝒜 Γ`), whenever the secondary weights
$\zeta_{i, n}$ are uniformly bounded with $\sum_{i \in \mathbb{Z}} \|\zeta_{i, n}\| = o(n)$,
$P(\|D_n\| > n \varepsilon) / (n P(\mathcal{A} Z_0 \in n \Gamma)) \to 0$ for every
$\varepsilon > 0$. -/
theorem tendsto_secondarySum_norm_gt_div_smul_zero [IsProbabilityMeasure P] [NeZero d]
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {B : ℝ} (hB : 0 < B)
    (hζ_bdd : ∀ i n,
      ‖secondaryWeight A (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) n i‖ ≤ B)
    (hζ_sum : ∀ n : ℕ, Summable fun i : ℤ ↦
      ‖secondaryWeight A (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) n i‖)
    (hζ_o : Tendsto (fun n : ℕ ↦ (∑' i : ℤ,
      ‖secondaryWeight A (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) n i‖) /
        (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε <
      ‖secondarySum A (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω‖} /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  obtain ⟨hΓ_meas, hΓ_bdd, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  simp_rw [secondarySum_apply]
  exact tendsto_operator_tsum_norm_gt_div_smul_zero h_indep h_ident hmean0 hRV hα
    (ζ := fun i n ↦
      secondaryWeight A (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) n i)
    hB hζ_bdd hζ_sum hζ_o hε 𝒜 hΓ_meas hΓ_bdd hΓ_pos hΓ_front

end SecondarySumNegligibility

end Papers.arxiv_2506_10256
