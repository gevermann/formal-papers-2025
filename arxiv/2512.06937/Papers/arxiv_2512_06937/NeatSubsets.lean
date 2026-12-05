module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2512_06937.ContinuedFraction

/-!
# Existence of Infinite Neat Subsets and Monotonicity of Convergent Denominators

Criteria guaranteeing the existence of infinite neat subsets for general and algorithmic complex
continued fraction expansions over discrete Euclidean subrings $\Gamma \le \mathbb{C}$, together
with partial-quotient conditions ensuring strict monotonicity of convergent denominator norms.

## Main declarations

* `Papers.arxiv_2512_06937.exists_gt_one_infinite_iter_norm`,
  `Papers.arxiv_2512_06937.one_lt_limsup_ennreal_norm_of_isIterationSeq`: along any iteration
  sequence over a
  discrete Euclidean subring $\Gamma \le \mathbb{C}$, there exists $\alpha > 1$ with
  $\|z_{n+1}\| > \alpha$ for infinitely many $n \ge 1$, so
  $\limsup_{n \to \infty} \|z_n\| > 1$ in $[0, \infty]$.
* `Papers.arxiv_2512_06937.monotone_norm_convDen_iff`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_limsup_lt_one`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_norm_convDen_mono`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset`: existence of infinite neat subsets when
  either
  $\limsup_{n \to \infty} \|z_n - a_n\| < 1$ or $\|q_{n-1}\| \le \|q_n\|$ for all $n \ge 1$.
* `Papers.arxiv_2512_06937.limsup_norm_sub_le_iterRadius`,
  `Papers.arxiv_2512_06937.limsup_norm_sub_lt_one_of_iterRadius_lt_one`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_iterRadius_lt_one`,
  `Papers.arxiv_2512_06937.iterRadius_le_of_fundamentalSet_subset_ball`,
  `Papers.arxiv_2512_06937.iterRadius_lt_one_of_fundamentalSet_subset_ball`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_fundamentalSet_subset_ball`,
  `Papers.arxiv_2512_06937.iterRadius_nearestIntAlgorithm_le_coveringRadius`,
  `Papers.arxiv_2512_06937.iterRadius_nearestIntAlgorithm_lt_one`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_nearestIntAlgorithm`: iteration-radius,
  fundamental-set,
  and nearest-integer-algorithm sufficient conditions for infinite neat subsets.
* `Papers.arxiv_2512_06937.norm_convDen_pred_lt_of_partialQuot_cond`,
  `Papers.arxiv_2512_06937.strictMono_norm_convDen_of_partialQuot_cond`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_partialQuot_cond`: strict denominator
  growth
  $\|q_{n-1}\| < \|q_n\|$ from lower bounds on $\|a_n\|$, $\|a_n + \overline{a_{n+1}}\|$ (when
  $\|a_{n+1}\| = \sqrt{2}$), and $\|2 a_n + \overline{a_{n+1}}\|$ (when $\|a_{n+1}\| = \sqrt{3}$),
  with concrete Gaussian and Eisenstein integer instantiations
  `Papers.arxiv_2512_06937.strictMono_norm_convDen_gaussianInt_one_add_I`,
  `Papers.arxiv_2512_06937.exists_gaussianInt_one_add_I_strictMono_norm_convDen`, and
  `Papers.arxiv_2512_06937.strictMono_norm_convDen_eisensteinInt_one_add_omega`.

## Source correspondence

* `neatsubsets` (lines 319–335, including the cited iterate-norm $\limsup$ theorem at line 334):
  `Papers.arxiv_2512_06937.exists_gt_one_infinite_iter_norm`,
  `Papers.arxiv_2512_06937.one_lt_limsup_ennreal_norm_of_isIterationSeq`,
  `Papers.arxiv_2512_06937.monotone_norm_convDen_iff`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_limsup_lt_one`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_norm_convDen_mono`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset`.
* `neatsubsets_funda` (lines 337–340):
  `Papers.arxiv_2512_06937.limsup_norm_sub_le_iterRadius`,
  `Papers.arxiv_2512_06937.limsup_norm_sub_lt_one_of_iterRadius_lt_one`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_iterRadius_lt_one`,
  `Papers.arxiv_2512_06937.iterRadius_le_of_fundamentalSet_subset_ball`,
  `Papers.arxiv_2512_06937.iterRadius_lt_one_of_fundamentalSet_subset_ball`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_fundamentalSet_subset_ball`,
  `Papers.arxiv_2512_06937.iterRadius_nearestIntAlgorithm_le_coveringRadius`,
  `Papers.arxiv_2512_06937.iterRadius_nearestIntAlgorithm_lt_one`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_nearestIntAlgorithm`.
* `mono` (lines 344–346):
  `Papers.arxiv_2512_06937.norm_convDen_pred_lt_of_partialQuot_cond`,
  `Papers.arxiv_2512_06937.strictMono_norm_convDen_of_partialQuot_cond`,
  `Papers.arxiv_2512_06937.exists_infinite_isNeatSubset_of_partialQuot_cond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex Matrix

/-! ### 1. Limsup of iterate norms along an iteration sequence -/

private lemma finite_unit_circle_inter_shifted {c : ℂ} (hc : c ≠ 0) :
    {ζ : ℂ | ‖ζ‖ = 1 ∧ ‖ζ - c‖ = 1}.Finite := by
  let r : ℝ := Complex.normSq c / 2
  let y : ℝ := Real.sqrt (Complex.normSq c - r ^ 2)
  let c' : ℂ := (starRingEnd ℂ c)⁻¹
  refine (({c' * ⟨r, y⟩, c' * ⟨r, -y⟩} : Set ℂ).toFinite).subset fun ζ hζ ↦ ?_
  rcases hζ with ⟨hζ1, hζc1⟩
  have hnsq_ζ : Complex.normSq ζ = 1 := by rw [normSq_eq_norm_sq, hζ1, one_pow]
  have hnsq_sub : Complex.normSq (ζ - c) = 1 := by rw [normSq_eq_norm_sq, hζc1, one_pow]
  let w : ℂ := starRingEnd ℂ c * ζ
  have hc'_ne : starRingEnd ℂ c ≠ 0 :=
    mt (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp hc
  have hζ_eq : ζ = c' * w := by dsimp [c', w]; rw [inv_mul_cancel_left₀ hc'_ne]
  have hw_nsq : w.re ^ 2 + w.im ^ 2 = Complex.normSq c := by
    have hmul : Complex.normSq w = Complex.normSq c := by
      dsimp [w]; rw [normSq_mul, normSq_conj, hnsq_ζ, mul_one]
    rw [normSq_apply] at hmul; linarith [hmul]
  have hw_re : w.re = r := by
    have h1 := normSq_apply ζ |>.symm.trans hnsq_ζ
    have h2 : (ζ.re - c.re) * (ζ.re - c.re) + (ζ.im - c.im) * (ζ.im - c.im) = 1 := by
      simpa [normSq_apply, sub_re, sub_im] using hnsq_sub
    have hre_calc : w.re = c.re * ζ.re + c.im * ζ.im := by simp [w]
    dsimp [r]; linarith [normSq_apply c]
  have hy_sq : y ^ 2 = w.im ^ 2 := by
    dsimp [y]
    rw [Real.sq_sqrt (by rw [← hw_nsq, hw_re]; linarith [sq_nonneg w.im]), ← hw_nsq, hw_re]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq.symm with him | him
  · exact Or.inl (by simp [hζ_eq, (Complex.ext hw_re him : w = ⟨r, y⟩)])
  · exact Or.inr (by simp [hζ_eq, (Complex.ext hw_re him : w = ⟨r, -y⟩)])

private lemma exists_pos_lt_of_finite {A : Set ℝ} (hfin : A.Finite) (hpos : ∀ x ∈ A, 0 < x) :
    ∃ δ > 0, ∀ x ∈ A, δ < x := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      Finset.exists_min_image hfin.toFinset id (hfin.toFinset_nonempty.mpr hne)
    have hx₀_pos : 0 < x₀ := hpos x₀ (hfin.mem_toFinset.mp hx₀_mem)
    exact ⟨x₀ / 2, half_pos hx₀_pos, fun x hx ↦
      (half_lt_self hx₀_pos).trans_le (hx₀_min x (hfin.mem_toFinset.mpr hx))⟩

private lemma tendsto_norm_iter_one_of_forall_finite {Γ : Subring ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hz : IsIterationSeq a z)
    (hfin : ∀ α : ℝ, 1 < α → {n : ℕ | 1 ≤ n ∧ α < ‖z (n + 1)‖}.Finite) :
    Filter.Tendsto (fun n ↦ ‖z n‖) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n ↦ ‖z n - (a n : ℂ)‖) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n ↦ ‖z n‖) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := (hfin (1 + ε / 2) (by linarith)).bddAbove
    refine ⟨K + 2, fun m hm ↦ ?_⟩
    have hgt : 1 < ‖z m‖ := hz.one_lt_norm_of_pos (by omega)
    have hle : ‖z m‖ ≤ 1 + ε / 2 := by
      by_contra hlt
      have hKm : m - 1 ≤ K := hK ⟨by omega, by
        simpa [show m - 1 + 1 = m by omega] using not_le.mp hlt⟩
      omega
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  refine ⟨h1, ((show Filter.Tendsto (fun n ↦ ‖z (n + 1)‖⁻¹) Filter.atTop (nhds 1) by
    simpa using ((Filter.tendsto_add_atTop_iff_nat 1).mpr h1).inv₀ one_ne_zero)).congr fun n ↦ ?_⟩
  rw [hz.succ_eq n, norm_inv, inv_inv]

private lemma eventually_exists_mem_limitSet {Γ : Subring ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    {F : Set Γ} (hF_fin : F.Finite)
    (hz_norm : Filter.Tendsto (fun n ↦ ‖z n‖) Filter.atTop (nhds 1))
    (hsub_norm : Filter.Tendsto (fun n ↦ ‖z n - (a n : ℂ)‖) Filter.atTop (nhds 1))
    {N₁ : ℕ} (hN₁ : ∀ n ≥ N₁, ‖z n‖ ≤ 3 / 2 ∧ a n ∈ F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∃ ζ ∈ {ζ : ℂ | ‖ζ‖ = 1 ∧ ∃ γ ∈ F, ‖ζ - (γ : ℂ)‖ = 1}, ‖z n - ζ‖ < ε := by
  classical
  let S : Set ℂ := {ζ : ℂ | ‖ζ‖ = 1 ∧ ∃ γ ∈ F, ‖ζ - (γ : ℂ)‖ = 1}
  by_contra hnot
  have hfreq : ∃ᶠ n in Filter.atTop, N₁ ≤ n ∧ ∀ ζ ∈ S, ε ≤ ‖z n - ζ‖ := by
    have hf1 : ∃ᶠ n in Filter.atTop, ∀ ζ ∈ S, ε ≤ ‖z n - ζ‖ := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono fun n hn ζ hζ ↦ not_lt.mp fun hlt ↦ hn ⟨ζ, hζ, hlt⟩
    exact hf1.and_eventually (Filter.eventually_ge_atTop N₁) |>
      Filter.Frequently.mono <| fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hex_ge : ∀ M : ℕ, ∃ n ≥ M, N₁ ≤ n ∧ ∀ ζ ∈ S, ε ≤ ‖z n - ζ‖ :=
    Filter.frequently_atTop.mp hfreq
  let ns : ℕ → ℕ := Nat.rec (hex_ge N₁).choose fun _ prev ↦ (hex_ge (prev + 1)).choose
  have hns_spec : ∀ k : ℕ, N₁ ≤ ns k ∧ ∀ ζ ∈ S, ε ≤ ‖z (ns k) - ζ‖ := by
    intro k
    induction k with
    | zero => exact (hex_ge N₁).choose_spec.2
    | succ k _ => exact (hex_ge (ns k + 1)).choose_spec.2
  have hns_mono : StrictMono ns :=
    strictMono_nat_of_lt_succ fun k ↦ (hex_ge (ns k + 1)).choose_spec.1
  have hex_fiber : ∃ γ₀ ∈ F, {k : ℕ | a (ns k) = γ₀}.Infinite := by
    by_contra! hall_fin
    have huniv : (Set.univ : Set ℕ) ⊆ ⋃ γ ∈ F, {k : ℕ | a (ns k) = γ} := fun k _ ↦
      Set.mem_biUnion (hN₁ (ns k) (hns_spec k).1).2 rfl
    exact Set.infinite_univ ((hF_fin.biUnion hall_fin).subset huniv)
  obtain ⟨γ₀, hγ₀F, hM_inf⟩ := hex_fiber
  have hex_M : ∀ m : ℕ, ∃ k : ℕ, a (ns k) = γ₀ ∧ m < k := fun m ↦ by
    obtain ⟨k, hkM, hmk⟩ := Set.infinite_iff_exists_gt.mp hM_inf m
    exact ⟨k, hkM, hmk⟩
  let ψ : ℕ → ℕ := Nat.rec (hex_M 0).choose fun _ prev ↦ (hex_M prev).choose
  have hψ_eq : ∀ j : ℕ, a (ns (ψ j)) = γ₀ := by
    intro j
    induction j with
    | zero => exact (hex_M 0).choose_spec.1
    | succ j _ => exact (hex_M (ψ j)).choose_spec.1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ (hex_M (ψ j)).choose_spec.2
  let m : ℕ → ℕ := fun j ↦ ns (ψ j)
  have hm_mono : StrictMono m := hns_mono.comp hψ_mono
  have hm_ball : ∀ j : ℕ, z (m j) ∈ Metric.closedBall (0 : ℂ) (3 / 2) := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hN₁ (m j) (hns_spec (ψ j)).1).1
  obtain ⟨ζ₀, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) (3 / 2)).tendsto_subseq hm_ball
  let ℓ : ℕ → ℕ := fun i ↦ m (φ i)
  have hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop :=
    (hm_mono.comp hφ_mono).tendsto_atTop
  have hζ₀_norm : ‖ζ₀‖ = 1 :=
    tendsto_nhds_unique hφ_tend.norm (hz_norm.comp hℓ_atTop)
  have hsub_tend₁ : Filter.Tendsto (fun i ↦ ‖z (ℓ i) - (γ₀ : ℂ)‖) Filter.atTop
      (nhds ‖ζ₀ - (γ₀ : ℂ)‖) :=
    (hφ_tend.sub tendsto_const_nhds).norm
  have hsub_tend₂ : Filter.Tendsto (fun i ↦ ‖z (ℓ i) - (γ₀ : ℂ)‖) Filter.atTop (nhds 1) := by
    refine (hsub_norm.comp hℓ_atTop).congr fun i ↦ ?_
    dsimp [ℓ, m]
    rw [hψ_eq (φ i)]
  have hζ₀_sub : ‖ζ₀ - (γ₀ : ℂ)‖ = 1 := tendsto_nhds_unique hsub_tend₁ hsub_tend₂
  have hfar : ∀ i : ℕ, ε ≤ ‖z (ℓ i) - ζ₀‖ := fun i ↦
    (hns_spec (ψ (φ i))).2 ζ₀ ⟨hζ₀_norm, γ₀, hγ₀F, hζ₀_sub⟩
  obtain ⟨i₀, hi₀⟩ := Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend) ε hε
  exact (hfar i₀).not_gt
    (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hi₀ i₀ le_rfl)

private noncomputable def iterProdInv (z : ℕ → ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (∏ k ∈ Finset.range (n + 1), z (k + 1))⁻¹

private lemma iterProdInv_props {Γ : Subring ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsIterationSeq a z) :
    (∀ n : ℕ, iterProdInv z n ≠ 0 ∧ ‖iterProdInv z n‖ < 1) ∧
      (∀ n : ℕ, iterProdInv z n = -z (n + 2) * iterProdInv z (n + 1)) ∧
      (∀ n : ℕ, iterProdInv z (n + 2) =
        (a (n + 2) : ℂ) * iterProdInv z (n + 1) + iterProdInv z n) := by
  have hprod_gt : ∀ n : ℕ, 1 < ∏ k ∈ Finset.range (n + 1), ‖z (k + 1)‖ := by
    intro n
    induction n with
    | zero => simpa using hz.one_lt_norm_succ 0
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact one_lt_mul_of_lt_of_le ih (hz.one_lt_norm_succ (k + 1)).le
  have hu_norm : ∀ n : ℕ, iterProdInv z n ≠ 0 ∧ ‖iterProdInv z n‖ < 1 := by
    intro n
    have hP_ne : (∏ k ∈ Finset.range (n + 1), z (k + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hz.ne_zero_of_pos (by omega)
    refine ⟨mul_ne_zero (pow_ne_zero n (by norm_num)) (inv_ne_zero hP_ne), ?_⟩
    dsimp [iterProdInv]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, Complex.norm_prod]
    exact inv_lt_one_of_one_lt₀ (hprod_gt n)
  have hu_step : ∀ n : ℕ, iterProdInv z n = -z (n + 2) * iterProdInv z (n + 1) := by
    intro n
    have hz_ne : z (n + 2) ≠ 0 := hz.ne_zero_of_pos (by omega)
    have hsucc : iterProdInv z (n + 1) =
        -iterProdInv z n * (z (n + 2))⁻¹ := by
      dsimp [iterProdInv]
      rw [Finset.prod_range_succ (fun k ↦ z (k + 1)) (n + 1), mul_inv, pow_succ]
      ring
    rw [hsucc]
    calc iterProdInv z n
        = iterProdInv z n * (z (n + 2) * (z (n + 2))⁻¹) := by rw [mul_inv_cancel₀ hz_ne, mul_one]
      _ = -z (n + 2) * (-iterProdInv z n * (z (n + 2))⁻¹) := by ring
  refine ⟨hu_norm, hu_step, fun n ↦ ?_⟩
  have h1 : iterProdInv z n = -z (n + 2) * iterProdInv z (n + 1) := hu_step n
  have h2 : iterProdInv z (n + 1) = -z (n + 3) * iterProdInv z (n + 2) := hu_step (n + 1)
  have hz3 : z (n + 3) * (z (n + 2) - (a (n + 2) : ℂ)) = 1 := by
    rw [hz.succ_eq (n + 2), inv_mul_cancel₀ (hz.sub_ne_zero (n + 2))]
  have hz3_ne : z (n + 3) ≠ 0 := hz.ne_zero_of_pos (by omega)
  apply mul_left_cancel₀ hz3_ne
  linear_combination h2 - z (n + 3) * h1 + iterProdInv z (n + 1) * hz3

private lemma exists_approx_unit_seq {Γ : Subring ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hz : IsIterationSeq a z) {F : Set Γ} (hF_fin : F.Finite)
    (hF_ne : ∀ γ ∈ F, γ ≠ 0) {N₁ : ℕ} (hN₁ : ∀ n ≥ N₁, ‖z n‖ ≤ 3 / 2 ∧ a n ∈ F)
    (hz_norm : Filter.Tendsto (fun n ↦ ‖z n‖) Filter.atTop (nhds 1))
    (hsub_norm : Filter.Tendsto (fun n ↦ ‖z n - (a n : ℂ)‖) Filter.atTop (nhds 1)) :
    let S : Set ℂ := {ζ : ℂ | ‖ζ‖ = 1 ∧ ∃ γ ∈ F, ‖ζ - (γ : ℂ)‖ = 1}
    ∃ (δ : ℝ) (N₀ : ℕ) (ζseq : ℕ → ℂ), 0 < δ ∧
      (∀ n ≥ N₀, ζseq n ∈ S ∧ ‖z n - ζseq n‖ < δ) ∧
      (∀ n ≥ N₀, ∀ ζ ∈ S, ‖z n - ζ‖ < δ → ζ = ζseq n) ∧
      (∀ n ≥ N₀, ζseq (n + 1) * (ζseq n - (a n : ℂ)) = 1) := by
  classical
  intro S
  have hS_fin : S.Finite :=
    (hF_fin.biUnion fun γ hγ ↦ finite_unit_circle_inter_shifted
      (Subtype.coe_ne_coe.mpr (hF_ne γ hγ))).subset fun _ ⟨h1, _, hγF, h2⟩ ↦
        Set.mem_biUnion hγF ⟨h1, h2⟩
  obtain ⟨_, ζ₀, hζ₀S, -⟩ :=
    (eventually_exists_mem_limitSet hF_fin hz_norm hsub_norm hN₁ one_pos).exists
  let A₁ : Set ℝ := (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ / 2) '' {p ∈ S ×ˢ S | p.1 ≠ p.2}
  have hA₁_fin : A₁.Finite :=
    (((hS_fin.prod hS_fin).subset fun p hp ↦ (hp : p ∈ S ×ˢ S ∧ p.1 ≠ p.2).1)).image _
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_lt_of_finite hA₁_fin
    (by rintro _ ⟨⟨ζ₁, ζ₂⟩, ⟨-, hne⟩, rfl⟩; exact half_pos (norm_sub_pos_iff.mpr hne))
  let A₂ : Set ℝ := (fun t : ℂ × Γ × ℂ ↦ ‖t.2.2 * (t.1 - (t.2.1 : ℂ)) - 1‖ / 5) ''
    {t ∈ S ×ˢ (F ×ˢ S) | t.2.2 * (t.1 - (t.2.1 : ℂ)) ≠ 1}
  have hA₂_fin : A₂.Finite :=
    (((hS_fin.prod (hF_fin.prod hS_fin)).subset fun t ht ↦
      (ht : t ∈ S ×ˢ (F ×ˢ S) ∧ t.2.2 * (t.1 - (t.2.1 : ℂ)) ≠ 1).1)).image _
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_lt_of_finite hA₂_fin (by
    rintro _ ⟨⟨ζ, γ, ζ'⟩, ⟨-, hne⟩, rfl⟩
    exact div_pos (norm_sub_pos_iff.mpr hne) (by norm_num))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (eventually_exists_mem_limitSet hF_fin hz_norm hsub_norm hN₁ hδ_pos)
  let N₀ : ℕ := max N₁ N₂
  let ζseq : ℕ → ℂ := fun n ↦ if h : ∃ ζ ∈ S, ‖z n - ζ‖ < δ then h.choose else ζ₀
  have hζseq : ∀ n ≥ N₀, ζseq n ∈ S ∧ ‖z n - ζseq n‖ < δ := fun n hn ↦ by
    have hex : ∃ ζ ∈ S, ‖z n - ζ‖ < δ := hN₂ n ((le_max_right N₁ N₂).trans hn)
    simp only [ζseq, hex, ↓reduceDIte]; exact hex.choose_spec
  refine ⟨δ, N₀, ζseq, hδ_pos, hζseq, fun n hn ζ hζS hζδ ↦ ?_, fun n hn ↦ ?_⟩
  · by_contra hne
    have hsep := hδ₁ _ ⟨⟨ζ, ζseq n⟩, ⟨⟨hζS, (hζseq n hn).1⟩, hne⟩, rfl⟩
    have htri : ‖ζ - ζseq n‖ < 2 * δ := by
      calc ‖ζ - ζseq n‖ = ‖(ζ - z n) + (z n - ζseq n)‖ := by ring_nf
        _ ≤ ‖ζ - z n‖ + ‖z n - ζseq n‖ := norm_add_le _ _
        _ = ‖z n - ζ‖ + ‖z n - ζseq n‖ := by rw [norm_sub_rev]
        _ < δ + δ := add_lt_add hζδ (hζseq n hn).2
        _ = 2 * δ := by ring
    linarith [min_le_left δ₁ δ₂]
  · by_contra hne
    have hlow := hδ₂ _ ⟨⟨ζseq n, a n, ζseq (n + 1)⟩,
      ⟨⟨(hζseq n hn).1, (hN₁ n ((le_max_left N₁ N₂).trans hn)).2,
        (hζseq (n + 1) (by omega)).1⟩, hne⟩, rfl⟩
    have hz_mul : z (n + 1) * (z n - (a n : ℂ)) = 1 := by
      rw [hz.succ_eq n, inv_mul_cancel₀ (hz.sub_ne_zero n)]
    have hdecomp : ζseq (n + 1) * (ζseq n - (a n : ℂ)) - 1 =
        ζseq (n + 1) * (ζseq n - z n) + (ζseq (n + 1) - z (n + 1)) * (z n - (a n : ℂ)) := by
      linear_combination hz_mul
    have hζ1 : ‖ζseq (n + 1)‖ = 1 := (hζseq (n + 1) (by omega)).1.1
    have hupp : ‖ζseq (n + 1) * (ζseq n - (a n : ℂ)) - 1‖ < 2 * δ := by
      rw [hdecomp]
      calc ‖ζseq (n + 1) * (ζseq n - z n) + (ζseq (n + 1) - z (n + 1)) * (z n - (a n : ℂ))‖
          ≤ ‖ζseq (n + 1)‖ * ‖ζseq n - z n‖ +
              ‖ζseq (n + 1) - z (n + 1)‖ * ‖z n - (a n : ℂ)‖ := by
            simpa only [norm_mul] using norm_add_le
              (ζseq (n + 1) * (ζseq n - z n)) ((ζseq (n + 1) - z (n + 1)) * (z n - (a n : ℂ)))
        _ = ‖z n - ζseq n‖ + ‖z (n + 1) - ζseq (n + 1)‖ * ‖z n - (a n : ℂ)‖ := by
            rw [hζ1, one_mul, norm_sub_rev (ζseq n), norm_sub_rev (ζseq (n + 1))]
        _ < δ + δ * 1 := add_lt_add (hζseq n hn).2
            (mul_lt_mul_of_nonneg_of_pos' (hζseq (n + 1) (by omega)).2.le
              (hz.norm_sub_lt_one n) (norm_nonneg _) hδ_pos)
        _ = 2 * δ := by ring
    linarith [min_le_right δ₁ δ₂]

/-- Along any iteration sequence over a discrete Euclidean subring $\Gamma \le \mathbb{C}$, there
exists $\alpha > 1$ such that $\|z_{n+1}\| > \alpha$ for infinitely many $n \ge 1$. -/
theorem exists_gt_one_infinite_iter_norm {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsIterationSeq a z) :
    ∃ α > (1 : ℝ), {n : ℕ | 1 ≤ n ∧ α < ‖z (n + 1)‖}.Infinite := by
  by_contra! hfin
  obtain ⟨hz_norm, hsub_norm⟩ := tendsto_norm_iter_one_of_forall_finite hz hfin
  obtain ⟨N₁', hN₁'⟩ := Metric.tendsto_atTop.mp hz_norm (1 / 2) (by norm_num)
  let N₁ : ℕ := max N₁' 1
  let F : Set Γ := {γ : Γ | γ ≠ 0 ∧ ‖(γ : ℂ)‖ ≤ 5 / 2}
  have hF_fin : F.Finite :=
    (finite_setOf_norm_sub_le Γ 0 (5 / 2)).subset fun _ hγ ↦ by simpa using hγ.2
  have hN₁ : ∀ n ≥ N₁, ‖z n‖ ≤ 3 / 2 ∧ a n ∈ F := fun n hn ↦ by
    have hd := hN₁' n ((le_max_left N₁' 1).trans hn)
    rw [Real.dist_eq] at hd
    have hn_le : ‖z n‖ ≤ 3 / 2 := by linarith [abs_lt.mp hd]
    exact ⟨hn_le, hz.partialQuot_ne_zero_of_pos ((le_max_right N₁' 1).trans hn),
      (hz.norm_partialQuot_le n).trans (by linarith)⟩
  obtain ⟨δ, N₀, ζseq, hδ_pos, hζseq, hζseq_uniq, hrel⟩ :=
    exists_approx_unit_seq hz hF_fin (fun _ hγ ↦ hγ.1) hN₁ hz_norm hsub_norm
  obtain ⟨hu_norm, hu_step, hu_rec⟩ := iterProdInv_props hz
  let w : ℕ → ℂ := fun m ↦ iterProdInv z m + ζseq (m + 2) * iterProdInv z (m + 1)
  have hw_fac : ∀ m : ℕ, w m = iterProdInv z (m + 1) * (ζseq (m + 2) - z (m + 2)) := fun m ↦ by
    dsimp [w]; rw [hu_step m]; ring
  have hw_step : ∀ m ≥ N₀, ‖w (m + 1)‖ = ‖w m‖ := fun m hm ↦ by
    have hid : w (m + 1) = ζseq (m + 3) * w m := by
      change iterProdInv z (m + 1) + ζseq (m + 3) * iterProdInv z (m + 2) =
        ζseq (m + 3) * (iterProdInv z m + ζseq (m + 2) * iterProdInv z (m + 1))
      rw [hu_rec m]; linear_combination -(iterProdInv z (m + 1) * hrel (m + 2) (by omega))
    rw [hid, norm_mul, (hζseq (m + 3) (by omega)).1.1, one_mul]
  have hw_const : ∀ k : ℕ, ‖w (N₀ + k)‖ = ‖w N₀‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, hw_step (N₀ + k) (Nat.le_add_right N₀ k), ih]
  let C₀ : ℝ := ‖w N₀‖
  have hC₀_pos : 0 < C₀ := by
    rw [show C₀ = ‖w N₀‖ from rfl, hw_fac N₀, norm_pos_iff]
    refine mul_ne_zero (hu_norm (N₀ + 1)).1 (sub_ne_zero.mpr fun heq ↦ ?_)
    have h1 : ‖ζseq (N₀ + 2)‖ = 1 := (hζseq (N₀ + 2) (by omega)).1.1
    exact (hz.one_lt_norm_succ (N₀ + 1)).ne' (heq ▸ h1)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (eventually_exists_mem_limitSet hF_fin hz_norm hsub_norm hN₁
      (lt_min hδ_pos (half_pos hC₀_pos)))
  obtain ⟨ζ, hζS, hζ_close⟩ := hN₃ (N₀ + N₃ + 2) (by omega)
  have hζ_eq : ζ = ζseq (N₀ + N₃ + 2) :=
    hζseq_uniq (N₀ + N₃ + 2) (by omega) ζ hζS (hζ_close.trans_le (min_le_left _ _))
  have hlow_C₀ : C₀ ≤ ‖z (N₀ + N₃ + 2) - ζseq (N₀ + N₃ + 2)‖ := by
    calc C₀ = ‖w (N₀ + N₃)‖ := (hw_const N₃).symm
      _ = ‖iterProdInv z (N₀ + N₃ + 1)‖ * ‖z (N₀ + N₃ + 2) - ζseq (N₀ + N₃ + 2)‖ := by
          rw [hw_fac (N₀ + N₃), norm_mul, norm_sub_rev]
      _ ≤ 1 * ‖z (N₀ + N₃ + 2) - ζseq (N₀ + N₃ + 2)‖ :=
          mul_le_mul_of_nonneg_right (hu_norm (N₀ + N₃ + 1)).2.le (norm_nonneg _)
      _ = ‖z (N₀ + N₃ + 2) - ζseq (N₀ + N₃ + 2)‖ := one_mul _
  linarith [hζ_eq ▸ hζ_close.trans_le (min_le_right δ (C₀ / 2))]

/-- Along any iteration sequence over a discrete Euclidean subring $\Gamma \le \mathbb{C}$, the
extended-real upper limit $\limsup_{n \to \infty} \|z_n\|$ is strictly greater than $1$. -/
theorem one_lt_limsup_ennreal_norm_of_isIterationSeq {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsIterationSeq a z) :
    (1 : ENNReal) < Filter.limsup (fun n : ℕ ↦ (‖z n‖₊ : ENNReal)) Filter.atTop := by
  obtain ⟨α, hα1, hinf⟩ := exists_gt_one_infinite_iter_norm hz
  have hfreq : ∃ᶠ n in Filter.atTop, ENNReal.ofReal α ≤ (‖z (n + 1)‖₊ : ENNReal) := by
    rw [Filter.frequently_atTop]
    intro m
    obtain ⟨n, hn_mem, hmn⟩ := Set.infinite_iff_exists_gt.mp hinf m
    exact ⟨n, hmn.le,
      (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr (by simpa using hn_mem.2.le)⟩
  have hle : ENNReal.ofReal α ≤
      Filter.limsup (fun n : ℕ ↦ (‖z (n + 1)‖₊ : ENNReal)) Filter.atTop :=
    Filter.le_limsup_of_frequently_le hfreq
  rw [Filter.limsup_nat_add (fun n : ℕ ↦ (‖z n‖₊ : ENNReal)) 1] at hle
  have h1_lt : (1 : ENNReal) < ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hα1) |>.mpr hα1
  exact h1_lt.trans_le hle

/-! ### 2. Existence of infinite neat subsets -/

/-- Monotonicity of the denominator-norm sequence $n \mapsto \|q_n\|$ is equivalent to the
stepwise inequality $\|q_{n-1}\| \le \|q_n\|$ for all $n \ge 1$. -/
theorem monotone_norm_convDen_iff {Γ : Subring ℂ} (a : ℕ → Γ) :
    Monotone (fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖) ↔
      ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖ :=
  ⟨fun h n _ ↦ h (Nat.sub_le n 1),
    fun h ↦ monotone_nat_of_le_succ fun k ↦ h (k + 1) (Nat.le_add_left 1 k)⟩

/-- If $(a, z)$ is a continued fraction expansion of $z_0$ over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ satisfying $\limsup_{n \to \infty} \|z_n - a_n\| < 1$, then $(a, z)$ admits
an infinite neat subset. -/
theorem exists_infinite_isNeatSubset_of_limsup_lt_one {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hcf : IsCFExpansion z₀ a z)
    (hsup : Filter.limsup (fun n : ℕ ↦ ‖z n - (a n : ℂ)‖) Filter.atTop < 1) :
    ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N := by
  classical
  obtain ⟨r, hsup_lt_r, hr1⟩ := exists_between hsup
  have hbdd : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ ‖z n - (a n : ℂ)‖) :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦ (hcf.isIterationSeq.norm_sub_lt_one n).le⟩
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hsup_lt_r hbdd)
  let n₀ : ℕ := max n₁ 1
  let f : ℕ → ℝ := fun k ↦ ‖(↑(convDen a k) : ℂ)‖
  let N : Set ℕ := {n : ℕ | n₀ ≤ n ∧ f (n - 1) ≤ f n}
  refine ⟨N, Set.infinite_iff_exists_gt.mpr fun m ↦ ?_, ?_⟩
  · let M : ℕ := max m n₀
    let B : ℝ := ((Finset.range (M + 1)).image f).max' (by simp)
    have hB_ge : ∀ k ≤ M, f k ≤ B := fun k hk ↦
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_norm_convDen_atTop hcf) (B + 1)
    have hex : ∃ n : ℕ, M < n ∧ B < f n :=
      ⟨max (M + 1) K, lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _),
        by linarith [hK (max (M + 1) K) (le_max_right _ _)]⟩
    let n : ℕ := Nat.find hex
    obtain ⟨hMn, hBn⟩ := Nat.find_spec hex
    refine ⟨n, ⟨(le_max_right m n₀).trans hMn.le, ?_⟩, (le_max_left m n₀).trans_lt hMn⟩
    by_cases hpred : n - 1 ≤ M
    · exact (hB_ge (n - 1) hpred).trans hBn.le
    · have hmin := Nat.find_min hex (show n - 1 < n by omega)
      have hleB : f (n - 1) ≤ B := by
        by_contra hgt
        exact hmin ⟨by omega, not_le.mp hgt⟩
      exact hleB.trans hBn.le
  · rw [hcf.isIterationSeq.isNeatSubset_iff_exists_lt_one]
    exact ⟨fun n hn ↦ (le_max_right n₁ 1).trans hn.1,
      ⟨r, hr1, fun n hn ↦ (hn₁ n ((le_max_left n₁ 1).trans hn.1)).le⟩,
      fun n hn ↦ hn.2⟩

/-- If $(a, z)$ is a continued fraction expansion of $z_0$ over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ whose denominator norms satisfy $\|q_{n-1}\| \le \|q_n\|$ for all
$n \ge 1$, then $(a, z)$ admits an infinite neat subset. -/
theorem exists_infinite_isNeatSubset_of_norm_convDen_mono {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hcf : IsCFExpansion z₀ a z)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N := by
  obtain ⟨α, hα1, hinf⟩ := exists_gt_one_infinite_iter_norm hcf.isIterationSeq
  let N : Set ℕ := {n : ℕ | 1 ≤ n ∧ α < ‖z (n + 1)‖}
  refine ⟨N, hinf, hcf.isIterationSeq.isNeatSubset_iff_exists_lt_one.mpr ?_⟩
  refine ⟨fun _ hn ↦ hn.1, ⟨α⁻¹, inv_lt_one_of_one_lt₀ hα1, fun n hn ↦ ?_⟩,
    fun n hn ↦ hmono n hn.1⟩
  have hinv : ‖z n - (a n : ℂ)‖ = ‖z (n + 1)‖⁻¹ := by
    rw [hcf.isIterationSeq.succ_eq n, norm_inv, inv_inv]
  rw [hinv]
  exact inv_anti₀ (zero_lt_one.trans hα1) hn.2.le

/-- Any continued fraction expansion $(a, z)$ of $z_0$ over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ satisfying either $\limsup_{n \to \infty} \|z_n - a_n\| < 1$ or
$\|q_{n-1}\| \le \|q_n\|$ for all $n \ge 1$ admits an infinite neat subset. -/
theorem exists_infinite_isNeatSubset {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (hcf : IsCFExpansion z₀ a z)
    (h : Filter.limsup (fun n : ℕ ↦ ‖z n - (a n : ℂ)‖) Filter.atTop < 1 ∨
      ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N :=
  h.elim (exists_infinite_isNeatSubset_of_limsup_lt_one hcf)
    (exists_infinite_isNeatSubset_of_norm_convDen_mono hcf)

/-! ### 3. Iteration-radius, fundamental-set, and nearest-integer-algorithm criteria -/

/-- Along any iteration sequence $(a, z)$, the upper limit $\limsup_{n \to \infty} \|z_n - a_n\|$
is bounded above by `iterRadius a z`. -/
theorem limsup_norm_sub_le_iterRadius {Γ : Subring ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hz : IsIterationSeq a z) :
    Filter.limsup (fun n : ℕ ↦ ‖z n - (a n : ℂ)‖) Filter.atTop ≤ iterRadius a z :=
  Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ hz.norm_sub_le_iterRadius hn⟩)

/-- Along any iteration sequence $(a, z)$ with `iterRadius a z < 1`, the upper limit
$\limsup_{n \to \infty} \|z_n - a_n\|$ is strictly less than $1$. -/
theorem limsup_norm_sub_lt_one_of_iterRadius_lt_one {Γ : Subring ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hz : IsIterationSeq a z) (hr : iterRadius a z < 1) :
    Filter.limsup (fun n : ℕ ↦ ‖z n - (a n : ℂ)‖) Filter.atTop < 1 :=
  (limsup_norm_sub_le_iterRadius hz).trans_lt hr

/-- Any continued fraction expansion $(a, z)$ of $z_0$ over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ with `iterRadius a z < 1` admits an infinite neat subset. -/
theorem exists_infinite_isNeatSubset_of_iterRadius_lt_one {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hcf : IsCFExpansion z₀ a z) (hr : iterRadius a z < 1) :
    ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N :=
  exists_infinite_isNeatSubset_of_limsup_lt_one hcf
    (limsup_norm_sub_lt_one_of_iterRadius_lt_one hcf.isIterationSeq hr)

/-- If $(a, z)$ is an algorithmic continued fraction expansion over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ generated by $f : \mathbb{C} \to \Gamma$ whose fundamental set
$\{\zeta - f(\zeta) \mid \zeta \notin K\}$ lies in the open ball of radius $r$, then
`iterRadius a z ≤ r`. -/
theorem iterRadius_le_of_fundamentalSet_subset_ball {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {f : ℂ → Γ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (halg : IsAlgorithmicCFExpansion z₀ f a z) {r : ℝ}
    (hball : ∀ ζ ∉ quotientSubfield Γ, ‖ζ - (f ζ : ℂ)‖ < r) :
    iterRadius a z ≤ r := by
  have hlt : ∀ n : ℕ, ‖z n - (a n : ℂ)‖ < r := fun n ↦ by
    rw [halg.partialQuot_eq n]
    exact hball (z n) (halg.isCFExpansion.iter_not_mem_quotientSubfield n)
  exact iterRadius_le_of_forall ((norm_nonneg _).trans (hlt 0).le) fun n _ ↦ (hlt n).le

/-- If $(a, z)$ is an algorithmic continued fraction expansion over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ generated by $f : \mathbb{C} \to \Gamma$ with $\|\zeta - f(\zeta)\| < r$
for all $\zeta \notin K$ and $r < 1$, then `iterRadius a z < 1`. -/
theorem iterRadius_lt_one_of_fundamentalSet_subset_ball {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {f : ℂ → Γ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (halg : IsAlgorithmicCFExpansion z₀ f a z) {r : ℝ} (hr : r < 1)
    (hball : ∀ ζ ∉ quotientSubfield Γ, ‖ζ - (f ζ : ℂ)‖ < r) :
    iterRadius a z < 1 :=
  (iterRadius_le_of_fundamentalSet_subset_ball halg hball).trans_lt hr

/-- Any algorithmic continued fraction expansion over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ whose fundamental set $\{\zeta - f(\zeta) \mid \zeta \notin K\}$ is
contained in an open ball of radius $r < 1$ about $0$ admits an infinite neat subset. -/
theorem exists_infinite_isNeatSubset_of_fundamentalSet_subset_ball {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {f : ℂ → Γ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (halg : IsAlgorithmicCFExpansion z₀ f a z) {r : ℝ} (hr : r < 1)
    (hball : ∀ ζ ∉ quotientSubfield Γ, ‖ζ - (f ζ : ℂ)‖ < r) :
    ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N :=
  exists_infinite_isNeatSubset_of_iterRadius_lt_one halg.isCFExpansion
    (iterRadius_lt_one_of_fundamentalSet_subset_ball halg hr hball)

/-- Every continued fraction expansion generated by `nearestIntAlgorithm Γ` has iteration radius at
most `coveringRadius Γ`. -/
theorem iterRadius_nearestIntAlgorithm_le_coveringRadius {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (halg : IsAlgorithmicCFExpansion z₀ (nearestIntAlgorithm Γ) a z) :
    iterRadius a z ≤ coveringRadius Γ :=
  iterRadius_le_of_forall (coveringRadius_nonneg Γ) fun n _ ↦ by
    rw [halg.partialQuot_eq n]
    exact norm_sub_nearestIntAlgorithm_le_coveringRadius Γ (z n)

/-- Every continued fraction expansion generated by `nearestIntAlgorithm Γ` over a discrete
Euclidean subring $\Gamma \le \mathbb{C}$ has iteration radius strictly less than $1$. -/
theorem iterRadius_nearestIntAlgorithm_lt_one {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (halg : IsAlgorithmicCFExpansion z₀ (nearestIntAlgorithm Γ) a z) :
    iterRadius a z < 1 :=
  (iterRadius_nearestIntAlgorithm_le_coveringRadius halg).trans_lt (coveringRadius_lt_one Γ)

/-- Every continued fraction expansion generated by `nearestIntAlgorithm Γ` over a discrete
Euclidean subring $\Gamma \le \mathbb{C}$ admits an infinite neat subset. -/
theorem exists_infinite_isNeatSubset_nearestIntAlgorithm {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (halg : IsAlgorithmicCFExpansion z₀ (nearestIntAlgorithm Γ) a z) :
    ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N :=
  exists_infinite_isNeatSubset_of_iterRadius_lt_one halg.isCFExpansion
    (iterRadius_nearestIntAlgorithm_lt_one halg)

/-! ### 4. Partial-quotient criterion for strict monotonicity of denominator norms -/

private lemma norm_mul_add_one_gt_of_partialQuot_step {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {b c : Γ} {v : ℂ}
    (hc_gt : 1 < ‖(c : ℂ)‖)
    (hsqrt2 : ‖(c : ℂ)‖ = Real.sqrt 2 → 2 ≤ ‖(b : ℂ) + starRingEnd ℂ (c : ℂ)‖)
    (hsqrt3 : ‖(c : ℂ)‖ = Real.sqrt 3 → 3 ≤ ‖2 * (b : ℂ) + starRingEnd ℂ (c : ℂ)‖)
    (hv_gt : 1 < ‖v‖) (hv_sub : ‖v - (b : ℂ)‖ < 1) :
    ‖v‖ < ‖(c : ℂ) * v + 1‖ := by
  rcases norm_gt_one_cases hc_gt with hc2 | hc3 | hc_ge2
  · have hcsq : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 2 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hc2, Real.sq_sqrt zero_le_two]
    have hid : ‖(c : ℂ) * v + 1‖ ^ 2 - ‖v‖ ^ 2 = ‖v + starRingEnd ℂ (c : ℂ)‖ ^ 2 - 1 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im,
        one_re, one_im, conj_re, conj_im]
      linear_combination (v.re * v.re + v.im * v.im - 1) * hcsq
    have htri : ‖(b : ℂ) + starRingEnd ℂ (c : ℂ)‖ ≤
        ‖v + starRingEnd ℂ (c : ℂ)‖ + ‖v - (b : ℂ)‖ := by
      have heq : (b : ℂ) + starRingEnd ℂ (c : ℂ) =
          (v + starRingEnd ℂ (c : ℂ)) - (v - (b : ℂ)) := by ring
      rw [heq]
      exact norm_sub_le _ _
    have hgt1 : 1 < ‖v + starRingEnd ℂ (c : ℂ)‖ := by linarith [hsqrt2 hc2]
    nlinarith [norm_nonneg v, norm_nonneg ((c : ℂ) * v + 1)]
  · have hcsq : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 3 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hc3, Real.sq_sqrt (by norm_num)]
    have hid : 2 * (‖(c : ℂ) * v + 1‖ ^ 2 - ‖v‖ ^ 2) =
        ‖2 * v + starRingEnd ℂ (c : ℂ)‖ ^ 2 - 1 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im,
        one_re, one_im, conj_re, conj_im, re_ofNat, im_ofNat]
      linear_combination (2 * (v.re * v.re + v.im * v.im) - 1) * hcsq
    have htri : ‖2 * (b : ℂ) + starRingEnd ℂ (c : ℂ)‖ ≤
        ‖2 * v + starRingEnd ℂ (c : ℂ)‖ + 2 * ‖v - (b : ℂ)‖ := by
      have heq : 2 * (b : ℂ) + starRingEnd ℂ (c : ℂ) =
          (2 * v + starRingEnd ℂ (c : ℂ)) - 2 * (v - (b : ℂ)) := by ring
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat]
    have hgt1 : 1 < ‖2 * v + starRingEnd ℂ (c : ℂ)‖ := by linarith [hsqrt3 hc3]
    nlinarith [norm_nonneg v, norm_nonneg ((c : ℂ) * v + 1)]
  · have htri : ‖(c : ℂ)‖ * ‖v‖ ≤ ‖(c : ℂ) * v + 1‖ + 1 := by
      have hsub := norm_sub_le ((c : ℂ) * v + 1) 1
      simpa only [add_sub_cancel_right, norm_mul, norm_one] using hsub
    have hge : 2 * ‖v‖ ≤ ‖(c : ℂ)‖ * ‖v‖ := mul_le_mul_of_nonneg_right hc_ge2 (norm_nonneg v)
    linarith

/-- If a sequence $a : \mathbb{N} \to \Gamma$ in a discrete Euclidean subring $\Gamma \le
\mathbb{C}$ satisfies, for every $n \ge 1$, $\|a_n\| > 1$, $\|a_n + \overline{a_{n+1}}\| \ge 2$
whenever $\|a_{n+1}\| = \sqrt{2}$, and $\|2 a_n + \overline{a_{n+1}}\| \ge 3$ whenever
$\|a_{n+1}\| = \sqrt{3}$, then its associated denominator sequence satisfies
$\|q_{n-1}\| < \|q_n\|$ for every $n \ge 1$. -/
theorem norm_convDen_pred_lt_of_partialQuot_cond {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {a : ℕ → Γ}
    (hgt : ∀ n : ℕ, 1 ≤ n → 1 < ‖(a n : ℂ)‖)
    (hsqrt2 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 2 →
      2 ≤ ‖(a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖)
    (hsqrt3 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 3 →
      3 ≤ ‖2 * (a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖) :
    ∀ n : ℕ, 1 ≤ n → ‖(↑(convDen a (n - 1)) : ℂ)‖ < ‖(↑(convDen a n) : ℂ)‖ := by
  have hstep : ∀ t : ℕ, ‖(↑(convDen a t) : ℂ)‖ < ‖(↑(convDen a (t + 1)) : ℂ)‖ := by
    intro t
    refine Nat.strongRecOn t fun t ih ↦ ?_
    rcases t with _ | k
    · simpa using hgt 1 le_rfl
    · let n : ℕ := k + 1
      have hn1 : 1 ≤ n := Nat.le_add_left 1 k
      have hk_lt : ‖(↑(convDen a k) : ℂ)‖ < ‖(↑(convDen a n) : ℂ)‖ := ih k (Nat.lt_succ_self k)
      have hprev_lt : ‖(↑(convDenPrev a k) : ℂ)‖ < ‖(↑(convDen a k) : ℂ)‖ := by
        rcases k with _ | j
        · simp
        · simpa using ih j (by omega)
      have hqk_pos : 0 < ‖(↑(convDen a k) : ℂ)‖ := (norm_nonneg _).trans_lt hprev_lt
      have hqk_ne : (↑(convDen a k) : ℂ) ≠ 0 := norm_pos_iff.mp hqk_pos
      let v : ℂ := (↑(convDen a n) : ℂ) / (↑(convDen a k) : ℂ)
      have hv_gt : 1 < ‖v‖ := by rw [norm_div]; exact (one_lt_div hqk_pos).mpr hk_lt
      have hv_sub : ‖v - (a n : ℂ)‖ < 1 := by
        have hqn_eq : (↑(convDen a n) : ℂ) =
            (a n : ℂ) * (↑(convDen a k) : ℂ) + (↑(convDenPrev a k) : ℂ) := by
          dsimp [n]
          rw [coe_convDen, convDen_succ, ← coe_convDen, ← coe_convDenPrev]
        have hdiff : v - (a n : ℂ) = (↑(convDenPrev a k) : ℂ) / (↑(convDen a k) : ℂ) := by
          dsimp [v]; rw [hqn_eq]; field_simp [hqk_ne]; ring
        rw [hdiff, norm_div]
        exact (div_lt_one hqk_pos).mpr hprev_lt
      have hmul_lt : ‖v‖ < ‖(a (n + 1) : ℂ) * v + 1‖ :=
        norm_mul_add_one_gt_of_partialQuot_step (hgt (n + 1) (by omega))
          (hsqrt2 n hn1) (hsqrt3 n hn1) hv_gt hv_sub
      have hqn1_eq : (↑(convDen a (n + 1)) : ℂ) =
          ((a (n + 1) : ℂ) * v + 1) * (↑(convDen a k) : ℂ) := by
        have hrec : (↑(convDen a (n + 1)) : ℂ) =
            (a (n + 1) : ℂ) * (↑(convDen a n) : ℂ) + (↑(convDen a k) : ℂ) := by
          rw [coe_convDen, convDen_succ, ← coe_convDen, ← coe_convDenPrev]
          simp [n]
        rw [hrec]
        dsimp [v]
        field_simp [hqk_ne]
      have hqn_mul : (↑(convDen a n) : ℂ) = v * (↑(convDen a k) : ℂ) := by
        dsimp [v]; exact (div_mul_cancel₀ _ hqk_ne).symm
      change ‖(↑(convDen a n) : ℂ)‖ < ‖(↑(convDen a (n + 1)) : ℂ)‖
      rw [hqn_mul, hqn1_eq, norm_mul, norm_mul]
      exact mul_lt_mul_of_pos_right hmul_lt hqk_pos
  intro n hn
  rcases n with _ | t
  · omega
  · simpa using hstep t

/-- Under the partial-quotient conditions $\|a_n\| > 1$,
$\|a_{n+1}\| = \sqrt{2} \implies \|a_n + \overline{a_{n+1}}\| \ge 2$, and
$\|a_{n+1}\| = \sqrt{3} \implies \|2 a_n + \overline{a_{n+1}}\| \ge 3$ for all $n \ge 1$, the
denominator-norm sequence $n \mapsto \|q_n\|$ is strictly increasing. -/
theorem strictMono_norm_convDen_of_partialQuot_cond {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {a : ℕ → Γ}
    (hgt : ∀ n : ℕ, 1 ≤ n → 1 < ‖(a n : ℂ)‖)
    (hsqrt2 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 2 →
      2 ≤ ‖(a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖)
    (hsqrt3 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 3 →
      3 ≤ ‖2 * (a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖) :
    StrictMono fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖ :=
  strictMono_nat_of_lt_succ fun k ↦
    norm_convDen_pred_lt_of_partialQuot_cond hgt hsqrt2 hsqrt3 (k + 1) (Nat.le_add_left 1 k)

/-- Any continued fraction expansion $(a, z)$ of $z_0$ over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ whose partial quotients satisfy $\|a_n\| > 1$,
$\|a_{n+1}\| = \sqrt{2} \implies \|a_n + \overline{a_{n+1}}\| \ge 2$, and
$\|a_{n+1}\| = \sqrt{3} \implies \|2 a_n + \overline{a_{n+1}}\| \ge 3$ for all $n \ge 1$ admits an
infinite neat subset. -/
theorem exists_infinite_isNeatSubset_of_partialQuot_cond {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (hcf : IsCFExpansion z₀ a z)
    (hgt : ∀ n : ℕ, 1 ≤ n → 1 < ‖(a n : ℂ)‖)
    (hsqrt2 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 2 →
      2 ≤ ‖(a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖)
    (hsqrt3 : ∀ n : ℕ, 1 ≤ n → ‖(a (n + 1) : ℂ)‖ = Real.sqrt 3 →
      3 ≤ ‖2 * (a n : ℂ) + starRingEnd ℂ (a (n + 1) : ℂ)‖) :
    ∃ N : Set ℕ, N.Infinite ∧ IsNeatSubset a z N :=
  exists_infinite_isNeatSubset_of_norm_convDen_mono hcf fun n hn ↦
    (norm_convDen_pred_lt_of_partialQuot_cond hgt hsqrt2 hsqrt3 n hn).le

/-- Concrete Gaussian integer benchmark: for any sequence $a : \mathbb{N} \to \mathbb{Z}[i]$ with
$a_n = 1 + i$ for all $n \ge 1$ (having norm $\sqrt{2}$ and satisfying
$|(1 + i) + \overline{1 + i}| = 2$), the convergent denominator norms $\|q_n\|$ are strictly
increasing, and such sequences exist in $\mathbb{Z}[i]$. -/
theorem strictMono_norm_convDen_gaussianInt_one_add_I {a : ℕ → gaussianIntSubring}
    (ha : ∀ n : ℕ, 1 ≤ n → (a n : ℂ) = 1 + Complex.I) :
    StrictMono fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖ := by
  have hnorm : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← normSq_eq_norm_sq]
    norm_num [normSq_apply]
  refine strictMono_norm_convDen_of_partialQuot_cond ?_ ?_ ?_
  · intro n hn
    rw [ha n hn, hnorm, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  · intro n hn _
    rw [ha n hn, ha (n + 1) (by omega)]
    have hsum : (1 + Complex.I : ℂ) + starRingEnd ℂ (1 + Complex.I) = 2 := by simp; ring
    rw [hsum, Complex.norm_ofNat]
  · intro n _ h3
    rw [ha (n + 1) (by omega), hnorm] at h3
    have h23 : (2 : ℝ) = 3 := (Real.sqrt_inj zero_le_two (by norm_num)).mp h3
    norm_num at h23

/-- Concrete Eisenstein integer benchmark: there exists a constant sequence
$a : \mathbb{N} \to \mathbb{Z}[\frac{1}{2}(1 + \sqrt{3}\,i)]$ with
$a_n = \frac{1}{2}(3 + \sqrt{3}\,i)$ (having norm $\sqrt{3}$ and satisfying
$|2 a_n + \overline{a_{n+1}}| = \sqrt{21} \ge 3$) whose convergent denominator norms $\|q_n\|$ are
strictly increasing. -/
theorem strictMono_norm_convDen_eisensteinInt_one_add_omega :
    ∃ a : ℕ → eisensteinIntSubring,
      (∀ n : ℕ, (a n : ℂ) = (3 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ∧
        StrictMono fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖ := by
  let γ : eisensteinIntSubring :=
    ⟨(3 + (Real.sqrt 3 : ℂ) * Complex.I) / 2,
      mem_eisensteinIntSubring_iff.mpr ⟨1, 1, by push_cast; ring⟩⟩
  refine ⟨fun _ ↦ γ, fun _ ↦ rfl, ?_⟩
  have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hnorm : ‖(γ : ℂ)‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg (γ : ℂ)), ← normSq_eq_norm_sq]
    congr 1
    change Complex.normSq ((3 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) = 3
    rw [normSq_apply]
    simp only [div_ofNat_re, div_ofNat_im, add_re, add_im, re_ofNat, im_ofNat, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im]
    nlinarith [h3sq]
  refine strictMono_norm_convDen_of_partialQuot_cond ?_ ?_ ?_
  · intro _ _
    rw [hnorm, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  · intro _ _ h2
    have h32 : (3 : ℝ) = 2 :=
      (Real.sqrt_inj (by norm_num) zero_le_two).mp (hnorm.symm.trans h2)
    norm_num at h32
  · intro _ _ _
    have hval : 2 * (γ : ℂ) + starRingEnd ℂ (γ : ℂ) =
        (9 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
      change 2 * ((3 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) +
          starRingEnd ℂ ((3 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) = _
      simp only [map_div₀, map_add, map_ofNat, map_mul, conj_ofReal, conj_I]
      ring
    have hsq : 9 ≤ ‖2 * (γ : ℂ) + starRingEnd ℂ (γ : ℂ)‖ ^ 2 := by
      rw [hval, ← normSq_eq_norm_sq, normSq_apply]
      simp only [div_ofNat_re, div_ofNat_im, add_re, add_im, re_ofNat, im_ofNat, mul_re, mul_im,
        ofReal_re, ofReal_im, I_re, I_im]
      nlinarith [h3sq]
    nlinarith [norm_nonneg (2 * (γ : ℂ) + starRingEnd ℂ (γ : ℂ))]

/-- Existence of a Gaussian integer sequence with $a_n = 1 + i$ and strictly increasing denominator
norms. -/
theorem exists_gaussianInt_one_add_I_strictMono_norm_convDen :
    ∃ a : ℕ → gaussianIntSubring,
      (∀ n : ℕ, (a n : ℂ) = 1 + Complex.I) ∧
        StrictMono fun n : ℕ ↦ ‖(↑(convDen a n) : ℂ)‖ :=
  ⟨fun _ ↦ ⟨1 + Complex.I, mem_gaussianIntSubring_iff.mpr ⟨1, 1, by simp⟩⟩,
    fun _ ↦ rfl, strictMono_norm_convDen_gaussianInt_one_add_I fun _ _ ↦ rfl⟩

end Papers.arxiv_2512_06937

end
