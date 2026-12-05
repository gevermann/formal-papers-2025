module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10932.MainEstimate

/-!
# Main Theorems A and B (`arXiv:2501.10932`)

Formalizes Section 3.3 and Theorems A and B of Leplaideur (`arXiv:2501.10932`,
lines 365–368 and 1096–1118):
- `theoA_of_tendsto_seq`: along any sequence $\beta_k \to +\infty$ with
  $\frac{1}{\beta_k} \log (P(\beta_k A) - h) \to \gamma$, every finite family of maximal-entropy
  irreducible components satisfies $\lambda(C_1, \dots, C_n) \le \gamma$.
- `pressure_gap_pos_of_exists_ne_zero` and `pressure_gap_rate_bounded`: whenever $A \le 0$ with
  $m(A) = 0$ is not identically zero, $P(\beta A) - h > 0$ for all $\beta \ge 0$ and
  $\beta^{-1} \log (P(\beta A) - h)$ stays bounded in $[-K - 1, 1]$ as $\beta \to +\infty$, so
  `Filter.liminf` is a finite nonpositive real limit point.
- `theoA_eigenvalue_le_liminf`, `theoA`, and `theoA_real`: Theorem A (`theoA`).
- `theoB`, `theoB_sup_eq`, and `theoB_real`: Theorem B (`theoB`) for a unique maximal-entropy
  irreducible component.
- `theoA_coboundary`: reduction from a general $(1/2)$-Hölder potential via `calibratedPotential`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10932

section MainTheorems

variable {ι : Type*}

private lemma maxPlusCycleMean_le_of_ineq
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    {V : Dynamics.OneSidedMarkovSpace T → ℝ} {γ : ℝ}
    {k : ℕ} (hk : 1 ≤ k) {c : Fin k → Set (Dynamics.OneSidedMarkovSpace T)}
    {x : Fin k → Dynamics.OneSidedMarkovSpace T}
    (hineq : ∀ r : Fin k,
      let next : Fin k := ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩
      externalCost T A (c next) (c r) + (V (x next) : WithBot ℝ) ≤
        ((γ + V (x r) : ℝ) : WithBot ℝ)) :
    maxPlusCycleMean T A c ≤ (γ : WithBot ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hkr_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [maxPlusCycleMean_def, hk0, ↓reduceIte]
  let nxt (r : Fin k) : Fin k := ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩
  by_cases hbot : ∃ r₀ : Fin k, externalCost T A (c (nxt r₀)) (c r₀) = ⊥
  · obtain ⟨r₀, hr₀⟩ := hbot
    have hsum_bot : (∑ r : Fin k, externalCost T A (c (nxt r)) (c r)) = ⊥ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hr₀' : externalCost T A (c ⟨(r₀.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r₀) = ⊥ := hr₀
      rw [hr₀', WithBot.bot_add]
    rw [hsum_bot]; simp
  · push Not at hbot
    have hex_real : ∀ r : Fin k,
        ∃ s : ℝ, externalCost T A (c (nxt r)) (c r) = (s : WithBot ℝ) := fun r ↦
      let ⟨s, hs⟩ := WithBot.ne_bot_iff_exists.mp (hbot r)
      ⟨s, hs.symm⟩
    choose s hs using hex_real
    have hstep_real : ∀ r : Fin k, s r + V (x (nxt r)) ≤ γ + V (x r) := fun r ↦ by
      have h := hineq r
      dsimp only at h
      have hsr : externalCost T A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r) =
          (s r : WithBot ℝ) := hs r
      rwa [hsr, ← WithBot.coe_add, WithBot.coe_le_coe] at h
    have hsum_le : ∑ r : Fin k, (s r + V (x (nxt r))) ≤ ∑ r : Fin k, (γ + V (x r)) :=
      Finset.sum_le_sum fun r _ ↦ hstep_real r
    have hbij : ∑ r : Fin k, V (x (nxt r)) = ∑ r : Fin k, V (x r) := by
      have : NeZero k := ⟨hk0⟩
      let e : Fin k ≃ Fin k := Equiv.addRight (1 : Fin k)
      have he : nxt = e := by
        ext r; dsimp [nxt, e, Fin.val_add]; simp [Nat.add_mod_mod]
      rw [he]
      exact Equiv.sum_comp e (fun r ↦ V (x r))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbij, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hs_le : (∑ r : Fin k, s r) / (k : ℝ) ≤ γ := (div_le_iff₀ hkr_pos).mpr (by linarith)
    have hsum_eq : (∑ r : Fin k,
        externalCost T A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r)) =
        ((∑ r : Fin k, s r : ℝ) : WithBot ℝ) := by
      have heq : (∑ r : Fin k,
          externalCost T A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r)) =
          ∑ r : Fin k, (s r : WithBot ℝ) := Finset.sum_congr rfl fun r _ ↦ hs r
      rw [heq]; push_cast; rfl
    rw [hsum_eq, WithBot.map_coe, WithBot.coe_le_coe]
    exact hs_le

/-- Sequential version of **Theorem A (`theoA`, Section 3.3, line 1110)**: along any sequence
$\beta_k \to +\infty$ with $P(\beta_k A) - h > 0$ and
$\frac{1}{\beta_k} \log (P(\beta_k A) - h) \to \gamma$, every finite family of maximal-entropy
irreducible components $(C_1, \dots, C_n)$ satisfies $\lambda(C_1, \dots, C_n) \le \gamma$. -/
theorem theoA_of_tendsto_seq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {γ : ℝ}
    (hP_pos : ∀ᶠ k in atTop,
      0 < Dynamics.sftTopologicalPressure T (β k • A) - Dynamics.groundStateEntropy T A)
    (hγ : Tendsto (fun k ↦
      (β k)⁻¹ * Real.log (Dynamics.sftTopologicalPressure T (β k • A) -
        Dynamics.groundStateEntropy T A)) atTop (𝓝 γ))
    {n : ℕ} (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
    (hC : ∀ r : Fin n, IsIrreducibleComponent T A (C r) ∧
      subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A) :
    maxPlusEigenvalue T A C ≤ (γ : WithBot ℝ) := by
  classical
  have hRG_ex : ∀ k : ℕ, ∃ (lam : ℝ) (H : Dynamics.OneSidedMarkovSpace T → ℝ)
      (m ν : Measure (Dynamics.OneSidedMarkovSpace T))
      (νHat : Measure (Dynamics.TwoSidedMarkovSpace T)),
      Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (β k • A) lam H m ν νHat := fun k ↦
    Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive hprim (by norm_num) (by norm_num)
      (hA.smul (β k))
  choose lam H m ν νHat hRG using hRG_ex
  obtain ⟨V, sub, hsub_mono, hV_cal, hV_unif⟩ :=
    exists_uniform_calibratedSubaction_of_tendsto hprim hA hmA hβ hRG
  have hβ_sub : Tendsto (β ∘ sub) atTop atTop := hβ.comp hsub_mono.tendsto_atTop
  have hP_sub : ∀ᶠ k in atTop,
      0 < Dynamics.sftTopologicalPressure T (β (sub k) • A) - Dynamics.groundStateEntropy T A :=
    hsub_mono.tendsto_atTop.eventually hP_pos
  have hγ_sub : Tendsto (fun k ↦
      (β (sub k))⁻¹ * Real.log (Dynamics.sftTopologicalPressure T (β (sub k) • A) -
        Dynamics.groundStateEntropy T A)) atTop (𝓝 γ) :=
    hγ.comp hsub_mono.tendsto_atTop
  have hx_ex : ∀ r : Fin n, ∃ x, x ∈ C r := fun r ↦ by
    obtain ⟨x₀, hx₀, hCeq⟩ := (hC r).1
    exact ⟨x₀, hCeq.symm ▸ aubryRel_refl_of_mem_aubrySet hx₀⟩
  choose x hx using hx_ex
  rw [maxPlusEigenvalue_def]
  refine csSup_le' ?_
  rintro _ ⟨k, hk1, hkn, idx, rfl⟩
  refine maxPlusCycleMean_le_of_ineq hk1 (V := V) (x := fun j ↦ x (idx j)) fun r ↦ ?_
  dsimp only [Function.comp_apply]
  exact prop_minoprincipale hprim hA hA_nonpos (hC (idx r)).1 (hC (idx _)).1 (hC (idx r)).2
    hβ_sub (fun j ↦ hRG (sub j)) hV_cal hV_unif hP_sub hγ_sub (hx (idx r)) (hx (idx _))

private lemma shift_iterate_mem_aubrySet {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {x : Dynamics.OneSidedMarkovSpace T}
    (hx : x ∈ aubrySet T A) (k : ℕ) :
    (Dynamics.oneSidedMarkovShift T)^[k] x ∈ aubrySet T A := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact shift_mem_aubrySet hA hA_nonpos ih

/-- Positivity of the pressure gap $P(\beta A) - h > 0$ for all $\beta \ge 0$ whenever $A \le 0$
with $m(A) = 0$ is not identically zero on a primitive SFT. -/
theorem pressure_gap_pos_of_exists_ne_zero [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0) (hne : ∃ x, A x ≠ 0) :
    ∀ β : ℝ, 0 ≤ β →
      0 < Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A := by
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) :=
    Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨x₀, hx₀⟩ := aubrySet_nonempty hprim hA hA_nonpos hmA
  have hgs_ne : (Dynamics.groundStateSet T A).Nonempty :=
    ⟨x₀, Dynamics.mem_groundStateSet_iff.mpr fun k ↦
      potential_eq_zero_of_mem_aubrySet hA hA_nonpos
        (shift_iterate_mem_aubrySet hA hA_nonpos hx₀ k)⟩
  have hgs_ne_univ : Dynamics.groundStateSet T A ≠ Set.univ := by
    intro huniv
    obtain ⟨z, hz⟩ := hne
    have hmem : z ∈ Dynamics.groundStateSet T A := huniv.symm ▸ Set.mem_univ z
    exact hz (by simpa using hmem 0)
  obtain ⟨m, K, hm_pos, _, hgap⟩ :=
    Dynamics.exists_exp_gap_calibrated_of_ne_univ hprim (by norm_num) (by norm_num)
      hA hA_nonpos hgs_ne hgs_ne_univ
  intro β hβ
  have hlog_pos : 0 < (1 / (m : ℝ)) *
      Real.log (1 + ((Fintype.card ι : ℝ)⁻¹) ^ m * Real.exp (-β * K)) := by
    refine mul_pos (by positivity) (Real.log_pos ?_)
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    linarith [show (0 : ℝ) < ((Fintype.card ι : ℝ)⁻¹) ^ m * Real.exp (-β * K) by positivity]
  linarith [hgap β hβ]

/-- Bounds on the exponential convergence rate $\beta^{-1} \log(P(\beta A) - h)$ as
$\beta \to +\infty$, ensuring genuine finite `liminf` (nonpositive and bounded below) when
$\exists x, A x \ne 0$. -/
theorem pressure_gap_rate_bounded [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0) (hne : ∃ x, A x ≠ 0) :
    ∃ L : ℝ,
      (∀ᶠ β : ℝ in atTop, L ≤ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A)) ∧
      (∀ᶠ β : ℝ in atTop, β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A) ≤ 1) ∧
      Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A)) atTop ≤
        0 := by
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) :=
    Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨x₀, hx₀⟩ := aubrySet_nonempty hprim hA hA_nonpos hmA
  have hgs_ne : (Dynamics.groundStateSet T A).Nonempty :=
    ⟨x₀, Dynamics.mem_groundStateSet_iff.mpr fun k ↦
      potential_eq_zero_of_mem_aubrySet hA hA_nonpos
        (shift_iterate_mem_aubrySet hA hA_nonpos hx₀ k)⟩
  have hgs_ne_univ : Dynamics.groundStateSet T A ≠ Set.univ := by
    intro huniv; obtain ⟨z, hz⟩ := hne
    have hmem : z ∈ Dynamics.groundStateSet T A := huniv.symm ▸ Set.mem_univ z
    exact hz (by simpa using hmem 0)
  obtain ⟨m, K, hm_pos, hK_nn, hgap⟩ :=
    Dynamics.exists_exp_gap_calibrated_of_ne_univ hprim (by norm_num) (by norm_num)
      hA hA_nonpos hgs_ne hgs_ne_univ
  have hcard_ge : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  let c : ℝ := ((Fintype.card ι : ℝ)⁻¹) ^ m / (2 * (m : ℝ))
  have hc_pos : 0 < c := by positivity
  have hlower : ∀ β : ℝ, 0 ≤ β →
      c * Real.exp (-β * K) ≤
        Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A := by
    intro β hβ
    let a : ℝ := ((Fintype.card ι : ℝ)⁻¹) ^ m * Real.exp (-β * K)
    have ha_pos : 0 < a := by positivity
    have ha_le1 : a ≤ 1 := by
      have h1 : ((Fintype.card ι : ℝ)⁻¹) ^ m ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hcard_ge)
      have h2 : Real.exp (-β * K) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by linarith)
    have hlog_lo : a / 2 ≤ Real.log (1 + a) := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + a)
      have hfrac : a / 2 ≤ 1 - (1 + a)⁻¹ := by
        have : 1 - (1 + a)⁻¹ = a / (1 + a) := by
          field_simp [show (1 + a) ≠ 0 by linarith]; ring
        rw [this]; exact div_le_div_of_nonneg_left ha_pos.le (by linarith) (by linarith)
      exact hfrac.trans h
    have h1 := hgap β hβ
    have h2 : c * Real.exp (-β * K) = (1 / (m : ℝ)) * (a / 2) := by
      dsimp [c, a]; ring
    linarith [mul_le_mul_of_nonneg_left hlog_lo (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
  let B_lo : ℝ := -(K + 1)
  have hlo_ev : ∀ᶠ β : ℝ in atTop, B_lo ≤ β⁻¹ * Real.log
      (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A) := by
    have hinv_c : Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log c) atTop (𝓝 0) := by
      simpa [div_eq_inv_mul, mul_comm] using
        (tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hinv_c.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with β hβ hlogc
    have hlog := Real.log_le_log (by positivity) (hlower β hβ.le)
    rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    rw [mul_add, show β⁻¹ * (-β * K) = -K by field_simp [hβ.ne']] at hmul
    dsimp [B_lo]; linarith
  have hlim_P0 : Tendsto (fun β : ℝ ↦
      Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A)
      atTop (𝓝 0) := by
    have h1 := Dynamics.tendsto_sftTopologicalPressure_calibrated_atTop (by norm_num) (by norm_num)
      hA hA_nonpos hgs_ne
    simpa using h1.sub (tendsto_const_nhds (x := Dynamics.groundStateEntropy T A))
  have hup_ev : ∀ᶠ β : ℝ in atTop, β⁻¹ * Real.log
      (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A) ≤ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim_P0.eventually (gt_mem_nhds zero_lt_one)] with β hβ hP1
    have hP_pos := pressure_gap_pos_of_exists_ne_zero hprim hA hA_nonpos hmA hne β hβ.le
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hβ.le) (Real.log_nonpos hP_pos.le hP1.le)
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun β : ℝ ↦ β⁻¹ * Real.log
      (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A)) :=
    ⟨B_lo, hlo_ev⟩
  refine ⟨B_lo, hlo_ev, hup_ev.mono fun _ h ↦ h.trans zero_le_one, ?_⟩
  exact Filter.liminf_le_of_frequently_le hup_ev.frequently hbdd_lo

private lemma exists_seq_tendsto_liminf_atTop {f : ℝ → ℝ} {a b : ℝ}
    (ha : ∀ᶠ t in atTop, a ≤ f t) (hb : ∀ᶠ t in atTop, f t ≤ b) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧ Tendsto (f ∘ β) atTop (𝓝 (Filter.liminf f atTop)) := by
  have hbd_lo : IsBoundedUnder (· ≥ ·) atTop f := ⟨a, ha⟩
  have hcobd_lo : IsCoboundedUnder (· ≥ ·) atTop f :=
    IsCoboundedUnder.of_frequently_le (a := b) hb.frequently
  let γ : ℝ := Filter.liminf f atTop
  have hfreq : ∀ n : ℕ, ∃ β : ℝ, (n : ℝ) ≤ β ∧ |f β - γ| < 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : ∀ᶠ t in atTop, γ - 1 / ((n : ℝ) + 1) < f t :=
      eventually_lt_of_lt_liminf (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        hbd_lo
    have h2 : ∃ᶠ t in atTop, f t < γ + 1 / ((n : ℝ) + 1) :=
      frequently_lt_of_liminf_lt hcobd_lo
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    obtain ⟨β, ⟨hβ_ge, hβ_lo⟩, hβ_hi⟩ :=
      (((eventually_ge_atTop (n : ℝ)).and h1).and_frequently h2).exists
    exact ⟨β, hβ_ge, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose β hβ_ge hβ_dist using hfreq
  refine ⟨β, tendsto_atTop_mono hβ_ge tendsto_natCast_atTop_atTop, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Function.comp_apply, Real.dist_eq]
  have hmono : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  exact (hβ_dist k).trans_le (hmono.trans hN.le)

/-- **Theorem A (`theoA`, per-family form, Section 1.2, lines 365–368)**: for any finite family
of irreducible components $C_1, \dots, C_n$ of maximal entropy $h$, the max-plus eigenvalue
$\lambda(C_1, \dots, C_n)$ bounds $\liminf_{\beta \to +\infty} \frac{1}{\beta} \log(P(\beta A) - h)$
from below. -/
theorem theoA_eigenvalue_le_liminf [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0) (hne : ∃ x, A x ≠ 0)
    {n : ℕ} (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
    (hC : ∀ r : Fin n, IsIrreducibleComponent T A (C r) ∧
      subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A) :
    maxPlusEigenvalue T A C ≤
      ((Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A))
          atTop : ℝ) : WithBot ℝ) := by
  obtain ⟨L, hlo, hup, _⟩ := pressure_gap_rate_bounded hprim hA hA_nonpos hmA hne
  obtain ⟨β, hβ_top, hβ_lim⟩ := exists_seq_tendsto_liminf_atTop hlo hup
  have hP_pos : ∀ᶠ k in atTop,
      0 < Dynamics.sftTopologicalPressure T (β k • A) - Dynamics.groundStateEntropy T A :=
    (hβ_top.eventually (eventually_ge_atTop (0 : ℝ))).mono fun k hk ↦
      pressure_gap_pos_of_exists_ne_zero hprim hA hA_nonpos hmA hne (β k) hk
  exact theoA_of_tendsto_seq hprim hA hA_nonpos hmA hβ_top hP_pos hβ_lim C hC

/-- **Theorem A (`theoA`, Section 1.2, lines 365–368)**: minimal exponential rate for the
convergence of $P(\beta A)$ to $h$ as $\beta \to +\infty$, as the supremum of max-plus
eigenvalues over all finite tuples of distinct maximal-entropy irreducible components. -/
theorem theoA [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0) (hne : ∃ x, A x ≠ 0) :
    (∀ β : ℝ, 0 ≤ β →
      0 < Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A) ∧
    (Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
      (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A)) atTop ≤ 0) ∧
    (⨆ (n : ℕ) (_ : 1 ≤ n) (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
      (_ : Function.Injective C)
      (_ : ∀ r : Fin n, IsIrreducibleComponent T A (C r) ∧
        subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A),
      maxPlusEigenvalue T A C) ≤
      ((Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A))
          atTop : ℝ) : WithBot ℝ) := by
  obtain ⟨_, _, _, hlim_le0⟩ := pressure_gap_rate_bounded hprim hA hA_nonpos hmA hne
  refine ⟨pressure_gap_pos_of_exists_ne_zero hprim hA hA_nonpos hmA hne, hlim_le0, ?_⟩
  exact ciSup_le' fun n ↦ ciSup_le' fun _ ↦ ciSup_le' fun C ↦ ciSup_le' fun _ ↦
    ciSup_le' fun hC ↦ theoA_eigenvalue_le_liminf hprim hA hA_nonpos hmA hne C hC

/-- Real-valued **Theorem A** whenever the family max-plus eigenvalue `maxPlusEigenvalue T A C`
is finite (`≠ ⊥`, e.g., when every component in `C` admits external 1-step preimages). -/
theorem theoA_real [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0) (hne : ∃ x, A x ≠ 0)
    {n : ℕ} (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
    (hC : ∀ r : Fin n, IsIrreducibleComponent T A (C r) ∧
      subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A)
    (hfin : maxPlusEigenvalue T A C ≠ ⊥) :
    (maxPlusEigenvalue T A C).unbotD 0 ≤
      Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A)) atTop := by
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hfin
  have hle := theoA_eigenvalue_le_liminf hprim hA hA_nonpos hmA hne C hC
  rw [← hr, WithBot.coe_le_coe] at hle
  rwa [show (maxPlusEigenvalue T A C).unbotD 0 = r by rw [← hr]; rfl]

/-- For a single maximal-entropy component $C'$, the max-plus eigenvalue of the 1-tuple `![C']`
equals $S^{\mathrm{ext}}(C', C')$. -/
lemma maxPlusEigenvalue_singleton {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (C' : Set (Dynamics.OneSidedMarkovSpace T)) :
    maxPlusEigenvalue T A ![C'] = externalCost T A C' C' := by
  rw [maxPlusEigenvalue_def]
  have hupper : ∀ r ∈ {r : WithBot ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 1)
      (idx : Fin k ↪ Fin 1), r = maxPlusCycleMean T A (![C'] ∘ idx)},
      r ≤ externalCost T A C' C' := by
    rintro _ ⟨k, hk1, hkn, idx, rfl⟩
    have hk_eq : k = 1 := by omega
    subst hk_eq
    simp only [maxPlusCycleMean_def, one_ne_zero, ↓reduceIte, Fin.sum_univ_one,
      Function.comp_apply, Matrix.cons_val_fin_one, Nat.cast_one]
    cases hval : externalCost T A C' C' with
    | bot => simp
    | coe s => simp [div_one]
  refine le_antisymm (csSup_le' hupper) (le_csSup ⟨externalCost T A C' C', hupper⟩ ?_)
  refine ⟨1, le_rfl, le_rfl, (Equiv.refl (Fin 1)).toEmbedding, ?_⟩
  simp only [maxPlusCycleMean_def, one_ne_zero, ↓reduceIte, Fin.sum_univ_one,
    Function.comp_apply, Equiv.coe_toEmbedding, Equiv.refl_apply,
    Matrix.cons_val_fin_one, Nat.cast_one]
  cases hval : externalCost T A C' C' with
  | bot => simp
  | coe s => simp [div_one]

private lemma maxPlusCycleMean_nonpos {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA_nonpos : ∀ x, A x ≤ 0)
    {k : ℕ} {c : Fin k → Set (Dynamics.OneSidedMarkovSpace T)}
    (hc : ∀ r : Fin k, IsIrreducibleComponent T A (c r)) :
    maxPlusCycleMean T A c ≤ (0 : WithBot ℝ) := by
  by_cases hk : k = 0
  · simp [maxPlusCycleMean_def, hk]
  · simp only [maxPlusCycleMean_def, hk, ↓reduceIte]
    let s0 := ∑ r : Fin k, externalCost T A
      (c ⟨(r.1 + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r))⟩)
      (c r)
    have hsum0 : s0 ≤ (0 : WithBot ℝ) := by
      have hle : s0 ≤ ∑ _ : Fin k, (0 : WithBot ℝ) :=
        Finset.sum_le_sum fun r _ ↦ externalCost_nonpos hA_nonpos (hc r)
      simpa using hle
    change WithBot.map (· / (k : ℝ)) s0 ≤ (0 : WithBot ℝ)
    cases hval : s0 with
    | bot => simp
    | coe s =>
      rw [hval, ← WithBot.coe_zero, WithBot.coe_le_coe] at hsum0
      simp only [WithBot.map_coe, ← WithBot.coe_zero, WithBot.coe_le_coe]
      exact div_nonpos_of_nonpos_of_nonneg hsum0 (Nat.cast_nonneg k)

/-- **Theorem B (`theoB`, Section 3.3, lines 1115–1118)**: if $\Omega$ has a unique irreducible
component $\Omega'$ with maximal entropy $h$, then
$\liminf_{\beta \to +\infty} \frac{1}{\beta} \log(P(\beta A) - h) \ge
S^{\mathrm{ext}}(\Omega', \Omega')$,
and the Theorem A supremum collapses to $S^{\mathrm{ext}}(\Omega', \Omega')$. -/
theorem theoB [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0) (hne : ∃ x, A x ≠ 0)
    {C' : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC' : IsIrreducibleComponent T A C')
    (hC'_ent : subshiftEntropy T C' = Dynamics.groundStateEntropy T A)
    (huniq : ∀ C : Set (Dynamics.OneSidedMarkovSpace T),
      IsIrreducibleComponent T A C →
      subshiftEntropy T C = Dynamics.groundStateEntropy T A → C = C') :
    externalCost T A C' C' ≤
      ((Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A))
          atTop : ℝ) : WithBot ℝ) ∧
    (⨆ (n : ℕ) (_ : 1 ≤ n) (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
      (_ : Function.Injective C)
      (_ : ∀ r : Fin n, IsIrreducibleComponent T A (C r) ∧
        subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A),
      maxPlusEigenvalue T A C) = externalCost T A C' C' := by
  have hsup_eq :
      (⨆ (n : ℕ) (_ : 1 ≤ n) (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
        (_ : Function.Injective C)
        (_ : ∀ r : Fin n, IsIrreducibleComponent T A (C r) ∧
          subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A),
        maxPlusEigenvalue T A C) = externalCost T A C' C' := by
    refine le_antisymm (ciSup_le' fun n ↦ ciSup_le' fun hn1 ↦ ciSup_le' fun C ↦
        ciSup_le' fun hC_inj ↦ ciSup_le' fun hC ↦ ?_) ?_
    · have hn_le1 : n ≤ 1 := by
        by_contra hgt
        have h1 : 1 < n := by omega
        have h0 : C ⟨0, by omega⟩ = C' := huniq _ (hC ⟨0, by omega⟩).1 (hC ⟨0, by omega⟩).2
        have h1' : C ⟨1, h1⟩ = C' := huniq _ (hC ⟨1, h1⟩).1 (hC ⟨1, h1⟩).2
        have heq := hC_inj (h0.trans h1'.symm)
        have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
        omega
      have hn_eq : n = 1 := by omega
      subst hn_eq
      have hC_eq : C = ![C'] := funext fun r ↦ by
        fin_cases r; exact huniq _ (hC 0).1 (hC 0).2
      rw [hC_eq, maxPlusEigenvalue_singleton]
    · have hbd : BddAbove (Set.range fun n : ℕ ↦
          ⨆ (_ : 1 ≤ n) (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
            (_ : Function.Injective C)
            (_ : ∀ r : Fin n, IsIrreducibleComponent T A (C r) ∧
              subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A),
            maxPlusEigenvalue T A C) := ⟨(0 : WithBot ℝ), by
        rintro _ ⟨n, rfl⟩
        exact ciSup_le' fun _ ↦ ciSup_le' fun C ↦ ciSup_le' fun _ ↦ ciSup_le' fun hC ↦ by
          rw [maxPlusEigenvalue_def]; refine csSup_le' ?_
          rintro _ ⟨_, _, _, idx, rfl⟩
          exact maxPlusCycleMean_nonpos hA_nonpos fun r ↦ (hC (idx r)).1⟩
      refine (le_ciSup hbd 1).trans' ?_
      rw [ciSup_pos (le_rfl)]
      have hbdC : BddAbove (Set.range fun C : Fin 1 → Set (Dynamics.OneSidedMarkovSpace T) ↦
          ⨆ (_ : Function.Injective C)
            (_ : ∀ r : Fin 1, IsIrreducibleComponent T A (C r) ∧
              subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A),
            maxPlusEigenvalue T A C) := ⟨(0 : WithBot ℝ), by
        rintro _ ⟨C, rfl⟩
        exact ciSup_le' fun _ ↦ ciSup_le' fun hC ↦ by
          rw [maxPlusEigenvalue_def]; refine csSup_le' ?_
          rintro _ ⟨_, _, _, idx, rfl⟩
          exact maxPlusCycleMean_nonpos hA_nonpos fun r ↦ (hC (idx r)).1⟩
      refine (le_ciSup hbdC ![C']).trans' ?_
      have hinj1 : Function.Injective ![C'] := fun a b _ ↦ Subsingleton.elim a b
      have hmem1 : ∀ r : Fin 1, IsIrreducibleComponent T A (![C'] r) ∧
          subshiftEntropy T (![C'] r) = Dynamics.groundStateEntropy T A := fun r ↦ by
        fin_cases r; exact ⟨hC', hC'_ent⟩
      rw [ciSup_pos hinj1, ciSup_pos hmem1, maxPlusEigenvalue_singleton]
  have h1 := theoA_eigenvalue_le_liminf hprim hA hA_nonpos hmA hne ![C']
    (fun r ↦ by fin_cases r; exact ⟨hC', hC'_ent⟩)
  rw [maxPlusEigenvalue_singleton] at h1
  exact ⟨h1, hsup_eq⟩

/-- Real-valued **Theorem B** when every point of $\Omega'$ admits an external 1-step preimage
outside $\Omega'$ (sharp correction of `lem-finitcosts3` and line 1120): then
$-\infty < S^{\mathrm{ext}}(\Omega', \Omega') < 0$ is a finite negative real number bounding
$\liminf_{\beta \to +\infty} \frac{1}{\beta} \log(P(\beta A) - h)$ from below. -/
theorem theoB_real [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    (hmA : Dynamics.maxErgodicAverage T A = 0) (hne : ∃ x, A x ≠ 0)
    {C' : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC' : IsIrreducibleComponent T A C')
    (hC'_ent : subshiftEntropy T C' = Dynamics.groundStateEntropy T A)
    (hpre : ∀ x ∈ C', ∃ z : Dynamics.OneSidedMarkovSpace T,
      Dynamics.oneSidedMarkovShift T z = x ∧ z ∉ C')
    (huniq : ∀ C : Set (Dynamics.OneSidedMarkovSpace T),
      IsIrreducibleComponent T A C →
      subshiftEntropy T C = Dynamics.groundStateEntropy T A → C = C') :
    externalCost T A C' C' ≠ ⊥ ∧
    (externalCost T A C' C').unbotD 0 < 0 ∧
    (externalCost T A C' C').unbotD 0 ≤
      Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A) - Dynamics.groundStateEntropy T A)) atTop := by
  have hne_bot := externalCost_ne_bot hprim hA hA_nonpos hC' hC' hpre
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
  have hlt0 := externalCost_self_lt_zero hA hA_nonpos hC'
  rw [← hr, ← WithBot.coe_zero, WithBot.coe_lt_coe] at hlt0
  have hle := (theoB hprim hA hA_nonpos hmA hne hC' hC'_ent huniq).1
  rw [← hr, WithBot.coe_le_coe] at hle
  have hunbot : (externalCost T A C' C').unbotD 0 = r := by rw [← hr]; rfl
  exact ⟨hne_bot, hunbot ▸ hlt0, hunbot ▸ hle⟩

/-- **Coboundary-reduced Theorem A** (Section 2.2.1, lines 664–671 and Section 1.2, line 268):
for a general $(1/2)$-Hölder potential $A_{\mathrm{gen}}$ with calibrated subaction $V$ and
reduction $A' = A_{\mathrm{gen}} + V - V \circ \sigma - m(A_{\mathrm{gen}})$ not identically
zero, Theorem A applies to $A'$ while shifting $P(\beta A_{\mathrm{gen}})$ by
$-\beta m(A_{\mathrm{gen}})$. -/
theorem theoA_coboundary [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A_gen V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A_gen) (hV : Dynamics.IsOneSidedHolder (1 / 2) V)
    (hcal : ∀ x : Dynamics.OneSidedMarkovSpace T,
      (⨆ (z : Dynamics.OneSidedMarkovSpace T) (_ : Dynamics.oneSidedMarkovShift T z = x),
        ((A_gen z + V z : ℝ) : WithBot ℝ)) =
        ((Dynamics.maxErgodicAverage T A_gen + V x : ℝ) : WithBot ℝ))
    (hne : ∃ x, Dynamics.calibratedPotential T A_gen V
      (Dynamics.maxErgodicAverage T A_gen) x ≠ 0) :
    let m := Dynamics.maxErgodicAverage T A_gen
    let A' := Dynamics.calibratedPotential T A_gen V m
    (⨆ (n : ℕ) (_ : 1 ≤ n) (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
      (_ : Function.Injective C)
      (_ : ∀ r : Fin n, IsIrreducibleComponent T A' (C r) ∧
        subshiftEntropy T (C r) = Dynamics.groundStateEntropy T A'),
      maxPlusEigenvalue T A' C) ≤
      ((Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A_gen) - β * m -
          Dynamics.groundStateEntropy T A')) atTop : ℝ) : WithBot ℝ) := by
  intro m A'
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) :=
    Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨hA'_hol, hA'_nonpos, hmA', _, hP_shift⟩ :=
    calibratedPotential_nonpos_and_maxErgodicAverage_zero hA hV hcal
  have heq_fn : (fun β : ℝ ↦ β⁻¹ * Real.log
      (Dynamics.sftTopologicalPressure T (β • A_gen) - β * m -
        Dynamics.groundStateEntropy T A')) =
      (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A') - Dynamics.groundStateEntropy T A')) := by
    ext β; rw [hP_shift β]
  rw [heq_fn]
  exact (theoA hprim hA'_hol hA'_nonpos hmA' hne).2.2

end MainTheorems

end Papers.arxiv_2501_10932
