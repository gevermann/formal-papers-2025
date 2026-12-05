module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2503_11105.ConformalPressure

/-!
# Conformal Stopping-Word Antichains and Lemma 2.3 under the Open Set Condition

This module formalizes conformal stopping-word antichains and Lemma 2.3 on the canonical
`Dynamics.IsConformalIFS` carrier from Section 2 of Shivam Dubey,
Mrinal Kanti Roychowdhury, and Saurabh Verma, *"Quantization dimension for a generalized
inhomogeneous bi-Lipschitz iterated function system"* (`arXiv:2503.11105v2`).
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics

variable {E : Type*} {κ : Type*} [MeasurableSpace κ]

/-! ### 4. Conformal Stopping-Word Antichains and Proof of Lemma 2.3 under OSC -/

/-- Auxiliary length bound for first-hitting conformal stopping words at threshold $u$. -/
noncomputable def conformalStoppingLen [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r u : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, ∀ w : Word κ, w.length = N → conformalCylinderWeight g V ν_hat r w ≤ u
    then Nat.find h else 0

/-- The first-hitting conformal stopping-word antichain at threshold $u > 0$, consisting of all
words $\tau \in \Sigma_1^*$ with $w(\tau) \le u$ whose proper prefixes all have weight $> u$. -/
noncomputable def conformalStoppingWords [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r u : ℝ) : Finset (Word κ) := by
  classical
  exact ((Finset.range (conformalStoppingLen g V ν_hat r u + 1)).biUnion
    (wordsOfLengthFinset κ)).filter fun τ ↦ conformalCylinderWeight g V ν_hat r τ ≤ u ∧
      ∀ k < τ.length, u < conformalCylinderWeight g V ν_hat r (τ.take k)

private noncomputable def extPartitionSum [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r t : ℝ) (u : Word κ) (k : ℕ) : ℝ :=
  ∑ v ∈ wordsOfLengthFinset κ k, (conformalCylinderWeight g V ν_hat r (u ++ v)) ^ t

private theorem conformalPartitionSum_eq_sum_antichain [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [Nonempty κ] (g : κ → E → E) (V : Set E) (ν_hat : Measure (ℕ → κ)) (r t : ℝ)
    {Λ : Finset (Word κ)} (hΛ : IsFiniteMaxAntichain Λ) {M : ℕ} (hM : ∀ τ ∈ Λ, τ.length ≤ M) :
    conformalPartitionSum g V ν_hat r t M =
      ∑ τ ∈ Λ, extPartitionSum g V ν_hat r t τ (M - τ.length) := by
  classical
  have hpart : wordsOfLengthFinset κ M =
      Λ.biUnion fun τ ↦ (wordsOfLengthFinset κ (M - τ.length)).image (τ ++ ·) := by
    ext w; simp only [mem_wordsOfLengthFinset_iff, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hw; obtain ⟨j₀⟩ := ‹Nonempty κ›; let σ := seqAppendWord w (fun _ ↦ j₀)
      obtain ⟨τ, hτ, hpref_σ⟩ := hΛ.exists_prefix σ
      have hτ_le : τ.length ≤ w.length := hw ▸ hM τ hτ
      have htake : τ = w.take τ.length := by
        have h1 := wordTruncate_seqRestrict (ω := σ) hτ_le
        rw [hpref_σ, wordTruncate_def, seqRestrict_seqAppendWord] at h1; exact h1.symm
      refine ⟨τ, hτ, w.drop τ.length, by rw [List.length_drop, hw], ?_⟩
      conv_rhs => rw [← List.take_append_drop τ.length w, ← htake]
    · rintro ⟨τ, hτ, v, hv, rfl⟩; have hτ_le := hM τ hτ; rw [List.length_append, hv]; omega
  rw [conformalPartitionSum_def, hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_image (fun v₁ _ v₂ _ hEq ↦ List.append_cancel_left hEq), extPartitionSum]
  · intro τ₁ hτ₁ τ₂ hτ₂ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases Finset.mem_image.mp hw₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨v₂, _, hEq⟩
    have hinc := wordsIncomparable_iff.mp (hΛ.incomparable hτ₁ hτ₂ hne)
    rcases le_total τ₁.length τ₂.length with hle | hle
    · have h1 : (τ₁ ++ v₁).take τ₁.length = (τ₂ ++ v₂).take τ₁.length := by rw [hEq]
      rw [List.take_left, List.take_append_of_le_length hle] at h1
      exact hinc.1 (h1 ▸ List.take_prefix τ₁.length τ₂)
    · have h1 : (τ₁ ++ v₁).take τ₂.length = (τ₂ ++ v₂).take τ₂.length := by rw [hEq]
      rw [List.take_left, List.take_append_of_le_length hle] at h1
      exact hinc.2 (h1.symm ▸ List.take_prefix τ₂.length τ₁)

private theorem zpow_two_floor_log_bounds {d : ℝ} (hd : 0 < d) :
    (2 : ℝ) ^ (⌊Real.log d / Real.log 2⌋ : ℤ) ≤ d ∧
      d ≤ (2 : ℝ) ^ (⌊Real.log d / Real.log 2⌋ + 1 : ℤ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (⌊Real.log d / Real.log 2⌋ : ℝ) * Real.log 2 ≤ Real.log d :=
    (le_div_iff₀ hlog2).mp (Int.floor_le _)
  have h2 : Real.log d ≤ ((⌊Real.log d / Real.log 2⌋ + 1 : ℤ) : ℝ) * Real.log 2 := by
    push_cast; exact ((div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)).le
  constructor
  · have := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hd, mul_comm, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_intCast] at this
  · have := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log hd, mul_comm, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_intCast] at this

private theorem card_Icc_floor_log_le {d_lo D₁ : ℝ} (hd_lo : 0 < d_lo) (hd_le : d_lo ≤ D₁) :
    ((Finset.Icc ⌊Real.log d_lo / Real.log 2⌋ ⌊Real.log D₁ / Real.log 2⌋).card : ℝ) ≤
      (Real.log D₁ - Real.log d_lo) / Real.log 2 + 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle_fl : ⌊Real.log d_lo / Real.log 2⌋ ≤ ⌊Real.log D₁ / Real.log 2⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hd_lo hd_le) hlog2.le)
  rw [Int.card_Icc]
  have hnn : 0 ≤ ⌊Real.log D₁ / Real.log 2⌋ + 1 - ⌊Real.log d_lo / Real.log 2⌋ := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  push_cast
  have h1 : (⌊Real.log D₁ / Real.log 2⌋ : ℝ) ≤ Real.log D₁ / Real.log 2 := Int.floor_le _
  have h2 : Real.log d_lo / Real.log 2 - 1 < (⌊Real.log d_lo / Real.log 2⌋ : ℝ) :=
    Int.sub_one_lt_floor _
  rw [sub_div]; linarith

section Lemma23

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {g : κ → E → E} {S V : Set E} {ν_hat : Measure (ℕ → κ)} {L c : ℝ}

private theorem exists_conformalStoppingLen_spec (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    ∀ w : Word κ, w.length = conformalStoppingLen g V ν_hat r u →
      conformalCylinderWeight g V ν_hat r w ≤ u := by
  classical
  obtain ⟨θ, _, hθ1, hdecay⟩ := exists_conformalCylinderWeight_exp_decay hg hν hr
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hu hθ1
  have hex : ∃ N : ℕ, ∀ w : Word κ, w.length = N → conformalCylinderWeight g V ν_hat r w ≤ u :=
    ⟨N₀, fun w hw ↦ (hdecay w).trans (hw ▸ hN₀.le)⟩
  simp only [conformalStoppingLen, hex, ↓reduceDIte]; exact Nat.find_spec hex

theorem mem_conformalStoppingWords_iff [Fintype κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (τ : Word κ) :
    τ ∈ conformalStoppingWords g V ν_hat r u ↔
      conformalCylinderWeight g V ν_hat r τ ≤ u ∧
        ∀ k < τ.length, u < conformalCylinderWeight g V ν_hat r (τ.take k) := by
  classical
  rw [conformalStoppingWords, Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h ↦ h.2, fun ⟨hle, hgt⟩ ↦ ⟨⟨τ.length, Finset.mem_range.mpr ?_,
    mem_wordsOfLengthFinset_iff.mpr rfl⟩, hle, hgt⟩⟩
  have hN := exists_conformalStoppingLen_spec hg hν hr hu
  by_contra! hge; have hlt : conformalStoppingLen g V ν_hat r u < τ.length := by omega
  have h1 := hgt _ hlt
  have h2 := hN (τ.take (conformalStoppingLen g V ν_hat r u))
    (by rw [List.length_take, Nat.min_eq_left hlt.le])
  linarith

theorem conformalCylinderWeight_conformalStoppingWords_bounds [Nontrivial E] [Fintype κ]
    [Nonempty κ] (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioc (0 : ℝ) 1)
    {τ : Word κ} (hτ : τ ∈ conformalStoppingWords g V ν_hat r u) :
    (c ^ r * L)⁻¹ * minConformalSingletonWeight g V ν_hat r * u ≤
        conformalCylinderWeight g V ν_hat r τ ∧
      conformalCylinderWeight g V ν_hat r τ ≤ u := by
  obtain ⟨hle, hgt⟩ := (mem_conformalStoppingWords_iff hg hν hr hu.1 τ).mp hτ
  refine ⟨?_, hle⟩
  have hcL : 1 ≤ c ^ r * L :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hc hr.le) hν.one_le_L
  have hcL_pos : 0 < c ^ r * L := zero_lt_one.trans_le hcL
  rcases eq_or_ne τ [] with rfl | hne
  · rw [conformalCylinderWeight_nil hg hν]
    have hξ1 := (minConformalSingletonWeight_lt_one hg hν hr).le
    have hα1 : (c ^ r * L)⁻¹ * minConformalSingletonWeight g V ν_hat r ≤ 1 := by
      rw [inv_mul_le_iff₀ hcL_pos, mul_one]; exact hξ1.trans hcL
    nlinarith [hu.1, hu.2]
  · have hprev := hgt (τ.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one)
    rw [← List.dropLast_eq_take] at hprev
    have hξ := minConformalSingletonWeight_le g V ν_hat r (τ.getLast hne)
    have hξ_pos := minConformalSingletonWeight_pos hg hν r
    conv_rhs => rw [← List.dropLast_append_getLast hne]
    have hmul : minConformalSingletonWeight g V ν_hat r * u ≤
        conformalCylinderWeight g V ν_hat r τ.dropLast *
          conformalCylinderWeight g V ν_hat r [τ.getLast hne] :=
      ((mul_le_mul_of_nonneg_left hprev.le hξ_pos.le).trans
        (mul_le_mul_of_nonneg_right hξ (hu.1.le.trans hprev.le))).trans_eq (mul_comm _ _)
    have hmul' := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hcL_pos.le)
    rw [← mul_assoc] at hmul'
    exact hmul'.trans
      (conformalCylinderWeight_append_lower hg hν hc hbdp hr τ.dropLast [τ.getLast hne])

theorem isFiniteMaxAntichain_conformalStoppingWords [Fintype κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    IsFiniteMaxAntichain (conformalStoppingWords g V ν_hat r u) := by
  have hnot_pref : ∀ ω ∈ conformalStoppingWords g V ν_hat r u,
      ∀ τ ∈ conformalStoppingWords g V ν_hat r u, ω ≠ τ → ¬ (ω <+: τ) := by
    intro ω hω τ hτ hne hpref; obtain ⟨v, rfl⟩ := hpref
    obtain ⟨hle_ω, _⟩ := (mem_conformalStoppingWords_iff hg hν hr hu ω).mp hω
    obtain ⟨_, hgt_τ⟩ := (mem_conformalStoppingWords_iff hg hν hr hu (ω ++ v)).mp hτ
    have hv : v ≠ [] := fun hv ↦ hne (by simp [hv])
    have hlt : ω.length < (ω ++ v).length := by
      rw [List.length_append]; exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hv)
    have h1 := hgt_τ ω.length hlt; rw [List.take_left] at h1; linarith
  rw [isFiniteMaxAntichain_iff]
  refine ⟨fun ω hω τ hτ hne ↦ wordsIncomparable_iff.mpr
    ⟨hnot_pref ω hω τ hτ hne, hnot_pref τ hτ ω hω hne.symm⟩, fun σ ↦ ?_⟩
  classical
  have hN := exists_conformalStoppingLen_spec hg hν hr hu
  have hex : ∃ n : ℕ, conformalCylinderWeight g V ν_hat r (seqRestrict σ n) ≤ u :=
    ⟨conformalStoppingLen g V ν_hat r u, hN _ (length_seqRestrict σ _)⟩
  let n₀ := Nat.find hex
  refine ⟨seqRestrict σ n₀, (mem_conformalStoppingWords_iff hg hν hr hu _).mpr
    ⟨Nat.find_spec hex, fun k hk ↦ ?_⟩, by rw [length_seqRestrict]⟩
  rw [length_seqRestrict] at hk; rw [← wordTruncate_def, wordTruncate_seqRestrict hk.le]
  exact not_le.mp (Nat.find_min hex hk)

private theorem extPartitionSum_bounds [Fintype κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (u : Word κ) (k : ℕ) :
    (c ^ r * L) ^ (-t) * (conformalCylinderWeight g V ν_hat r u) ^ t *
        conformalPartitionSum g V ν_hat r t k ≤
      extPartitionSum g V ν_hat r t u k ∧
    extPartitionSum g V ν_hat r t u k ≤
      (c ^ r * L) ^ t * (conformalCylinderWeight g V ν_hat r u) ^ t *
        conformalPartitionSum g V ν_hat r t k := by
  have hcL : 0 < c ^ r * L := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) r) hν.L_pos
  have hwu := conformalCylinderWeight_nonneg g V hν r u
  rw [extPartitionSum, conformalPartitionSum_def, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun v _ ↦ ?_, Finset.sum_le_sum fun v _ ↦ ?_⟩
  · have hwv := conformalCylinderWeight_nonneg g V hν r v
    have hlow := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hcL.le) (mul_nonneg hwu hwv))
      (conformalCylinderWeight_append_lower hg hν hc hbdp hr u v) ht
    rwa [Real.mul_rpow (inv_nonneg.mpr hcL.le) (mul_nonneg hwu hwv),
      Real.inv_rpow hcL.le, ← Real.rpow_neg hcL.le, Real.mul_rpow hwu hwv, ← mul_assoc] at hlow
  · have hwv := conformalCylinderWeight_nonneg g V hν r v
    have hL_le : L ≤ c ^ r * L := le_mul_of_one_le_left hν.L_pos.le (Real.one_le_rpow hc hr.le)
    have hup := Real.rpow_le_rpow (conformalCylinderWeight_nonneg g V hν r (u ++ v))
      ((conformalCylinderWeight_append_upper hg hν hr u v).trans
        (mul_le_mul_of_nonneg_right hL_le (mul_nonneg hwu hwv))) ht
    rwa [Real.mul_rpow hcL.le (mul_nonneg hwu hwv), Real.mul_rpow hwu hwv, ← mul_assoc] at hup

theorem sum_conformalCylinderWeight_rpow_antichain_at_root [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r k_r : ℝ} (hr : 0 < r) (hk : 0 ≤ k_r)
    (hroot : conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0)
    {Λ : Finset (Word κ)} (hΛ : IsFiniteMaxAntichain Λ) :
    (c ^ r * L) ^ (-(3 * (k_r / (r + k_r)))) ≤
        ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ (k_r / (r + k_r)) ∧
      ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ (k_r / (r + k_r)) ≤
        (c ^ r * L) ^ (3 * (k_r / (r + k_r))) := by
  set t₀ := k_r / (r + k_r); have ht₀ : 0 ≤ t₀ := div_nonneg hk (by linarith)
  have hcL : 1 ≤ c ^ r * L :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hc hr.le) hν.one_le_L
  have hcL_pos : 0 < c ^ r * L := zero_lt_one.trans_le hcL
  have hSk_bounds : ∀ k : ℕ, (c ^ r * L) ^ (-t₀) ≤ conformalPartitionSum g V ν_hat r t₀ k ∧
      conformalPartitionSum g V ν_hat r t₀ k ≤ (c ^ r * L) ^ t₀ := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [conformalPartitionSum_zero_level hg hν]
      exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hcL (neg_nonpos.mpr ht₀),
        Real.one_le_rpow hcL ht₀⟩
    · exact lemma2_4_conformalPartitionSum_at_root hg hν hc hbdp hr hk hroot
        (Nat.one_le_iff_ne_zero.mpr hk0)
  set M := maxAntichainLen Λ + 1
  have hM : ∀ τ ∈ Λ, τ.length ≤ M := fun τ hτ ↦ (le_maxAntichainLen hτ).trans (Nat.le_succ _)
  have hSM := conformalPartitionSum_eq_sum_antichain g V ν_hat r t₀ hΛ hM
  have hSM_bounds := hSk_bounds M; constructor
  · have hup : conformalPartitionSum g V ν_hat r t₀ M ≤
        (c ^ r * L) ^ (2 * t₀) * ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ t₀ := by
      rw [hSM, Finset.mul_sum]; refine Finset.sum_le_sum fun τ _ ↦ ?_
      have h1 := (extPartitionSum_bounds hg hν hc hbdp hr ht₀ τ (M - τ.length)).2
      have h2 := (hSk_bounds (M - τ.length)).2
      have hw_nn := Real.rpow_nonneg (conformalCylinderWeight_nonneg g V hν r τ) t₀
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) hw_nn))).trans_eq
        (by rw [two_mul, Real.rpow_add hcL_pos]; ring)
    have hle := hSM_bounds.1.trans hup
    rwa [← div_le_iff₀' (Real.rpow_pos_of_pos hcL_pos (2 * t₀)),
      ← Real.rpow_sub hcL_pos, show -t₀ - 2 * t₀ = -(3 * t₀) by ring] at hle
  · have hlow : (c ^ r * L) ^ (-(2 * t₀)) *
        ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ t₀ ≤
        conformalPartitionSum g V ν_hat r t₀ M := by
      rw [hSM, Finset.mul_sum]; refine Finset.sum_le_sum fun τ _ ↦ ?_
      have h1 := (extPartitionSum_bounds hg hν hc hbdp hr ht₀ τ (M - τ.length)).1
      have h2 := (hSk_bounds (M - τ.length)).1
      have hw_nn := Real.rpow_nonneg (conformalCylinderWeight_nonneg g V hν r τ) t₀
      exact (by rw [show -(2 * t₀) = -t₀ + -t₀ by ring, Real.rpow_add hcL_pos]; ring : _ = _
        ).trans_le ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) hw_nn)).trans h1)
    have hle := hlow.trans hSM_bounds.2
    rwa [← le_div_iff₀' (Real.rpow_pos_of_pos hcL_pos (-(2 * t₀))),
      ← Real.rpow_sub hcL_pos, show t₀ - -(2 * t₀) = 3 * t₀ by ring] at hle

theorem card_conformalStoppingWords_bounds [Nontrivial E] [Fintype κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L) (hc : 1 ≤ c)
    (hbdp : ∀ w : Word κ, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap g w) y‖ ≤ c * ‖fderiv ℝ (wordMap g w) x‖)
    {r k_r u : ℝ} (hr : 0 < r) (hk : 0 < k_r)
    (hroot : conformalPressure g V ν_hat r (k_r / (r + k_r)) = 0) (hu : u ∈ Ioc (0 : ℝ) 1) :
    (c ^ r * L) ^ (-(3 * (k_r / (r + k_r)))) / u ^ (k_r / (r + k_r)) ≤
        ((conformalStoppingWords g V ν_hat r u).card : ℝ) ∧
      ((conformalStoppingWords g V ν_hat r u).card : ℝ) ≤
        (c ^ r * L) ^ (3 * (k_r / (r + k_r))) /
          ((c ^ r * L)⁻¹ * minConformalSingletonWeight g V ν_hat r * u) ^ (k_r / (r + k_r)) := by
  set t₀ := k_r / (r + k_r); have ht₀ : 0 < t₀ := div_pos hk (by linarith)
  set Λ := conformalStoppingWords g V ν_hat r u
  have hΛ := isFiniteMaxAntichain_conformalStoppingWords hg hν hr hu.1
  have hsum := sum_conformalCylinderWeight_rpow_antichain_at_root hg hν hc hbdp hr hk.le hroot hΛ
  have hcL : 0 < c ^ r * L := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) r) hν.L_pos
  have hαu : 0 < (c ^ r * L)⁻¹ * minConformalSingletonWeight g V ν_hat r * u :=
    mul_pos (mul_pos (inv_pos.mpr hcL) (minConformalSingletonWeight_pos hg hν r)) hu.1
  refine ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hu.1 t₀)).mpr ?_,
    (le_div_iff₀ (Real.rpow_pos_of_pos hαu t₀)).mpr ?_⟩
  · have hle : ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ t₀ ≤ ∑ _τ ∈ Λ, u ^ t₀ :=
      Finset.sum_le_sum fun τ hτ ↦ Real.rpow_le_rpow (conformalCylinderWeight_nonneg g V hν r τ)
        (conformalCylinderWeight_conformalStoppingWords_bounds hg hν hc hbdp hr hu hτ).2 ht₀.le
    rw [Finset.sum_const, nsmul_eq_mul] at hle; exact hsum.1.trans hle
  · have hle : ∑ _τ ∈ Λ, ((c ^ r * L)⁻¹ * minConformalSingletonWeight g V ν_hat r * u) ^ t₀ ≤
        ∑ τ ∈ Λ, (conformalCylinderWeight g V ν_hat r τ) ^ t₀ :=
      Finset.sum_le_sum fun τ hτ ↦ Real.rpow_le_rpow hαu.le
        (conformalCylinderWeight_conformalStoppingWords_bounds hg hν hc hbdp hr hu hτ).1 ht₀.le
    rw [Finset.sum_const, nsmul_eq_mul] at hle; exact hle.trans hsum.2

omit [MeasurableSpace κ] in
private theorem exists_common_prefix_of_wordsIncomparable {τ₁ τ₂ : Word κ}
    (h : WordsIncomparable τ₁ τ₂) :
    ∃ (u v₁ v₂ : Word κ) (i j : κ), i ≠ j ∧ τ₁ = u ++ (i :: v₁) ∧ τ₂ = u ++ (j :: v₂) := by
  rw [wordsIncomparable_iff] at h
  induction τ₁ generalizing τ₂ with
  | nil => exact (h.1 List.nil_prefix).elim
  | cons i w₁ ih =>
    cases τ₂ with
    | nil => exact (h.2 List.nil_prefix).elim
    | cons j w₂ =>
      by_cases hij : i = j
      · subst hij
        obtain ⟨u, v₁, v₂, i', j', hij', h₁, h₂⟩ :=
          ih ⟨fun hp ↦ h.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
            fun hp ↦ h.2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)⟩
        exact ⟨i :: u, v₁, v₂, i', j', hij', by simp [h₁], by simp [h₂]⟩
      · exact ⟨[], w₁, w₂, i, j, hij, rfl, rfl⟩

omit [MeasurableSpace κ] in
/-- Under the Strong Separation Condition on `hg.limitSet`, the preimage of a limit-set cylinder
under `hg.codingMap` equals the symbolic cylinder `PiNat.wordCylinder τ`. -/
theorem preimage_wordMap_image_eq_wordCylinder (hg : IsConformalIFS g S V)
    (hssc : SatisfiesSSC g hg.limitSet) (τ : Word κ) :
    hg.codingMap ⁻¹' (wordMap g τ '' hg.limitSet) = PiNat.wordCylinder τ := by
  ext σ; rw [mem_preimage, mem_wordCylinder_iff_seqRestrict_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hlen : (seqRestrict σ τ.length).length = τ.length := length_seqRestrict σ τ.length
    have hinc : WordsIncomparable (seqRestrict σ τ.length) τ :=
      wordsIncomparable_iff.mpr ⟨fun hp ↦ hne (hp.eq_of_length_le hlen.ge),
        fun hp ↦ hne (hp.eq_of_length_le hlen.le).symm⟩
    obtain ⟨p, v₁, v₂, i, j, hij, hu₁, hu₂⟩ := exists_common_prefix_of_wordsIncomparable hinc
    have hmem₁ : hg.codingMap σ ∈ wordMap g (seqRestrict σ τ.length) '' hg.limitSet := by
      refine ⟨hg.codingMap (seqShift^[τ.length] σ), mem_range_self _, ?_⟩
      rw [← hg.codingMap_seqAppendWord, seqAppendWord_seqRestrict_seqShift]
    rw [hu₁] at hmem₁; rw [hu₂] at h
    rcases hmem₁ with ⟨z₁, hz₁, hz₁_eq⟩; rcases h with ⟨z₂, hz₂, hz₂_eq⟩
    simp only [wordMap_append, wordMap_cons, Function.comp_apply] at hz₁_eq hz₂_eq
    have ha_mem : g i (wordMap g v₁ z₁) ∈ g i '' hg.limitSet :=
      ⟨wordMap g v₁ z₁, hg.image_wordMap_limitSet_subset v₁ ⟨z₁, hz₁, rfl⟩, rfl⟩
    have hb_mem : g j (wordMap g v₂ z₂) ∈ g j '' hg.limitSet :=
      ⟨wordMap g v₂ z₂, hg.image_wordMap_limitSet_subset v₂ ⟨z₂, hz₂, rfl⟩, rfl⟩
    have ha_V : g i (wordMap g v₁ z₁) ∈ V := hg.X_subset_V (hg.limitSet_subset_X
      (by rw [hg.limitSet_eq_iUnion]; exact mem_iUnion.mpr ⟨i, ha_mem⟩))
    have hb_V : g j (wordMap g v₂ z₂) ∈ V := hg.X_subset_V (hg.limitSet_subset_X
      (by rw [hg.limitSet_eq_iUnion]; exact mem_iUnion.mpr ⟨j, hb_mem⟩))
    have hab := hg.wordMap_injOn_V p ha_V hb_V (hz₁_eq.trans hz₂_eq.symm)
    exact Set.disjoint_left.mp (hssc.pairwise_disjoint hij) ha_mem (hab ▸ hb_mem)
  · refine ⟨hg.codingMap (seqShift^[τ.length] σ), mem_range_self _, ?_⟩
    conv_rhs => rw [← seqAppendWord_seqRestrict_seqShift σ τ.length, hg.codingMap_seqAppendWord, h]

private theorem quantizationDistortion_map_codingMap_eq [Finite κ] [MeasurableSingletonClass κ]
    (hg : IsConformalIFS g S V) (ν_hat : Measure (ℕ → κ)) {r : ℝ} (hr : 0 < r) (A : Set E) :
    quantizationDistortion (ν_hat.map hg.codingMap) r A =
      ∫ ω, (Metric.infDist (hg.codingMap ω) A) ^ r ∂ν_hat := by
  rw [quantizationDistortion_def]
  have hf_cont : Continuous fun x : E ↦ (Metric.infDist x A) ^ r :=
    (Metric.continuous_infDist_pt (s := A)).rpow_const fun _ ↦ Or.inr hr.le
  exact integral_map (measurable_codingMap_of_isConformalIFS hg).aemeasurable
    hf_cont.aestronglyMeasurable

private theorem integrable_infDist_rpow_codingMap [Finite κ] [MeasurableSingletonClass κ]
    (hg : IsConformalIFS g S V) (ν_hat : Measure (ℕ → κ)) [IsProbabilityMeasure ν_hat]
    {r : ℝ} (hr : 0 < r) {A : Set E} (hA : A.Nonempty) :
    Integrable (fun ω : ℕ → κ ↦ (Metric.infDist (hg.codingMap ω) A) ^ r) ν_hat := by
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨x₀, hx₀⟩ := hg.nonempty_X
  have hmeas : Measurable fun ω : ℕ → κ ↦ (Metric.infDist (hg.codingMap ω) A) ^ r :=
    ((Metric.continuous_infDist_pt (s := A)).rpow_const fun _ ↦ Or.inr hr.le).measurable.comp
      (measurable_codingMap_of_isConformalIFS hg)
  refine (integrable_const ((Metric.diam S + dist x₀ a₀) ^ r)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg r)]
  exact Real.rpow_le_rpow Metric.infDist_nonneg ((Metric.infDist_le_dist_of_mem ha₀).trans
    ((dist_triangle (hg.codingMap ω) x₀ a₀).trans (add_le_add_left (Metric.dist_le_diam_of_mem
      hg.isCompact_X.isBounded (hg.codingMap_mem_X ω) hx₀) (dist x₀ a₀)))) hr.le

private theorem integrable_sum_wordCylinder_indicator [MeasurableSingletonClass κ]
    (ν_hat : Measure (ℕ → κ)) [IsProbabilityMeasure ν_hat] (Γ : Finset (Word κ))
    (Φ : Word κ → ℝ) :
    Integrable (fun ω ↦ ∑ τ ∈ Γ, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω) ν_hat := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ τ ∈ insert a s, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω) =
      fun ω ↦ (PiNat.wordCylinder a).indicator (fun _ ↦ Φ a) ω +
        ∑ τ ∈ s, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ((integrable_const (Φ a)).indicator (PiNat.measurableSet_wordCylinder a)).add ih

private theorem integral_sum_wordCylinder_indicator [MeasurableSingletonClass κ]
    (ν_hat : Measure (ℕ → κ)) [IsProbabilityMeasure ν_hat] (Γ : Finset (Word κ))
    (Φ : Word κ → ℝ) :
    (∫ ω, (∑ τ ∈ Γ, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω) ∂ν_hat) =
      ∑ τ ∈ Γ, Φ τ * (ν_hat (PiNat.wordCylinder τ)).toReal := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ τ ∈ insert a s, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω) =
      fun ω ↦ (PiNat.wordCylinder a).indicator (fun _ ↦ Φ a) ω +
        ∑ τ ∈ s, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω from
      funext fun _ ↦ Finset.sum_insert ha,
      integral_add ((integrable_const (Φ a)).indicator (PiNat.measurableSet_wordCylinder a))
        (integrable_sum_wordCylinder_indicator ν_hat s Φ), ih, Finset.sum_insert ha,
      integral_indicator_const (Φ a) (PiNat.measurableSet_wordCylinder a),
      measureReal_def, smul_eq_mul, mul_comm (Φ a)]

private theorem quantizationError_map_codingMap_le_of_antichain
    [Finite κ] [Nonempty κ] [MeasurableSingletonClass κ]
    (hg : IsConformalIFS g S V) (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {D₁ : ℝ} (hD₁ : 1 ≤ D₁)
    (hdiam : ∀ w : Word κ, diam (wordMap g w '' S) ≤ D₁ * derivSupNorm g V w)
    {r : ℝ} (hr : 0 < r) {Λ : Finset (Word κ)} (hΛ : IsFiniteMaxAntichain Λ)
    {n : ℕ} (hcard : Λ.card ≤ n) :
    quantizationError (ν_hat.map hg.codingMap) r n ≤
      D₁ ^ r * ∑ τ ∈ Λ, conformalCylinderWeight g V ν_hat r τ := by
  classical
  have := hν.isProbabilityMeasure; obtain ⟨x₀, hx₀⟩ := hg.nonempty_X
  let A : Finset E := Λ.image (fun τ ↦ wordMap g τ x₀)
  have hA_ne : A.Nonempty := hΛ.nonempty.image _
  refine (quantizationError_le_of_finset (ν_hat.map hg.codingMap) r hA_ne
    (Finset.card_image_le.trans hcard)).trans ?_
  rw [quantizationDistortion_map_codingMap_eq hg ν_hat hr (A : Set E)]
  let Φ : Word κ → ℝ := fun τ ↦ D₁ ^ r * (derivSupNorm g V τ) ^ r
  have hD₁_nn : 0 ≤ D₁ := zero_le_one.trans hD₁
  have hΦ_nn : ∀ τ', 0 ≤ Φ τ' := fun τ' ↦ mul_nonneg (Real.rpow_nonneg hD₁_nn r)
    (Real.rpow_nonneg (derivSupNorm_nonneg g V τ') r)
  have hle : (∫ ω, (Metric.infDist (hg.codingMap ω) (A : Set E)) ^ r ∂ν_hat) ≤
      ∫ ω, (∑ τ ∈ Λ, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω) ∂ν_hat := by
    refine integral_mono (integrable_infDist_rpow_codingMap hg ν_hat hr
      (Finset.coe_nonempty.mpr hA_ne)) (integrable_sum_wordCylinder_indicator ν_hat Λ Φ) fun ω ↦ ?_
    obtain ⟨τ, hτ, hpref⟩ := hΛ.exists_prefix ω
    have hω_cyl : ω ∈ PiNat.wordCylinder τ := (mem_wordCylinder_iff_seqRestrict_eq τ ω).mpr hpref
    have haA : wordMap g τ x₀ ∈ (A : Set E) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hτ)
    have hdist : Metric.infDist (hg.codingMap ω) (A : Set E) ≤ D₁ * derivSupNorm g V τ :=
      (Metric.infDist_le_dist_of_mem haA).trans ((Metric.dist_le_diam_of_mem
        (hg.isCompact_wordMap_image_X τ).isBounded
        (hpref ▸ hg.codingMap_mem_wordMap_image ω τ.length) ⟨x₀, hx₀, rfl⟩).trans (hdiam τ))
    have hpt : (Metric.infDist (hg.codingMap ω) (A : Set E)) ^ r ≤ Φ τ :=
      (Real.rpow_le_rpow Metric.infDist_nonneg hdist hr.le).trans_eq
        (Real.mul_rpow hD₁_nn (derivSupNorm_nonneg g V τ))
    exact (by rw [indicator_of_mem hω_cyl]; exact hpt : _ ≤ _).trans
      (Finset.single_le_sum (f := fun τ' ↦ (PiNat.wordCylinder τ').indicator (fun _ ↦ Φ τ') ω)
        (fun τ' _ ↦ indicator_nonneg (fun _ _ ↦ hΦ_nn τ') ω) hτ)
  refine hle.trans_eq ?_; rw [integral_sum_wordCylinder_indicator, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by dsimp [Φ]; rw [conformalCylinderWeight_apply]; ring

omit [MeasurableSpace κ] in
private theorem exists_derivSupNorm_ge_pow [Nontrivial E] [Finite κ] [Nonempty κ]
    (hg : IsConformalIFS g S V) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ w : Word κ, β ^ w.length ≤ derivSupNorm g V w := by
  have _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨K_bdp, hK_ge1, hbdp⟩ := hg.bdp; have hK_pos : 0 < K_bdp := zero_lt_one.trans_le hK_ge1
  obtain ⟨ξ, hξ, hξ_lt⟩ := hg.contraction_lt_one
  let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : κ ↦ derivSupNorm g V [j])
  have hd_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hg.derivSupNorm_pos [j]
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hd_lt1 : d_min < 1 := by
    have h1 : d_min ≤ derivSupNorm g V [j₀] := Finset.inf'_le _ (Finset.mem_univ j₀)
    have h2 : derivSupNorm g V [j₀] ≤ ξ ^ ([j₀] : Word κ).length :=
      hg.derivSupNorm_le_pow hξ.1.le (fun j y hy ↦ (hξ_lt j y hy).le) [j₀]
    simp only [List.length_singleton, pow_one] at h2; exact (h1.trans h2).trans_lt hξ.2
  refine ⟨K_bdp⁻¹ * d_min, mul_pos (inv_pos.mpr hK_pos) hd_pos,
    (mul_le_of_le_one_left hd_pos.le (inv_le_one_of_one_le₀ hK_ge1)).trans_lt hd_lt1, fun w ↦ ?_⟩
  induction w with
  | nil => rw [List.length_nil, pow_zero, derivSupNorm_nil g hg.nonempty_V]
  | cons j v ih =>
    rw [List.length_cons, pow_succ]
    have hj : K_bdp⁻¹ * d_min ≤ K_bdp⁻¹ * derivSupNorm g V [j] :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) (inv_nonneg.mpr hK_pos.le)
    calc
      (K_bdp⁻¹ * d_min) ^ v.length * (K_bdp⁻¹ * d_min)
        ≤ derivSupNorm g V v * (K_bdp⁻¹ * derivSupNorm g V [j]) :=
          mul_le_mul ih hj (by positivity) (derivSupNorm_nonneg g V v)
      _ = K_bdp⁻¹ * derivSupNorm g V [j] * derivSupNorm g V v := by ring
      _ ≤ derivSupNorm g V ([j] ++ v) := hg.le_derivSupNorm_append hK_pos hbdp [j] v

private theorem le_quantizationError_map_codingMap_of_osc [Nontrivial E] [Finite κ] [Nonempty κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L)
    {D₁ : ℝ} (hD₁ : 1 ≤ D₁)
    (hdiam : ∀ w : Word κ, D₁⁻¹ * derivSupNorm g V w ≤ diam (wordMap g w '' S) ∧
      diam (wordMap g w '' S) ≤ D₁ * derivSupNorm g V w)
    {M_ov : ℕ}
    (h_ov : ∀ (z : E) {ρ : ℝ}, 0 < ρ → ∀ s : Finset (Word κ),
      ((s : Set (Word κ)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u) →
      (∀ w ∈ s, (ball z ρ ∩ (wordMap g w '' S)).Nonempty ∧ ρ / 2 ≤ diam (wordMap g w '' S)) →
      s.card ≤ M_ov)
    {r w_min d_lo : ℝ} (hr : 0 < r) (hw_min : 0 ≤ w_min) (hd_lo : 0 < d_lo)
    {Λ : Finset (Word κ)} (hΛ : IsFiniteMaxAntichain Λ)
    (hlow_w : ∀ τ ∈ Λ, w_min ≤ conformalCylinderWeight g V ν_hat r τ)
    (hband_d : ∀ τ ∈ Λ, d_lo ≤ diam (wordMap g τ '' S) ∧ diam (wordMap g τ '' S) ≤ D₁)
    {n : ℕ} (hn : 1 ≤ n) :
    (D₁⁻¹) ^ r *
        ((Λ.card : ℝ) - (n : ℝ) * (M_ov : ℝ) *
          ((Finset.Icc ⌊Real.log d_lo / Real.log 2⌋ ⌊Real.log D₁ / Real.log 2⌋).card : ℝ)) *
        w_min ≤
      quantizationError (ν_hat.map hg.codingMap) r n := by
  classical
  have := hν.isProbabilityMeasure; have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le hD₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Kset : Finset ℤ := Finset.Icc ⌊Real.log d_lo / Real.log 2⌋ ⌊Real.log D₁ / Real.log 2⌋
  rw [le_quantizationError_iff hn]; intro A hA hA_card
  let S_hit : E → ℤ → Finset (Word κ) := fun a k ↦
    Λ.filter fun τ ↦ (2 : ℝ) ^ k ≤ diam (wordMap g τ '' S) ∧
      diam (wordMap g τ '' S) ≤ (2 : ℝ) ^ (k + 1) ∧
      (ball a ((2 : ℝ) ^ (k + 1)) ∩ (wordMap g τ '' S)).Nonempty
  have hS_hit_card : ∀ a ∈ A, ∀ k ∈ Kset, (S_hit a k).card ≤ M_ov := fun a _ k _ ↦ by
    refine h_ov a (zpow_pos zero_lt_two (k + 1)) (S_hit a k)
      (fun u hu v hv huv ↦ wordsIncomparable_iff.mp (hΛ.incomparable
        (Finset.mem_of_mem_filter u hu) (Finset.mem_of_mem_filter v hv) huv)) fun w hw ↦ ?_
    obtain ⟨_, hd_ge, _, hinter⟩ := Finset.mem_filter.mp hw
    refine ⟨hinter, ?_⟩; rwa [zpow_add_one₀ two_ne_zero, mul_div_cancel_right₀ _ two_ne_zero]
  let Γ_hit : Finset (Word κ) := (A ×ˢ Kset).biUnion fun p ↦ S_hit p.1 p.2
  have hΓ_hit_sub : Γ_hit ⊆ Λ := fun τ hτ ↦ by
    obtain ⟨p, _, hpτ⟩ := Finset.mem_biUnion.mp hτ; exact Finset.mem_of_mem_filter τ hpτ
  have hΓ_hit_card : Γ_hit.card ≤ n * M_ov * Kset.card :=
    calc
      Γ_hit.card ≤ ∑ p ∈ A ×ˢ Kset, (S_hit p.1 p.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ A ×ˢ Kset, M_ov := Finset.sum_le_sum fun p hp ↦
          hS_hit_card p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      _ = A.card * Kset.card * M_ov := by rw [Finset.sum_const, smul_eq_mul, Finset.card_product]
      _ ≤ n * Kset.card * M_ov := Nat.mul_le_mul_right M_ov (Nat.mul_le_mul_right _ hA_card)
      _ = n * M_ov * Kset.card := by ring
  let Γ : Finset (Word κ) := Λ \ Γ_hit
  have hcard_Γ : (Λ.card : ℝ) - (n : ℝ) * (M_ov : ℝ) * (Kset.card : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : (Γ.card : ℝ) + (Γ_hit.card : ℝ) = (Λ.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hΓ_hit_sub
    have h2 : (Γ_hit.card : ℝ) ≤ (n : ℝ) * (M_ov : ℝ) * (Kset.card : ℝ) := by
      exact_mod_cast hΓ_hit_card
    linarith
  have hΓ_dist : ∀ τ ∈ Γ, ∀ a ∈ A, ∀ x ∈ wordMap g τ '' S,
      D₁⁻¹ * derivSupNorm g V τ ≤ dist x a := by
    intro τ hτ a ha x hx
    have hτΛ : τ ∈ Λ := (Finset.mem_sdiff.mp hτ).1
    have hτnot : τ ∉ Γ_hit := (Finset.mem_sdiff.mp hτ).2
    have hbd := hband_d τ hτΛ; set d := diam (wordMap g τ '' S)
    have hd_pos : 0 < d := hd_lo.trans_le hbd.1; let k : ℤ := ⌊Real.log d / Real.log 2⌋
    have hk_mem : k ∈ Kset := Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hd_lo hbd.1) hlog2.le),
        Int.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hd_pos hbd.2) hlog2.le)⟩
    have hk_bds := zpow_two_floor_log_bounds hd_pos
    have hnot_hit : τ ∉ S_hit a k := fun hmem ↦
      hτnot (Finset.mem_biUnion.mpr ⟨(a, k), Finset.mem_product.mpr ⟨ha, hk_mem⟩, hmem⟩)
    have hnot_inter : ¬ (ball a ((2 : ℝ) ^ (k + 1)) ∩ (wordMap g τ '' S)).Nonempty := fun hinter ↦
      hnot_hit (Finset.mem_filter.mpr ⟨hτΛ, hk_bds.1, hk_bds.2, hinter⟩)
    have hge_2k : (2 : ℝ) ^ (k + 1) ≤ dist x a :=
      not_lt.mp (mem_ball.not.mp fun hxB ↦ hnot_inter ⟨x, hxB, hx⟩)
    exact ((hdiam τ).1.trans hk_bds.2).trans hge_2k
  rw [quantizationDistortion_map_codingMap_eq hg ν_hat hr (A : Set E)]
  let Φ : Word κ → ℝ := fun τ ↦ (D₁⁻¹) ^ r * (derivSupNorm g V τ) ^ r
  have hge : (∫ ω, (∑ τ ∈ Γ, (PiNat.wordCylinder τ).indicator (fun _ ↦ Φ τ) ω) ∂ν_hat) ≤
      ∫ ω, (Metric.infDist (hg.codingMap ω) (A : Set E)) ^ r ∂ν_hat := by
    refine integral_mono (integrable_sum_wordCylinder_indicator ν_hat Γ Φ)
      (integrable_infDist_rpow_codingMap hg ν_hat hr (Finset.coe_nonempty.mpr hA)) fun ω ↦ ?_
    by_cases hex : ∃ τ ∈ Γ, ω ∈ PiNat.wordCylinder τ
    · obtain ⟨τ, hτ, hωτ⟩ := hex; rw [Finset.sum_eq_single τ]
      · rw [indicator_of_mem hωτ]
        have hπ_mem : hg.codingMap ω ∈ wordMap g τ '' S :=
          (mem_wordCylinder_iff_seqRestrict_eq τ ω).mp hωτ ▸
            hg.codingMap_mem_wordMap_image ω τ.length
        have hinf : D₁⁻¹ * derivSupNorm g V τ ≤ Metric.infDist (hg.codingMap ω) (A : Set E) :=
          (Metric.le_infDist (Finset.coe_nonempty.mpr hA)).mpr fun a ha ↦
            hΓ_dist τ hτ a ha (hg.codingMap ω) hπ_mem
        exact (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hD₁_pos.le)
          (derivSupNorm_nonneg g V τ)) hinf hr.le).trans_eq'
          (Real.mul_rpow (inv_nonneg.mpr hD₁_pos.le) (derivSupNorm_nonneg g V τ))
      · intro τ' hτ' hne
        have hinc := wordsIncomparable_iff.mp (hΛ.incomparable
          (Finset.mem_sdiff.mp hτ).1 (Finset.mem_sdiff.mp hτ').1 hne.symm)
        exact indicator_of_notMem (Set.disjoint_left.mp
          (PiNat.disjoint_wordCylinder_iff.mpr (by tauto)) hωτ) _
      · intro hnot; exact (hnot hτ).elim
    · simp only [not_exists, not_and] at hex
      rw [Finset.sum_eq_zero fun τ hτ ↦ indicator_of_notMem (hex τ hτ) _]
      exact Real.rpow_nonneg Metric.infDist_nonneg r
  refine le_trans ?_ hge
  rw [integral_sum_wordCylinder_indicator,
    show ∑ τ ∈ Γ, Φ τ * (ν_hat (PiNat.wordCylinder τ)).toReal =
      (D₁⁻¹) ^ r * ∑ τ ∈ Γ, conformalCylinderWeight g V ν_hat r τ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by
        dsimp [Φ]; rw [conformalCylinderWeight_apply]; ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((mul_le_mul_of_nonneg_right hcard_Γ hw_min).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])).trans
    (Finset.sum_le_sum fun τ hτ ↦ hlow_w τ (Finset.mem_sdiff.mp hτ).1)

/-- Asymptotic two-sided bounds on $V_{n,r}(\nu)$ for the self-conformal measure
$\nu = \hat{\nu} \circ \pi^{-1}$ at $k_r = \mathrm{conformalDimRoot}\ g\ V\ \hat{\nu}\ r$
under the Open Set Condition alone (no Strong Separation Condition required). -/
theorem lemma2_3_eventually_quantizationError_bounds [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop,
      C₁ * ((n : ℝ) * Real.log (n : ℝ)) ^ (-(r / conformalDimRoot g V ν_hat r)) ≤
          quantizationError (ν_hat.map hg.codingMap) r n ∧
        quantizationError (ν_hat.map hg.codingMap) r n ≤
          C₂ * (n : ℝ) ^ (-(r / conformalDimRoot g V ν_hat r)) := by
  obtain ⟨K_bdp, hK_ge1, hbdp⟩ := hg.bdp
  obtain ⟨D₁, hD₁_ge1, hdiamX⟩ := hg.exists_diam_image_X_bounds
  obtain ⟨M_ov, hM_ov_ge1, h_ov⟩ := hg.exists_bounded_overlap
  obtain ⟨θ, hθ0, hθ1, hdec⟩ := exists_conformalCylinderWeight_exp_decay hg hν hr
  obtain ⟨β, hβ0, hβ1, hβ_le⟩ := exists_derivSupNorm_ge_pow hg
  obtain ⟨ξ, hξ, hξ_lt⟩ := hg.contraction_lt_one
  set k_r := conformalDimRoot g V ν_hat r; have hk : 0 < k_r := conformalDimRoot_pos hg hν hr
  have hroot := conformalPressure_conformalDimRoot hg hν hr
  set t₀ := k_r / (r + k_r); have ht₀ : 0 < t₀ := div_pos hk (by linarith)
  have ht₀_inv : -t₀⁻¹ * t₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ ht₀.ne']
  have hcL_pos : 0 < K_bdp ^ r * L :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hK_ge1) r) hν.L_pos
  have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le hD₁_ge1
  have hM_ov_pos : (0 : ℝ) < (M_ov : ℝ) := Nat.cast_pos.mpr hM_ov_ge1
  set α := (K_bdp ^ r * L)⁻¹ * minConformalSingletonWeight g V ν_hat r
  have hα_pos : 0 < α := mul_pos (inv_pos.mpr hcL_pos) (minConformalSingletonWeight_pos hg hν r)
  have hα_lt1 : α < 1 := by
    have h1 : 1 ≤ K_bdp ^ r * L :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK_ge1 hr.le) hν.one_le_L
    exact (mul_le_of_le_one_left (minConformalSingletonWeight_pos hg hν r).le
      (inv_le_one_of_one_le₀ h1)).trans_lt (minConformalSingletonWeight_lt_one hg hν hr)
  set p := Real.log β / Real.log θ
  have hp_pos : 0 < p := div_pos_of_neg_of_neg (Real.log_neg hβ0 hβ1) (Real.log_neg hθ0 hθ1)
  have hθp : θ ^ p = β := by
    rw [Real.rpow_def_of_pos hθ0, show Real.log θ * p = Real.log β by
      dsimp [p]; exact mul_div_cancel₀ _ (Real.log_neg hθ0 hθ1).ne, Real.exp_log hβ0]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₀ := (2 * Real.log D₁ - p * Real.log α) / Real.log 2 + 2
  set C_band := p / Real.log 2; have hC_band : 0 < C_band := div_pos hp_pos hlog2
  set C_lin := 1 + C_band * (1 + 2 * t₀⁻¹); have hC_lin : 0 < C_lin := by positivity
  set B₀ := (K_bdp ^ r * L) ^ (-(3 * t₀)); have hB₀ : 0 < B₀ := Real.rpow_pos_of_pos hcL_pos _
  set B_low := (B₀ / (2 * (M_ov : ℝ) * C_lin)) ^ t₀⁻¹
  have hB_low : 0 < B_low := Real.rpow_pos_of_pos (by positivity) _
  set B_up := (K_bdp ^ r * L) ^ 3 / α; have hB_up : 0 < B_up := by positivity
  refine ⟨(D₁⁻¹) ^ r * ((M_ov : ℝ) * C_lin) * (α * B_low), D₁ ^ r * B_up,
    by positivity, by positivity, ?_⟩
  have ht_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_nlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ ht_log
  have h_ev_up : ∀ᶠ n : ℕ in atTop, B_up * (n : ℝ) ^ (-t₀⁻¹) ≤ 1 := by
    have ht : Tendsto (fun n : ℕ ↦ B_up * (n : ℝ) ^ (-t₀⁻¹)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (inv_pos.mpr ht₀)).comp tendsto_natCast_atTop_atTop)
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  have h_ev_low : ∀ᶠ n : ℕ in atTop,
      B_low * ((n : ℝ) * Real.log (n : ℝ)) ^ (-t₀⁻¹) ≤ 1 := by
    have ht : Tendsto (fun n : ℕ ↦ B_low * ((n : ℝ) * Real.log (n : ℝ)) ^ (-t₀⁻¹))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (inv_pos.mpr ht₀)).comp ht_nlog)
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 3, h_ev_up, h_ev_low,
    ht_log.eventually_ge_atTop (-Real.log B_low),
    ht_log.eventually_ge_atTop C₀] with n hn3 hup1 hlow1 hlogB hlogC₀
  have hn1 : 1 ≤ n := by omega
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hnlog_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
  have hexp_id : (1 : ℝ) + (-t₀⁻¹) = -(r / k_r) := by
    dsimp [t₀]; have := hr.ne'; have := hk.ne'; field_simp; ring
  constructor
  · set u₁ := B_low * ((n : ℝ) * Real.log (n : ℝ)) ^ (-t₀⁻¹)
    have hu₁_pos : 0 < u₁ := mul_pos hB_low (Real.rpow_pos_of_pos hnlog_pos _)
    have hu₁_mem : u₁ ∈ Ioc (0 : ℝ) 1 := ⟨hu₁_pos, hlow1⟩
    set Λ₁ := conformalStoppingWords g V ν_hat r u₁
    have hΛ₁ := isFiniteMaxAntichain_conformalStoppingWords hg hν hr hu₁_pos
    set d_lo := D₁⁻¹ * (α * u₁) ^ p
    have hd_lo_pos : 0 < d_lo :=
      mul_pos (inv_pos.mpr hD₁_pos) (Real.rpow_pos_of_pos (by positivity) p)
    have hαu₁_le1 : α * u₁ ≤ 1 :=
      (mul_le_of_le_one_left hu₁_pos.le hα_lt1.le).trans hlow1
    have hd_lo_le : d_lo ≤ D₁ :=
      (mul_le_of_le_one_right (inv_nonneg.mpr hD₁_pos.le)
        (Real.rpow_le_one (by positivity) hαu₁_le1 hp_pos.le)).trans
        ((inv_le_one_of_one_le₀ hD₁_ge1).trans hD₁_ge1)
    have hband_d : ∀ τ ∈ Λ₁, d_lo ≤ diam (wordMap g τ '' S) ∧ diam (wordMap g τ '' S) ≤ D₁ := by
      intro τ hτ
      have hαu_le_θ : α * u₁ ≤ θ ^ τ.length :=
        (conformalCylinderWeight_conformalStoppingWords_bounds hg hν hK_ge1 hbdp hr
          hu₁_mem hτ).1.trans (hdec τ)
      have hpow_p : (α * u₁) ^ p ≤ β ^ τ.length := by
        have h1 := Real.rpow_le_rpow (by positivity) hαu_le_θ hp_pos.le
        rwa [← Real.rpow_natCast θ τ.length, ← Real.rpow_mul hθ0.le,
          mul_comm (τ.length : ℝ) p, Real.rpow_mul hθ0.le, hθp, Real.rpow_natCast] at h1
      have hsn_le1 : derivSupNorm g V τ ≤ 1 :=
        (hg.derivSupNorm_le_pow hξ.1.le (fun j y hy ↦ (hξ_lt j y hy).le) τ).trans
          (pow_le_one₀ hξ.1.le hξ.2.le)
      exact ⟨(mul_le_mul_of_nonneg_left (hpow_p.trans (hβ_le τ))
          (inv_nonneg.mpr hD₁_pos.le)).trans (hdiamX τ).1,
        (hdiamX τ).2.trans ((mul_le_mul_of_nonneg_left hsn_le1 hD₁_pos.le).trans_eq (mul_one _))⟩
    have hIcc_le :
        ((Finset.Icc ⌊Real.log d_lo / Real.log 2⌋ ⌊Real.log D₁ / Real.log 2⌋).card : ℝ) ≤
          C_lin * Real.log (n : ℝ) := by
      have hlog_dlo : Real.log d_lo = -Real.log D₁ + p * (Real.log α + Real.log u₁) := by
        dsimp [d_lo]
        rw [Real.log_mul (inv_pos.mpr hD₁_pos).ne' (Real.rpow_pos_of_pos (by positivity) p).ne',
          Real.log_inv, Real.log_rpow (by positivity), Real.log_mul hα_pos.ne' hu₁_pos.ne']
      have hcard_C :
          ((Finset.Icc ⌊Real.log d_lo / Real.log 2⌋ ⌊Real.log D₁ / Real.log 2⌋).card : ℝ) ≤
            C₀ + C_band * (-Real.log u₁) :=
        (card_Icc_floor_log_le hd_lo_pos hd_lo_le).trans_eq <| by
          rw [hlog_dlo]; dsimp [C₀, C_band]; field_simp [hlog2.ne']; ring
      have hlogu₁ : Real.log u₁ =
          Real.log B_low + (-t₀⁻¹) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
        dsimp [u₁]
        rw [Real.log_mul hB_low.ne' (Real.rpow_pos_of_pos hnlog_pos _).ne',
          Real.log_rpow hnlog_pos, Real.log_mul hn_pos.ne' hlogn_pos.ne']
      have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hlogn_pos).trans (by linarith)
      have hmul_t : t₀⁻¹ * Real.log (Real.log (n : ℝ)) ≤ t₀⁻¹ * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hloglog (inv_nonneg.mpr ht₀.le)
      have hneg_logu₁ : -Real.log u₁ ≤ (1 + 2 * t₀⁻¹) * Real.log (n : ℝ) := by
        rw [hlogu₁]; linarith
      have hband_mul := mul_le_mul_of_nonneg_left hneg_logu₁ hC_band.le
      have hlin_eq : Real.log (n : ℝ) + C_band * ((1 + 2 * t₀⁻¹) * Real.log (n : ℝ)) =
          C_lin * Real.log (n : ℝ) := by dsimp [C_lin]; ring
      linarith
    have hΛ₁_card : 2 * (M_ov : ℝ) * C_lin * ((n : ℝ) * Real.log (n : ℝ)) ≤ (Λ₁.card : ℝ) := by
      have hc := (card_conformalStoppingWords_bounds hg hν hK_ge1 hbdp hr hk hroot hu₁_mem).1
      have hu₁_t₀ : u₁ ^ t₀ = B₀ / (2 * (M_ov : ℝ) * C_lin * ((n : ℝ) * Real.log (n : ℝ))) := by
        dsimp [u₁, B_low]
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), inv_mul_cancel₀ ht₀.ne', Real.rpow_one,
          ← Real.rpow_mul hnlog_pos.le, ht₀_inv, Real.rpow_neg_one, ← div_eq_mul_inv, div_div]
      rw [hu₁_t₀, div_div_eq_mul_div, mul_div_cancel_left₀ _ hB₀.ne'] at hc; exact hc
    have hosc := le_quantizationError_map_codingMap_of_osc hg hν hD₁_ge1 hdiamX h_ov hr
      (mul_pos hα_pos hu₁_pos).le hd_lo_pos hΛ₁
      (fun τ hτ ↦
        (conformalCylinderWeight_conformalStoppingWords_bounds hg hν hK_ge1 hbdp hr hu₁_mem hτ).1)
      hband_d hn1
    have hmul_le : (n : ℝ) * (M_ov : ℝ) *
        ((Finset.Icc ⌊Real.log d_lo / Real.log 2⌋ ⌊Real.log D₁ / Real.log 2⌋).card : ℝ) ≤
        (M_ov : ℝ) * C_lin * ((n : ℝ) * Real.log (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hIcc_le (by positivity)).trans_eq (by ring)
    have hdiff_ge : (M_ov : ℝ) * C_lin * ((n : ℝ) * Real.log (n : ℝ)) ≤
        (Λ₁.card : ℝ) - (n : ℝ) * (M_ov : ℝ) *
          ((Finset.Icc ⌊Real.log d_lo / Real.log 2⌋ ⌊Real.log D₁ / Real.log 2⌋).card : ℝ) := by
      linarith
    have hexp_nlog : ((n : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) ^ (-t₀⁻¹) =
        ((n : ℝ) * Real.log (n : ℝ)) ^ (-(r / k_r)) := by
      rw [← hexp_id, Real.rpow_add hnlog_pos, Real.rpow_one]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff_ge (by positivity : 0 ≤ (D₁⁻¹) ^ r))
      (mul_pos hα_pos hu₁_pos).le
    exact ((by dsimp [u₁]; rw [← hexp_nlog]; ring : _ = _).trans_le hstep).trans hosc
  · set u₂ := B_up * (n : ℝ) ^ (-t₀⁻¹)
    have hu₂_pos : 0 < u₂ := mul_pos hB_up (Real.rpow_pos_of_pos hn_pos _)
    have hu₂_mem : u₂ ∈ Ioc (0 : ℝ) 1 := ⟨hu₂_pos, hup1⟩
    set Λ₂ := conformalStoppingWords g V ν_hat r u₂
    have hΛ₂ := isFiniteMaxAntichain_conformalStoppingWords hg hν hr hu₂_pos
    have hcard₂ : Λ₂.card ≤ n := by
      have hc := (card_conformalStoppingWords_bounds hg hν hK_ge1 hbdp hr hk hroot hu₂_mem).2
      have hαu₂ : α * u₂ = (K_bdp ^ r * L) ^ (3 : ℝ) * (n : ℝ) ^ (-t₀⁻¹) := by
        dsimp [u₂, B_up]; rw [← Real.rpow_natCast (K_bdp ^ r * L) 3]; norm_num
        field_simp [hα_pos.ne']
      have hu₂_t₀ : (α * u₂) ^ t₀ = (K_bdp ^ r * L) ^ (3 * t₀) / (n : ℝ) := by
        rw [hαu₂, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hcL_pos.le, ← Real.rpow_mul hn_pos.le,
          ht₀_inv, Real.rpow_neg_one, div_eq_mul_inv]
      rw [hu₂_t₀, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hcL_pos _).ne']
        at hc
      exact_mod_cast hc
    have hle := quantizationError_map_codingMap_le_of_antichain hg hν hD₁_ge1
      (fun w ↦ (hdiamX w).2) hr hΛ₂ hcard₂
    have hsum_le : ∑ τ ∈ Λ₂, conformalCylinderWeight g V ν_hat r τ ≤ (n : ℝ) * u₂ := by
      have h1 : ∑ τ ∈ Λ₂, conformalCylinderWeight g V ν_hat r τ ≤ ∑ _τ ∈ Λ₂, u₂ :=
        Finset.sum_le_sum fun τ hτ ↦
          (conformalCylinderWeight_conformalStoppingWords_bounds hg hν hK_ge1 hbdp hr hu₂_mem hτ).2
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard₂) hu₂_pos.le)
    have hexp_n : (n : ℝ) * (n : ℝ) ^ (-t₀⁻¹) = (n : ℝ) ^ (-(r / k_r)) := by
      rw [← hexp_id, Real.rpow_add hn_pos, Real.rpow_one]
    exact (hle.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans_eq
      (by dsimp [u₂]; rw [← hexp_n]; ring)

/-- For all sufficiently large $n$, the quantization error $V_{n,r}(\nu)$ of the self-conformal
measure $\nu = \hat{\nu} \circ \pi^{-1}$ lies strictly in $(0, 1)$. -/
theorem lemma2_3_eventually_quantizationError_pos_and_lt_one [Nontrivial E] [Finite κ]
    [Nontrivial κ] [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop,
      0 < quantizationError (ν_hat.map hg.codingMap) r n ∧
        quantizationError (ν_hat.map hg.codingMap) r n < 1 := by
  have _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨C₁, C₂, hC₁, _, hev⟩ := lemma2_3_eventually_quantizationError_bounds hg hν hr
  have hk : 0 < conformalDimRoot g V ν_hat r := conformalDimRoot_pos hg hν hr
  have ht_up : Tendsto (fun n : ℕ ↦ C₂ * (n : ℝ) ^ (-(r / conformalDimRoot g V ν_hat r)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (div_pos hr hk)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hev, ht_up.eventually (gt_mem_nhds zero_lt_one)]
    with n hn3 hbounds hlt1
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnlog_pos : 0 < (n : ℝ) * Real.log (n : ℝ) :=
    mul_pos (zero_lt_one.trans hn_gt1) (Real.log_pos hn_gt1)
  exact ⟨(mul_pos hC₁ (Real.rpow_pos_of_pos hnlog_pos _)).trans_le hbounds.1,
    hbounds.2.trans_lt hlt1⟩

/-- Lemma 2.3 (`\label{lemma1000}`, Equation (8) `\label{eq97}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:342–347`): For the self-conformal image measure $\nu =
\hat{\nu} \circ \pi^{-1}$ of a shift-invariant bounded distortion measure $\hat{\nu}$ under the
canonical coding map $\pi$ of a conformal IFS satisfying the Open Set Condition
(`Dynamics.IsConformalIFS`), the quantization dimension of order $r$ of $\nu$ exists and equals the
unique root $k_r = \mathrm{conformalDimRoot}\ g\ V\ \hat{\nu}\ r$ of $h(k_r / (r + k_r)) = 0$. -/
theorem lemma2_3_hasQuantizationDim [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    HasQuantizationDim (ν_hat.map hg.codingMap) r (conformalDimRoot g V ν_hat r) := by
  rw [hasQuantizationDim_iff_tendsto]
  set k_r := conformalDimRoot g V ν_hat r; have hk : 0 < k_r := conformalDimRoot_pos hg hν hr
  obtain ⟨C₁, C₂, hC₁, hC₂, hev⟩ := lemma2_3_eventually_quantizationError_bounds hg hν hr
  have ht_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_atTop : Tendsto (fun n : ℕ ↦ r * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hr ht_log
  have hloglog_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht_log
  have hinv_tend : Tendsto
      (fun n : ℕ ↦ -Real.log (quantizationError (ν_hat.map hg.codingMap) r n) /
        (r * Real.log (n : ℝ)))
      atTop (𝓝 (k_r⁻¹)) := by
    have ht_lo : Tendsto (fun n : ℕ ↦ k_r⁻¹ - Real.log C₂ / (r * Real.log (n : ℝ)))
        atTop (𝓝 (k_r⁻¹)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_atTop)
    have ht_hi : Tendsto
        (fun n : ℕ ↦ k_r⁻¹ + k_r⁻¹ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
          Real.log C₁ / (r * Real.log (n : ℝ)))
        atTop (𝓝 (k_r⁻¹)) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hloglog_div)).sub
        (tendsto_const_nhds.div_atTop hlog_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 3, hev] with n hn3 hbounds
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hV_pos : 0 < quantizationError (ν_hat.map hg.codingMap) r n :=
        (mul_pos hC₁ (Real.rpow_pos_of_pos (mul_pos hn_pos hlogn) _)).trans_le hbounds.1
      have hlogV := Real.log_le_log hV_pos hbounds.2
      rw [Real.log_mul hC₂.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos] at hlogV
      have hid : k_r⁻¹ - Real.log C₂ / (r * Real.log (n : ℝ)) =
          ((r / k_r) * Real.log (n : ℝ) - Real.log C₂) / (r * Real.log (n : ℝ)) := by
        have := hr.ne'; have := hk.ne'; have := hlogn.ne'; field_simp
      rw [hid, div_le_div_iff_of_pos_right (mul_pos hr hlogn)]; linarith
    · filter_upwards [eventually_ge_atTop 3, hev] with n hn3 hbounds
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hnlog_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn
      have hlogV := Real.log_le_log (mul_pos hC₁ (Real.rpow_pos_of_pos hnlog_pos _)) hbounds.1
      rw [Real.log_mul hC₁.ne' (Real.rpow_pos_of_pos hnlog_pos _).ne',
        Real.log_rpow hnlog_pos, Real.log_mul hn_pos.ne' hlogn.ne'] at hlogV
      have hid : k_r⁻¹ + k_r⁻¹ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
          Real.log C₁ / (r * Real.log (n : ℝ)) =
          ((r / k_r) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) - Real.log C₁) /
            (r * Real.log (n : ℝ)) := by
        have := hr.ne'; have := hk.ne'; have := hlogn.ne'; field_simp
      rw [hid, div_le_div_iff_of_pos_right (mul_pos hr hlogn)]; linarith
  have h := hinv_tend.inv₀ (inv_ne_zero hk.ne'); rw [inv_inv] at h
  exact h.congr fun n ↦ by rw [inv_div, quantizationDimRatio_apply]

/-- Corollary of Lemma 2.3: $D_r(\nu) = k_r$. -/
theorem lemma2_3_quantizationDim_eq [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    quantizationDim (ν_hat.map hg.codingMap) r = conformalDimRoot g V ν_hat r :=
  (lemma2_3_hasQuantizationDim hg hν hr).quantizationDim_eq

/-- Corollary of Lemma 2.3: $\underline{D}_r(\nu) = k_r$. -/
theorem lemma2_3_lowerQuantizationDim_eq [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    lowerQuantizationDim (ν_hat.map hg.codingMap) r = (conformalDimRoot g V ν_hat r : EReal) :=
  (lemma2_3_hasQuantizationDim hg hν hr).lowerQuantizationDim_eq

/-- Corollary of Lemma 2.3: $\overline{D}_r(\nu) = k_r$. -/
theorem lemma2_3_upperQuantizationDim_eq [Nontrivial E] [Fintype κ] [Nontrivial κ]
    [MeasurableSingletonClass κ] (hg : IsConformalIFS g S V)
    (hν : IsBoundedDistortionCodeMeasure ν_hat L) {r : ℝ} (hr : 0 < r) :
    upperQuantizationDim (ν_hat.map hg.codingMap) r = (conformalDimRoot g V ν_hat r : EReal) :=
  (lemma2_3_hasQuantizationDim hg hν hr).upperQuantizationDim_eq

end Lemma23

end Papers.arxiv_2503_11105
