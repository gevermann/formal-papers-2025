module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.LowerBound
public import Papers.arxiv_2506_15926.Centralized

import Mathlib.Tactic

/-!
# Special Lower-Bound Instances and Corollaries (`arxiv-2506.15926`, §5 and Appendix D.1)

Formalizes Section 5 (`lower.tex:43–67, 84`) and Appendix D.1 (`appendix_lower_v2.tex:21–54`,
`proof_app_lower.tex:81`) of Soumya Basu, *"Competing Bandits in Matching Markets via Super
Stability"* (`arXiv:2506.15926v2`) under standard Lean axioms:

1. **Regret-free instances**: `badParams_eq_empty_of_lockedPairs_eq_univ`, interior cyclic rotation
   instance `cyclicRotationBandit` (`Fin N × Fin N`, `N ≥ 1`) with stable `cyclicMatching N l`,
   and warm-started centralized policy `warmCentralizedExec` (`exploreRounds T = ⌈(log T)^2⌉`,
   matching `v2` `proof_app_lower.tex:81`): `O(T^α)` for all `α > 0` on every `HasNoTies`
   instance and `O(1)` when `lockedPairs θ = Set.univ`.
2. **Serial dictatorship** (`corr_serial_dictatorship`, `lower.tex:44–54`,
   `appendix_lower_v2.tex:23–43`): `serialDictatorshipBound θ hNK ≤ primalLowerVal θ`, with
   `EReal`/`liminf`/`eventually` forms and an interior `Fin 2 × Fin 3` witness
   (`exists_pos_serialDictatorshipBound`).
3. **Redundant arms** (`corr_redundant_arm`, `lower.tex:56–65`, `appendix_lower_v2.tex:46–54`):
   `redundantArmBoundTotal θ hNK.le ≤ primalLowerVal θ` for `1 ≤ N < K`, with
   `EReal`/`liminf`/`eventually` forms and an interior `Fin 2 × Fin 3` witness with two stable
   matchings (`exists_pos_redundantArmBoundTotal`).
-/

public section

namespace Papers.arxiv_2506_15926

open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2506_15926
open Filter GameTheory InformationTheory MeasureTheory Optimization.CrossEntropy
  ProbabilityTheory

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

@[instance_reducible]
private noncomputable def fintypePEquiv (N K : ℕ) : Fintype (Fin N ≃. Fin K) :=
  let _ := finite_pequiv (Fin N) (Fin K); Fintype.ofFinite _

section BoundarySafeKLAndPerturbations

/-- Boundary-safe inverse binary KL divergence `kl(p, q)⁻¹` (`0` when `q = 0` or `q = 1`). -/
noncomputable def invBinaryKL (p q : unitInterval) : ℝ :=
  if (q : ℝ) = 0 ∨ (q : ℝ) = 1 then 0 else (binaryKLDiv (p : ℝ) (q : ℝ))⁻¹

theorem invBinaryKL_def (p q : unitInterval) :
    invBinaryKL p q =
      if (q : ℝ) = 0 ∨ (q : ℝ) = 1 then 0 else (binaryKLDiv (p : ℝ) (q : ℝ))⁻¹ := by rfl

theorem invBinaryKL_nonneg (p q : unitInterval) : 0 ≤ invBinaryKL p q := by
  rw [invBinaryKL_def]; split_ifs with h
  · exact le_rfl
  · rw [not_or] at h
    exact inv_nonneg.mpr (binaryKLDiv_nonneg p.2
      ⟨lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm h.1),
       lt_of_le_of_ne (unitInterval.le_one _) h.2⟩)

theorem invBinaryKL_eq_one_div {p q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    invBinaryKL p q = 1 / binaryKLDiv (p : ℝ) (q : ℝ) := by
  have hnot : ¬ ((q : ℝ) = 0 ∨ (q : ℝ) = 1) := by rintro (h | h) <;> linarith [hq.1, hq.2]
  rw [invBinaryKL_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, one_div]

theorem invBinaryKL_pos_of_ne {p q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hne : (p : ℝ) ≠ q) : 0 < invBinaryKL p q := by
  rw [invBinaryKL_eq_one_div hq, one_div_pos]; exact (binaryKLDiv_pos_iff p.2 hq).mpr hne

@[simp] theorem invBinaryKL_self (q : unitInterval) : invBinaryKL q q = 0 := by
  rw [invBinaryKL_def]; split_ifs <;> simp

private lemma invBinaryKL_le_of_Ioo {p q₀ : unitInterval} {w : ℝ} (hw : 0 ≤ w) (F : Finset ℝ)
    (hbound : ∀ q : unitInterval, (q : ℝ) ∈ Set.Ioo (q₀ : ℝ) 1 → (q : ℝ) ∉ F →
      1 ≤ w * binaryKLDiv (p : ℝ) (q : ℝ)) : invBinaryKL p q₀ ≤ w := by
  by_cases hbd : (q₀ : ℝ) = 0 ∨ (q₀ : ℝ) = 1
  · rw [invBinaryKL_def, ite_eq_left_iff.mpr fun h ↦ absurd hbd h]; exact hw
  have hq₀ : (q₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [not_or] at hbd
    exact ⟨lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hbd.1),
      lt_of_le_of_ne (unitInterval.le_one _) hbd.2⟩
  by_cases hpq : (p : ℝ) = (q₀ : ℝ)
  · rw [invBinaryKL_def, ite_eq_right_iff.mpr fun h ↦ absurd h hbd, ← hpq, binaryKLDiv_self,
      inv_zero]; exact hw
  have hex (n : ℕ) : ∃ q : unitInterval,
      (q : ℝ) ∈ Set.Ioo (q₀ : ℝ) (min 1 ((q₀ : ℝ) + 1 / ((n : ℝ) + 1))) ∧ (q : ℝ) ∉ F := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hx, hxF⟩ := (Set.Ioo_infinite
      (lt_min hq₀.2 (lt_add_of_pos_right (q₀ : ℝ) hpos))).exists_notMem_finset F
    exact ⟨⟨x, hq₀.1.le.trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩, hx, hxF⟩
  choose q hq_mem hq_not using hex
  have htend_q : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 (q₀ : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Eventually.of_forall fun n ↦ (hq_mem n).1.le)
      (Eventually.of_forall fun n ↦ (hq_mem n).2.le.trans (min_le_right _ _))
  have h1_le : 1 ≤ w * binaryKLDiv (p : ℝ) (q₀ : ℝ) := ge_of_tendsto
    (tendsto_const_nhds.mul (tendsto_binaryKLDiv tendsto_const_nhds htend_q hq₀))
    (Eventually.of_forall fun n ↦
      hbound (q n) ⟨(hq_mem n).1, (hq_mem n).2.trans_le (min_le_left _ _)⟩ (hq_not n))
  rw [invBinaryKL_eq_one_div hq₀]
  exact (div_le_iff₀ ((binaryKLDiv_pos_iff p.2 hq₀).mpr hpq)).mpr (by linarith)

private lemma inj_ite_eq {α : Type*} [DecidableEq α] {f : α → unitInterval}
    (hf : Function.Injective fun x ↦ (f x : ℝ)) {x₀ : α} {q : unitInterval}
    (hq : ∀ x ≠ x₀, (q : ℝ) ≠ f x) :
    Function.Injective fun x ↦ ((if x = x₀ then q else f x : unitInterval) : ℝ) := fun a b h ↦ by
  dsimp only at h
  by_cases ha : a = x₀ <;> by_cases hb : b = x₀ <;> simp only [ha, ↓reduceIte, hb] at h
  · exact ha.trans hb.symm
  · exact absurd h (hq b hb)
  · exact absurd h.symm (hq a ha)
  · exact hf h

private lemma tsum_compl_indicator_nonneg {N K : ℕ} (S : Set (Fin N ≃. Fin K))
    {η : (Fin N ≃. Fin K) → ℝ} (hη : ∀ M, 0 ≤ η M) :
    0 ≤ ∑' M : Fin N ≃. Fin K, Sᶜ.indicator η M := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K; rw [(hasSum_fintype _).tsum_eq]
  exact Finset.sum_nonneg fun M _ ↦ Set.indicator_nonneg (fun _ _ ↦ hη _) M

private lemma tsum_ite_compl_indicator_nonneg {N K : ℕ} (S : Set (Fin N ≃. Fin K))
    {η : (Fin N ≃. Fin K) → ℝ} (hη : ∀ M, 0 ≤ η M) (i : Fin N) (j : Fin K) :
    0 ≤ ∑' M : Fin N ≃. Fin K, if M i = some j then Sᶜ.indicator η M else 0 := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K; rw [(hasSum_fintype _).tsum_eq]
  exact Finset.sum_nonneg fun M _ ↦ by
    split_ifs <;> [exact Set.indicator_nonneg (fun _ _ ↦ hη _) _; exact le_rfl]

private lemma pull_lb_of_single_edit {N K : ℕ} (θ : BanditParams N K)
    {η : (Fin N ≃. Fin K) → ℝ} (hη : IsFeasibleLower θ η) (i₀ : Fin N) (j₀ : Fin K)
    (p q₀ : unitInterval) (F : Finset ℝ) (hnl : (i₀, j₀) ∉ lockedPairs θ)
    (mk : ∀ q : unitInterval, (q : ℝ) ∈ Set.Ioo (q₀ : ℝ) 1 → (q : ℝ) ∉ F → BanditParams N K)
    (hspec : ∀ q hq hF,
      (∀ i j, if i = i₀ ∧ j = j₀ then pairKL θ (mk q hq hF) i j ≠ ⊤
        else (mk q hq hF).μ i j = θ.μ i j ∧ (mk q hq hF).γ j i = θ.γ j i) ∧
      (∀ i j, pairKLReal θ (mk q hq hF) i j =
        if i = i₀ ∧ j = j₀ then binaryKLDiv (p : ℝ) (q : ℝ) else 0) ∧
      Disjoint (mk q hq hF).stableMatchings θ.stableMatchings) :
    invBinaryKL p q₀ ≤
      ∑' M : Fin N ≃. Fin K,
        if M i₀ = some j₀ then (θ.stableMatchingsᶜ).indicator η M else 0 := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  refine invBinaryKL_le_of_Ioo (tsum_ite_compl_indicator_nonneg θ.stableMatchings
    (isFeasibleLower_iff_matchKL.mp hη).1 i₀ j₀) F fun q hqIoo hqF ↦ ?_
  obtain ⟨hkl_ite, hreal, hdisj⟩ := hspec q hqIoo hqF; let lam := mk q hqIoo hqF
  have hbad : lam ∈ badParamsAC θ := mem_badParamsAC_iff.mpr ⟨mem_badParams_iff.mpr
    ⟨forall_stable_matchKL_eq_zero_iff_lockedPairs.mpr fun r _ ↦ by
      have hne : ¬ (r.1 = i₀ ∧ r.2 = j₀) := fun ⟨h1, h2⟩ ↦ hnl (by rwa [← h1, ← h2])
      simpa [hne] using hkl_ite r.1 r.2, hdisj⟩, fun i j ↦ by
    have := hkl_ite i j; split_ifs at this with hij
    · exact this
    · rw [pairKL_def, this.1, this.2, binaryKL_self, binaryKL_self, add_zero]; simp⟩
  have hfeas := (isFeasibleLower_iff_matchKL.mp hη).2 lam hbad
  rw [(hasSum_fintype _).tsum_eq] at hfeas
  have hm_eq (M : Fin N ≃. Fin K) : matchKLReal θ lam M =
      if M i₀ = some j₀ then binaryKLDiv (p : ℝ) (q : ℝ) else 0 := by
    rw [matchKLReal_def, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by cases M i with | none => rfl | some j => simp [lam, hreal i j, hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    cases hm : M i₀ with
    | none => simp
    | some j =>
      by_cases hj : j = j₀
      · subst hj; simpa [lam] using hreal i₀ j
      · simp [lam, hreal i₀ j, hj]
  have hrew : ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M =
      (∑' M : Fin N ≃. Fin K, if M i₀ = some j₀ then (θ.stableMatchingsᶜ).indicator η M else 0) *
        binaryKLDiv (p : ℝ) (q : ℝ) := by
    rw [(hasSum_fintype _).tsum_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun M _ ↦ by rw [hm_eq M]; split_ifs <;> ring
  exact hrew ▸ hfeas

private lemma modifyUserParam_pull_lb {N K : ℕ} (θ : BanditParams N K)
    {η : (Fin N ≃. Fin K) → ℝ} (hη : IsFeasibleLower θ η) (i₀ : Fin N) (j₀ : Fin K)
    {q₀ : unitInterval} (hnl : (i₀, j₀) ∉ lockedPairs θ)
    (hblk : ∀ (q : unitInterval), (q : ℝ) ∈ Set.Ioo (q₀ : ℝ) 1 → ∀ M ∈ θ.stableMatchings,
      (∀ j', M i₀ = some j' → (θ.μ i₀ j' : ℝ) < (q : ℝ)) ∧
      (∀ i', M.symm j₀ = some i' → (θ.γ j₀ i' : ℝ) < (θ.γ j₀ i₀ : ℝ))) :
    invBinaryKL (θ.μ i₀ j₀) q₀ ≤
      ∑' M : Fin N ≃. Fin K,
        if M i₀ = some j₀ then (θ.stableMatchingsᶜ).indicator η M else 0 :=
  pull_lb_of_single_edit θ hη i₀ j₀ (θ.μ i₀ j₀) q₀
    (Finset.univ.image fun j' : Fin K ↦ (θ.μ i₀ j' : ℝ)) hnl
    (fun q _ hqF ↦
      { μ := fun i j ↦ if i = i₀ ∧ j = j₀ then q else θ.μ i j, γ := θ.γ
        noTies := (hasNoTies_iff).mpr ⟨fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simpa using inj_ite_eq (θ.noTies.user_inj i) fun j' _ heq ↦
              hqF (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, heq.symm⟩)
          · simpa [hi] using θ.noTies.user_inj i, θ.noTies.arm_inj⟩ })
    fun q hqIoo _ ↦ ⟨fun i j ↦ by
        split_ifs with h
        · exact (pairKL_def .. ▸ ENNReal.add_ne_top).mpr
            ⟨by simp [h, binaryKL_ne_top_of_pos_of_lt_one _
              ((unitInterval.nonneg _).trans_lt hqIoo.1) hqIoo.2], by simp⟩
        · simp [h],
      fun i j ↦ by split_ifs with h <;> simp [pairKLReal_def, h],
      Set.disjoint_right.mpr fun M hM hlamM ↦ by
        obtain ⟨hu, ha⟩ := hblk q hqIoo M hM
        refine isStableMatching_iff.mp ((BanditParams.mem_stableMatchings_iff _).mp hlamM) i₀ j₀
          (isBlockingPair_iff.mpr ⟨userStrictlyPrefers_iff.mpr fun j' hj' ↦ ?_,
            armStrictlyPrefers_iff.mpr fun i' hi' ↦
              (BanditParams.armRank_lt_iff _).mpr (ha i' hi')⟩)
        have hne : j' ≠ j₀ := fun h ↦ hnl (mem_lockedPairs_iff.mpr ⟨M, hM, h ▸ hj'⟩)
        rw [BanditParams.userRank_lt_iff]; simpa [hne] using hu j' hj'⟩

private lemma modifyArmParam_pull_lb {N K : ℕ} (θ : BanditParams N K)
    {η : (Fin N ≃. Fin K) → ℝ} (hη : IsFeasibleLower θ η) (j₀ : Fin K) (i₀ : Fin N)
    {q₀ : unitInterval} (hnl : (i₀, j₀) ∉ lockedPairs θ)
    (hblk : ∀ (q : unitInterval), (q : ℝ) ∈ Set.Ioo (q₀ : ℝ) 1 → ∀ M ∈ θ.stableMatchings,
      (∀ j', M i₀ = some j' → (θ.μ i₀ j' : ℝ) < (θ.μ i₀ j₀ : ℝ)) ∧
      (∀ i', M.symm j₀ = some i' → (θ.γ j₀ i' : ℝ) < (q : ℝ))) :
    invBinaryKL (θ.γ j₀ i₀) q₀ ≤
      ∑' M : Fin N ≃. Fin K,
        if M i₀ = some j₀ then (θ.stableMatchingsᶜ).indicator η M else 0 :=
  pull_lb_of_single_edit θ hη i₀ j₀ (θ.γ j₀ i₀) q₀
    (Finset.univ.image fun i' : Fin N ↦ (θ.γ j₀ i' : ℝ)) hnl
    (fun q _ hqF ↦
      { μ := θ.μ, γ := fun j i ↦ if i = i₀ ∧ j = j₀ then q else θ.γ j i
        noTies := (hasNoTies_iff).mpr ⟨θ.noTies.user_inj, fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; simpa [And.comm] using inj_ite_eq (θ.noTies.arm_inj j) fun i' _ heq ↦
              hqF (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, heq.symm⟩)
          · simpa [hj] using θ.noTies.arm_inj j⟩ })
    fun q hqIoo _ ↦ ⟨fun i j ↦ by
        split_ifs with h
        · exact (pairKL_def .. ▸ ENNReal.add_ne_top).mpr
            ⟨by simp, by simp [h, binaryKL_ne_top_of_pos_of_lt_one _
              ((unitInterval.nonneg _).trans_lt hqIoo.1) hqIoo.2]⟩
        · simp [h],
      fun i j ↦ by split_ifs with h <;> simp [pairKLReal_def, h],
      Set.disjoint_right.mpr fun M hM hlamM ↦ by
        obtain ⟨hu, ha⟩ := hblk q hqIoo M hM
        refine isStableMatching_iff.mp ((BanditParams.mem_stableMatchings_iff _).mp hlamM) i₀ j₀
          (isBlockingPair_iff.mpr ⟨userStrictlyPrefers_iff.mpr fun j' hj' ↦
            (BanditParams.userRank_lt_iff _).mpr (hu j' hj'),
            armStrictlyPrefers_iff.mpr fun i' hi' ↦ ?_⟩)
        have hne : i' ≠ i₀ :=
          fun h ↦ hnl (mem_lockedPairs_iff.mpr ⟨M, hM, h ▸ M.eq_some_iff.mp hi'⟩)
        rw [BanditParams.armRank_lt_iff]; simpa [hne] using ha i' hi'⟩

private lemma sum_pullSum_le {α : Type*} [Fintype α] [DecidableEq α] {N K : ℕ}
    {S : Set (Fin N ≃. Fin K)} {η : (Fin N ≃. Fin K) → ℝ} (hη : ∀ M, 0 ≤ η M)
    (f : (Fin N ≃. Fin K) → Option α) :
    ∑ a : α, (∑' M : Fin N ≃. Fin K, if f M = some a then Sᶜ.indicator η M else 0) ≤
      ∑' M : Fin N ≃. Fin K, Sᶜ.indicator η M := by
  classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  simp_rw [(hasSum_fintype _).tsum_eq]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun M _ ↦ ?_
  cases hf : f M with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ hη _) M
  | some _ => simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_rfl]

private lemma sum_col_pullSum_le {N K : ℕ} {S : Set (Fin N ≃. Fin K)}
    {η : (Fin N ≃. Fin K) → ℝ} (hη : ∀ M, 0 ≤ η M) (j : Fin K) :
    ∑ i : Fin N, (∑' M : Fin N ≃. Fin K, if M i = some j then Sᶜ.indicator η M else 0) ≤
      ∑' M : Fin N ≃. Fin K, Sᶜ.indicator η M :=
  le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦
      tsum_congr fun M ↦ by simp only [M.eq_some_iff]))
    (sum_pullSum_le hη (S := S) (fun M ↦ M.symm j))

end BoundarySafeKLAndPerturbations

section RegretFreeInstances

theorem badParams_eq_empty_of_lockedPairs_eq_univ {N K : ℕ} {θ : BanditParams N K}
    (hlock : lockedPairs θ = Set.univ) :
    badParams θ = ∅ ∧ badParamsEq5 θ = ∅ ∧ primalLowerVal θ = 0 := by
  have h5 : badParamsEq5 θ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ by
    obtain rfl : lam = θ := BanditParams.ext
      (funext fun i ↦ funext fun j ↦
        ((mem_badParamsEq5_iff.mp hlam).2 (i, j) (hlock ▸ Set.mem_univ _)).1)
      (funext fun j ↦ funext fun i ↦
        ((mem_badParamsEq5_iff.mp hlam).2 (i, j) (hlock ▸ Set.mem_univ _)).2)
    exact (mem_badParamsEq5_iff.mp hlam).1 (Set.mem_iUnion₂.mpr
      ⟨(strictToDigraph lam.userRank, strictToDigraph lam.armRank),
        strictToDigraph_mem_admissible _ _, by simp⟩)
  have hb : badParams θ = ∅ := Set.eq_empty_of_subset (badParams_subset_badParamsEq5 θ) h5
  have h0 : IsFeasibleLower θ 0 := isFeasibleLower_iff_matchKL.mpr ⟨fun _ ↦ le_rfl, fun lam hlam ↦
    False.elim (Set.notMem_empty lam (hb ▸ (mem_badParamsAC_iff.mp hlam).1))⟩
  have hle : primalLowerVal θ ≤ 0 := by
    simpa only [Pi.zero_apply, Set.indicator_zero', tsum_zero] using
      primalLowerVal_le_of_isFeasibleLower h0
  exact ⟨hb, h5, le_antisymm hle (primalLowerVal_nonneg θ)⟩

private lemma mod_add_sub_invol {l x N : ℕ} (hl : l < N) (hx : x < N) :
    (l + N - (l + N - x) % N) % N = x := by
  by_cases h : x ≤ l
  · rw [show l + N - x = l - x + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : l - x < N), show l + N - (l - x) = x + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · rw [Nat.mod_eq_of_lt (by omega : l + N - x < N),
      show l + N - (l + N - x) = x by omega, Nat.mod_eq_of_lt hx]

/-- Cyclic matching `(i ↦ (l - i) mod N)` on `Fin N × Fin N` (`appendix_lower_v2.tex:30–32`). -/
def cyclicMatching (N : ℕ) [NeZero N] (l : Fin N) : Fin N ≃. Fin N where
  toFun i := some ⟨(l.1 + N - i.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  invFun j := some ⟨(l.1 + N - j.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  inv i j := by
    constructor <;> intro h <;> obtain rfl := (Option.some.inj h).symm <;>
      exact congrArg some (Fin.ext (mod_add_sub_invol l.2 (by simp)))

@[simp] theorem cyclicMatching_apply (N : ℕ) [NeZero N] (l i : Fin N) :
    cyclicMatching N l i = some ⟨(l.1 + N - i.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

@[simp] theorem cyclicMatching_symm_apply (N : ℕ) [NeZero N] (l j : Fin N) :
    (cyclicMatching N l).symm j = some ⟨(l.1 + N - j.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

private lemma add_mod_cancel_left {a b₁ b₂ N : ℕ} (hb₁ : b₁ < N) (hb₂ : b₂ < N)
    (h : (a + b₁) % N = (a + b₂) % N) : b₁ = b₂ := by
  have h1 : (a + b₁ + (N - a % N)) % N = (a + b₂ + (N - a % N)) % N := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have h2 (b : ℕ) (hb : b < N) : (a + b + (N - a % N)) % N = b := by
    have := Nat.mod_lt a (Nat.zero_lt_of_lt hb); have := Nat.div_add_mod a N
    rw [show a + b + (N - a % N) = N * (a / N + 1) + b by rw [mul_add, mul_one]; omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  exact (h2 b₁ hb₁).symm.trans (h1.trans (h2 b₂ hb₂))

/-- Explicit interior cyclic rotation bandit instance on `Fin N × Fin N` (`N ≥ 1`) realizing
`U_i = rot([N], i)` and `A_j = rev(rot([N], j))` (`appendix_lower_v2.tex:30–32`). -/
noncomputable def cyclicRotationBandit (N : ℕ) [NeZero N] : BanditParams N N where
  μ i j := ⟨(((i.1 + j.1) % N : ℕ) + 1 : ℝ) / ((N : ℝ) + 1), by positivity,
    (div_le_one (by positivity : (0 : ℝ) < N + 1)).mpr (by
      exact_mod_cast le_trans (Nat.succ_le_of_lt (Nat.mod_lt _ (NeZero.pos N))) (Nat.le_succ N))⟩
  γ j i := ⟨(N - ((i.1 + j.1) % N) : ℕ) / ((N : ℝ) + 1), by positivity,
    (div_le_one (by positivity : (0 : ℝ) < N + 1)).mpr (by
      exact_mod_cast le_trans (Nat.sub_le _ _) (Nat.le_succ N))⟩
  noTies := (hasNoTies_iff).mpr ⟨fun i j₁ j₂ heq ↦ Fin.ext (add_mod_cancel_left j₁.2 j₂.2 (by
    exact_mod_cast add_right_cancel ((div_left_inj₀ (by positivity : (N : ℝ) + 1 ≠ 0)).mp heq))),
    fun j i₁ i₂ heq ↦ by
    have hval : N - ((i₁.1 + j.1) % N) = N - ((i₂.1 + j.1) % N) := by
      exact_mod_cast (div_left_inj₀ (by positivity : (N : ℝ) + 1 ≠ 0)).mp heq
    have := Nat.mod_lt (i₁.1 + j.1) (NeZero.pos N); have := Nat.mod_lt (i₂.1 + j.1) (NeZero.pos N)
    exact Fin.ext (add_mod_cancel_left i₁.2 i₂.2 (by rw [add_comm j.1, add_comm j.1]; omega))⟩

theorem cyclicRotationBandit_isInterior (N : ℕ) [NeZero N] :
    (cyclicRotationBandit N).isInterior := by
  rw [BanditParams.isInterior_iff]; intro i j
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hm := Nat.mod_lt (i.1 + j.1) (NeZero.pos N)
  exact ⟨⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by exact_mod_cast by omega)⟩,
    ⟨div_pos (by exact_mod_cast (by omega : 0 < N - (i.1 + j.1) % N)) hden,
      (div_lt_one hden).mpr (by exact_mod_cast (by omega : N - (i.1 + j.1) % N < N + 1))⟩⟩

theorem cyclicMatching_mem_stableMatchings_cyclicRotationBandit (N : ℕ) [NeZero N] (l : Fin N) :
    cyclicMatching N l ∈ (cyclicRotationBandit N).stableMatchings := by
  rw [BanditParams.mem_stableMatchings_iff, isStableMatching_iff]; intro i j hblk
  rcases isBlockingPair_iff.mp hblk with ⟨hu, ha⟩
  have hN := NeZero.pos N; have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let ji : Fin N := ⟨(l.1 + N - i.1) % N, Nat.mod_lt _ hN⟩
  let ij : Fin N := ⟨(l.1 + N - j.1) % N, Nat.mod_lt _ hN⟩
  have hru : ((i.1 + ji.1) % N : ℕ) + 1 < ((i.1 + j.1) % N : ℕ) + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp ((BanditParams.userRank_lt_iff _).mp
      (userStrictlyPrefers_iff.mp hu ji (cyclicMatching_apply N l i)))
  have hra : N - (ij.1 + j.1) % N < N - (i.1 + j.1) % N := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp ((BanditParams.armRank_lt_iff _).mp
      (armStrictlyPrefers_iff.mp ha ij (cyclicMatching_symm_apply N l j)))
  have hmod_ji : (i.1 + ji.1) % N = l.1 := by
    dsimp [ji]; rw [Nat.add_mod_mod, show i.1 + (l.1 + N - i.1) = l.1 + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.2]
  have hmod_ij : (ij.1 + j.1) % N = l.1 := by
    dsimp [ij]; rw [add_comm, Nat.add_mod_mod, show j.1 + (l.1 + N - j.1) = l.1 + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt l.2]
  rw [hmod_ji] at hru; rw [hmod_ij] at hra; omega

theorem cyclicRotationBandit_regret_free (N : ℕ) [NeZero N] :
    (cyclicRotationBandit N).isInterior ∧
      (∀ l : Fin N, cyclicMatching N l ∈ (cyclicRotationBandit N).stableMatchings) ∧
      lockedPairs (cyclicRotationBandit N) = Set.univ ∧ badParams (cyclicRotationBandit N) = ∅ ∧
      badParamsEq5 (cyclicRotationBandit N) = ∅ ∧ primalLowerVal (cyclicRotationBandit N) = 0 := by
  have hlock : lockedPairs (cyclicRotationBandit N) = Set.univ := by
    ext ⟨i, j⟩; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ mem_lockedPairs_iff.mpr ?_⟩
    let l : Fin N := ⟨(i.1 + j.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
    refine ⟨cyclicMatching N l, cyclicMatching_mem_stableMatchings_cyclicRotationBandit N l, ?_⟩
    rw [cyclicMatching_apply, Option.some.injEq, Fin.ext_iff]; dsimp [l]
    have hN := NeZero.pos N; have hi := i.2; have hj := j.2
    rw [show (i.1 + j.1) % N + N - i.1 = (i.1 + j.1) % N + (N - i.1) by omega,
      Nat.mod_add_mod, show i.1 + j.1 + (N - i.1) = j.1 + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have ⟨hb, h5, hv⟩ := badParams_eq_empty_of_lockedPairs_eq_univ hlock
  exact ⟨cyclicRotationBandit_isInterior N,
    cyclicMatching_mem_stableMatchings_cyclicRotationBandit N, hlock, hb, h5, hv⟩

/-- Warm-start exploration length `⌈(Real.log T)^2⌉` (`O(T^α)` for every `α > 0`, matching `v2`
`proof_app_lower.tex:81`). -/
noncomputable def warmExploreRounds (T : ℕ) : ℕ := Nat.ceil ((Real.log (T : ℝ)) ^ 2)

/-- Post-warm-start count of exploration rounds `k ∈ [r₀, r)`. -/
noncomputable def warmPostExploreCount {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r₀ r : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.Ico r₀ r,
    if extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none then 1 else 0

private lemma ucbLcb_congr_warm_of_lt {Ω : Type*} {N K : ℕ} {m₁ m₂ : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {r₀ r : ℕ} {ω : Ω}
    (hm : ∀ k < r, m₁ k ω = m₂ k ω) :
    ucbLcbUserDag m₁ Y r ω = ucbLcbUserDag m₂ Y r ω ∧
      ucbLcbArmDag m₁ Ya r ω = ucbLcbArmDag m₂ Ya r ω ∧
      warmPostExploreCount m₁ Y Ya r₀ r ω = warmPostExploreCount m₂ Y Ya r₀ r ω := by
  have hc (k : ℕ) (hk : k ≤ r) (i : Fin N) (j : Fin K) :
      pullCount m₁ k i j ω = pullCount m₂ k i j ω := by
    simp only [pullCount_apply]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hm t ((Finset.mem_range.mp ht).trans_le hk)]
  have hud (k : ℕ) (hk : k ≤ r) : ucbLcbUserDag m₁ Y k ω = ucbLcbUserDag m₂ Y k ω := by
    have hu (i : Fin N) (j : Fin K) : empUserSum m₁ Y k i j ω = empUserSum m₂ Y k i j ω := by
      simp only [empUserSum_apply]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hm t ((Finset.mem_range.mp ht).trans_le hk)]
    funext i; ext j' j
    simp only [ucbLcbUserDag_adj, userUCB_apply, userLCB_apply, empUserMean_apply, hc k hk, hu]
  have had (k : ℕ) (hk : k ≤ r) : ucbLcbArmDag m₁ Ya k ω = ucbLcbArmDag m₂ Ya k ω := by
    have ha (j : Fin K) (i : Fin N) : empArmSum m₁ Ya k j i ω = empArmSum m₂ Ya k j i ω := by
      simp only [empArmSum_apply]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hm t ((Finset.mem_range.mp ht).trans_le hk)]
    funext j; ext i' i
    simp only [ucbLcbArmDag_adj, armUCB_apply, armLCB_apply, empArmMean_apply, hc k hk, ha]
  refine ⟨hud r le_rfl, had r le_rfl, Finset.sum_congr rfl fun k hk ↦ ?_⟩
  rw [hud k (Finset.mem_Ico.mp hk).2.le, had k (Finset.mem_Ico.mp hk).2.le]

/-- Horizon-indexed warm-started centralized algorithm (`appendix_lower_v2.tex:27–33`): plays `S`
round-robin for `r < warmExploreRounds T` (if `S ≠ []`), then runs UCB–LCB `extendedGS` with
round-robin fallback. -/
noncomputable def warmCentralizedExec {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (S : List (Fin N ≃. Fin K)) (T : ℕ) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (ω : Ω) : Fin N ≃. Fin K :=
  if _hr : r < warmExploreRounds T then
    match S with
    | [] => exploreMatching N K hNK 0
    | M :: Ms => (M :: Ms)[r % (M :: Ms).length]'(Nat.mod_lt _ (by simp))
  else
    let prev : ℕ → Ω → (Fin N ≃. Fin K) := fun k ω' ↦
      if _ : k < r then warmCentralizedExec hNK S T Y Ya k ω' else exploreMatching N K hNK 0
    match extendedGS (ucbLcbUserDag prev Y r ω) (ucbLcbArmDag prev Ya r ω) with
    | none => exploreMatching N K hNK (warmPostExploreCount prev Y Ya (warmExploreRounds T) r ω)
    | some M => M
termination_by r

private lemma warmCentralizedExec_lt {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    {S : List (Fin N ≃. Fin K)} (hSne : S ≠ []) {T r : ℕ} (hr : r < warmExploreRounds T)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (ω : Ω) :
    warmCentralizedExec hNK S T Y Ya r ω =
      S[r % S.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hSne)) := by
  rw [warmCentralizedExec.eq_def, dite_eq_left hr]
  cases S with | nil => exact absurd rfl hSne | cons _ _ => rfl

private lemma warmCentralizedExec_ge {Ω : Type*} {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (S : List (Fin N ≃. Fin K)) {T r : ℕ} (hr : warmExploreRounds T ≤ r)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (ω : Ω) :
    warmCentralizedExec hNK S T Y Ya r ω =
      match extendedGS (ucbLcbUserDag (warmCentralizedExec hNK S T Y Ya) Y r ω)
          (ucbLcbArmDag (warmCentralizedExec hNK S T Y Ya) Ya r ω) with
      | none => exploreMatching N K hNK
          (warmPostExploreCount (warmCentralizedExec hNK S T Y Ya) Y Ya
            (warmExploreRounds T) r ω)
      | some M => M := by
  let prev : ℕ → Ω → (Fin N ≃. Fin K) := fun k ω' ↦
    if _ : k < r then warmCentralizedExec hNK S T Y Ya k ω' else exploreMatching N K hNK 0
  have hcon := ucbLcb_congr_warm_of_lt (m₁ := prev) (m₂ := warmCentralizedExec hNK S T Y Ya)
    (Y := Y) (Ya := Ya) (r₀ := warmExploreRounds T) (r := r) (ω := ω) fun _ hk ↦ dite_eq_left hk
  conv_lhs => rw [warmCentralizedExec.eq_def]
  rw [dite_eq_right (Nat.not_lt.mpr hr)]; dsimp only; rw [hcon.1, hcon.2.1, hcon.2.2]

private lemma exists_warmPostExploreCount_eq_of_lt {Ω : Type*} {N K : ℕ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {ω : Ω} (r₀ : ℕ) : ∀ {r t : ℕ}, t < warmPostExploreCount m Y Ya r₀ r ω →
      ∃ k ∈ Finset.Ico r₀ r,
        extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none ∧
        warmPostExploreCount m Y Ya r₀ k ω = t
  | 0, _, ht => by simp [warmPostExploreCount] at ht
  | r + 1, t, ht => by
    by_cases hr : r₀ ≤ r
    · have hsucc : warmPostExploreCount m Y Ya r₀ (r + 1) ω = warmPostExploreCount m Y Ya r₀ r ω +
          if extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = none then 1 else 0 := by
        unfold warmPostExploreCount; rw [Finset.sum_Ico_succ_top hr]
      rw [hsucc] at ht
      by_cases hnone : extendedGS (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) = none
      · simp only [eq_true hnone, ite_true] at ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · obtain ⟨k, hk, h1, h2⟩ := exists_warmPostExploreCount_eq_of_lt r₀ hlt
          exact ⟨k, Finset.Ico_subset_Ico_right (Nat.le_succ _) hk, h1, h2⟩
        · exact ⟨r, Finset.mem_Ico.mpr ⟨hr, Nat.lt_succ_self r⟩, hnone, rfl⟩
      · simp only [eq_false hnone, ite_false, add_zero] at ht
        obtain ⟨k, hk, h1, h2⟩ := exists_warmPostExploreCount_eq_of_lt r₀ ht
        exact ⟨k, Finset.Ico_subset_Ico_right (Nat.le_succ _) hk, h1, h2⟩
    · simp [warmPostExploreCount, Finset.Ico_eq_empty (by omega : ¬ r₀ < r + 1)] at ht

private lemma warm_pullCount_ge_div {Ω : Type*} {N K : ℕ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {r n b : ℕ} {i : Fin N} {j : Fin K} {ω : Ω}
    (pick : Fin (n / b) → ℕ) (hmem : ∀ q, pick q < r ∧ m (pick q) ω i = some j)
    (hinj : Function.Injective pick) : n / b ≤ pullCount m r i j ω := by
  classical
  rw [pullCount_apply, ← Finset.card_filter (p := fun k ↦ m k ω i = some j)]
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun q ↦ (⟨pick q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmem q).1, (hmem q).2⟩⟩ :
      (Finset.range r).filter fun k ↦ m k ω i = some j))
    fun q₁ q₂ h ↦ hinj (congrArg Subtype.val h)

private lemma warm_lt_div_of_mul {m b : ℕ} (hb : 1 ≤ b) {x : ℝ}
    (hx : (b : ℝ) + (b : ℝ) * x < (m : ℝ) + 1) : x < ((m / b : ℕ) : ℝ) := by
  have hm : (m : ℝ) = (b : ℝ) * ((m / b : ℕ) : ℝ) + ((m % b : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m b).symm
  have hmod : ((m % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt m hb)
  exact (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hb)).mp (by linarith)

private lemma warm_admissible_of_pull {Ω : Type*} {N K : ℕ} {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ) {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {T r : ℕ} (hT2 : 2 ≤ T) (hr : r < T)
    {ω : Ω} (hg : ω ∈ goodEvent m Y Ya μ γ r) {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔ_adm : Δ ≤ admissibleGap μ γ hnt)
    (hpull : ∀ (i : Fin N) (j : Fin K), 96 * Real.log (T : ℝ) / Δ ^ 2 < (pullCount m r i j ω : ℝ)) :
    (ucbLcbUserDag m Y r ω, ucbLcbArmDag m Ya r ω) ∈
      admissiblePartialRanks (trueUserRank μ hnt) (trueArmRank γ hnt) := by
  let Pu := ucbLcbUserDag m Y r ω; let Pa := ucbLcbArmDag m Ya r ω
  have hP := isPartialRank_ucbLcbDag m Y Ya r ω; have hcompat := lemm_contains_true hnt hg
  have hrad (i : Fin N) (j : Fin K) :
      0 < pullCount m r i j ω ∧ confRadius r (pullCount m r i j ω) < Δ / 4 := by
    have hn_pos : (0 : ℝ) < (pullCount m r i j ω : ℝ) := lt_trans (div_pos
      (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hT2))) (sq_pos_of_pos hΔ)) (hpull i j)
    refine ⟨Nat.cast_pos.mp hn_pos, ?_⟩; rw [confRadius_apply, Real.sqrt_lt' (by positivity)]
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt hr : ((r : ℝ) + 1) ≤ (T : ℝ))
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hΔ)).mp (hpull i j)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num))
      hn_pos.le).trans_lt ((div_lt_iff₀ hn_pos).mpr (by nlinarith))
  have hsep {a b ma mb ra rb : ℝ} (hgap : Δ ≤ |a - b|) (hra : ra < Δ / 4) (hrb : rb < Δ / 4)
      (ha : |a - ma| ≤ ra) (hb : |b - mb| ≤ rb) (h1 : ma - ra ≤ mb + rb)
      (h2 : mb - rb ≤ ma + ra) : False := by
    have := abs_sub_le_iff.mp ha; have := abs_sub_le_iff.mp hb
    exact not_lt_of_ge hgap (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨P', hP'_adm, hP'_gap⟩ := exists_mem_admissible_minGap_eq_admissibleGap μ γ hnt
  rcases isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP'_adm) with
    ⟨hP'_acyc, hP'_compat, hP'_ss⟩
  have hc := (isCompatibleFullRank_iff hP).mp (mem_compatibleFullRanks_iff.mp hcompat)
  have hc' := (isCompatibleFullRank_iff hP'_acyc).mp (mem_compatibleFullRanks_iff.mp hP'_compat)
  have hfull_sub : compatibleFullRanks Pu Pa ⊆ compatibleFullRanks P'.1 P'.2 := fun F hF ↦ by
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP] at hF
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP'_acyc]
    refine ⟨fun i j j' hp' ↦ hF.1 i j j' ?_, fun j i i' hp' ↦ hF.2 j i i' ?_⟩
    · by_cases h1 : userStrictPref Pu i j j'; · exact h1
      by_cases h2 : userStrictPref Pu i j' j
      · linarith [(trueUserRank_lt_iff (hnt := hnt)).mp (hc'.1 i j j' hp'),
          (trueUserRank_lt_iff (hnt := hnt)).mp (hc.1 i j' j h2)]
      · simp only [Pu, userStrictPref_ucbLcbUserDag_iff, ucbLcbUserDag_adj, userUCB_apply,
          userLCB_apply, not_and, not_lt] at h1 h2
        obtain ⟨hj, hrj⟩ := hrad i j; obtain ⟨hj', hrj'⟩ := hrad i j'
        exact False.elim (hsep (hΔ_adm.trans (hP'_gap ▸ minGap_le_user_of_strictPref hp')) hrj hrj'
          (mem_goodEvent_iff.mp hg i j hj).1 (mem_goodEvent_iff.mp hg i j' hj').1
          (h1 hj' hj) (h2 hj hj'))
    · by_cases h1 : armStrictPref Pa j i i'; · exact h1
      by_cases h2 : armStrictPref Pa j i' i
      · linarith [(trueArmRank_lt_iff (hnt := hnt)).mp (hc'.2 j i i' hp'),
          (trueArmRank_lt_iff (hnt := hnt)).mp (hc.2 j i' i h2)]
      · simp only [Pa, armStrictPref_ucbLcbArmDag_iff, ucbLcbArmDag_adj, armUCB_apply,
          armLCB_apply, not_and, not_lt] at h1 h2
        obtain ⟨hi, hri⟩ := hrad i j; obtain ⟨hi', hri'⟩ := hrad i' j
        exact False.elim (hsep (hΔ_adm.trans (hP'_gap ▸ minGap_le_arm_of_strictPref hp')) hri hri'
          (mem_goodEvent_iff.mp hg i j hi).2 (mem_goodEvent_iff.mp hg i' j hi').2
          (h1 hi' hi) (h2 hi hi'))
  rw [mem_admissiblePartialRanks_iff, isAdmissiblePartialRank_iff]
  exact ⟨hP, hcompat, hP'_ss.mono (by
    rw [superStableMatchings_eq_iInter_compatibleFullRanks hP'_acyc,
      superStableMatchings_eq_iInter_compatibleFullRanks hP]
    exact Set.biInter_subset_biInter_left hfull_sub)⟩

private lemma warmCentralized_binaryRegret_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) [NeZero K]
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    (S : List (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (T : ℕ) (hband : IsTwoSidedSubGaussianBandit ℱ P μ γ (warmCentralizedExec hNK S T Y Ya) Y Ya) :
    expectedBinaryStableRegret P μ γ hnt T (fun t : Fin T ↦ warmCentralizedExec hNK S T Y Ya t.1) ≤
      (warmExploreRounds T : ℝ) + (K : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 +
        96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 := by
  let m := warmCentralizedExec hNK S T Y Ya; let r₀ := warmExploreRounds T
  let B₀ : ℝ := (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2
  let goodExplore : Fin T → Set Ω := fun t ↦ {ω | r₀ ≤ t.1 ∧ ω ∈ goodEvent m Y Ya μ γ t.1 ∧
    extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) = none}
  have hB₀ : 0 ≤ B₀ := by
    have hlogT : 0 ≤ Real.log (T : ℝ) := by
      rcases eq_or_ne T 0 with rfl | hT0; · simp
      · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hT0))
    dsimp [B₀]; positivity
  have hround_prob (t : Fin T) : P.real {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} ≤
      (if t.1 < r₀ then (1 : ℝ) else 0) + P.real (goodExplore t) +
        P.real (goodEvent m Y Ya μ γ t.1)ᶜ := by
    by_cases hlt : t.1 < r₀
    · simp only [hlt, ↓reduceIte]
      linarith [measureReal_le_one (μ := P) (s := {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt}),
        measureReal_nonneg (μ := P) (s := goodExplore t),
        measureReal_nonneg (μ := P) (s := (goodEvent m Y Ya μ γ t.1)ᶜ)]
    · simp only [hlt, ↓reduceIte, zero_add]; have hge : r₀ ≤ t.1 := Nat.le_of_not_lt hlt
      refine (measureReal_mono (fun ω hnot ↦ ?_) (measure_ne_top P _)).trans
        (measureReal_union_le _ _)
      by_cases hg : ω ∈ goodEvent m Y Ya μ γ t.1
      · refine Or.inl ⟨hge, hg, ?_⟩
        cases hegs : extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) with
        | none => rfl
        | some M =>
          have hM_eq := warmCentralizedExec_ge hNK S hge Y Ya ω
          change m t.1 ω = _ at hM_eq; rw [hegs] at hM_eq
          exact absurd
            (hM_eq ▸ mem_trueStableMatchings_of_goodEvent_of_extendedGS_eq_some hnt hg hegs) hnot
      · exact Or.inr hg
  have hmeas (t : Fin T) : MeasurableSet (goodExplore t) := by
    by_cases hlt : r₀ ≤ t.1
    · exact (by ext ω; simp [goodExplore, hlt] : goodExplore t =
        {ω | ω ∈ goodEvent m Y Ya μ γ t.1 ∧
          extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) = none}) ▸
        measurableSet_goodExploreRound hband t.1
    · exact (by ext ω; simp [goodExplore, hlt] : goodExplore t = ∅) ▸ MeasurableSet.empty
  let c : Ω → ℝ := fun ω ↦ ∑ t : Fin T, (goodExplore t).indicator (fun _ ↦ (1 : ℝ)) ω
  have hint (t : Fin T) : Integrable ((goodExplore t).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hmeas t)
  have hc_le (ω : Ω) : c ω ≤ B₀ := by
    classical
    let F : Finset (Fin T) := Finset.univ.filter fun t ↦ ω ∈ goodExplore t
    have hc_eq : c ω = (F.card : ℝ) := by
      dsimp [c, F]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : ω ∈ goodExplore t <;> simp [ht]
    rw [hc_eq]; by_cases hF : F.Nonempty
    · let t₀ := F.max' hF; have ht₀ := Finset.max'_mem F hF
      have h3 : ((F.erase t₀).image Fin.val).card ≤ warmPostExploreCount m Y Ya r₀ t₀.1 ω := by
        unfold warmPostExploreCount
        rw [← Finset.card_filter (p := fun k ↦
          extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none)]
        refine Finset.card_le_card fun k hk ↦ ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk; have htm := (Finset.mem_erase.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp htm).2.1,
          Fin.lt_def.mp (lt_of_le_of_ne (Finset.le_max' F t htm) (Finset.mem_erase.mp ht).1)⟩,
          (Finset.mem_filter.mp htm).2.2.2⟩
      have hce : (F.erase t₀).card + 1 = F.card := Finset.card_erase_add_one ht₀
      have himg : ((F.erase t₀).image Fin.val).card = (F.erase t₀).card :=
        Finset.card_image_of_injective _ Fin.val_injective
      by_contra hgt; push Not at hgt
      have hΔ := admissibleGap_pos hN hK hnt; have hKpos : 0 < K := NeZero.pos K
      have hexp : B₀ < (warmPostExploreCount m Y Ya r₀ t₀.1 ω : ℝ) + 1 := hgt.trans_le
        (by exact_mod_cast (by omega : F.card ≤ warmPostExploreCount m Y Ya r₀ t₀.1 ω + 1))
      have hT2 : 2 ≤ T := by
        by_contra hlt; have hT1 : T = 1 := by have := t₀.2; omega
        subst hT1; have ht0 : t₀.1 = 0 := by have := t₀.2; omega
        have h0 : warmPostExploreCount m Y Ya (warmExploreRounds 1) 0 ω = 0 := by
          unfold warmPostExploreCount; rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        change _ < (warmPostExploreCount m Y Ya (warmExploreRounds 1) t₀.1 ω : ℝ) + 1 at hexp
        rw [ht0, h0] at hexp; dsimp [B₀] at hexp; simp at hexp
        linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
      have hdiv : 96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
          ((warmPostExploreCount m Y Ya r₀ t₀.1 ω / K : ℕ) : ℝ) :=
        warm_lt_div_of_mul (by omega) (by dsimp [B₀] at hexp; linarith [show
          (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 =
            (K : ℝ) + (K : ℝ) * (96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2) by ring])
      have hpull (i : Fin N) (j : Fin K) :
          96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 < (pullCount m t₀.1 i j ω : ℝ) := by
        refine hdiv.trans_le (Nat.cast_le.mpr ?_)
        have hiK : i.1 < K := lt_of_lt_of_le i.2 hNK; let d := (j.1 + K - i.1) % K
        have hspec (q : Fin (warmPostExploreCount m Y Ya r₀ t₀.1 ω / K)) :
            ∃ k ∈ Finset.Ico r₀ t₀.1,
              extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none ∧
              warmPostExploreCount m Y Ya r₀ k ω = q.1 * K + d :=
          exists_warmPostExploreCount_eq_of_lt r₀ (lt_of_lt_of_le
            ((show q.1 * K + d < (q.1 + 1) * K by
              have := Nat.mod_lt (j.1 + K - i.1) hKpos; rw [add_mul, one_mul]; omega).trans_le
              (Nat.mul_le_mul_right K q.2)) (Nat.div_mul_le_self _ K))
        refine warm_pullCount_ge_div (fun q ↦ (hspec q).choose) (fun q ↦ by
          obtain ⟨hk, hnone, hcnt⟩ := (hspec q).choose_spec
          refine ⟨(Finset.mem_Ico.mp hk).2, ?_⟩
          have hm_q := warmCentralizedExec_ge hNK S (Finset.mem_Ico.mp hk).1 Y Ya ω
          change m (hspec q).choose ω = _ at hm_q; rw [hnone] at hm_q
          rw [hm_q, exploreMatching_apply, hcnt, Option.some.injEq, Fin.ext_iff]
          dsimp only [d]; rw [show i.1 + (q.1 * K + (j.1 + K - i.1) % K) =
            K * q.1 + (i.1 + (j.1 + K - i.1) % K) by ring, Nat.mul_add_mod, Nat.add_mod_mod,
            show i.1 + (j.1 + K - i.1) = j.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
          fun q₁ q₂ hq ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hKpos (by
            have := (hspec q₁).choose_spec.2.2.symm.trans
              ((congrArg (fun k ↦ warmPostExploreCount m Y Ya r₀ k ω) hq).trans
                (hspec q₂).choose_spec.2.2); omega))
      exact absurd (warm_admissible_of_pull hnt hT2 t₀.2 (Finset.mem_filter.mp ht₀).2.2.1
        hΔ le_rfl hpull) ((lemm_explore hNK hnt (Finset.mem_filter.mp ht₀).2.2.1).mp
          (Finset.mem_filter.mp ht₀).2.2.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]; exact hB₀
  have hexp_le : ∑ t : Fin T, P.real (goodExplore t) ≤ B₀ := by
    have hc_int : ∫ ω, c ω ∂P = ∑ t : Fin T, P.real (goodExplore t) := by
      change ∫ ω, ∑ t : Fin T, (goodExplore t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
      rw [integral_finsetSum Finset.univ fun t _ ↦ hint t]
      exact Finset.sum_congr rfl fun t _ ↦ integral_indicator_one (hmeas t)
    have h1 := integral_mono (integrable_finsetSum Finset.univ fun t _ ↦ hint t)
      (integrable_const B₀) hc_le
    rwa [hc_int, integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul] at h1
  have hwarm_le : (∑ t : Fin T, if t.1 < r₀ then (1 : ℝ) else 0) ≤ (r₀ : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < r₀ then (1 : ℝ) else 0) T, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_card fun k hk ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans_eq (Finset.card_range r₀)
  have hbad_le := (Fin.sum_univ_eq_sum_range
    (fun r ↦ P.real (goodEvent m Y Ya μ γ r)ᶜ) T).symm ▸ sum_lemm_bad_event_prob_le hband T
  rw [expectedBinaryStableRegret_def]
  have hsum : ∑ t : Fin T, P.real {ω | m t.1 ω ∉ trueStableMatchings μ γ hnt} ≤
      (∑ t : Fin T, if t.1 < r₀ then (1 : ℝ) else 0) + (∑ t : Fin T, P.real (goodExplore t)) +
        ∑ t : Fin T, P.real (goodEvent m Y Ya μ γ t.1)ᶜ := by
    simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun t _ ↦ hround_prob t
  dsimp [B₀] at hexp_le; linarith

/-- For every candidate list `S`, `warmCentralizedExec` incurs `O(T^α)` binary regret for every
`α > 0` on every `1`-sub-Gaussian matching bandit instance with `HasNoTies` and `2 ≤ K`
(`proof_app_lower.tex:81`, `appendix_lower_v2.tex:21`). -/
theorem warmCentralized_regret_isBigO_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) [NeZero K]
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} (hnt : HasNoTies μ γ)
    (S : List (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (hY : ∀ T : ℕ, IsTwoSidedSubGaussianBandit ℱ P μ γ (warmCentralizedExec hNK S T Y Ya) Y Ya)
    {α : ℝ} (hα : 0 < α) :
    (fun T : ℕ ↦ expectedBinaryStableRegret P μ γ hnt T
      (fun t : Fin T ↦ warmCentralizedExec hNK S T Y Ya t.1)) =O[atTop]
      fun T : ℕ ↦ (T : ℝ) ^ α := by
  have hlog2 : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ)) ^ 2 / (T : ℝ) ^ α) atTop (𝓝 0) := by
    have hsq := ((isLittleO_log_rpow_atTop (half_pos hα)).tendsto_div_nhds_zero).pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine ((hsq.congr' (f₂ := fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ α) ?_)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (α / 2)) 2, ← Real.rpow_mul hx.le]; ring_nf
  have hlog1 := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let Cconst : ℝ := 1 + (K : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3
  let Clog : ℝ := 96 * (K : ℝ) / (admissibleGap μ γ hnt) ^ 2
  have hClog : 0 < Clog := div_pos (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < K)))
    (sq_pos_of_pos (admissibleGap_pos hN hK hnt))
  rw [Asymptotics.isBigO_iff]; refine ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    hlog2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Cconst,
    hlog1.eventually (Iio_mem_nhds (inv_pos.mpr hClog))] with T _ h1 h2 h3
  have hrpow_pos : (0 : ℝ) < (T : ℝ) ^ α :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < T)) α
  have hreg_nn : 0 ≤ expectedBinaryStableRegret P μ γ hnt T
      (fun t : Fin T ↦ warmCentralizedExec hNK S T Y Ya t.1) := by
    rw [expectedBinaryStableRegret_def]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hbd := warmCentralized_binaryRegret_le hN hNK hK hnt S Y Ya T (hY T)
  have hceil : (warmExploreRounds T : ℝ) ≤ (Real.log (T : ℝ)) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h1' : (Real.log (T : ℝ)) ^ 2 ≤ (T : ℝ) ^ α := ((div_lt_one hrpow_pos).mp h1).le
  have h3' : Clog * Real.log (T : ℝ) ≤ (T : ℝ) ^ α := by
    have h := mul_lt_mul_of_pos_left h3 hClog
    change Clog * (Real.log (T : ℝ) / (T : ℝ) ^ α) < Clog * Clog⁻¹ at h
    rw [mul_inv_cancel₀ hClog.ne', ← mul_div_assoc] at h
    exact ((div_lt_one hrpow_pos).mp h).le
  rw [Real.norm_of_nonneg hreg_nn, Real.norm_of_nonneg hrpow_pos.le]
  have hrew : (warmExploreRounds T : ℝ) + (K : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 +
      96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 =
      ((warmExploreRounds T : ℝ) - 1) + Cconst + Clog * Real.log (T : ℝ) := by
    dsimp [Cconst, Clog]; ring
  change Cconst ≤ (T : ℝ) ^ α at h2; linarith

/-- When `lockedPairs θ = Set.univ` and `S` is a nonempty list of `θ.stableMatchings` covering
all `(i, j)` pairs, `warmCentralizedExec` incurs `O(1)` expected binary regret on `θ`
(`appendix_lower_v2.tex:27–33`). -/
theorem warmCentralized_regret_O1_of_lockedPairs_eq_univ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K) [NeZero K]
    (θ : BanditParams N K) (S : List (Fin N ≃. Fin K)) (hSne : S ≠ [])
    (hS_st : ∀ M ∈ S, M ∈ θ.stableMatchings)
    (hS_cov : ∀ (i : Fin N) (j : Fin K), ∃ M ∈ S, M i = some j)
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (hY : ∀ T : ℕ, IsTwoSidedSubGaussianBandit ℱ P θ.userMeans θ.armMeans
      (warmCentralizedExec hNK S T Y Ya) Y Ya) :
    (fun T : ℕ ↦ expectedBinaryStableRegret P θ.userMeans θ.armMeans θ.noTies_means T
      (fun t : Fin T ↦ warmCentralizedExec hNK S T Y Ya t.1)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
  let Δ := fullMinGap θ.userMeans θ.armMeans θ.noTies_means
  have hΔ := fullMinGap_pos hN hK θ.noTies_means
  have hΔ_adm := fullMinGap_le_admissibleGap θ.userMeans θ.armMeans θ.noTies_means
  have hSlen := List.length_pos_of_ne_nil hSne
  let L₀ : ℝ := max 2 (2 * (S.length : ℝ) * (96 / Δ ^ 2 + 1))
  rw [Asymptotics.isBigO_iff]; refine ⟨max ((N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3) 1, ?_⟩
  filter_upwards [(eventually_ge_atTop 2).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₀)]
    with T ⟨hT2, hlog⟩
  change L₀ ≤ Real.log (T : ℝ) at hlog
  have hL2 := (le_max_left 2 _).trans hlog; have hLM := (le_max_right 2 _).trans hlog
  have hdiv : 96 * Real.log (T : ℝ) / Δ ^ 2 < ((warmExploreRounds T / S.length : ℕ) : ℝ) := by
    apply warm_lt_div_of_mul hSlen
    have := le_mul_of_one_le_right (Nat.cast_nonneg S.length) (by linarith : 1 ≤ Real.log T)
    have : (S.length : ℝ) * (96 / Δ ^ 2 + 1) * Real.log (T : ℝ) =
        (S.length : ℝ) * Real.log (T : ℝ) + (S.length : ℝ) * (96 * Real.log (T : ℝ) / Δ ^ 2) := by
      ring
    have h2 : (S.length : ℝ) * (96 / Δ ^ 2 + 1) * Real.log (T : ℝ) ≤
        (Real.log (T : ℝ) / 2) * Real.log (T : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [sq_nonneg (Real.log (T : ℝ)),
      show (Real.log (T : ℝ)) ^ 2 ≤ (warmExploreRounds T : ℝ) from Nat.le_ceil _]
  let m := warmCentralizedExec hNK S T Y Ya
  have hround_le (t : Fin T) :
      P.real {ω | m t.1 ω ∉ trueStableMatchings θ.userMeans θ.armMeans θ.noTies_means} ≤
        P.real (goodEvent m Y Ya θ.userMeans θ.armMeans t.1)ᶜ := by
    by_cases hlt : t.1 < warmExploreRounds T
    · have hemp :
          {ω | m t.1 ω ∉ trueStableMatchings θ.userMeans θ.armMeans θ.noTies_means} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        rw [← θ.stableMatchings_def]; refine hS_st _ ?_
        change warmCentralizedExec hNK S T Y Ya t.1 ω ∈ S
        rw [warmCentralizedExec_lt hNK hSne hlt]; exact List.getElem_mem _
      rw [hemp, measureReal_empty]; exact measureReal_nonneg
    · have hge : warmExploreRounds T ≤ t.1 := Nat.le_of_not_lt hlt
      refine measureReal_mono (fun ω hnot hg ↦ hnot ?_) (measure_ne_top P _)
      have hpull (i : Fin N) (j : Fin K) :
          96 * Real.log (T : ℝ) / Δ ^ 2 < (pullCount m t.1 i j ω : ℝ) := by
        refine hdiv.trans_le (Nat.cast_le.mpr ?_)
        obtain ⟨M, hM_mem, hMij⟩ := hS_cov i j
        obtain ⟨d, hd_lt, hd_eq⟩ := List.getElem_of_mem hM_mem
        let pick := fun q : Fin (warmExploreRounds T / S.length) ↦ q.1 * S.length + d
        exact warm_pullCount_ge_div pick (fun q ↦ by
          have hq : pick q < warmExploreRounds T := lt_of_lt_of_le ((show q.1 * S.length + d <
            (q.1 + 1) * S.length by rw [add_mul, one_mul]; omega).trans_le
            (Nat.mul_le_mul_right S.length q.2)) (Nat.div_mul_le_self _ _)
          refine ⟨hq.trans_le hge, ?_⟩
          have hm_q : m (pick q) ω = warmCentralizedExec hNK S T Y Ya (pick q) ω := rfl
          rw [hm_q, warmCentralizedExec_lt hNK hSne hq]
          have hmod : pick q % S.length = d := by
            dsimp [pick]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt]
          simp [hmod, hd_eq, hMij])
          fun q₁ q₂ hq ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hSlen (by dsimp [pick] at hq; omega))
      have hadm := warm_admissible_of_pull θ.noTies_means hT2 t.2 hg hΔ hΔ_adm hpull
      cases hegs : extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) with
      | none => exact absurd hadm ((lemm_explore hNK θ.noTies_means hg).mp hegs)
      | some M =>
        have hM_eq := warmCentralizedExec_ge hNK S hge Y Ya ω
        change m t.1 ω = _ at hM_eq; rw [hegs] at hM_eq
        exact hM_eq ▸
          mem_trueStableMatchings_of_goodEvent_of_extendedGS_eq_some θ.noTies_means hg hegs
  have hsum_le : expectedBinaryStableRegret P θ.userMeans θ.armMeans θ.noTies_means T
      (fun t : Fin T ↦ m t.1) ≤ (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := by
    rw [expectedBinaryStableRegret_def]
    exact (Finset.sum_le_sum fun t _ ↦ hround_le t).trans
      ((Fin.sum_univ_eq_sum_range (fun r ↦ P.real (goodEvent m Y Ya θ.userMeans θ.armMeans r)ᶜ)
        T).symm ▸ sum_lemm_bad_event_prob_le (hY T) T)
  have hreg_nn : 0 ≤ expectedBinaryStableRegret P θ.userMeans θ.armMeans θ.noTies_means T
      (fun t : Fin T ↦ m t.1) := by
    rw [expectedBinaryStableRegret_def]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  rw [Real.norm_of_nonneg hreg_nn, Real.norm_of_nonneg zero_le_one, mul_one]
  exact hsum_le.trans (le_max_left _ _)

end RegretFreeInstances

section SerialDictatorship

/-- Diagonal matching `i ↦ i` on `Fin N ≃. Fin K` for `N ≤ K` (`lower.tex:45`,
`appendix_lower_v2.tex:24`). -/
def diagMatching (N K : ℕ) (hNK : N ≤ K) : Fin N ≃. Fin K where
  toFun i := some ⟨i.1, lt_of_lt_of_le i.2 hNK⟩
  invFun j := if hj : j.1 < N then some ⟨j.1, hj⟩ else none
  inv i j := by
    constructor <;> intro h
    · split_ifs at h with hj; obtain rfl : i = ⟨j.1, hj⟩ := (Option.some.inj h).symm; rfl
    · obtain rfl : j = ⟨i.1, lt_of_lt_of_le i.2 hNK⟩ := (Option.some.inj h).symm
      rw [dite_eq_left i.2]

@[simp] theorem diagMatching_apply (N K : ℕ) (hNK : N ≤ K) (i : Fin N) :
    diagMatching N K hNK i = some ⟨i.1, lt_of_lt_of_le i.2 hNK⟩ := by rfl

@[simp] theorem diagMatching_symm_apply_of_lt {N K : ℕ} (hNK : N ≤ K) {j : Fin K} (hj : j.1 < N) :
    (diagMatching N K hNK).symm j = some ⟨j.1, hj⟩ := dite_eq_left hj

@[simp] theorem diagMatching_symm_apply_of_le {N K : ℕ} (hNK : N ≤ K) {j : Fin K} (hj : N ≤ j.1) :
    (diagMatching N K hNK).symm j = none := dite_eq_right (Nat.not_lt.mpr hj)

/-- Serial dictatorship instance with `N ≤ K`, uniform strict arm preferences `0 > 1 > …`, and
unique stable matching `diagMatching N K hNK` (`lower.tex:45`, `appendix_lower_v2.tex:24`). -/
def IsSerialDictatorship {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) : Prop :=
  (∀ (j : Fin K) (i i' : Fin N), i < i' → (θ.γ j i' : ℝ) < (θ.γ j i : ℝ)) ∧
    θ.stableMatchings = {diagMatching N K hNK}

theorem isSerialDictatorship_def {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) :
    IsSerialDictatorship θ hNK =
      ((∀ (j : Fin K) (i i' : Fin N), i < i' → (θ.γ j i' : ℝ) < (θ.γ j i : ℝ)) ∧
        θ.stableMatchings = {diagMatching N K hNK}) := by rfl

theorem isSerialDictatorship_iff {N K : ℕ} {θ : BanditParams N K} {hNK : N ≤ K} :
    IsSerialDictatorship θ hNK ↔
      (∀ (j : Fin K) (i i' : Fin N), i < i' → (θ.γ j i' : ℝ) < (θ.γ j i : ℝ)) ∧
        θ.stableMatchings = {diagMatching N K hNK} := by rfl

/-- Dominated arms `D_i(θ) = {j < i : μ_{i, j}(θ) > μ_{i, i}(θ)}` (`lower.tex:48`,
`appendix_lower_v2.tex:24`). -/
noncomputable def dominatedArms {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (i : Fin N) :
    Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun j : Fin K ↦
    (θ.μ i ⟨i.1, lt_of_lt_of_le i.2 hNK⟩ : ℝ) < (θ.μ i j : ℝ) ∧ j.1 ≤ i.1

theorem mem_dominatedArms_iff {N K : ℕ} {θ : BanditParams N K} {hNK : N ≤ K} {i : Fin N}
    {j : Fin K} : j ∈ dominatedArms θ hNK i ↔
      (θ.μ i ⟨i.1, lt_of_lt_of_le i.2 hNK⟩ : ℝ) < (θ.μ i j : ℝ) ∧ j.1 ≤ i.1 := by
  classical
  unfold dominatedArms; simp

theorem lt_of_mem_dominatedArms {N K : ℕ} {θ : BanditParams N K} {hNK : N ≤ K} {i : Fin N}
    {j : Fin K} (hj : j ∈ dominatedArms θ hNK i) : j.1 < i.1 := by
  obtain ⟨hμ, hle⟩ := mem_dominatedArms_iff.mp hj
  rcases hle.eq_or_lt with heq | hlt
  · obtain rfl : j = ⟨i.1, lt_of_lt_of_le i.2 hNK⟩ := Fin.ext heq; exact absurd hμ (lt_irrefl _)
  · exact hlt

/-- Per-user lower bound `c_{u, i}(θ)` in serial dictatorship (`lower.tex:51`). -/
noncomputable def serialUserBound {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (i : Fin N) : ℝ :=
  (∑ j ∈ (dominatedArms θ hNK i).attach,
      invBinaryKL (θ.γ j.1 i) (θ.γ j.1 ⟨j.1.1, (lt_of_mem_dominatedArms j.2).trans i.2⟩)) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i.1 < j.1),
      invBinaryKL (θ.μ i j) (θ.μ i ⟨i.1, lt_of_lt_of_le i.2 hNK⟩)

/-- Per-arm lower bound `c_{a, j}(θ)` in serial dictatorship (`lower.tex:52`). -/
noncomputable def serialArmBound {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (j : Fin K) : ℝ :=
  (∑ i ∈ (Finset.univ.filter fun i : Fin N ↦ j ∈ dominatedArms θ hNK i).attach,
      invBinaryKL (θ.γ j i.1)
        (θ.γ j ⟨j.1, (lt_of_mem_dominatedArms (Finset.mem_filter.mp i.2).2).trans i.1.2⟩)) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1),
      invBinaryKL (θ.μ i j) (θ.μ i ⟨i.1, lt_of_lt_of_le i.2 hNK⟩)

/-- Total serial-dictatorship lower bound `max(max_i c_{u, i}(θ), max_j c_{a, j}(θ))`
(`lower.tex:47`, `appendix_lower_v2.tex:53`). -/
noncomputable def serialDictatorshipBound {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) : ℝ :=
  max (⨆ i : Fin N, serialUserBound θ hNK i) (⨆ j : Fin K, serialArmBound θ hNK j)

private lemma not_mem_lockedPairs_of_sd {N K : ℕ} {θ : BanditParams N K} {hNK : N ≤ K}
    (hsd : IsSerialDictatorship θ hNK) {i : Fin N} {j : Fin K} (hne : j.1 ≠ i.1) :
    (i, j) ∉ lockedPairs θ := fun hp ↦ by
  obtain ⟨M, hM, hMp⟩ := mem_lockedPairs_iff.mp hp
  rw [hsd.2, Set.mem_singleton_iff] at hM; subst hM
  exact hne (congrArg Fin.val (Option.some.inj (hMp.symm.trans (diagMatching_apply N K hNK i))))

private lemma serial_arm_pull_lb {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K)
    (hsd : IsSerialDictatorship θ hNK) {η : (Fin N ≃. Fin K) → ℝ} (hη : IsFeasibleLower θ η)
    {i : Fin N} {j : Fin K} (hj : j ∈ dominatedArms θ hNK i) :
    invBinaryKL (θ.γ j i) (θ.γ j ⟨j.1, (lt_of_mem_dominatedArms hj).trans i.2⟩) ≤
      ∑' M : Fin N ≃. Fin K, if M i = some j then (θ.stableMatchingsᶜ).indicator η M else 0 := by
  have hjN : j.1 < N := (lt_of_mem_dominatedArms hj).trans i.2
  refine modifyArmParam_pull_lb θ hη j i
    (not_mem_lockedPairs_of_sd hsd (lt_of_mem_dominatedArms hj).ne) fun q hqIoo M hM ↦ ?_
  rw [hsd.2, Set.mem_singleton_iff] at hM; subst hM
  refine ⟨fun j' hj' ↦ ?_, fun i' hi' ↦ ?_⟩
  · obtain rfl : j' = ⟨i.1, lt_of_lt_of_le i.2 hNK⟩ :=
      Option.some.inj (hj'.symm.trans (diagMatching_apply N K hNK i))
    exact (mem_dominatedArms_iff.mp hj).1
  · obtain rfl : i' = ⟨j.1, hjN⟩ :=
      Option.some.inj (hi'.symm.trans (diagMatching_symm_apply_of_lt hNK hjN)); exact hqIoo.1

private lemma serial_user_pull_lb {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K)
    (hsd : IsSerialDictatorship θ hNK) {η : (Fin N ≃. Fin K) → ℝ} (hη : IsFeasibleLower θ η)
    {i : Fin N} {j : Fin K} (hij : i.1 < j.1) :
    invBinaryKL (θ.μ i j) (θ.μ i ⟨i.1, lt_of_lt_of_le i.2 hNK⟩) ≤
      ∑' M : Fin N ≃. Fin K, if M i = some j then (θ.stableMatchingsᶜ).indicator η M else 0 := by
  refine modifyUserParam_pull_lb θ hη i j (not_mem_lockedPairs_of_sd hsd hij.ne')
    fun q hqIoo M hM ↦ ?_
  rw [hsd.2, Set.mem_singleton_iff] at hM; subst hM
  refine ⟨fun j' hj' ↦ ?_, fun i' hi' ↦ ?_⟩
  · obtain rfl : j' = ⟨i.1, lt_of_lt_of_le i.2 hNK⟩ :=
      Option.some.inj (hj'.symm.trans (diagMatching_apply N K hNK i)); exact hqIoo.1
  · by_cases hjN : j.1 < N
    · obtain rfl : i' = ⟨j.1, hjN⟩ :=
        Option.some.inj (hi'.symm.trans (diagMatching_symm_apply_of_lt hNK hjN))
      exact hsd.1 j i ⟨j.1, hjN⟩ hij
    · rw [diagMatching_symm_apply_of_le hNK (Nat.le_of_not_lt hjN)] at hi'; cases hi'

private lemma ciSup_le_of_nonneg {α : Type*} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, f a ≤ c) : (⨆ a, f a) ≤ c := by
  rcases isEmpty_or_nonempty α with _ | _ <;> [simp [hc]; exact ciSup_le h]

theorem serialDictatorshipBound_le_primalLowerVal {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K)
    (hsd : IsSerialDictatorship θ hNK) :
    serialDictatorshipBound θ hNK ≤ primalLowerVal θ := by
  classical
  refine le_primalLowerVal_of_forall fun η hη ↦ ?_
  have hη_nn := (isFeasibleLower_iff_matchKL.mp hη).1
  have htot_nn := tsum_compl_indicator_nonneg θ.stableMatchings hη_nn
  let w : Fin N → Fin K → ℝ := fun i j ↦
    ∑' M : Fin N ≃. Fin K, if M i = some j then (θ.stableMatchingsᶜ).indicator η M else 0
  have hw_nn := tsum_ite_compl_indicator_nonneg θ.stableMatchings hη_nn
  refine max_le (ciSup_le_of_nonneg htot_nn fun i ↦ ?_) (ciSup_le_of_nonneg htot_nn fun j ↦ ?_)
  · have hdisj : Disjoint (dominatedArms θ hNK i) (Finset.univ.filter fun j : Fin K ↦ i.1 < j.1) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (lt_of_mem_dominatedArms hj1).not_ge (Finset.mem_filter.mp hj2).2.le
    have hsum_u := Finset.sum_le_univ_sum_of_nonneg (hw_nn i)
      (s := dominatedArms θ hNK i ∪ Finset.univ.filter fun j : Fin K ↦ i.1 < j.1)
    rw [Finset.sum_union hdisj] at hsum_u
    exact (add_le_add ((Finset.sum_attach (dominatedArms θ hNK i) (fun j ↦ w i j)).symm ▸
        Finset.sum_le_sum fun j _ ↦ serial_arm_pull_lb θ hNK hsd hη j.2)
      (Finset.sum_le_sum fun j hj ↦ serial_user_pull_lb θ hNK hsd hη
        (Finset.mem_filter.mp hj).2)).trans (hsum_u.trans (sum_pullSum_le hη_nn (fun M ↦ M i)))
  · let Dc := Finset.univ.filter fun i : Fin N ↦ j ∈ dominatedArms θ hNK i
    have hdisj : Disjoint Dc (Finset.univ.filter fun i : Fin N ↦ i.1 < j.1) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ (lt_of_mem_dominatedArms
        (Finset.mem_filter.mp hi1).2).not_ge (Finset.mem_filter.mp hi2).2.le
    have hsum_u := Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hw_nn i j)
      (s := Dc ∪ Finset.univ.filter fun i : Fin N ↦ i.1 < j.1)
    rw [Finset.sum_union hdisj] at hsum_u
    exact (add_le_add ((Finset.sum_attach Dc (fun i ↦ w i j)).symm ▸ Finset.sum_le_sum fun i _ ↦
        serial_arm_pull_lb θ hNK hsd hη (Finset.mem_filter.mp i.2).2)
      (Finset.sum_le_sum fun i hi ↦ serial_user_pull_lb θ hNK hsd hη
        (Finset.mem_filter.mp hi).2)).trans (hsum_u.trans (sum_col_pullSum_le hη_nn j))

/-- **Corollary (Serial Dictatorship, `EReal` form, `lower.tex:44–54`)**. -/
theorem corr_serial_dictatorship_ereal {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    (hNK : N ≤ K) (hsd : IsSerialDictatorship θ hNK) {π : Policy N K}
    (hgood : IsUniformlyGood π) :
    (serialDictatorshipBound θ hNK : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal)) atTop :=
  (EReal.coe_le_coe_iff.mpr (serialDictatorshipBound_le_primalLowerVal θ hNK hsd)).trans
    (thm_centralized_lower_combes_ereal θ hθ hgood)

/-- **Corollary (Serial Dictatorship, `ℝ` `Filter.liminf` form, `lower.tex:44–54`)**. -/
theorem corr_serial_dictatorship {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    (hNK : N ≤ K) (hsd : IsSerialDictatorship θ hNK) {π : Policy N K} (hgood : IsUniformlyGood π)
    (hcob : Filter.IsCoboundedUnder (fun x₁ x₂ ↦ x₂ ≤ x₁) atTop
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T)) :
    serialDictatorshipBound θ hNK ≤
      Filter.liminf (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T) atTop :=
  (serialDictatorshipBound_le_primalLowerVal θ hNK hsd).trans
    (thm_centralized_lower_combes θ hθ hgood hcob)

/-- **Corollary (Serial Dictatorship, asymptotic `eventually` form, `lower.tex:44–54`)**. -/
theorem corr_serial_dictatorship_eventually {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    (hNK : N ≤ K) (hsd : IsSerialDictatorship θ hNK) {π : Policy N K} (hgood : IsUniformlyGood π)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop,
      serialDictatorshipBound θ hNK - ε ≤ expectedBinaryRegretPolicy π θ T / Real.log T := by
  filter_upwards [thm_centralized_lower_combes_eventually θ hθ hgood hε] with T hT
  linarith [serialDictatorshipBound_le_primalLowerVal θ hNK hsd]

private noncomputable def p15 : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
private noncomputable def p25 : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
private noncomputable def p35 : unitInterval := ⟨3 / 5, by norm_num, by norm_num⟩
private noncomputable def p45 : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩

private lemma twoThree_inj3 {a b c d e f : unitInterval} (hab : (a : ℝ) ≠ b) (hac : (a : ℝ) ≠ c)
    (hbc : (b : ℝ) ≠ c) (hde : (d : ℝ) ≠ e) (hdf : (d : ℝ) ≠ f) (hef : (e : ℝ) ≠ f) :
    ∀ i : Fin 2, Function.Injective fun j : Fin 3 ↦
      ((if i = 0 then (if j = 0 then a else if j = 1 then b else c)
        else (if j = 0 then d else if j = 1 then e else f) : unitInterval) : ℝ) := by
  intro i j₁ j₂ h; by_contra hne
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at h <;> first
    | exact absurd rfl hne | exact absurd h hab | exact absurd h.symm hab
    | exact absurd h hac | exact absurd h.symm hac | exact absurd h hbc | exact absurd h.symm hbc
    | exact absurd h hde | exact absurd h.symm hde | exact absurd h hdf | exact absurd h.symm hdf
    | exact absurd h hef | exact absurd h.symm hef

/-- Non-vacuity witness for serial dictatorship on `Fin 2 × Fin 3`: an interior instance with
`(0 : Fin 3) ∈ dominatedArms θ (by decide) 1` and strictly positive `serialDictatorshipBound`. -/
theorem exists_pos_serialDictatorshipBound :
    ∃ θ : BanditParams 2 3, θ.isInterior ∧ IsSerialDictatorship θ (by decide : 2 ≤ 3) ∧
      (0 : Fin 3) ∈ dominatedArms θ (by decide : 2 ≤ 3) 1 ∧
      0 < serialDictatorshipBound θ (by decide : 2 ≤ 3) := by
  let μ : Fin 2 → Fin 3 → unitInterval := fun i j ↦
    if i = 0 then (if j = 0 then p35 else if j = 1 then p25 else p15)
    else (if j = 0 then p45 else if j = 1 then p25 else p15)
  let γ : Fin 3 → Fin 2 → unitInterval := fun _ i ↦ if i = 0 then p45 else p15
  let θ : BanditParams 2 3 := ⟨μ, γ, (hasNoTies_iff).mpr
    ⟨twoThree_inj3 (by norm_num [p25, p35]) (by norm_num [p15, p35]) (by norm_num [p15, p25])
      (by norm_num [p25, p45]) (by norm_num [p15, p45]) (by norm_num [p15, p25]),
     fun _ i₁ i₂ h ↦ by fin_cases i₁ <;> fin_cases i₂ <;>
       first | rfl | (dsimp only [γ] at h; norm_num [p15, p45] at h)⟩⟩
  have hint : θ.isInterior := (BanditParams.isInterior_iff θ).mpr fun i j ↦ by
    constructor <;> fin_cases i <;> fin_cases j <;> norm_num [θ, μ, γ, p15, p25, p35, p45]
  have hdiag : diagMatching 2 3 (by decide) ∈ θ.stableMatchings := by
    rw [BanditParams.mem_stableMatchings_iff, isStableMatching_iff]; intro i j hblk
    rcases isBlockingPair_iff.mp hblk with ⟨hu, ha⟩
    have hu_lt := (BanditParams.userRank_lt_iff _).mp
      (userStrictlyPrefers_iff.mp hu _ (diagMatching_apply 2 3 (by decide) i))
    fin_cases i <;> fin_cases j <;> try exact lt_irrefl _ hu_lt
    · norm_num [θ, μ, p25, p35] at hu_lt
    · norm_num [θ, μ, p15, p35] at hu_lt
    · have ha_lt := (BanditParams.armRank_lt_iff _).mp (armStrictlyPrefers_iff.mp ha 0
        (diagMatching_symm_apply_of_lt (by decide) (by decide : (0 : Fin 3).1 < 2)))
      norm_num [θ, γ, p15, p45] at ha_lt
    · norm_num [θ, μ, p15, p25] at hu_lt
  have huniq : θ.stableMatchings = {diagMatching 2 3 (by decide)} := by
    ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ (Set.mem_singleton_iff.mp hM) ▸ hdiag⟩
    have hM' := θ.mem_stableMatchings_iff.mp hM
    have h0 : M 0 = some 0 := by
      rcases Option.isSome_iff_exists.mp
        (isSome_of_isStableMatching_of_card_le hM' (by decide) 0) with ⟨j, hj⟩
      have hbad (h1 : j = 1 ∨ j = 2) : False := isStableMatching_iff.mp hM' 0 0
        (isBlockingPair_iff.mpr ⟨userStrictlyPrefers_iff.mpr fun j' hj' ↦ by
          obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hj)
          rw [BanditParams.userRank_lt_iff]
          rcases h1 with rfl | rfl <;> norm_num [θ, μ, p15, p25, p35],
         armStrictlyPrefers_iff.mpr fun i' hi' ↦ by
          fin_cases i'
          · exact absurd ((M.eq_some_iff.mp hi').symm.trans hj)
              (by rcases h1 with rfl | rfl <;> decide)
          · rw [BanditParams.armRank_lt_iff]; norm_num [θ, γ, p15, p45]⟩)
      fin_cases j <;> [exact hj; exact absurd (Or.inl rfl) hbad; exact absurd (Or.inr rfl) hbad]
    have h1 : M 1 = some 1 := by
      rcases Option.isSome_iff_exists.mp
        (isSome_of_isStableMatching_of_card_le hM' (by decide) 1) with ⟨j, hj⟩
      fin_cases j
      · exact absurd ((M.eq_some_iff.mpr h0).symm.trans (M.eq_some_iff.mpr hj)) (by decide)
      · exact hj
      · exfalso; exact isStableMatching_iff.mp hM' 1 1 (isBlockingPair_iff.mpr
          ⟨userStrictlyPrefers_iff.mpr fun j' hj' ↦ by
            obtain rfl : j' = 2 := Option.some.inj (hj'.symm.trans hj)
            rw [BanditParams.userRank_lt_iff]; norm_num [θ, μ, p15, p25],
           armStrictlyPrefers_iff.mpr fun i' hi' ↦ by
            fin_cases i' <;> exact absurd ((M.eq_some_iff.mp hi').symm.trans (by assumption))
              (by decide)⟩)
    rw [Set.mem_singleton_iff]; ext i; fin_cases i <;> simp [h0, h1, diagMatching]
  have hsd : IsSerialDictatorship θ (by decide : 2 ≤ 3) :=
    ⟨fun _ i i' hii' ↦ by fin_cases i <;> fin_cases i' <;> simp at hii'; norm_num [θ, γ, p15, p45],
      huniq⟩
  have hdom : (0 : Fin 3) ∈ dominatedArms θ (by decide : 2 ≤ 3) 1 := by
    rw [mem_dominatedArms_iff]; norm_num [θ, μ, p25, p45]
  have hpos : 0 < serialDictatorshipBound θ (by decide : 2 ≤ 3) := by
    have hkl : 0 < invBinaryKL (θ.γ 0 1) (θ.γ 0 0) :=
      invBinaryKL_pos_of_ne (by norm_num [θ, γ, p45]) (by norm_num [θ, γ, p15, p45])
    have hterm : invBinaryKL (θ.γ 0 1) (θ.γ 0 0) ≤
        ∑ j ∈ (dominatedArms θ (by decide : 2 ≤ 3) 1).attach,
          invBinaryKL (θ.γ j.1 1)
            (θ.γ j.1 ⟨j.1.1, lt_of_lt_of_le (lt_of_mem_dominatedArms j.2) (by decide)⟩) :=
      Finset.single_le_sum (f := fun j : {j : Fin 3 // j ∈ dominatedArms θ (by decide) 1} ↦
        invBinaryKL (θ.γ j.1 1)
          (θ.γ j.1 ⟨j.1.1, lt_of_lt_of_le (lt_of_mem_dominatedArms j.2) (by decide)⟩))
        (fun _ _ ↦ invBinaryKL_nonneg _ _) (Finset.mem_attach _ ⟨0, hdom⟩)
    have hle1 : invBinaryKL (θ.γ 0 1) (θ.γ 0 0) ≤ serialUserBound θ (by decide) 1 :=
      le_add_of_le_of_nonneg hterm (Finset.sum_nonneg fun _ _ ↦ invBinaryKL_nonneg _ _)
    exact lt_of_lt_of_le hkl
      (hle1.trans ((le_ciSup (Finite.bddAbove_range _) (1 : Fin 2)).trans (le_max_left _ _)))
  exact ⟨θ, hint, hsd, hdom, hpos⟩

end SerialDictatorship

section RedundantArms

/-- Arms `j : Fin K` appearing in no stable matching of `θ` (`lower.tex:60–61`). -/
noncomputable def redundantArms {N K : ℕ} (θ : BanditParams N K) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun j : Fin K ↦ ∀ i : Fin N, (i, j) ∉ lockedPairs θ

theorem mem_redundantArms_iff {N K : ℕ} {θ : BanditParams N K} {j : Fin K} :
    j ∈ redundantArms θ ↔ ∀ i : Fin N, (i, j) ∉ lockedPairs θ := by
  classical
  unfold redundantArms; simp

theorem redundantArms_symm_eq_none {N K : ℕ} {θ : BanditParams N K} {j : Fin K}
    (hj : j ∈ redundantArms θ) {M : Fin N ≃. Fin K} (hM : M ∈ θ.stableMatchings) :
    M.symm j = none := by
  cases hm : M.symm j with
  | none => rfl
  | some i => exact False.elim ((mem_redundantArms_iff.mp hj i)
      (mem_lockedPairs_iff.mpr ⟨M, hM, M.eq_some_iff.mp hm⟩))

theorem redundantArms_nonempty_of_lt {N K : ℕ} (θ : BanditParams N K) (hNK : N < K) :
    (redundantArms θ).Nonempty := by
  classical
  obtain ⟨M, hM⟩ := θ.nonempty_stableMatchings
  let used : Finset (Fin K) := Finset.univ.biUnion fun i : Fin N ↦ (M i).toFinset
  have hcard_le : used.card ≤ N := Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun i _ ↦ (by cases M i <;> simp : (M i).toFinset.card ≤ 1)).trans
      (by simp))
  obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show used.card < (Finset.univ : Finset (Fin K)).card by simpa using hcard_le.trans_lt hNK)
  refine ⟨j, mem_redundantArms_iff.mpr fun i hp ↦ ?_⟩
  obtain ⟨M', hM', hM'ij⟩ := mem_lockedPairs_iff.mp hp
  have hsymm := symm_isSome_eq_of_isStableMatching (θ.mem_stableMatchings_iff.mp hM')
    (θ.mem_stableMatchings_iff.mp hM) j
  have hnone : M.symm j = none := by
    cases hm : M.symm j with
    | none => rfl
    | some i₀ => exact absurd (Finset.mem_biUnion.mpr
        ⟨i₀, Finset.mem_univ _, by simp [M.eq_some_iff.mp hm]⟩) hj_not
  simp [M'.eq_some_iff.mpr hM'ij, hnone] at hsymm

theorem lt_of_mem_redundantArms_of_mem_lockedPairs {N K : ℕ} {θ : BanditParams N K}
    {i : Fin N} {j j' : Fin K} (hj : j ∈ redundantArms θ) (hj' : (i, j') ∈ lockedPairs θ) :
    (θ.μ i j : ℝ) < (θ.μ i j' : ℝ) := by
  obtain ⟨M, hM, hMij'⟩ := mem_lockedPairs_iff.mp hj'; by_contra hnot
  have hinj : (θ.μ i j : ℝ) ≠ (θ.μ i j' : ℝ) := fun h ↦
    mem_redundantArms_iff.mp hj i (θ.noTies.user_inj i h ▸ hj')
  exact isStableMatching_iff.mp (θ.mem_stableMatchings_iff.mp hM) i j
    (isBlockingPair_iff.mpr ⟨userStrictlyPrefers_iff.mpr fun j₀ hj₀ ↦ by
      obtain rfl : j₀ = j' := Option.some.inj (hj₀.symm.trans hMij')
      exact (BanditParams.userRank_lt_iff _).mpr (lt_of_le_of_ne (not_lt.mp hnot) hinj.symm),
     armStrictlyPrefers_iff.mpr fun _ hi₀ ↦ by
      rw [redundantArms_symm_eq_none hj hM] at hi₀; cases hi₀⟩)

private lemma exists_bestLockedArm {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (i : Fin N) :
    ∃ j : Fin K, (i, j) ∈ lockedPairs θ ∧
      ∀ j' : Fin K, (i, j') ∈ lockedPairs θ → (θ.μ i j' : ℝ) ≤ (θ.μ i j : ℝ) := by
  classical
  have hne : (Finset.univ.filter fun j : Fin K ↦ (i, j) ∈ lockedPairs θ).Nonempty := by
    obtain ⟨M, hM⟩ := θ.nonempty_stableMatchings
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (isSome_of_isStableMatching_of_card_le
      (θ.mem_stableMatchings_iff.mp hM) (by simpa using hNK) i)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_lockedPairs_iff.mpr ⟨M, hM, hj⟩⟩⟩
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image _ (fun j ↦ (θ.μ i j : ℝ)) hne
  exact ⟨j, (Finset.mem_filter.mp hj_mem).2,
    fun j' hj' ↦ hj_max j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)⟩

/-- Unique arm `j*(i)` maximizing `μ_{i, j}(θ)` over `(i, j) ∈ lockedPairs θ` (`lower.tex:59`). -/
noncomputable def bestLockedArm {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (i : Fin N) :
    Fin K := (exists_bestLockedArm θ hNK i).choose

theorem bestLockedArm_mem_lockedPairs {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (i : Fin N) :
    (i, bestLockedArm θ hNK i) ∈ lockedPairs θ := (exists_bestLockedArm θ hNK i).choose_spec.1

theorem le_bestLockedArm {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (i : Fin N) {j : Fin K}
    (hj : (i, j) ∈ lockedPairs θ) : (θ.μ i j : ℝ) ≤ (θ.μ i (bestLockedArm θ hNK i) : ℝ) :=
  (exists_bestLockedArm θ hNK i).choose_spec.2 j hj

/-- Per-user lower bound `c_{u, i}(θ)` in the redundant-arm case (`lower.tex:64`). -/
noncomputable def redundantUserBound {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (i : Fin N) :
    ℝ := ∑ j ∈ redundantArms θ, invBinaryKL (θ.μ i j) (θ.μ i (bestLockedArm θ hNK i))

/-- Per-arm lower bound `c_{a, j}(θ)` in the redundant-arm case (`lower.tex:65`). -/
noncomputable def redundantArmBound {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) (j : Fin K) :
    ℝ := ∑ i : Fin N, invBinaryKL (θ.μ i j) (θ.μ i (bestLockedArm θ hNK i))

/-- Total redundant-arm lower bound (`lower.tex:60–61`). -/
noncomputable def redundantArmBoundTotal {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K) : ℝ :=
  max (⨆ i : Fin N, redundantUserBound θ hNK i)
    (⨆ j ∈ redundantArms θ, redundantArmBound θ hNK j)

private lemma redundant_pair_pull_lb {N K : ℕ} (θ : BanditParams N K) (hNK : N ≤ K)
    {η : (Fin N ≃. Fin K) → ℝ} (hη : IsFeasibleLower θ η) {i : Fin N} {j : Fin K}
    (hj : j ∈ redundantArms θ) : invBinaryKL (θ.μ i j) (θ.μ i (bestLockedArm θ hNK i)) ≤
      ∑' M : Fin N ≃. Fin K, if M i = some j then (θ.stableMatchingsᶜ).indicator η M else 0 :=
  modifyUserParam_pull_lb θ hη i j (q₀ := θ.μ i (bestLockedArm θ hNK i))
    (mem_redundantArms_iff.mp hj i) fun _ hqIoo M hM ↦
      ⟨fun _ hj' ↦ (le_bestLockedArm θ hNK i (mem_lockedPairs_iff.mpr ⟨M, hM, hj'⟩)).trans_lt
        hqIoo.1, fun _ hi' ↦ by rw [redundantArms_symm_eq_none hj hM] at hi'; cases hi'⟩

theorem redundantArmBoundTotal_le_primalLowerVal {N K : ℕ} (θ : BanditParams N K) (hN : 1 ≤ N)
    (hNK : N < K) : redundantArmBoundTotal θ hNK.le ≤ primalLowerVal θ := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine le_primalLowerVal_of_forall fun η hη ↦ ?_
  have hη_nn := (isFeasibleLower_iff_matchKL.mp hη).1
  have htot_nn := tsum_compl_indicator_nonneg θ.stableMatchings hη_nn
  refine max_le (ciSup_le fun i ↦ (Finset.sum_le_sum fun j hj ↦
    redundant_pair_pull_lb θ hNK.le hη hj).trans ((Finset.sum_le_univ_sum_of_nonneg
      (tsum_ite_compl_indicator_nonneg θ.stableMatchings hη_nn i)).trans
        (sum_pullSum_le hη_nn (fun M ↦ M i)))) (ciSup_le_of_nonneg htot_nn fun j ↦ ?_)
  by_cases hj : j ∈ redundantArms θ
  · simp only [hj, ciSup_pos]
    exact (Finset.sum_le_sum fun _ _ ↦ redundant_pair_pull_lb θ hNK.le hη hj).trans
      (sum_col_pullSum_le hη_nn j)
  · simp only [hj, Real.iSup_of_isEmpty]; exact htot_nn

/-- **Corollary (Redundant Arms, `EReal` form, `lower.tex:56–65`)**. -/
theorem corr_redundant_arm_ereal {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    (hN : 1 ≤ N) (hNK : N < K) {π : Policy N K} (hgood : IsUniformlyGood π) :
    (redundantArmBoundTotal θ hNK.le : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal)) atTop :=
  (EReal.coe_le_coe_iff.mpr (redundantArmBoundTotal_le_primalLowerVal θ hN hNK)).trans
    (thm_centralized_lower_combes_ereal θ hθ hgood)

/-- **Corollary (Redundant Arms, `ℝ` `Filter.liminf` form, `lower.tex:56–65`)**. -/
theorem corr_redundant_arm {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    (hN : 1 ≤ N) (hNK : N < K) {π : Policy N K} (hgood : IsUniformlyGood π)
    (hcob : Filter.IsCoboundedUnder (fun x₁ x₂ ↦ x₂ ≤ x₁) atTop
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T)) :
    redundantArmBoundTotal θ hNK.le ≤
      Filter.liminf (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T) atTop :=
  (redundantArmBoundTotal_le_primalLowerVal θ hN hNK).trans
    (thm_centralized_lower_combes θ hθ hgood hcob)

/-- **Corollary (Redundant Arms, asymptotic `eventually` form, `lower.tex:56–65`)**. -/
theorem corr_redundant_arm_eventually {N K : ℕ} (θ : BanditParams N K) (hθ : θ.isInterior)
    (hN : 1 ≤ N) (hNK : N < K) {π : Policy N K} (hgood : IsUniformlyGood π) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop,
      redundantArmBoundTotal θ hNK.le - ε ≤ expectedBinaryRegretPolicy π θ T / Real.log T := by
  filter_upwards [thm_centralized_lower_combes_eventually θ hθ hgood hε] with T hT
  linarith [redundantArmBoundTotal_le_primalLowerVal θ hN hNK]

/-- Non-vacuity witness for redundant arms on `Fin 2 × Fin 3`: an interior instance with
two distinct stable matchings on `{0, 1}`, redundant arm `2`, and `0 < redundantArmBoundTotal`. -/
theorem exists_pos_redundantArmBoundTotal :
    ∃ θ : BanditParams 2 3, θ.isInterior ∧ (2 : Fin 3) ∈ redundantArms θ ∧
      (∃ M₁ M₂ : Fin 2 ≃. Fin 3, M₁ ≠ M₂ ∧
        M₁ ∈ θ.stableMatchings ∧ M₂ ∈ θ.stableMatchings) ∧
      0 < redundantArmBoundTotal θ (by decide : 2 ≤ 3) := by
  let μ : Fin 2 → Fin 3 → unitInterval := fun i j ↦
    if i = 0 then (if j = 0 then p45 else if j = 1 then p25 else p15)
    else (if j = 0 then p25 else if j = 1 then p45 else p15)
  let γ : Fin 3 → Fin 2 → unitInterval := fun j i ↦
    if j = 0 then (if i = 0 then p25 else p45) else (if i = 0 then p45 else p25)
  let θ : BanditParams 2 3 := ⟨μ, γ, (hasNoTies_iff).mpr
    ⟨twoThree_inj3 (by norm_num [p25, p45]) (by norm_num [p15, p45]) (by norm_num [p15, p25])
      (by norm_num [p25, p45]) (by norm_num [p15, p25]) (by norm_num [p15, p45]),
     fun j i₁ i₂ h ↦ by fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
       first | rfl | (dsimp only [γ] at h; norm_num [p25, p45] at h)⟩⟩
  have hint : θ.isInterior := (BanditParams.isInterior_iff θ).mpr fun i j ↦ by
    constructor <;> fin_cases i <;> fin_cases j <;> norm_num [θ, μ, γ, p15, p25, p45]
  let M₁ : Fin 2 ≃. Fin 3 := diagMatching 2 3 (by decide)
  let M₂ : Fin 2 ≃. Fin 3 :=
    { toFun := fun i ↦ if i = 0 then some 1 else some 0
      invFun := fun j ↦ if j = 0 then some 1 else if j = 1 then some 0 else none
      inv := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide }
  have hM₁ : M₁ ∈ θ.stableMatchings := by
    rw [BanditParams.mem_stableMatchings_iff, isStableMatching_iff]; intro i j hblk
    have hu_lt := (BanditParams.userRank_lt_iff _).mp
      (userStrictlyPrefers_iff.mp (isBlockingPair_iff.mp hblk).1 _ (diagMatching_apply 2 3 _ i))
    fin_cases i <;> fin_cases j <;> norm_num [θ, μ, p15, p25, p45] at hu_lt
  have hM₂ : M₂ ∈ θ.stableMatchings := by
    rw [BanditParams.mem_stableMatchings_iff, isStableMatching_iff]; intro i j hblk
    rcases isBlockingPair_iff.mp hblk with ⟨hu, ha⟩
    have h0 : M₂ 0 = some 1 := rfl; have h1 : M₂ 1 = some 0 := rfl
    fin_cases i <;> fin_cases j
    · have := (BanditParams.armRank_lt_iff _).mp
        (armStrictlyPrefers_iff.mp ha 1 (M₂.eq_some_iff.mpr h1)); norm_num [θ, γ, p25, p45] at this
    · exact lt_irrefl _ ((BanditParams.userRank_lt_iff _).mp (userStrictlyPrefers_iff.mp hu 1 h0))
    · have := (BanditParams.userRank_lt_iff _).mp (userStrictlyPrefers_iff.mp hu 1 h0)
      norm_num [θ, μ, p15, p25] at this
    · exact lt_irrefl _ ((BanditParams.userRank_lt_iff _).mp (userStrictlyPrefers_iff.mp hu 0 h1))
    · have := (BanditParams.armRank_lt_iff _).mp
        (armStrictlyPrefers_iff.mp ha 0 (M₂.eq_some_iff.mpr h0)); norm_num [θ, γ, p25, p45] at this
    · have := (BanditParams.userRank_lt_iff _).mp (userStrictlyPrefers_iff.mp hu 0 h1)
      norm_num [θ, μ, p15, p25] at this
  have hred2 : (2 : Fin 3) ∈ redundantArms θ := mem_redundantArms_iff.mpr fun i hp ↦ by
    obtain ⟨M, hM, hMi2⟩ := mem_lockedPairs_iff.mp hp
    have heq := symm_isSome_eq_of_isStableMatching (θ.mem_stableMatchings_iff.mp hM)
      (θ.mem_stableMatchings_iff.mp hM₁) 2
    have hnone : M₁.symm 2 = none := diagMatching_symm_apply_of_le (by decide) (by decide)
    simp [M.eq_some_iff.mpr hMi2, hnone] at heq
  have hpos : 0 < redundantArmBoundTotal θ (by decide : 2 ≤ 3) := by
    let jstar := bestLockedArm θ (by decide : 2 ≤ 3) 0
    have hkl : 0 < invBinaryKL (θ.μ 0 2) (θ.μ 0 jstar) := invBinaryKL_pos_of_ne
      ((BanditParams.isInterior_iff θ).mp hint 0 jstar).1
      (lt_of_mem_redundantArms_of_mem_lockedPairs hred2
        (bestLockedArm_mem_lockedPairs θ (by decide : 2 ≤ 3) 0)).ne
    have hle : invBinaryKL (θ.μ 0 2) (θ.μ 0 jstar) ≤ redundantUserBound θ (by decide : 2 ≤ 3) 0 :=
      Finset.single_le_sum (fun _ _ ↦ invBinaryKL_nonneg _ _) hred2
    exact lt_of_lt_of_le hkl
      (hle.trans ((le_ciSup (Finite.bddAbove_range _) (0 : Fin 2)).trans (le_max_left _ _)))
  exact ⟨θ, hint, hred2, ⟨M₁, M₂, fun h ↦ by
    have : M₁ 0 = M₂ 0 := congrArg (fun M ↦ M 0) h; simp [M₁, M₂] at this, hM₁, hM₂⟩, hpos⟩

end RedundantArms

end Papers.arxiv_2506_15926
