module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Haim Permuter, Flavio P. Calmon, "Optimized Couplings for Watermarking
   Large Language Models", arXiv:2505.08878 (v1), https://arxiv.org/abs/2505.08878. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08878.PartitionOptimization

/-!
# Hypergeometric Closed Forms and Special-Regime Optimal Max-Min Detection

Formalizes the exact hypergeometric closed form for `minimaxDetection` under balanced random
partitions (`\label{thm:optimal_maxmin_detection}`), the $\lambda = 1 / k$ binomial-ratio
reduction, the two-atom identity and binary balanced-class maximizer (`\label{eq:Rd_k2}`,
`\label{eq:alpha*_k2}`), and the piecewise closed form on $[1 / 3, 1]$ for $k = 2$
(`\label{eq:opt_b_thm}`) under standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2505.08878v1`)
- §3.3 (`\label{thm:optimal_maxmin_detection}`, `main_arxiv.tex` lines 606–620) & Appendix
  (`appendix.tex` lines 522–545): `hypergeomColorL1Dev`,
  `subsetL1Avg_adversarialDist_eq_hypergeomColorL1Dev`,
  `expectedPartitionL1Dev_adversarialDist_permClassDist_eq`,
  `expectedPartitionL1Dev_adversarialDist_balanced_eq`, `thm_optimal_maxmin_detection`,
  `mem_permClass_balancedMultiplicity_fin_two`, `minimaxDetection_at_inv_card`.
- §3.3 (`\label{eq:opt_b_thm}`, `main_arxiv.tex` lines 622–635) & Appendix (`\label{eq:Rd_k2}`,
  `\label{eq:alpha*_k2}`, `appendix.tex` lines 546–613):
  `expectedPartitionL1Dev_adversarialDist_balanced_inv_card`, `cor_optimal_maxmin_inv_card`,
  `distinctFirstTwoProb`, `distinctFirstTwoProb_permClassDist_fin_two`,
  `distinctFirstTwoProb_permClassDist_fin_two_le_balanced`,
  `expectedCCDetection_adversarialDist_permClassDist_ge_half`,
  `cor_optimal_maxmin_fin_two_ge_half`, `cor_optimal_maxmin_fin_two_third_to_half`,
  `cor_optimal_maxmin_fin_two`.
-/

public section
namespace Papers.arxiv_2505_08878
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Finset Nat

section PrefixHelpers
private lemma indicator_eq_ite_val {α S : Type*} [DecidableEq S] (b : α → S) (s : S)
    (q : α → ℝ) (x : α) {v : ℝ} (hq : q x = v) :
    {y : α | b y = s}.indicator q x = if b x = s then v else 0 := by
  by_cases h : b x = s
  · rw [Set.indicator_of_mem h, hq, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
private lemma sum_fin_eq_sum_prefix_of_eq_zero {m r : ℕ} (hr : r ≤ m) (f : Fin m → ℝ)
    (hz : ∀ x : Fin m, r ≤ x.1 → f x = 0) :
    ∑ x : Fin m, f x = ∑ i : Fin r, f (i.castLE hr) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : Fin m ↦ x.1 < r))
    fun x _ hx ↦ by
      rw [Finset.mem_filter, not_and] at hx
      exact hz x (Nat.le_of_not_lt (hx (Finset.mem_univ x)))]
  exact Finset.sum_bij (fun (x : Fin m) hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    (fun i _ ↦ ⟨i.castLE hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)
private lemma sum_permClassDist_prefix_eq {m k r : ℕ} {n : Fin k → ℕ} (hn : ∑ s, n s = m)
    (hr : r ≤ m) (g : (Fin r → Fin k) → ℝ) :
    ∑ b : Fin m → Fin k, permClassDist n b * g (fun i : Fin r ↦ b (i.castLE hr)) =
      ∑ b₀ : Fin r → Fin k, urnWithoutReplacementDist n r b₀ * g b₀ := by
  simp_rw [permClassDist_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_fiberwise_of_maps_to (s := permClass (m := m) n)
      (t := (Finset.univ : Finset (Fin r → Fin k)))
      (g := fun b : Fin m → Fin k ↦ fun i : Fin r ↦ b (i.castLE hr))
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
    urnWithoutReplacementDist_eq_sum_permClass n hn hr]
private lemma exists_perm_fin_two_of_colorCounts_eq {m : ℕ} {b₀ b : Fin m → Fin 2}
    (hcnt : colorCounts b = colorCounts b₀) : ∃ τ : Equiv.Perm (Fin m), b₀ ∘ τ = b := by
  classical
  have hc0 : #(Finset.univ.filter fun i : Fin m ↦ b i = 0) =
      #(Finset.univ.filter fun i : Fin m ↦ b₀ i = 0) := by
    simpa [colorCounts_apply] using congr_fun hcnt 0
  have hs0 : Fintype.card {i : Fin m // b i = 0} = Fintype.card {i : Fin m // b₀ i = 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hc0]
  have hs1 : Fintype.card {i : Fin m // ¬ b i = 0} = Fintype.card {i : Fin m // ¬ b₀ i = 0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hs0]
  let e₀ := Fintype.equivOfCardEq hs0; let e₁ := Fintype.equivOfCardEq hs1
  refine ⟨{ toFun := fun i ↦ if hi : b i = 0 then (e₀ ⟨i, hi⟩).1 else (e₁ ⟨i, hi⟩).1
            invFun := fun j ↦ if hj : b₀ j = 0 then (e₀.symm ⟨j, hj⟩).1 else (e₁.symm ⟨j, hj⟩).1
            left_inv := fun i ↦ by
              by_cases hi : b i = 0 <;> simp only [hi, ↓reduceDIte, (e₀ _).2, (e₁ _).2] <;>
                [exact congrArg Subtype.val (e₀.symm_apply_apply ⟨i, hi⟩);
                 exact congrArg Subtype.val (e₁.symm_apply_apply ⟨i, hi⟩)]
            right_inv := fun j ↦ by
              by_cases hj : b₀ j = 0 <;>
                simp only [hj, ↓reduceDIte, (e₀.symm _).2, (e₁.symm _).2] <;>
                [exact congrArg Subtype.val (e₀.apply_symm_apply ⟨j, hj⟩);
                 exact congrArg Subtype.val (e₁.apply_symm_apply ⟨j, hj⟩)] }, funext fun i ↦ ?_⟩
  by_cases hi : b i = 0
  · change b₀ (if h : b i = 0 then (e₀ ⟨i, h⟩).1 else (e₁ ⟨i, h⟩).1) = b i
    simp only [hi, ↓reduceDIte]; exact (e₀ ⟨i, hi⟩).2
  · change b₀ (if h : b i = 0 then (e₀ ⟨i, h⟩).1 else (e₁ ⟨i, h⟩).1) = b i
    simp only [hi, ↓reduceDIte]; have h1 : b₀ (e₁ ⟨i, hi⟩).1 ≠ 0 := (e₁ ⟨i, hi⟩).2
    generalize b₀ (e₁ ⟨i, hi⟩).1 = u at h1; generalize b i = v at hi
    fin_cases u <;> fin_cases v <;> simp_all
private lemma subsetL1Avg_eq_sum_permClassDist {m : ℕ} (q : Fin m → ℝ) (k : ℕ)
    {N : ℕ} (hNm : N ≤ m) : subsetL1Avg q k N = ∑ b : Fin m → Fin 2, permClassDist ![N, m - N] b *
      |(∑ i : Fin m, if b i = 0 then q i else 0) - (k : ℝ)⁻¹| := by
  let n₂ : Fin 2 → ℕ := ![N, m - N]; let b₀ : Fin m → Fin 2 := fun i ↦ if i.1 < N then 0 else 1
  have hcnt₀ : colorCounts b₀ = n₂ := by
    have h0 : colorCounts b₀ 0 = N := by
      rw [colorCounts_apply, show (Finset.univ.filter fun i : Fin m ↦ b₀ i = 0) =
        Finset.univ.filter (fun i : Fin m ↦ i.1 < N) by ext i; simp [b₀]]
      refine (Finset.card_bij (fun (i : Fin m) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin N))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
        (fun j _ ↦ ⟨j.castLE hNm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)).trans ?_
      simp
    have hs := sum_colorCounts b₀; rw [Fin.sum_univ_two, h0] at hs
    ext s; fin_cases s <;> [exact h0; (dsimp [n₂]; omega)]
  set S₀ := #(Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ = b₀)
  have hstab (b : Fin m → Fin 2) (hb : b ∈ permClass (m := m) n₂) :
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ = b) = S₀ := by
    obtain ⟨τ, hτ⟩ := exists_perm_fin_two_of_colorCounts_eq
      ((mem_permClass_iff_colorCounts.mp hb).trans hcnt₀.symm)
    refine Finset.card_bij (fun σ _ ↦ τ.symm.trans σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ by
        have h1 := congr_fun (Finset.mem_filter.mp hσ).2 (τ.symm i)
        have h2 := congr_fun hτ (τ.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
        simpa [Function.comp_apply, h2] using h1⟩)
      (fun _ _ _ _ h ↦ Equiv.ext fun i ↦ by
        simpa using congr_arg (fun e : Equiv.Perm (Fin m) ↦ e (τ i)) h)
      (fun σ₀ hσ₀ ↦ ⟨τ.trans σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ by
        rw [Function.comp_apply, Equiv.trans_apply,
          show b₀ (σ₀ (τ i)) = b₀ (τ i) from congr_fun (Finset.mem_filter.mp hσ₀).2 (τ i)]
        exact congr_fun hτ i⟩, by ext i; simp⟩)
  have hfib (g : (Fin m → Fin 2) → ℝ) :
      ∑ σ : Equiv.Perm (Fin m), g (b₀ ∘ σ) = ∑ b ∈ permClass (m := m) n₂, (S₀ : ℝ) * g b := by
    have hmem (σ : Equiv.Perm (Fin m)) : b₀ ∘ σ ∈ permClass (m := m) n₂ :=
      (comp_perm_mem_permClass_iff b₀ σ).mpr (hcnt₀ ▸ self_mem_permClass_colorCounts b₀)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := permClass (m := m) n₂)
      (g := fun σ : Equiv.Perm (Fin m) ↦ b₀ ∘ σ) (fun σ _ ↦ hmem σ)]
    exact Finset.sum_congr rfl fun b hb ↦ by
      rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
        Finset.sum_const, hstab b hb, nsmul_eq_mul]
  have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
      (#(permClass (m := m) n₂) : ℝ) * (S₀ : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hfib (fun _ ↦ (1 : ℝ))
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (#(permClass (m := m) n₂) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (permClass_nonempty n₂ (hcnt₀ ▸ sum_colorCounts b₀)))
  have hratio : (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * (S₀ : ℝ) =
      (#(permClass (m := m) n₂) : ℝ)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ hperm_pos.ne', hcard, mul_comm (#(permClass (m := m) n₂) : ℝ),
      mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
  rw [subsetL1Avg_apply, show (∑ σ : Equiv.Perm (Fin m),
      |(∑ i : Fin m, if i.1 < N then q (σ i) else 0) - (k : ℝ)⁻¹|) =
      ∑ σ : Equiv.Perm (Fin m), |(∑ j : Fin m, if (b₀ ∘ σ) j = 0 then q j else 0) - (k : ℝ)⁻¹| by
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 2; rw [← Equiv.sum_comp σ]; exact Finset.sum_congr rfl fun i _ ↦ by simp [b₀],
    hfib (fun b ↦ |(∑ j : Fin m, if b j = 0 then q j else 0) - (k : ℝ)⁻¹|), Finset.mul_sum]
  simp_rw [permClassDist_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, hratio]
end PrefixHelpers

section HypergeomClosedForm
/-- Single-color expected $\ell^1$ deviation under hypergeometric sampling without replacement at
adversarial token concentration $\lambda$, with $t = \lfloor 1 / \lambda \rfloor$. -/
noncomputable def hypergeomColorL1Dev (m k N : ℕ) (lam : ℝ) : ℝ :=
  let t := ⌊1 / lam⌋₊
  ∑ c : Fin (t + 1), hypergeomProbDist m N t c *
    ((((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (t : ℝ))) *
      |(c.1 : ℝ) * lam + (1 - lam * (t : ℝ)) - (k : ℝ)⁻¹| +
    (1 - ((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (t : ℝ))) * |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|)
lemma hypergeomColorL1Dev_def (m k N : ℕ) :
    hypergeomColorL1Dev m k N = fun lam ↦ let t := ⌊1 / lam⌋₊
      ∑ c : Fin (t + 1), hypergeomProbDist m N t c *
        ((((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (t : ℝ))) *
          |(c.1 : ℝ) * lam + (1 - lam * (t : ℝ)) - (k : ℝ)⁻¹| +
        (1 - ((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (t : ℝ))) *
          |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|) := by rfl
@[simp, grind =] lemma hypergeomColorL1Dev_apply (m k N : ℕ) (lam : ℝ) :
    hypergeomColorL1Dev m k N lam =
      ∑ c : Fin (⌊1 / lam⌋₊ + 1), hypergeomProbDist m N ⌊1 / lam⌋₊ c *
        ((((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (⌊1 / lam⌋₊ : ℝ))) *
          |(c.1 : ℝ) * lam + (1 - lam * (⌊1 / lam⌋₊ : ℝ)) - (k : ℝ)⁻¹| +
        (1 - ((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (⌊1 / lam⌋₊ : ℝ))) *
          |(c.1 : ℝ) * lam - (k : ℝ)⁻¹|) := by rfl
private lemma card_fin_two_zeros_eq_choose (t c : ℕ) :
    #(Finset.univ.filter fun b' : Fin t → Fin 2 ↦
        #(Finset.univ.filter fun i : Fin t ↦ b' i = 0) = c) = t.choose c := by
  trans #((Finset.univ : Finset (Fin t)).powersetCard c)
  · refine Finset.card_bij (fun b' _ ↦ Finset.univ.filter fun i : Fin t ↦ b' i = 0)
      (fun _ hb' ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb').2⟩)
      (fun b₁ _ b₂ _ h ↦ funext fun i ↦ by
        have hiff := Finset.ext_iff.mp h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        generalize b₁ i = u at hiff; generalize b₂ i = v at hiff
        fin_cases u <;> fin_cases v <;> simp_all)
      (fun S hS ↦ ⟨fun i ↦ if i ∈ S then 0 else 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by ext i; simp⟩)
    rw [show (Finset.univ.filter fun i : Fin t ↦
      (if i ∈ S then (0 : Fin 2) else 1) = 0) = S by ext i; simp,
      (Finset.mem_powersetCard.mp hS).2]
  · simp
private lemma choose_mul_urn_snoc_eq_hypergeom {m N t : ℕ} (hNm : N ≤ m) (htm : t + 1 ≤ m)
    (c : Fin (t + 1)) (A B : ℝ) :
    (t.choose c.1 : ℝ) *
        ((((N.descFactorial (c.1 + 1) * (m - N).descFactorial (t - c.1) : ℕ) : ℝ) /
            ((m.descFactorial (t + 1) : ℕ) : ℝ)) * A +
          (((N.descFactorial c.1 * (m - N).descFactorial (t - c.1 + 1) : ℕ) : ℝ) /
            ((m.descFactorial (t + 1) : ℕ) : ℝ)) * B) =
      hypergeomProbDist m N t c * ((((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (t : ℝ))) * A +
        (1 - ((N : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (t : ℝ))) * B) := by
  have hct : c.1 ≤ t := Nat.le_of_lt_succ c.2
  have hmt_pos : (0 : ℝ) < (m : ℝ) - (t : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr htm)
  have htfac_pos : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hmch_pos : (0 : ℝ) < (m.choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_succ_le htm))
  have hm_desc : ((m.descFactorial (t + 1) : ℕ) : ℝ) =
      ((m : ℝ) - (t : ℝ)) * ((t ! : ℝ) * (m.choose t : ℝ)) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose]; push_cast
    rw [Nat.cast_sub (Nat.le_of_succ_le htm)]
  have hbase : (t.choose c.1 : ℝ) * ((N.descFactorial c.1 : ℝ) *
      ((m - N).descFactorial (t - c.1) : ℝ)) =
      (t ! : ℝ) * ((N.choose c.1 * (m - N).choose (t - c.1) : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial hct; push_cast
    calc (t.choose c.1 : ℝ) * ((c.1 ! : ℝ) * (N.choose c.1 : ℝ) *
          (((t - c.1)! : ℝ) * ((m - N).choose (t - c.1) : ℝ)))
        = (((t.choose c.1 * c.1 ! * (t - c.1)! : ℕ) : ℝ)) *
            ((N.choose c.1 : ℝ) * ((m - N).choose (t - c.1) : ℝ)) := by push_cast; ring
      _ = _ := by rw [hch]
  by_cases hvalid : c.1 ≤ N ∧ t - c.1 ≤ m - N
  · obtain ⟨hcN, htc⟩ := hvalid
    have hsub2 : ((((m - N) - (t - c.1) : ℕ) : ℝ)) =
        ((m : ℝ) - (t : ℝ)) - ((N : ℝ) - (c.1 : ℝ)) := by
      rw [show (m - N) - (t - c.1) = (m - t) - (N - c.1) by omega,
        Nat.cast_sub (by omega : N - c.1 ≤ m - t), Nat.cast_sub (Nat.le_of_succ_le htm),
        Nat.cast_sub hcN]
    rw [Nat.descFactorial_succ N c.1, Nat.descFactorial_succ (m - N) (t - c.1), hm_desc,
      hypergeomProbDist_apply]
    push_cast; rw [Nat.cast_sub hcN, hsub2]; push_cast at hbase
    field_simp [hmt_pos.ne', htfac_pos.ne', hmch_pos.ne']
    linear_combination (((N : ℝ) - (c.1 : ℝ)) * A +
      (((m : ℝ) - (t : ℝ)) - ((N : ℝ) - (c.1 : ℝ))) * B) * hbase
  · have hzero : N.choose c.1 * (m - N).choose (t - c.1) = 0 := by
      rw [not_and_or, not_le, not_le] at hvalid
      rcases hvalid with h1 | h2 <;> [rw [Nat.choose_eq_zero_of_lt h1, zero_mul];
        rw [Nat.choose_eq_zero_of_lt h2, mul_zero]]
    have hz1 : N.descFactorial (c.1 + 1) * (m - N).descFactorial (t - c.1) = 0 := by
      rw [Nat.descFactorial_succ, mul_assoc, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose]
      linear_combination (N - c.1) * c.1 ! * (t - c.1)! * hzero
    have hz2 : N.descFactorial c.1 * (m - N).descFactorial (t - c.1 + 1) = 0 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose]
      linear_combination c.1 ! * (m - N - (t - c.1)) * (t - c.1)! * hzero
    rw [hypergeomProbDist_apply, hzero, hz1, hz2]; simp
/-- For $1 \le m$, $1 \le k$, $N \le m$, and $m^{-1} < \lambda$, the uniform $N$-subset $\ell^1$
deviation `subsetL1Avg (adversarialDist m lam) k N` equals `hypergeomColorL1Dev m k N lam`. -/
theorem subsetL1Avg_adversarialDist_eq_hypergeomColorL1Dev {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hNm : N ≤ m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ < lam) :
    subsetL1Avg (adversarialDist m lam) k N = hypergeomColorL1Dev m k N lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlam_pos : 0 < lam := lt_trans (inv_pos.mpr hm_pos) hlo
  set t := ⌊1 / lam⌋₊
  have hdiv_lt : 1 / lam < (m : ℝ) := (div_lt_iff₀ hlam_pos).mpr <|
    calc (1 : ℝ) = (m : ℝ) * (m : ℝ)⁻¹ := (mul_inv_cancel₀ hm_pos.ne').symm
      _ < (m : ℝ) * lam := mul_lt_mul_of_pos_left hlo hm_pos
  have htm : t + 1 ≤ m := Nat.cast_lt.mp ((Nat.floor_le (by positivity)).trans_lt hdiv_lt)
  let n₂ : Fin 2 → ℕ := ![N, m - N]
  have hn₂ : ∑ s : Fin 2, n₂ s = m := by rw [Fin.sum_univ_two]; dsimp [n₂]; omega
  rw [subsetL1Avg_eq_sum_permClassDist _ k hNm]
  let g : (Fin (t + 1) → Fin 2) → ℝ := fun b₀ ↦
    |(∑ i : Fin t, if b₀ i.castSucc = 0 then lam else 0) +
      (if b₀ (Fin.last t) = 0 then 1 - (t : ℝ) * lam else 0) - unifProbDist (Fin k) ⟨0, hk⟩|
  have hpref (b : Fin m → Fin 2) :
      |(∑ x : Fin m, if b x = 0 then adversarialDist m lam x else 0) - (k : ℝ)⁻¹| =
        g (fun i : Fin (t + 1) ↦ b (i.castLE htm)) := by
    dsimp only [g]; rw [unifProbDist_apply, Fintype.card_fin]; congr 2
    rw [sum_fin_eq_sum_prefix_of_eq_zero htm
      (fun x ↦ if b x = 0 then adversarialDist m lam x else 0) fun x hx ↦ by
        have h1 : ¬ x.1 < ⌊1 / lam⌋₊ := by omega
        have h2 : x.1 ≠ ⌊1 / lam⌋₊ := by omega
        rw [adversarialDist_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_self], Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · have hi : ((i.castSucc).castLE htm).1 < ⌊1 / lam⌋₊ := i.2
      rw [adversarialDist_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    · have hl : ¬ ((Fin.last t).castLE htm).1 < ⌊1 / lam⌋₊ := Nat.lt_irrefl t
      have he : ((Fin.last t).castLE htm).1 = ⌊1 / lam⌋₊ := rfl
      rw [adversarialDist_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hl,
        ite_eq_left_iff.mpr fun h ↦ absurd he h]
  simp_rw [hpref]
  rw [sum_permClassDist_prefix_eq hn₂ htm g,
    ← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin 2))
      (fun p ↦ urnWithoutReplacementDist n₂ (t + 1) (Fin.snoc p.2 p.1) * g (Fin.snoc p.2 p.1))
      (fun b₀ ↦ urnWithoutReplacementDist n₂ (t + 1) b₀ * g b₀) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  let z : (Fin t → Fin 2) → Fin (t + 1) := fun b' ↦
    ⟨#(Finset.univ.filter fun i : Fin t ↦ b' i = 0),
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin t))⟩
  have hsnoc_pt (b' : Fin t → Fin 2) :
      ∑ x : Fin 2, urnWithoutReplacementDist n₂ (t + 1) (Fin.snoc b' x) * g (Fin.snoc b' x) =
        (((N.descFactorial ((z b').1 + 1) * (m - N).descFactorial (t - (z b').1) : ℕ) : ℝ) /
            ((m.descFactorial (t + 1) : ℕ) : ℝ)) *
          |((z b').1 : ℝ) * lam + (1 - lam * (t : ℝ)) - (k : ℝ)⁻¹| +
        (((N.descFactorial (z b').1 * (m - N).descFactorial (t - (z b').1 + 1) : ℕ) : ℝ) /
            ((m.descFactorial (t + 1) : ℕ) : ℝ)) * |((z b').1 : ℝ) * lam - (k : ℝ)⁻¹| := by
    have hcnt1 : #(Finset.univ.filter fun i : Fin t ↦ b' i = 1) = t - (z b').1 := by
      have hs := sum_colorCounts b'
      rw [Fin.sum_univ_two, colorCounts_apply, colorCounts_apply] at hs
      change (z b').1 + #(Finset.univ.filter fun i : Fin t ↦ b' i = 1) = t at hs; omega
    have hc_snoc (x s : Fin 2) :
        #(Finset.univ.filter fun i : Fin (t + 1) ↦ Fin.snoc (α := fun _ ↦ Fin 2) b' x i = s) =
          #(Finset.univ.filter fun i : Fin t ↦ b' i = s) + if x = s then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hsum_lam : (∑ i : Fin t, if b' i = 0 then lam else 0) = ((z b').1 : ℝ) * lam := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Fin.sum_univ_two]
    simp only [urnWithoutReplacementDist_apply, hn₂, Fin.prod_univ_two, hc_snoc, hcnt1, g,
      Fin.snoc_castSucc, Fin.snoc_last, hsum_lam, unifProbDist_apply, Fintype.card_fin]
    dsimp [n₂, z]; simp only [add_zero, mul_comm (t : ℝ) lam]
  simp_rw [hsnoc_pt]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := z)
    (fun _ _ ↦ Finset.mem_univ _), hypergeomColorL1Dev_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfeq : (Finset.univ.filter fun b' : Fin t → Fin 2 ↦ z b' = c) = Finset.univ.filter
      (fun b' : Fin t → Fin 2 ↦ #(Finset.univ.filter fun i : Fin t ↦ b' i = 0) = c.1) := by
    ext b'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; rfl
  rw [Finset.sum_congr rfl fun b' hb' ↦ by rw [(Finset.mem_filter.mp hb').2],
    Finset.sum_const, hfeq, card_fin_two_zeros_eq_choose, nsmul_eq_mul]
  exact choose_mul_urn_snoc_eq_hypergeom hNm htm c _ _
/-- For $1 \le m$, $1 \le k$, $\sum_s n(s) = m$, and $m^{-1} < \lambda$,
`expectedPartitionL1Dev (adversarialDist m lam) (permClassDist n)` equals
$\sum_{s : \mathrm{Fin}\,k} \mathrm{hypergeomColorL1Dev}\,m\,k\,(n(s))\,\lambda$. -/
theorem expectedPartitionL1Dev_adversarialDist_permClassDist_eq {m k : ℕ} (hm : 1 ≤ m)
    (hk : 1 ≤ k) {n : Fin k → ℕ} (hn : ∑ s, n s = m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ < lam) :
    expectedPartitionL1Dev (adversarialDist m lam) (permClassDist n) =
      ∑ s : Fin k, hypergeomColorL1Dev m k (n s) lam := by
  rw [expectedPartitionL1Dev_permClassDist_eq_sum_subsetL1Avg _ hn]
  refine Finset.sum_congr rfl fun s _ ↦ subsetL1Avg_adversarialDist_eq_hypergeomColorL1Dev hm hk
    (by have := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (n u)) (Finset.mem_univ s); omega) hlo
/-- For $1 \le m$, $1 \le k$, $k \mid m$, and $m^{-1} < \lambda$,
`expectedPartitionL1Dev (adversarialDist m lam) (balancedPartitionDist m k)` equals
$k \cdot \mathrm{hypergeomColorL1Dev}\,m\,k\,(m / k)\,\lambda$. -/
theorem expectedPartitionL1Dev_adversarialDist_balanced_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hdvd : k ∣ m) {lam : ℝ} (hlo : (m : ℝ)⁻¹ < lam) :
    expectedPartitionL1Dev (adversarialDist m lam) (balancedPartitionDist m k) =
      (k : ℝ) * hypergeomColorL1Dev m k (m / k) lam := by
  rw [balancedPartitionDist_def,
    expectedPartitionL1Dev_adversarialDist_permClassDist_eq hm hk (sum_balancedMultiplicity hdvd)
      hlo]; simp [balancedMultiplicity_apply]
/-- For $1 \le m$, $1 \le k$, $k \mid m$, and $m^{-1} < \lambda \le 1$,
`minimaxDetection (Fin m) (Fin k) lam` is achieved by `balancedPartitionDist m k` and equals
$1 - \frac{1}{2k} - \frac{k}{4}\,\mathrm{hypergeomColorL1Dev}\,m\,k\,(m / k)\,\lambda$. -/
theorem thm_optimal_maxmin_detection {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hdvd : k ∣ m)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ < lam) (hhi : lam ≤ 1) :
    minimaxDetection (Fin m) (Fin k) lam = worstCaseDetection lam (balancedPartitionDist m k) ∧
      minimaxDetection (Fin m) (Fin k) lam = 1 - 1 / (2 * (k : ℝ)) -
        (1 / 4 : ℝ) * ((k : ℝ) * hypergeomColorL1Dev m k (m / k) lam) := by
  obtain ⟨hopt, hform⟩ := minimaxDetection_eq_balancedPartitionDist hm hk hdvd hlo.le hhi
  rw [expectedPartitionL1Dev_adversarialDist_balanced_eq hm hk hdvd hlo] at hform
  exact ⟨hopt, hform⟩
/-- A binary sequence $b : \mathrm{Fin}\,m \to \mathrm{Fin}\,2$ belongs to
`permClass (balancedMultiplicity m 2)` if and only if both $0$ and $1$ occur exactly $m / 2$
times. -/
theorem mem_permClass_balancedMultiplicity_fin_two {m : ℕ} (b : Fin m → Fin 2) :
    b ∈ permClass (balancedMultiplicity m 2) ↔
      #(Finset.univ.filter fun i : Fin m ↦ b i = 0) = m / 2 ∧
        #(Finset.univ.filter fun i : Fin m ↦ b i = 1) = m / 2 := by
  rw [mem_permClass, Fin.forall_fin_two]; simp [balancedMultiplicity_apply]
/-- Boundary evaluation at $\lambda = m^{-1}$: `adversarialDist m m⁻¹` is uniform on `Fin m`, so
every balanced partition induces exact uniform marginals and achieves zero $\ell^1$ deviation. -/
theorem minimaxDetection_at_inv_card {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hdvd : k ∣ m) :
    expectedPartitionL1Dev (adversarialDist m (m : ℝ)⁻¹) (balancedPartitionDist m k) = 0 ∧
      minimaxDetection (Fin m) (Fin k) (m : ℝ)⁻¹ = 1 - 1 / (2 * (k : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht : ⌊1 / (m : ℝ)⁻¹⌋₊ = m := by rw [one_div, inv_inv, Nat.floor_natCast]
  have hadv (i : Fin m) : adversarialDist m (m : ℝ)⁻¹ i = (m : ℝ)⁻¹ := by
    rw [adversarialDist_apply, ht, ite_eq_left_iff.mpr fun h ↦ absurd i.2 h]
  have hexp : expectedPartitionL1Dev (adversarialDist m (m : ℝ)⁻¹)
      (balancedPartitionDist m k) = 0 := by
    rw [expectedPartitionL1Dev_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [balancedPartitionDist_apply, permClassDist_apply]; split_ifs with hb
    · suffices partitionL1Dev (adversarialDist m (m : ℝ)⁻¹) b = 0 by rw [this, mul_zero]
      rw [partitionL1Dev_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hp : partitionDist (adversarialDist m (m : ℝ)⁻¹) b s = unifProbDist (Fin k) s := by
        rw [partitionDist_apply, unifProbDist_apply, Fintype.card_fin]
        simp_rw [indicator_eq_ite_val b s _ _ (hadv _), ← Finset.sum_filter]
        rw [Finset.sum_const, (mem_permClass.mp hb) s, balancedMultiplicity_apply, nsmul_eq_mul]
        have hkm : (k : ℝ) * ((m / k : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        field_simp [hm_pos.ne', hk_pos.ne']; linarith [hkm]
      rw [hp, sub_self, abs_zero]
    · exact zero_mul _
  obtain ⟨_, hform⟩ := minimaxDetection_eq_balancedPartitionDist hm hk hdvd le_rfl
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm))
  rw [hexp, mul_zero, sub_zero] at hform; exact ⟨hexp, hform⟩
end HypergeomClosedForm

section SpecialRegimeClosedForms
/-- For $1 \le m$, $1 \le k$, and $k \mid m$, the expected balanced-partition $\ell^1$ deviation at
$\lambda = k^{-1}$ simplifies to $2 \binom{(k - 1)(m / k)}{k} / \binom{m}{k}$. -/
theorem expectedPartitionL1Dev_adversarialDist_balanced_inv_card {m k : ℕ} (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hdvd : k ∣ m) :
    expectedPartitionL1Dev (adversarialDist m (k : ℝ)⁻¹) (balancedPartitionDist m k) =
      2 * (((((k - 1) * (m / k)).choose k : ℕ) : ℝ) / ((m.choose k : ℕ) : ℝ)) := by
  have hkm : k ≤ m := Nat.le_of_dvd hm hdvd
  rcases hkm.eq_or_lt with rfl | hlt
  · rw [(minimaxDetection_at_inv_card hm hk hdvd).1, Nat.div_self hk, mul_one,
      Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]; simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlo : (m : ℝ)⁻¹ < (k : ℝ)⁻¹ := inv_strictAnti₀ hk_pos (Nat.cast_lt.mpr hlt)
    have ht : ⌊1 / (k : ℝ)⁻¹⌋₊ = k := by rw [one_div, inv_inv, Nat.floor_natCast]
    rw [expectedPartitionL1Dev_adversarialDist_balanced_eq hm hk hdvd hlo,
      hypergeomColorL1Dev_apply, ht]
    have hterm (c : Fin (k + 1)) :
        hypergeomProbDist m (m / k) k c *
            (((((m / k : ℕ) : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (k : ℝ))) *
              |(c.1 : ℝ) * (k : ℝ)⁻¹ + (1 - (k : ℝ)⁻¹ * (k : ℝ)) - (k : ℝ)⁻¹| +
            (1 - (((m / k : ℕ) : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (k : ℝ))) *
              |(c.1 : ℝ) * (k : ℝ)⁻¹ - (k : ℝ)⁻¹|) =
          (k : ℝ)⁻¹ * (((c.1 : ℝ) - 1) * hypergeomProbDist m (m / k) k c +
            if c = 0 then 2 * hypergeomProbDist m (m / k) k 0 else 0) := by
      have hc_abs : |(c.1 : ℝ) - 1| = ((c.1 : ℝ) - 1) + if c = 0 then 2 else 0 := by
        by_cases hc0 : c = 0
        · subst hc0; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc0, add_zero, abs_of_nonneg
            (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h))))]
      rw [inv_mul_cancel₀ hk_pos.ne', sub_self, add_zero,
        show ((((m / k : ℕ) : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (k : ℝ))) *
            |(c.1 : ℝ) * (k : ℝ)⁻¹ - (k : ℝ)⁻¹| +
          (1 - (((m / k : ℕ) : ℝ) - (c.1 : ℝ)) / ((m : ℝ) - (k : ℝ))) *
            |(c.1 : ℝ) * (k : ℝ)⁻¹ - (k : ℝ)⁻¹| = |(c.1 : ℝ) * (k : ℝ)⁻¹ - (k : ℝ)⁻¹| by ring,
        show (c.1 : ℝ) * (k : ℝ)⁻¹ - (k : ℝ)⁻¹ = (k : ℝ)⁻¹ * ((c.1 : ℝ) - 1) by ring,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), hc_abs]
      by_cases hc0 : c = 0 <;> [subst hc0; skip] <;> simp [*] <;> ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 1))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmul : (k : ℝ) * ((m / k : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hlin : (∑ x : Fin (k + 1), ((x.1 : ℝ) - 1) * hypergeomProbDist m (m / k) k x) = 0 := by
      simp_rw [sub_mul, one_mul]
      rw [Finset.sum_sub_distrib, sum_mul_hypergeomProbDist hm (Nat.div_le_self m k) hkm,
        (isProbDist_hypergeomProbDist (Nat.div_le_self m k) hkm).sum_eq_one, ← mul_div_assoc,
        hmul, div_self hm_pos.ne', sub_self]
    have hsub_m : m - m / k = (k - 1) * (m / k) := by
      have h1 := Nat.mul_div_cancel' hdvd
      rcases k with _ | k'
      · omega
      · simp only [Nat.add_sub_cancel, Nat.succ_mul] at h1 ⊢; omega
    rw [hlin, zero_add, hypergeomProbDist_apply, Fin.val_zero, Nat.choose_zero_right, one_mul,
      Nat.sub_zero, hsub_m]
/-- For $1 \le m$, $1 \le k$, and $k \mid m$, `minimaxDetection (Fin m) (Fin k) (k : ℝ)⁻¹` equals
$1 - \frac{1}{2k} - \frac{1}{2} \binom{(k - 1)(m / k)}{k} / \binom{m}{k}$. -/
theorem cor_optimal_maxmin_inv_card {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hdvd : k ∣ m) :
    minimaxDetection (Fin m) (Fin k) (k : ℝ)⁻¹ = 1 - 1 / (2 * (k : ℝ)) -
      (1 / 2 : ℝ) * (((((k - 1) * (m / k)).choose k : ℕ) : ℝ) / ((m.choose k : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [(minimaxDetection_eq_balancedPartitionDist hm hk hdvd
      (inv_anti₀ hk_pos (Nat.cast_le.mpr (Nat.le_of_dvd hm hdvd)))
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk))).2,
    expectedPartitionL1Dev_adversarialDist_balanced_inv_card hm hk hdvd]; ring
/-- Probability $\Pr_{B \sim P_B}[B_0 \ne B_1]$ that the first two coordinates of a random
partition $B : \mathrm{Fin}\,m \to \mathrm{Fin}\,k$ ($2 \le m$) take distinct values. -/
noncomputable def distinctFirstTwoProb {m k : ℕ} (PB : (Fin m → Fin k) → ℝ) (hm : 2 ≤ m) : ℝ :=
  ∑ b : Fin m → Fin k, if b ⟨0, Nat.zero_lt_of_lt hm⟩ ≠ b ⟨1, hm⟩ then PB b else 0
lemma distinctFirstTwoProb_def {m k : ℕ} (PB : (Fin m → Fin k) → ℝ) (hm : 2 ≤ m) :
    distinctFirstTwoProb PB hm =
      ∑ b : Fin m → Fin k, if b ⟨0, Nat.zero_lt_of_lt hm⟩ ≠ b ⟨1, hm⟩ then PB b else 0 := by rfl
@[simp, grind =] lemma distinctFirstTwoProb_apply {m k : ℕ} (PB : (Fin m → Fin k) → ℝ)
    (hm : 2 ≤ m) : distinctFirstTwoProb PB hm =
      ∑ b : Fin m → Fin k, if b ⟨0, Nat.zero_lt_of_lt hm⟩ ≠ b ⟨1, hm⟩ then PB b else 0 := by rfl
/-- For $2 \le m$ and $\alpha \le m$, the probability that the first two coordinates of a uniformly
random binary sequence in `permClass ![m - α, α]` are distinct equals
$2 \alpha (m - \alpha) / (m (m - 1))$. -/
theorem distinctFirstTwoProb_permClassDist_fin_two {m α : ℕ} (hm : 2 ≤ m) (hα : α ≤ m) :
    distinctFirstTwoProb (permClassDist (m := m) ![m - α, α]) hm =
      2 * (α : ℝ) * ((m - α : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  let n : Fin 2 → ℕ := ![m - α, α]
  have hn : ∑ s : Fin 2, n s = m := by rw [Fin.sum_univ_two]; dsimp [n]; omega
  let g : (Fin 2 → Fin 2) → ℝ := fun b₀ ↦ if b₀ 0 ≠ b₀ 1 then 1 else 0
  have hrew : distinctFirstTwoProb (permClassDist (m := m) n) hm =
      ∑ b : Fin m → Fin 2, permClassDist n b * g (fun i : Fin 2 ↦ b (i.castLE hm)) := by
    rw [distinctFirstTwoProb_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [g, Fin.castLE]; by_cases h : b ⟨0, Nat.zero_lt_of_lt hm⟩ ≠ b ⟨1, hm⟩ <;> simp [h]
  rw [hrew, sum_permClassDist_prefix_eq hn hm g]
  let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2, invFun := fun b₀ ↦ (b₀ 0, b₀ 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun b₀ ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  have hc (x y s : Fin 2) : #(Finset.univ.filter fun i : Fin 2 ↦ e2 (x, y) i = s) =
      (if x = s then 1 else 0) + (if y = s then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_two]; rfl
  have hm_desc : ((m.descFactorial 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, mul_comm]
  simp only [urnWithoutReplacementDist_apply, hn, Fin.prod_univ_two, hc, g, e2, hm_desc]
  dsimp [n]; norm_num [Nat.descFactorial_one]; ring
/-- For $2 \le m$ with $2 \mid m$ and $\alpha \le m$, `distinctFirstTwoProb` over binary
permutation classes `permClassDist ![m - α, α]` is bounded above by `balancedPartitionDist m 2`,
with equality if and only if $\alpha = m / 2$. -/
theorem distinctFirstTwoProb_permClassDist_fin_two_le_balanced {m α : ℕ} (hm : 2 ≤ m)
    (hdvd : 2 ∣ m) (hα : α ≤ m) :
    distinctFirstTwoProb (permClassDist (m := m) ![m - α, α]) hm ≤
      distinctFirstTwoProb (balancedPartitionDist m 2) hm ∧
      (distinctFirstTwoProb (permClassDist (m := m) ![m - α, α]) hm =
        distinctFirstTwoProb (balancedPartitionDist m 2) hm ↔ α = m / 2) := by
  have hbal_eq : (balancedMultiplicity m 2 : Fin 2 → ℕ) = ![m - m / 2, m / 2] := by
    have hsub : m - m / 2 = m / 2 := by obtain ⟨q, rfl⟩ := hdvd; omega
    ext s; fin_cases s <;> simp [balancedMultiplicity_apply, hsub]
  rw [balancedPartitionDist_def, hbal_eq, distinctFirstTwoProb_permClassDist_fin_two hm hα,
    distinctFirstTwoProb_permClassDist_fin_two hm (Nat.div_le_self m 2)]
  set q := m / 2
  have hmq : (m : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; nlinarith
  rw [Nat.cast_sub hα, Nat.cast_sub (Nat.div_le_self m 2)]
  change _ ≤ 2 * (q : ℝ) * ((m : ℝ) - (q : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) ∧
    (_ = 2 * (q : ℝ) * ((m : ℝ) - (q : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) ↔ α = q)
  refine ⟨div_le_div_of_nonneg_right (by nlinarith [hmq, sq_nonneg ((α : ℝ) - (q : ℝ))])
    hden_pos.le, ?_⟩
  rw [div_left_inj₀ hden_pos.ne']
  exact ⟨fun heq ↦ Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [hmq, heq] : ((α : ℝ) - (q : ℝ)) ^ 2 = 0))), fun h ↦ by rw [h]⟩
private lemma adversarialDist_ge_half_coords {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlo : 1 / 2 ≤ lam) (hhi : lam ≤ 1) :
    adversarialDist m lam ⟨0, Nat.zero_lt_of_lt hm⟩ = lam ∧
      adversarialDist m lam ⟨1, hm⟩ = 1 - lam ∧
      ∀ x : Fin m, 2 ≤ x.1 → adversarialDist m lam x = 0 := by
  have hpos : 0 < lam := by linarith
  have h1div : 1 ≤ 1 / lam := (one_le_div hpos).mpr hhi
  have hdiv2 : 1 / lam ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  have ht_ge1 : 1 ≤ ⌊1 / lam⌋₊ := Nat.le_floor (by exact_mod_cast h1div)
  have ht_le2 : ⌊1 / lam⌋₊ ≤ 2 := Nat.floor_le_of_le hdiv2
  refine ⟨by rw [adversarialDist_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht_ge1 h, ?_,
    fun x hx ↦ adversarialDist_eq_zero_of_ceil_le hpos
      ((Nat.ceil_le.mpr (by exact_mod_cast hdiv2)).trans hx)⟩
  rw [adversarialDist_apply]
  rcases (by omega : ⌊1 / lam⌋₊ = 1 ∨ ⌊1 / lam⌋₊ = 2) with h1 | h2
  · rw [h1]; simp
  · have hge2 : (2 : ℝ) ≤ 1 / lam := by
      rw [← Nat.cast_two, ← h2]; exact Nat.floor_le (by positivity)
    have hlam : lam = 1 / 2 := by
      linarith [(div_eq_iff hpos.ne').mp (le_antisymm hdiv2 hge2)]
    rw [h2, hlam]; norm_num
/-- For $2 \le m$, $2 \le k$, $\sum_s n(s) = m$, and $1 / 2 \le \lambda \le 1$,
`expectedCCDetection (adversarialDist m lam) (permClassDist n)` decomposes in terms of
`distinctFirstTwoProb (permClassDist n) hm`. -/
theorem expectedCCDetection_adversarialDist_permClassDist_ge_half {m k : ℕ} (hm : 2 ≤ m)
    (hk : 2 ≤ k) {n : Fin k → ℕ} (hn : ∑ s, n s = m) {lam : ℝ} (hlo : 1 / 2 ≤ lam)
    (hhi : lam ≤ 1) :
    expectedCCDetection (adversarialDist m lam) (permClassDist n) = 1 - 1 / (2 * (k : ℝ)) -
      (1 - distinctFirstTwoProb (permClassDist n) hm) * (((k : ℝ) - 1) / (2 * (k : ℝ))) -
      (1 / 4 : ℝ) * distinctFirstTwoProb (permClassDist n) hm *
        (1 - 2 / (k : ℝ) + |lam - (k : ℝ)⁻¹| + |1 - lam - (k : ℝ)⁻¹|) := by
  have hneS : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_inv_le : (m : ℝ)⁻¹ ≤ lam := by
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) (Nat.ofNat_le_cast.mpr hm)]
  have hQ := (isBoundedInfDist_adversarialDist (by omega) hm_inv_le hhi).isProbDist
  have hPB := isProbDist_permClassDist hn
  obtain ⟨hq0, hq1, hqz⟩ := adversarialDist_ge_half_coords hm hlo hhi
  let i₀ : Fin m := ⟨0, Nat.zero_lt_of_lt hm⟩; let i₁ : Fin m := ⟨1, hm⟩
  have hpdist (b : Fin m → Fin k) (s : Fin k) :
      partitionDist (adversarialDist m lam) b s =
        (if b i₀ = s then lam else 0) + (if b i₁ = s then 1 - lam else 0) := by
    rw [partitionDist_apply, sum_fin_eq_sum_prefix_of_eq_zero hm _ fun x hx ↦ by
      rw [indicator_eq_ite_val b s _ x (hqz x hx), ite_self], Fin.sum_univ_two]
    dsimp only [Fin.castLE, Fin.val_zero, Fin.val_one]
    rw [indicator_eq_ite_val b s _ i₀ hq0, indicator_eq_ite_val b s _ i₁ hq1]
  have hl1 (b : Fin m → Fin k) :
      partitionL1Dev (adversarialDist m lam) b =
        if b i₀ ≠ b i₁ then 1 - 2 / (k : ℝ) + |lam - (k : ℝ)⁻¹| + |1 - lam - (k : ℝ)⁻¹|
        else 2 * (((k : ℝ) - 1) / (k : ℝ)) := by
    rw [partitionL1Dev_apply]; simp_rw [hpdist, unifProbDist_apply, Fintype.card_fin]
    by_cases hne : b i₀ ≠ b i₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      have hi₁_mem : b i₁ ∈ Finset.univ.erase (b i₀) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (b i₀)),
        ← Finset.add_sum_erase (Finset.univ.erase (b i₀)) _ hi₁_mem,
        Finset.sum_congr rfl (g := fun _ ↦ (k : ℝ)⁻¹) fun s hs ↦ by
          have hs1 : s ≠ b i₁ := (Finset.mem_erase.mp hs).1
          have hs0 : s ≠ b i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          simp [hs0.symm, hs1.symm, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)],
        Finset.sum_const, Finset.card_erase_of_mem hi₁_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, show k - 1 - 1 = k - 2 by omega, Nat.cast_sub hk]
      simp only [↓reduceIte, hne, hne.symm, add_zero, zero_add]; field_simp [hk_pos.ne']; ring
    · push Not at hne; simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (b i₁)),
        Finset.sum_congr rfl (g := fun _ ↦ (k : ℝ)⁻¹) fun s hs ↦ by
          simp [(Finset.mem_erase.mp hs).1.symm, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k)]
      have hk1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega))
      simp only [↓reduceIte, add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr hk1)]
      field_simp [hk_pos.ne']; ring
  rw [expectedCCDetection_eq_sub_expectedPartitionL1Dev hQ hPB, Fintype.card_fin,
    expectedPartitionL1Dev_apply]
  simp_rw [hl1, show ∀ (b : Fin m → Fin k) (A B : ℝ),
    permClassDist n b * (if b i₀ ≠ b i₁ then A else B) =
      (if b i₀ ≠ b i₁ then permClassDist n b else 0) * A +
        (permClassDist n b - if b i₀ ≠ b i₁ then permClassDist n b else 0) * B from
    fun b A B ↦ by by_cases h : b i₀ ≠ b i₁ <;> simp [h]]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hPB.sum_eq_one, ← distinctFirstTwoProb_apply]; ring
/-- For $1 \le m$ with $2 \mid m$ and $1 / 2 \le \lambda \le 1$, binary max-min correlated-channel
detection equals $\frac{3}{4} - \frac{m \lambda - 1}{4(m - 1)}$. -/
theorem cor_optimal_maxmin_fin_two_ge_half {m : ℕ} (hm : 1 ≤ m) (hdvd : 2 ∣ m)
    {lam : ℝ} (hlo : 1 / 2 ≤ lam) (hhi : lam ≤ 1) :
    minimaxDetection (Fin m) (Fin 2) lam =
      3 / 4 - ((m : ℝ) * lam - 1) / (4 * ((m : ℝ) - 1)) := by
  have hm2 : 2 ≤ m := Nat.le_of_dvd hm hdvd
  have hm_inv_le : (m : ℝ)⁻¹ ≤ lam := by
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) (Nat.ofNat_le_cast.mpr hm2)]
  have hbal_eq : (balancedMultiplicity m 2 : Fin 2 → ℕ) = ![m - m / 2, m / 2] := by
    have hsub : m - m / 2 = m / 2 := by obtain ⟨q, rfl⟩ := hdvd; omega
    ext s; fin_cases s <;> simp [balancedMultiplicity_apply, hsub]
  rw [(minimaxDetection_eq_balancedPartitionDist hm (by decide) hdvd hm_inv_le hhi).1,
    worstCaseDetection_eq_expectedCCDetection_adversarialDist hm hm_inv_le hhi
      (isProbDist_balancedPartitionDist hdvd) (isCoordPermInvariant_balancedPartitionDist m 2),
    balancedPartitionDist_def,
    expectedCCDetection_adversarialDist_permClassDist_ge_half hm2 (by decide)
      (sum_balancedMultiplicity hdvd) hlo hhi,
    hbal_eq, distinctFirstTwoProb_permClassDist_fin_two hm2 (Nat.div_le_self m 2),
    Nat.cast_sub (Nat.div_le_self m 2)]
  have hmq : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
  push_cast
  rw [show |lam - (2 : ℝ)⁻¹| = lam - 1 / 2 by
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, abs_of_nonneg (by linarith)],
    show |1 - lam - (2 : ℝ)⁻¹| = lam - 1 / 2 by
      rw [show 1 - lam - (2 : ℝ)⁻¹ = -(lam - 1 / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith)],
    show 2 * ((m / 2 : ℕ) : ℝ) * ((m : ℝ) - ((m / 2 : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) / 2) by
      nlinarith [hmq]]
  field_simp (disch := linarith); ring
private lemma adversarialDist_third_to_half_coords {m : ℕ} (hm : 3 ≤ m) {lam : ℝ}
    (hlo : 1 / 3 ≤ lam) (hhi : lam < 1 / 2) :
    adversarialDist m lam ⟨0, by omega⟩ = lam ∧ adversarialDist m lam ⟨1, by omega⟩ = lam ∧
      adversarialDist m lam ⟨2, hm⟩ = 1 - 2 * lam ∧
      ∀ x : Fin m, 3 ≤ x.1 → adversarialDist m lam x = 0 := by
  have hpos : 0 < lam := by linarith
  have hdiv_gt2 : 2 < 1 / lam := (lt_div_iff₀ hpos).mpr (by linarith)
  have hdiv_le3 : 1 / lam ≤ 3 := (div_le_iff₀ hpos).mpr (by linarith)
  have ht_ge2 : 2 ≤ ⌊1 / lam⌋₊ := Nat.le_floor (by exact_mod_cast hdiv_gt2.le)
  have ht_le3 : ⌊1 / lam⌋₊ ≤ 3 := Nat.floor_le_of_le hdiv_le3
  refine ⟨?_, ?_, ?_, fun x hx ↦ adversarialDist_eq_zero_of_ceil_le hpos
    ((Nat.ceil_le.mpr (by exact_mod_cast hdiv_le3)).trans hx)⟩
  · have h0lt : (⟨0, by omega⟩ : Fin m).1 < ⌊1 / lam⌋₊ := by change 0 < _; omega
    rw [adversarialDist_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0lt h]
  · have h1lt : (⟨1, by omega⟩ : Fin m).1 < ⌊1 / lam⌋₊ := by change 1 < _; omega
    rw [adversarialDist_apply, ite_eq_left_iff.mpr fun h ↦ absurd h1lt h]
  · rw [adversarialDist_apply]
    rcases (by omega : ⌊1 / lam⌋₊ = 2 ∨ ⌊1 / lam⌋₊ = 3) with h2 | h3
    · rw [h2]; simp
    · have hge3 : (3 : ℝ) ≤ 1 / lam := by
        rw [← Nat.cast_three, ← h3]; exact Nat.floor_le (by positivity)
      have hlam : lam = 1 / 3 := by
        linarith [(div_eq_iff hpos.ne').mp (le_antisymm hdiv_le3 hge3)]
      rw [h3, hlam]; norm_num
/-- For $4 \le m$ with $2 \mid m$ and $1 / 3 \le \lambda < 1 / 2$, the $\lambda$-linear terms
cancel across three-coordinate balanced marginals, yielding
`minimaxDetection (Fin m) (Fin 2) lam = 3 / 4 - (m - 2) / (8 * (m - 1))`. -/
theorem cor_optimal_maxmin_fin_two_third_to_half {m : ℕ} (hm : 4 ≤ m) (hdvd : 2 ∣ m)
    {lam : ℝ} (hlo : 1 / 3 ≤ lam) (hhi : lam < 1 / 2) :
    minimaxDetection (Fin m) (Fin 2) lam = 3 / 4 - ((m : ℝ) - 2) / (8 * ((m : ℝ) - 1)) := by
  have hm3 : 3 ≤ m := by omega
  have hm_inv_le : (m : ℝ)⁻¹ ≤ lam := by
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4) (Nat.ofNat_le_cast.mpr hm)]
  obtain ⟨hq0, hq1, hq2, hqz⟩ := adversarialDist_third_to_half_coords hm3 hlo hhi
  rw [(minimaxDetection_eq_balancedPartitionDist (by omega) (by decide) hdvd hm_inv_le
      (by linarith)).2, balancedPartitionDist_def]
  let g3 : (Fin 3 → Fin 2) → ℝ := fun b₀ ↦ ∑ s : Fin 2,
    |((if b₀ 0 = s then lam else 0) + (if b₀ 1 = s then lam else 0) +
        (if b₀ 2 = s then 1 - 2 * lam else 0)) - (1 / 2 : ℝ)|
  have hl1_pref (b : Fin m → Fin 2) :
      partitionL1Dev (adversarialDist m lam) b = g3 (fun i : Fin 3 ↦ b (i.castLE hm3)) := by
    dsimp only [g3, Fin.castLE]; rw [partitionL1Dev_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [unifProbDist_apply, Fintype.card_fin]; push_cast
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; congr 2
    rw [partitionDist_apply, sum_fin_eq_sum_prefix_of_eq_zero hm3 _ fun x hx ↦ by
      rw [indicator_eq_ite_val b s _ x (hqz x hx), ite_self], Fin.sum_univ_three]
    dsimp only [Fin.castLE, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [indicator_eq_ite_val b s _ _ hq0, indicator_eq_ite_val b s _ _ hq1,
      indicator_eq_ite_val b s _ _ hq2]
  rw [expectedPartitionL1Dev_apply]
  simp_rw [hl1_pref]
  rw [sum_permClassDist_prefix_eq (sum_balancedMultiplicity hdvd) hm3 g3]
  let e3 : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
      invFun := fun b₀ ↦ (b₀ 0, b₀ 1, b₀ 2), left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun b₀ ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]
  have hc (x y z s : Fin 2) : #(Finset.univ.filter fun i : Fin 3 ↦ e3 (x, y, z) i = s) =
      (if x = s then 1 else 0) + (if y = s then 1 else 0) + (if z = s then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]; rfl
  obtain ⟨h, rfl⟩ := hdvd; have hh2 : 2 ≤ h := by omega
  have hdiv2 : 2 * h / 2 = h := Nat.mul_div_right h (by decide)
  simp only [urnWithoutReplacementDist_apply, Fin.prod_univ_two, balancedMultiplicity_apply,
    hdiv2, hc, g3, Fin.sum_univ_two, e3]
  norm_num [Nat.descFactorial_zero, Nat.descFactorial_one]
  have hh_cast : (2 : ℝ) ≤ (h : ℝ) := Nat.ofNat_le_cast.mpr hh2
  rw [Nat.cast_sub hh2, Nat.cast_sub (by omega : 1 ≤ h),
    Nat.cast_sub (by omega : 2 ≤ h + h), Nat.cast_sub (by omega : 1 ≤ h + h),
    show lam + lam + (1 - 2 * lam) - 1 / 2 = (1 / 2 : ℝ) by ring,
    show lam + lam - 1 / 2 = 2 * lam - 1 / 2 by ring,
    show lam + (1 - 2 * lam) - 1 / 2 = 1 / 2 - lam by ring,
    show 1 - 2 * lam - 1 / 2 = -(2 * lam - 1 / 2) by ring,
    show lam - 1 / 2 = -(1 / 2 - lam) by ring, abs_neg, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (by linarith : 0 ≤ 2 * lam - 1 / 2),
    abs_of_nonneg (by linarith : 0 ≤ 1 / 2 - lam)]
  push_cast; field_simp (disch := nlinarith); ring
/-- For $4 \le m$ with $2 \mid m$ and $1 / 3 \le \lambda \le 1$, binary max-min correlated-channel
detection equals $\frac{3}{4} - \frac{m \lambda - 1}{4(m - 1)}$ for $\lambda \ge 1 / 2$ and
$\frac{3}{4} - \frac{m - 2}{8(m - 1)}$ for $\lambda < 1 / 2$. -/
theorem cor_optimal_maxmin_fin_two {m : ℕ} (hm : 4 ≤ m) (hdvd : 2 ∣ m)
    {lam : ℝ} (hlo : 1 / 3 ≤ lam) (hhi : lam ≤ 1) :
    minimaxDetection (Fin m) (Fin 2) lam =
      if 1 / 2 ≤ lam then 3 / 4 - ((m : ℝ) * lam - 1) / (4 * ((m : ℝ) - 1))
      else 3 / 4 - ((m : ℝ) - 2) / (8 * ((m : ℝ) - 1)) := by
  split_ifs with hge
  · exact cor_optimal_maxmin_fin_two_ge_half (by omega) hdvd hge hhi
  · exact cor_optimal_maxmin_fin_two_third_to_half hm hdvd hlo (lt_of_not_ge hge)
end SpecialRegimeClosedForms

end Papers.arxiv_2505_08878
