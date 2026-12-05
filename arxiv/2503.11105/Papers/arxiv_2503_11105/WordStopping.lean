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

public import Papers.arxiv_2503_11105.Defs

/-!
# Finite-Word Stopping Antichains for Multiplicative Weights

This module provides finite-word stopping-word antichains `wordStoppingWords` and super-threshold
word-prefix sets `wordStoppingPrefixes` for positive contractive weight tuples
$q : \iota \to (0, 1)$, together with their prefix-freeness, maximal-antichain, stem-union, and
telescoping sum identities used in Section 3 (`MainResult.lean`) of Shivam Dubey, Mrinal Kanti
Roychowdhury, and Saurabh Verma, *"Quantization dimension for a generalized inhomogeneous
bi-Lipschitz iterated function system"* (`arXiv:2503.11105v2`).
-/

public section

namespace Papers.arxiv_2503_11105

open Set Dynamics

variable {ι : Type*}

/-- Auxiliary length bound for finite-word stopping prefixes and stopping words. -/
noncomputable def wordStoppingLen (q : ι → ℝ) (u : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, ∀ w : Word ι, w.length = N → wordProd q w ≤ u then
    Nat.find h else 0

/-- The finite set $\{v \in \iota^* : q_v > u\}$ of super-threshold prefixes. -/
noncomputable def wordStoppingPrefixes [Fintype ι] (q : ι → ℝ) (u : ℝ) : Finset (Word ι) := by
  classical
  exact ((Finset.range (wordStoppingLen q u)).biUnion (wordsOfLengthFinset ι)).filter
    fun v ↦ u < wordProd q v

theorem wordStoppingPrefixes_def [Fintype ι] (q : ι → ℝ) (u : ℝ) :
    wordStoppingPrefixes q u = by
      classical
      exact ((Finset.range (wordStoppingLen q u)).biUnion (wordsOfLengthFinset ι)).filter
        fun v ↦ u < wordProd q v := by rfl

/-- The stopping-word family at scale $u \in (0, 1]$. -/
noncomputable def wordStoppingWords [Fintype ι] (q : ι → ℝ) (u : ℝ) : Finset (Word ι) := by
  classical
  exact if u = 1 then {[]} else
    ((Finset.range (wordStoppingLen q u + 1)).biUnion (wordsOfLengthFinset ι)).filter
      fun w ↦ w ≠ [] ∧ wordProd q w ≤ u ∧ u < wordProd q w.dropLast

theorem wordStoppingWords_def [Fintype ι] (q : ι → ℝ) (u : ℝ) :
    wordStoppingWords q u = by
      classical
      exact if u = 1 then {[]} else
        ((Finset.range (wordStoppingLen q u + 1)).biUnion (wordsOfLengthFinset ι)).filter
          fun w ↦ w ≠ [] ∧ wordProd q w ≤ u ∧ u < wordProd q w.dropLast := by rfl

@[simp]
theorem wordStoppingWords_one [Fintype ι] (q : ι → ℝ) : wordStoppingWords q 1 = {[]} := by
  classical simp [wordStoppingWords_def]

@[simp]
theorem wordStoppingPrefixes_one [Fintype ι] (q : ι → ℝ) : wordStoppingPrefixes q 1 = ∅ := by
  classical
  have hz : wordStoppingLen q 1 = 0 := by
    dsimp [wordStoppingLen]
    split_ifs
    · rw [Nat.find_eq_zero]; intro w hw; cases List.length_eq_zero_iff.mp hw; simp
    · rfl
  simp [wordStoppingPrefixes_def, hz]

theorem wordProd_take_le {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (w : Word ι) (N : ℕ) : wordProd q w ≤ wordProd q (w.take N) := by
  conv_lhs => rw [← List.take_append_drop N w, wordProd_append]
  have hle1 : ∀ u : Word ι, wordProd q u ≤ 1 := fun u ↦ by
    induction u with
    | nil => simp
    | cons i t ih =>
      rw [wordProd_cons]
      exact (mul_le_mul (hq1 i) ih (wordProd_nonneg hq0 t) zero_le_one).trans_eq (one_mul 1)
  exact mul_le_of_le_one_right (wordProd_nonneg hq0 _) (hle1 _)

private lemma exists_wordStoppingLen_spec [Finite ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : 0 < u) :
    ∃ N : ℕ, (∀ w : Word ι, w.length = N → wordProd q w ≤ u) ∧
      N = wordStoppingLen q u := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hu (sup_r_lt_one hq1)
  have hex : ∃ N : ℕ, ∀ w : Word ι, w.length = N → wordProd q w ≤ u :=
    ⟨N₀, fun w hw ↦ (wordProd_le_pow_sup (fun i ↦ (hq0 i).le) w).trans (hw ▸ hN₀.le)⟩
  refine ⟨wordStoppingLen q u, ?_, rfl⟩
  dsimp [wordStoppingLen]
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

private lemma length_lt_wordStoppingLen_of_lt_wordProd [Finite ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : 0 < u) {v : Word ι}
    (hv : u < wordProd q v) : v.length < wordStoppingLen q u := by
  obtain ⟨N, hN, hNeq⟩ := exists_wordStoppingLen_spec hq0 hq1 hu
  rw [← hNeq]; by_contra! hle
  linarith [(wordProd_take_le (fun i ↦ (hq0 i).le) (fun i ↦ (hq1 i).le) v N).trans
    (hN _ (List.length_take_of_le hle))]

theorem mem_wordStoppingPrefixes_iff [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : 0 < u) (v : Word ι) :
    v ∈ wordStoppingPrefixes q u ↔ u < wordProd q v := by
  classical
  rw [wordStoppingPrefixes_def, Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨v.length,
    Finset.mem_range.mpr (length_lt_wordStoppingLen_of_lt_wordProd hq0 hq1 hu hv),
    mem_wordsOfLengthFinset_iff.mpr rfl⟩, hv⟩⟩

theorem mem_wordStoppingWords_iff [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : Word ι) :
    w ∈ wordStoppingWords q u ↔ w ≠ [] ∧ wordProd q w ≤ u ∧ u < wordProd q w.dropLast := by
  classical
  rw [wordStoppingWords_def]
  simp only [hu.2.ne, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h ↦ h.2, fun ⟨hne, hle, hgt⟩ ↦ ⟨⟨w.length, Finset.mem_range.mpr ?_,
    mem_wordsOfLengthFinset_iff.mpr rfl⟩, hne, hle, hgt⟩⟩
  have hdrop := length_lt_wordStoppingLen_of_lt_wordProd hq0 hq1 hu.1 hgt
  rw [List.length_dropLast] at hdrop; have := List.length_pos_of_ne_nil hne; omega

theorem wordProd_wordStoppingWords_bounds [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w : Word ι} (hw : w ∈ wordStoppingWords q u) :
    (Finset.univ.inf' Finset.univ_nonempty q) * u < wordProd q w ∧ wordProd q w ≤ u := by
  let qmin := Finset.univ.inf' Finset.univ_nonempty q
  have hqmin0 : 0 < qmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hq0 i
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [wordStoppingWords_one, Finset.mem_singleton] at hw; subst hw
    simpa [qmin] using (Finset.inf'_lt_iff Finset.univ_nonempty).mpr
      ⟨Classical.arbitrary ι, Finset.mem_univ _, hq1 _⟩
  · obtain ⟨hne, hle, hgt⟩ := (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ w).mp hw
    refine ⟨?_, hle⟩
    conv_rhs => rw [← List.dropLast_append_getLast hne, wordProd_append, wordProd_singleton]
    calc qmin * u < qmin * wordProd q w.dropLast := mul_lt_mul_of_pos_left hgt hqmin0
      _ ≤ q (w.getLast hne) * wordProd q w.dropLast := mul_le_mul_of_nonneg_right
          (Finset.inf'_le q (Finset.mem_univ _)) (wordProd_nonneg (fun i ↦ (hq0 i).le) _)
      _ = wordProd q w.dropLast * q (w.getLast hne) := mul_comm _ _

theorem wordStoppingWords_prefixFree [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w₁ w₂ : Word ι} (hw₁ : w₁ ∈ wordStoppingWords q u) (hw₂ : w₂ ∈ wordStoppingWords q u)
    (hpref : w₁ <+: w₂) : w₁ = w₂ := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp only [wordStoppingWords_one, Finset.mem_singleton] at hw₁ hw₂
    exact hw₁.trans hw₂.symm
  · obtain ⟨_, hle₁, _⟩ := (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ w₁).mp hw₁
    obtain ⟨_, _, hgt₂⟩ := (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ w₂).mp hw₂
    by_contra hne; rcases hpref with ⟨t, rfl⟩
    have ht_ne : t ≠ [] := fun ht ↦ hne (by simp [ht])
    rw [List.dropLast_append_of_ne_nil ht_ne, wordProd_append] at hgt₂
    have hle1 : wordProd q t.dropLast ≤ 1 := by
      simpa using wordProd_take_le (fun i ↦ (hq0 i).le) (fun i ↦ (hq1 i).le) t.dropLast 0
    have hprod_le : wordProd q w₁ * wordProd q t.dropLast ≤ u :=
      (mul_le_of_le_one_right (wordProd_nonneg (fun i ↦ (hq0 i).le) w₁) hle1).trans hle₁
    linarith

theorem existsUnique_wordStoppingWords_prefix [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (ω : ℕ → ι) :
    ∃! w : Word ι, w ∈ wordStoppingWords q u ∧ seqRestrict ω w.length = w := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact ⟨[], ⟨by simp, rfl⟩, fun w ⟨hw, _⟩ ↦ by simpa using hw⟩
  · obtain ⟨N, hN, _⟩ := exists_wordStoppingLen_spec hq0 hq1 hu.1
    have hex : ∃ n : ℕ, wordProd q (seqRestrict ω n) ≤ u :=
      ⟨N, hN _ (length_seqRestrict ω N)⟩
    classical
    let n₀ := Nat.find hex
    have hn₀_pos : 0 < n₀ := by
      by_contra! h0
      have hspec : wordProd q (seqRestrict ω n₀) ≤ u := Nat.find_spec hex
      rw [Nat.le_zero.mp h0, seqRestrict_zero, wordProd_nil] at hspec
      linarith [hu1]
    let w₀ := seqRestrict ω n₀
    have hw₀_ne : w₀ ≠ [] := fun h ↦ by
      have : w₀.length = 0 := by rw [h]; rfl
      rw [length_seqRestrict] at this; omega
    have hw₀_drop : w₀.dropLast = seqRestrict ω (n₀ - 1) := by
      dsimp [w₀]
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hn₀_pos, seqRestrict_succ_append]
      simp
    have hw₀_mem : w₀ ∈ wordStoppingWords q u :=
      (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ w₀).mpr
        ⟨hw₀_ne, Nat.find_spec hex, hw₀_drop ▸
          lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hn₀_pos zero_lt_one))⟩
    refine ⟨w₀, ⟨hw₀_mem, by simp [w₀]⟩, fun w ⟨hw, hseq⟩ ↦ ?_⟩
    rcases le_total w.length w₀.length with hle | hle
    · exact wordStoppingWords_prefixFree hq0 hq1 hu hw hw₀_mem
        (by simpa [w₀, hseq] using seqRestrict_prefix_of_le ω hle)
    · exact (wordStoppingWords_prefixFree hq0 hq1 hu hw₀_mem hw
        (by simpa [w₀, hseq] using seqRestrict_prefix_of_le ω hle)).symm

private lemma sum_wordStoppingPrefixes_addCommMonoid [Fintype ι] [Nonempty ι]
    {M : Type*} [AddCommMonoid M] {q : ι → ℝ} (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (F : Word ι → M) :
    F [] + ∑ v ∈ wordStoppingPrefixes q u, ∑ i : ι, F (v ++ [i]) =
      ∑ v ∈ wordStoppingPrefixes q u, F v + ∑ w ∈ wordStoppingWords q u, F w := by
  classical
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp
  · let T := wordStoppingPrefixes q u; let W := wordStoppingWords q u
    let f : Word ι × ι → Word ι := fun p ↦ p.1 ++ [p.2]
    have hf_inj : Set.InjOn f (T ×ˢ Finset.univ : Finset (Word ι × ι)) := by
      rintro ⟨v₁, i₁⟩ _ ⟨v₂, i₂⟩ _ h
      have hv : v₁ = v₂ := by
        simpa [f, List.dropLast_append_of_ne_nil] using congrArg List.dropLast h
      subst hv
      have hi : i₁ = i₂ := by simpa [f] using congrArg (List.drop v₁.length) h
      simp [hi]
    have himg : (T ×ˢ (Finset.univ : Finset ι)).image f = (T.erase []) ∪ W := by
      ext w; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_erase, f, T, W]
      constructor
      · rintro ⟨⟨v, i⟩, hvT, rfl⟩
        have hv_gt := (mem_wordStoppingPrefixes_iff hq0 hq1 hu.1 v).mp hvT
        by_cases hgt : u < wordProd q (v ++ [i])
        · exact Or.inl ⟨by simp, (mem_wordStoppingPrefixes_iff hq0 hq1 hu.1 _).mpr hgt⟩
        · exact Or.inr <| (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ _).mpr
            ⟨by simp, le_of_not_gt hgt, by simpa [List.dropLast_append_of_ne_nil] using hv_gt⟩
      · rintro (⟨hne, hwT⟩ | hwW)
        · refine ⟨⟨w.dropLast, w.getLast hne⟩,
            (mem_wordStoppingPrefixes_iff hq0 hq1 hu.1 _).mpr ?_,
            List.dropLast_append_getLast hne⟩
          have hprod : wordProd q w ≤ wordProd q w.dropLast := by
            conv_lhs =>
              rw [← List.dropLast_append_getLast hne, wordProd_append, wordProd_singleton]
            exact mul_le_of_le_one_right (wordProd_nonneg (fun i ↦ (hq0 i).le) _) (hq1 _).le
          exact ((mem_wordStoppingPrefixes_iff hq0 hq1 hu.1 w).mp hwT).trans_le hprod
        · obtain ⟨hne, _, hw_drop⟩ := (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ w).mp hwW
          exact ⟨⟨w.dropLast, w.getLast hne⟩,
            (mem_wordStoppingPrefixes_iff hq0 hq1 hu.1 _).mpr hw_drop,
            List.dropLast_append_getLast hne⟩
    have hdisj : Disjoint (T.erase []) W := Finset.disjoint_left.mpr fun w hwT hwW ↦ by
      linarith [(mem_wordStoppingPrefixes_iff hq0 hq1 hu.1 w).mp (Finset.mem_of_mem_erase hwT),
        ((mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ w).mp hwW).2.1]
    have hnil : [] ∈ T := (mem_wordStoppingPrefixes_iff hq0 hq1 hu.1 []).mpr (by simpa using hu1)
    rw [show ∑ v ∈ T, ∑ i : ι, F (v ++ [i]) = ∑ w ∈ (T ×ˢ Finset.univ).image f, F w by
        rw [Finset.sum_image hf_inj, Finset.sum_product],
      himg, Finset.sum_union hdisj, ← add_assoc, Finset.add_sum_erase T F hnil]

theorem sum_wordStoppingPrefixes_telescoping [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (F : Word ι → ℝ) :
    ∑ w ∈ wordStoppingWords q u, F w - F [] =
      ∑ v ∈ wordStoppingPrefixes q u, (∑ i : ι, F (v ++ [i]) - F v) := by
  have h := sum_wordStoppingPrefixes_addCommMonoid hq0 hq1 hu F
  simp only [Finset.sum_sub_distrib]; linarith

theorem sum_wordStoppingWords_rpow_eq_one [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {s : ℝ} (hdim : ∑ i : ι, (q i) ^ s = 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∑ w ∈ wordStoppingWords q u, (wordProd q w) ^ s = 1 := by
  have htel := sum_wordStoppingPrefixes_telescoping hq0 hq1 hu fun w ↦ (wordProd q w) ^ s
  have hzero : ∀ v : Word ι, ∑ i : ι, (wordProd q (v ++ [i])) ^ s - (wordProd q v) ^ s = 0 :=
    fun v ↦ by
      simp_rw [wordProd_append, wordProd_singleton,
        Real.mul_rpow (wordProd_nonneg (fun j ↦ (hq0 j).le) v) (hq0 _).le,
        ← Finset.mul_sum, hdim, mul_one, sub_self]
  simp_rw [hzero, Finset.sum_const_zero, wordProd_nil, Real.one_rpow] at htel; linarith

theorem isFiniteMaxAntichain_wordStoppingWords [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    IsFiniteMaxAntichain (wordStoppingWords q u) := by
  rw [isFiniteMaxAntichain_iff]
  refine ⟨fun ω hω τ hτ hne ↦ wordsIncomparable_iff.mpr
    ⟨fun hpref ↦ hne (wordStoppingWords_prefixFree hq0 hq1 hu hω hτ hpref),
      fun hpref ↦ hne (wordStoppingWords_prefixFree hq0 hq1 hu hτ hω hpref).symm⟩, fun σ ↦ ?_⟩
  obtain ⟨w, ⟨hw, hseq⟩, _⟩ := existsUnique_wordStoppingWords_prefix hq0 hq1 hu σ
  exact ⟨w, hw, hseq⟩

theorem coe_wordStoppingPrefixes_eq_antichainStem_union [Fintype ι] [Nonempty ι] {q : ι → ℝ}
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ((wordStoppingPrefixes q u : Finset (Word ι)) : Set (Word ι)) =
      (⋃ m < minAntichainLen (wordStoppingWords q u), wordsOfLength ι m) ∪
        antichainStem (wordStoppingWords q u) := by
  have hΓ := isFiniteMaxAntichain_wordStoppingWords hq0 hq1 hu
  have h_pref : ∀ {σ τ : Word ι} {i₀ : ι},
      seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) σ.length = σ → τ.length < σ.length →
      τ <+: σ := fun {σ τ _} hseq hlt ↦ by
    have h_take : wordTruncate σ τ.length = τ := by
      rw [← hseq, wordTruncate_seqRestrict hlt.le, seqRestrict_seqAppendWord]
    rw [wordTruncate_def] at h_take; exact h_take ▸ List.take_prefix τ.length σ
  have h_strict : (⋃ m < minAntichainLen (wordStoppingWords q u), wordsOfLength ι m) ∪
      antichainStem (wordStoppingWords q u) =
      {τ : Word ι | ∃ σ ∈ wordStoppingWords q u, τ <+: σ ∧ τ.length < σ.length} := by
    ext τ; simp only [mem_union, mem_iUnion, mem_wordsOfLength_iff, mem_antichainStem_iff,
      mem_ofPred]
    refine ⟨?_, fun ⟨σ, hσ, hpref, hlt⟩ ↦ ?_⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨_, σ, hσ, hpref, hlt⟩)
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        obtain ⟨σ, hσ, hseq⟩ := hΓ.exists_prefix (seqAppendWord τ (fun _ ↦ i₀))
        have hlt : τ.length < σ.length := hm.trans_le (minAntichainLen_le hσ)
        exact ⟨σ, hσ, h_pref hseq hlt, hlt⟩
      · exact ⟨σ, hσ, hpref, hlt⟩
    · by_cases hlen : minAntichainLen (wordStoppingWords q u) ≤ τ.length
      · exact Or.inr ⟨hlen, σ, hσ, hpref, hlt⟩
      · exact Or.inl ⟨τ.length, lt_of_not_ge hlen, rfl⟩
  rw [h_strict]; ext τ
  simp only [Finset.mem_coe, mem_wordStoppingPrefixes_iff hq0 hq1 hu.1, mem_ofPred]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · refine ⟨fun hgt ↦ ?_, fun ⟨σ, hσ, _, hlt⟩ ↦ ?_⟩
    · have hle1 : wordProd q τ ≤ 1 := by
        simpa using wordProd_take_le (fun i ↦ (hq0 i).le) (fun i ↦ (hq1 i).le) τ 0
      linarith
    · rw [wordStoppingWords_one, Finset.mem_singleton] at hσ; subst hσ; simp at hlt
  · refine ⟨fun hgt ↦ ?_, fun ⟨σ, hσ, hpref, hlt⟩ ↦ ?_⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      obtain ⟨σ, hσ, hseq⟩ := hΓ.exists_prefix (seqAppendWord τ (fun _ ↦ i₀))
      obtain ⟨_, hσ_le, _⟩ := (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ σ).mp hσ
      have hlt : τ.length < σ.length := by
        by_contra! hle
        have h_take : wordTruncate τ σ.length = σ := by
          rw [← seqRestrict_seqAppendWord τ (fun _ ↦ i₀), wordTruncate_seqRestrict hle, hseq]
        rw [wordTruncate_def] at h_take
        have h_prod_le : wordProd q τ ≤ wordProd q σ := by
          rw [← h_take]; exact wordProd_take_le (fun i ↦ (hq0 i).le) (fun i ↦ (hq1 i).le) τ σ.length
        linarith
      exact ⟨σ, hσ, h_pref hseq hlt, hlt⟩
    · obtain ⟨_, _, hdrop_gt⟩ := (mem_wordStoppingWords_iff hq0 hq1 ⟨hu.1, hu1⟩ σ).mp hσ
      have h_take_drop : σ.dropLast.take τ.length = τ := by
        rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
        exact (List.prefix_iff_eq_take.mp hpref).symm
      exact hdrop_gt.trans_le (h_take_drop ▸
        wordProd_take_le (fun i ↦ (hq0 i).le) (fun i ↦ (hq1 i).le) σ.dropLast τ.length)

end Papers.arxiv_2503_11105
