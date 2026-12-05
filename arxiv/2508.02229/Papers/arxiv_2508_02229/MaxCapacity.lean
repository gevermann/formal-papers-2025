module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Bariffi, Antonia Wachter-Zeh, Eitan
   Yaakobi, "Sequence Reconstruction over Coloring Channels for Protein Identification",
   arXiv:2508.02229 (v1), https://arxiv.org/abs/2508.02229v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02229.Defs
public import PaperLib.Combinatorics.SetFamily.CoveringDesign
public import PaperLib.Combinatorics.SetFamily.Schonheim

/-!
# Channels Achieving Maximum Capacity and Extremal Profile Sizes

Formalization of Section IV (`Sections/Max_Capacity.tex`) of
Jessica Bariffi, Antonia Wachter-Zeh, and Eitan Yaakobi,
*Sequence Reconstruction over Coloring Channels for Protein Identification* (`arXiv:2508.02229v1`).

## Main declarations

- `Papers.arxiv_2508_02229.isProfileReconstructible_iff_pair_covered`,
  `Papers.arxiv_2508_02229.isProfileReconstructible_iff_distinct_pair_covered`:
  Theorem 4, characterizing universal sequence reconstructibility of
  a coloring profile $\mathbf{I}$ over $\mathcal{A}_q$ ($q \ge 2$) by the condition that every pair
  $(a, b) \in \mathcal{A}_q^2$ (equivalently, every pair of distinct symbols $a \ne b$) is
  contained in at least one coloring $I_j$.
- `Papers.arxiv_2508_02229.isProfileReconstructible_iff_isCoveringDesign`,
  `Papers.arxiv_2508_02229.minReconstructibleProfileSize_eq_coveringNumber`,
  `Papers.arxiv_2508_02229.schonheimBound_le_minReconstructibleProfileSize`:
  Definition 1 equivalence between universally reconstructible $c$-coloring
  profiles and $(q, c, 2)$-covering designs, identifying $t_{\min}(q, c)$ with the minimum
  covering number and establishing Schönheim's lower bound (`Eqs. (5), (7)`).
- `Papers.arxiv_2508_02229.minUniversalProfileSize_two_eq`,
  `Papers.arxiv_2508_02229.minUniversalProfileSize_sub_one_eq`:
  Corollary 1, evaluating $T_{\min}(q, 2) = t_{\min}(q, 2) =
  \binom{q}{2}$ and $T_{\min}(q, q - 1) = t_{\min}(q, q - 1) = 3$ for all $q \ge 3$.
- `Papers.arxiv_2508_02229.minUniversalProfileSize_eq`:
  Proposition 2, proving the exact worst-case threshold
  $T_{\min}(q, c) = \binom{q - 1}{c} + \binom{q - 2}{c - 1} + 1$ for all $q \ge 4$ and
  $2 \le c \le q$.

## Source correspondence

- `Sections/Max_Capacity.tex`:
  - Theorem 4 (, lines 3–22):
    `isProfileReconstructible_iff_pair_covered`,
    `isProfileReconstructible_iff_distinct_pair_covered`.
  - Definition 1 (, lines 25–27) and Eqs. (5), (7) (lines 29–39):
    `isProfileReconstructible_iff_isCoveringDesign`,
    `minReconstructibleProfileSize_eq_coveringNumber`,
    `schonheimBound_le_minReconstructibleProfileSize`.
  - Corollary 1 (, lines 45–51):
    `minUniversalProfileSize_two_eq`, `minUniversalProfileSize_sub_one_eq`.
  - Proposition 2 (, lines 54–64):
    `minUniversalProfileSize_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02229

section PairCoveringCharacterization

/-- One-step unfolding of `coloredSubseq` along the head `x 0` and tail `Fin.tail x` of a
nonempty word `x : Fin (n + 1) → Fin q`. -/
private lemma coloredSubseq_cons {q n : ℕ} (I : Finset (Fin q)) (x : Fin (n + 1) → Fin q) :
    coloredSubseq I x =
      if x 0 ∈ I then x 0 :: coloredSubseq I (Fin.tail x) else coloredSubseq I (Fin.tail x) := by
  rw [coloredSubseq_def, coloredSubseq_def, List.ofFn_succ, List.filter_cons, Fin.tail_def]
  simp only [decide_eq_true_eq]

/-- Inductively, if every pair `(a, b) ∈ Fin q × Fin q` is contained in at least one coloring of
`I`, then `profileSubseq I` is injective on `Fin n → Fin q` for every `n : ℕ`. -/
private theorem profileSubseq_injective_of_pair_covered {q t : ℕ} {I : Fin t → Finset (Fin q)}
    (hcov : ∀ a b : Fin q, ∃ j : Fin t, a ∈ I j ∧ b ∈ I j) :
    ∀ (n : ℕ) (x x' : Fin n → Fin q), profileSubseq I x' = profileSubseq I x → x' = x
  | 0, x, x', _ => Subsingleton.elim x' x
  | n + 1, x, x', heq => by
    obtain ⟨j, hjx', hjx⟩ := hcov (x' 0) (x 0)
    have hsub_j : coloredSubseq (I j) x' = coloredSubseq (I j) x := by
      simpa [profileSubseq_apply] using congrFun heq j
    rw [coloredSubseq_cons (I j) x', coloredSubseq_cons (I j) x,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjx')),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjx))] at hsub_j
    have h0 : x' 0 = x 0 := (List.cons.inj hsub_j).1
    have htail_eq : profileSubseq I (Fin.tail x') = profileSubseq I (Fin.tail x) := by
      funext k
      have hsub_k : coloredSubseq (I k) x' = coloredSubseq (I k) x := by
        simpa [profileSubseq_apply] using congrFun heq k
      rw [coloredSubseq_cons (I k) x', coloredSubseq_cons (I k) x, h0] at hsub_k
      by_cases hk : x 0 ∈ I k
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))] at hsub_k
        simpa [profileSubseq_apply] using (List.cons.inj hsub_k).2
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h))] at hsub_k
        simpa [profileSubseq_apply] using hsub_k
    have htail : Fin.tail x' = Fin.tail x :=
      profileSubseq_injective_of_pair_covered hcov n (Fin.tail x) (Fin.tail x') htail_eq
    calc x' = Fin.cons (x' 0) (Fin.tail x') := (Fin.cons_self_tail x').symm
      _ = Fin.cons (x 0) (Fin.tail x) := by rw [h0, htail]
      _ = x := Fin.cons_self_tail x

/-- Evaluation of `coloredSubseq` on a length-2 word `![a, b]`. -/
private lemma coloredSubseq_pair {q : ℕ} (I : Finset (Fin q)) (a b : Fin q) :
    coloredSubseq I ![a, b] =
      (if a ∈ I then [a] else []) ++ (if b ∈ I then [b] else []) := by
  rw [coloredSubseq_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, List.filter_cons,
    decide_eq_true_eq, List.filter_nil]
  split_ifs <;> simp

/-- If no coloring of `I` contains both `a` and `b`, then the length-2 words `![a, b]` and
`![b, a]` produce identical output tuples under `I`. -/
private lemma profileSubseq_pair_swap_eq {q t : ℕ} {I : Fin t → Finset (Fin q)} {a b : Fin q}
    (hnot : ∀ j : Fin t, a ∈ I j → b ∉ I j) :
    profileSubseq I ![b, a] = profileSubseq I ![a, b] := by
  funext j
  simp only [profileSubseq_apply, coloredSubseq_pair]
  by_cases ha : a ∈ I j <;> by_cases hb : b ∈ I j
  · exact False.elim (hnot j ha hb)
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- For `q ≥ 2` and a coloring profile `I : Fin t → Finset (Fin q)`, universal sequence
reconstructibility holds if and only if every pair `(a, b) ∈ Fin q × Fin q` is contained in at
least one coloring `I j`. -/
theorem isProfileReconstructible_iff_pair_covered {q t : ℕ} (hq : 2 ≤ q)
    (I : Fin t → Finset (Fin q)) :
    IsProfileReconstructible I ↔ ∀ a b : Fin q, ∃ j : Fin t, a ∈ I j ∧ b ∈ I j := by
  constructor
  · intro hrec a b
    by_contra hnot
    push Not at hnot
    by_cases hab : a = b
    · subst hab
      have hex : ∃ b' : Fin q, b' ≠ a := by
        by_cases ha0 : a.val = 0
        · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
          have : (1 : ℕ) = a.val := congrArg Fin.val h
          omega
        · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
          have : (0 : ℕ) = a.val := congrArg Fin.val h
          omega
      obtain ⟨b', hb'a⟩ := hex
      have hnot' : ∀ j : Fin t, a ∈ I j → b' ∉ I j := fun j ha _ ↦ hnot j ha ha
      have hxx' := hrec 2 ![a, b'] ![b', a] (profileSubseq_pair_swap_eq hnot')
      exact hb'a (congrFun hxx' 0)
    · have hxx' := hrec 2 ![a, b] ![b, a] (profileSubseq_pair_swap_eq hnot)
      exact hab (congrFun hxx' 0).symm
  · intro hcov n x x' heq
    exact profileSubseq_injective_of_pair_covered hcov n x x' heq

/-- For `q ≥ 2` and a coloring profile `I : Fin t → Finset (Fin q)`, universal sequence
reconstructibility holds if and only if every pair of distinct symbols `a ≠ b` in `Fin q` is
contained in at least one coloring `I j`. -/
theorem isProfileReconstructible_iff_distinct_pair_covered {q t : ℕ} (hq : 2 ≤ q)
    (I : Fin t → Finset (Fin q)) :
    IsProfileReconstructible I ↔ ∀ a b : Fin q, a ≠ b → ∃ j : Fin t, a ∈ I j ∧ b ∈ I j := by
  rw [isProfileReconstructible_iff_pair_covered hq I]
  constructor
  · intro hcov a b _
    exact hcov a b
  · intro hcov a b
    by_cases hab : a = b
    · subst hab
      have hex : ∃ b' : Fin q, a ≠ b' := by
        by_cases ha0 : a.val = 0
        · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
          have : a.val = 1 := congrArg Fin.val h
          omega
        · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
          have : a.val = 0 := congrArg Fin.val h
          omega
      obtain ⟨b', hab'⟩ := hex
      obtain ⟨j, hj, _⟩ := hcov a b' hab'
      exact ⟨j, hj, hj⟩
    · exact hcov a b hab

end PairCoveringCharacterization

section CoveringDesignBridge

/-- For `q ≥ 2`, a `c`-coloring profile `I : Fin t → Finset (Fin q)` achieves universal sequence
reconstruction if and only if its block set `Finset.univ.image I` forms a `(q, c, 2)`-covering
design over `Fin q`. -/
theorem isProfileReconstructible_iff_isCoveringDesign {q t c : ℕ} (hq : 2 ≤ q)
    {I : Fin t → Finset (Fin q)} (hI : IsColoringProfile c I) :
    IsProfileReconstructible I ↔
      Finset.IsCoveringDesign (Finset.univ : Finset (Fin q)) c 2 (Finset.univ.image I) := by
  rw [isProfileReconstructible_iff_distinct_pair_covered hq I, Finset.isCoveringDesign_iff]
  refine ⟨fun hcov ↦ ⟨?_, ?_⟩, fun hdes a b hab ↦ ?_⟩
  · intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨Finset.subset_univ _, hI.2 j⟩
  · intro T _ hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
    obtain ⟨j, ha, hb⟩ := hcov a b hab
    refine ⟨I j, Finset.mem_image_of_mem I (Finset.mem_univ j), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rw [Finset.mem_singleton.mp hx']
      exact hb
  · obtain ⟨B, hBmem, hsub⟩ :=
      hdes.2 {a, b} (Finset.subset_univ _) (Finset.card_pair hab)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hBmem
    exact ⟨j, hsub (Finset.mem_insert_self a {b}),
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩

/-- For `2 ≤ c ≤ q - 1`, the minimum reconstructible profile size `t_{\min}(q, c)` equals the
covering number `Finset.coveringNumber (Finset.univ : Finset (Fin q)) c 2`. -/
theorem minReconstructibleProfileSize_eq_coveringNumber {q c : ℕ} (hc : 2 ≤ c)
    (hcq : c ≤ q - 1) :
    minReconstructibleProfileSize q c =
      Finset.coveringNumber (Finset.univ : Finset (Fin q)) c 2 := by
  have hq : 2 ≤ q := by omega
  rw [minReconstructibleProfileSize_def, Finset.coveringNumber_def]
  congr 1
  ext t
  constructor
  · rintro ⟨I, hI, hrec⟩
    refine ⟨Finset.univ.image I, ?_, ?_⟩
    · exact (isProfileReconstructible_iff_isCoveringDesign hq hI).mp hrec
    · rw [Finset.card_image_of_injective _ hI.1, Finset.card_fin]
  · rintro ⟨B, hB, hBcard⟩
    have hcard_eq : Fintype.card B = t := by simpa using hBcard
    let e : Fin t ≃ B := (Fintype.equivFinOfCardEq hcard_eq).symm
    let I : Fin t → Finset (Fin q) := fun j ↦ (e j).1
    have hI : IsColoringProfile c I := by
      refine ⟨fun j₁ j₂ heq ↦ e.injective (Subtype.ext heq), fun j ↦ ?_⟩
      exact hB.card_block (e j).2
    have himg : Finset.univ.image I = B := by
      ext b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, I]
      constructor
      · rintro ⟨j, rfl⟩
        exact (e j).2
      · intro hb
        refine ⟨e.symm ⟨b, hb⟩, ?_⟩
        simp
    refine ⟨I, hI, (isProfileReconstructible_iff_isCoveringDesign hq hI).mpr ?_⟩
    rwa [himg]

/-- Schönheim's lower bound for `t_{\min}(q, c)`:
$\lceil \frac{q}{c} \lceil \frac{q-1}{c-1} \rceil \rceil \le t_{\min}(q, c)$ whenever
$2 \le c \le q - 1$. -/
theorem schonheimBound_le_minReconstructibleProfileSize {q c : ℕ} (hc : 2 ≤ c)
    (hcq : c ≤ q - 1) :
    Finset.schonheimBound q c 2 ≤ minReconstructibleProfileSize q c := by
  rw [minReconstructibleProfileSize_eq_coveringNumber hc hcq]
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.schonheimBound_le_coveringNumber
      (V := (Finset.univ : Finset (Fin q))) (k := c) (t := 2)
      (by omega) hc (by simp; omega)

end CoveringDesignBridge

section WorstCaseThreshold

/-- The subfamily of `c`-colorings over `Fin q` containing both `a` and `b`. -/
private def coloringsContainingPair (q c : ℕ) (a b : Fin q) : Finset (Finset (Fin q)) :=
  (colorings q c).filter (fun J ↦ a ∈ J ∧ b ∈ J)

/-- The subfamily of `c`-colorings over `Fin q` not containing both `a` and `b`. -/
private def coloringsAvoidingPair (q c : ℕ) (a b : Fin q) : Finset (Finset (Fin q)) :=
  (colorings q c).filter (fun J ↦ ¬ (a ∈ J ∧ b ∈ J))

/-- For `2 ≤ c ≤ q` and distinct `a ≠ b : Fin q`, exactly `(q - 2).choose (c - 2)` `c`-subsets
of `Fin q` contain both `a` and `b`. -/
private lemma card_coloringsContainingPair {q c : ℕ} (hc : 2 ≤ c) {a b : Fin q}
    (hab : a ≠ b) :
    (coloringsContainingPair q c a b).card = (q - 2).choose (c - 2) := by
  let rest : Finset (Fin q) := Finset.univ \ ({a, b} : Finset (Fin q))
  have hrest_card : rest.card = q - 2 := by
    rw [Finset.card_sdiff]
    simp [Finset.card_pair hab]
  have himg : (rest.powersetCard (c - 2)).image (fun K ↦ insert a (insert b K)) =
      coloringsContainingPair q c a b := by
    ext J
    simp only [Finset.mem_image, Finset.mem_powersetCard, coloringsContainingPair,
      Finset.mem_filter, mem_colorings_iff]
    constructor
    · rintro ⟨K, ⟨hKsub, hKcard⟩, rfl⟩
      have haK : a ∉ K := fun ha ↦ (Finset.mem_sdiff.mp (hKsub ha)).2 (Finset.mem_insert_self a _)
      have hbK : b ∉ K := fun hb ↦
        (Finset.mem_sdiff.mp (hKsub hb)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have habK : a ∉ insert b K := by simp [hab, haK]
      refine ⟨?_, Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
      rw [Finset.card_insert_of_notMem habK, Finset.card_insert_of_notMem hbK, hKcard]
      omega
    · rintro ⟨hJcard, haJ, hbJ⟩
      let K : Finset (Fin q) := (J.erase b).erase a
      have hKsub : K ⊆ rest := by
        intro x hx
        simp only [K, Finset.mem_erase, ne_eq] at hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx.1, hx.2.1]⟩
      have hb_erase : b ∈ J.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbJ⟩
      have hKcard : K.card = c - 2 := by
        have hK_eq : K = (J.erase a).erase b := by
          ext x
          simp only [K, Finset.mem_erase]
          tauto
        rw [hK_eq, Finset.card_erase_of_mem hb_erase, Finset.card_erase_of_mem haJ, hJcard]
        omega
      refine ⟨K, ⟨hKsub, hKcard⟩, ?_⟩
      ext x
      simp only [K, Finset.mem_insert, Finset.mem_erase, ne_eq]
      by_cases hxa : x = a
      · subst hxa
        simp [haJ]
      · by_cases hxb : x = b
        · subst hxb
          simp [hbJ]
        · simp [hxa, hxb]
  have hinj : Set.InjOn (fun K : Finset (Fin q) ↦ insert a (insert b K))
      (rest.powersetCard (c - 2)) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have hK₁sub := (Finset.mem_powersetCard.mp hK₁).1
    have hK₂sub := (Finset.mem_powersetCard.mp hK₂).1
    ext x
    by_cases hxa : x = a
    · subst hxa
      have h1 : x ∉ K₁ := fun hx ↦ (Finset.mem_sdiff.mp (hK₁sub hx)).2 (Finset.mem_insert_self x _)
      have h2 : x ∉ K₂ := fun hx ↦ (Finset.mem_sdiff.mp (hK₂sub hx)).2 (Finset.mem_insert_self x _)
      simp [h1, h2]
    · by_cases hxb : x = b
      · subst hxb
        have h1 : x ∉ K₁ := fun hx ↦
          (Finset.mem_sdiff.mp (hK₁sub hx)).2
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
        have h2 : x ∉ K₂ := fun hx ↦
          (Finset.mem_sdiff.mp (hK₂sub hx)).2
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
        simp [h1, h2]
      · have hmem := Finset.ext_iff.mp heq x
        simp only [Finset.mem_insert, hxa, hxb, false_or] at hmem
        exact hmem
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hrest_card]

/-- Pascal's binomial identity applied twice: for `2 ≤ c ≤ q`,
$\binom{q}{c} = \binom{q - 2}{c - 2} + \binom{q - 1}{c} + \binom{q - 2}{c - 1}$. -/
private lemma choose_eq_choose_add_choose_add_choose {q c : ℕ} (hc : 2 ≤ c) (hcq : c ≤ q) :
    q.choose c = (q - 2).choose (c - 2) + (q - 1).choose c + (q - 2).choose (c - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, show k + 2 - 2 = k by omega,
    show m + 2 - 1 = m + 1 by omega, show k + 2 - 1 = k + 1 by omega]
  have h1 : (m + 2).choose (k + 2) = (m + 1).choose (k + 1) + (m + 1).choose (k + 2) :=
    Nat.choose_succ_succ (m + 1) (k + 1)
  have h2 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
    Nat.choose_succ_succ m k
  omega

/-- For `2 ≤ c ≤ q` and distinct `a ≠ b : Fin q`, the number of `c`-subsets of `Fin q` not
containing both `a` and `b` is $\binom{q - 1}{c} + \binom{q - 2}{c - 1}$. -/
private lemma card_coloringsAvoidingPair {q c : ℕ} (hc : 2 ≤ c) (hcq : c ≤ q) {a b : Fin q}
    (hab : a ≠ b) :
    (coloringsAvoidingPair q c a b).card = (q - 1).choose c + (q - 2).choose (c - 1) := by
  have hunion :
      coloringsContainingPair q c a b ∪ coloringsAvoidingPair q c a b = colorings q c := by
    ext J
    simp only [Finset.mem_union, coloringsContainingPair, coloringsAvoidingPair, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (coloringsContainingPair q c a b) (coloringsAvoidingPair q c a b) := by
    rw [Finset.disjoint_left]
    intro J h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsum : (coloringsContainingPair q c a b).card + (coloringsAvoidingPair q c a b).card =
      (colorings q c).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_coloringsContainingPair hc hab, card_colorings,
    choose_eq_choose_add_choose_add_choose hc hcq] at hsum
  omega

/-- Any `c`-coloring profile of size at least $\binom{q - 1}{c} + \binom{q - 2}{c - 1} + 1$
(`2 ≤ c ≤ q`) achieves universal sequence reconstruction. -/
private theorem isProfileReconstructible_of_choose_add_choose_add_one_le {q c t : ℕ}
    (hc : 2 ≤ c) (hcq : c ≤ q) (ht : (q - 1).choose c + (q - 2).choose (c - 1) + 1 ≤ t)
    {I : Fin t → Finset (Fin q)} (hI : IsColoringProfile c I) :
    IsProfileReconstructible I := by
  have hq : 2 ≤ q := by omega
  rw [isProfileReconstructible_iff_distinct_pair_covered hq I]
  intro a b hab
  by_contra hnot
  push Not at hnot
  have hsub : Finset.univ.image I ⊆ coloringsAvoidingPair q c a b := by
    intro J hJ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
    exact Finset.mem_filter.mpr ⟨mem_colorings_iff.mpr (hI.2 j), fun h ↦ hnot j h.1 h.2⟩
  have hcard_le : (Finset.univ.image I).card ≤ (coloringsAvoidingPair q c a b).card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hI.1, Finset.card_fin,
    card_coloringsAvoidingPair hc hcq hab] at hcard_le
  omega

/-- Upper bound for `minUniversalProfileSize`: for `2 ≤ c ≤ q`,
$T_{\min}(q, c) \le \binom{q - 1}{c} + \binom{q - 2}{c - 1} + 1$. -/
private theorem minUniversalProfileSize_le_choose_add_choose_add_one {q c : ℕ} (hc : 2 ≤ c)
    (hcq : c ≤ q) :
    minUniversalProfileSize q c ≤ (q - 1).choose c + (q - 2).choose (c - 1) + 1 :=
  Nat.sInf_le fun _ ht _ hI ↦
    isProfileReconstructible_of_choose_add_choose_add_one_le hc hcq ht hI

/-- General monotonicity inequality `t_{\min}(q, c) ≤ T_{\min}(q, c)` for `2 ≤ c ≤ q`. -/
private theorem minReconstructibleProfileSize_le_minUniversalProfileSize {q c : ℕ} (hc : 2 ≤ c)
    (hcq : c ≤ q) :
    minReconstructibleProfileSize q c ≤ minUniversalProfileSize q c := by
  set T := minUniversalProfileSize q c
  have hnonempty : {M : ℕ | ∀ (t : ℕ), M ≤ t → ∀ I : Fin t → Finset (Fin q),
      IsColoringProfile c I → IsProfileReconstructible I}.Nonempty :=
    ⟨(q - 1).choose c + (q - 2).choose (c - 1) + 1,
      fun _ ht _ hI ↦ isProfileReconstructible_of_choose_add_choose_add_one_le hc hcq ht hI⟩
  have hT_mem := Nat.sInf_mem hnonempty
  have hT_le_bound : T ≤ (q - 1).choose c + (q - 2).choose (c - 1) + 1 :=
    minUniversalProfileSize_le_choose_add_choose_add_one hc hcq
  have hpos : 1 ≤ (q - 2).choose (c - 2) := Nat.choose_pos (by omega)
  have hchoose := choose_eq_choose_add_choose_add_choose hc hcq
  have hT_le_card : T ≤ (colorings q c).card := by
    rw [card_colorings]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hT_le_card
  have hcard_eq : Fintype.card S = T := by simpa using hScard
  let e : Fin T ≃ S := (Fintype.equivFinOfCardEq hcard_eq).symm
  let I : Fin T → Finset (Fin q) := fun j ↦ (e j).1
  have hI : IsColoringProfile c I := by
    refine ⟨fun j₁ j₂ heq ↦ e.injective (Subtype.ext heq), fun j ↦ ?_⟩
    exact mem_colorings_iff.mp (hSsub (e j).2)
  exact Nat.sInf_le ⟨I, hI, hT_mem T le_rfl I hI⟩

/-- For `q ≥ 3`, $T_{\min}(q, 2) = t_{\min}(q, 2) = \binom{q}{2}$. -/
theorem minUniversalProfileSize_two_eq {q : ℕ} (hq : 3 ≤ q) :
    minUniversalProfileSize q 2 = minReconstructibleProfileSize q 2 ∧
      minReconstructibleProfileSize q 2 = q.choose 2 := by
  have hmin : minReconstructibleProfileSize q 2 = q.choose 2 := by
    rw [minReconstructibleProfileSize_eq_coveringNumber le_rfl (by omega),
      Finset.coveringNumber_two_two (V := (Finset.univ : Finset (Fin q)))
        (by simpa using (show 2 ≤ q by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hlow : q.choose 2 ≤ minUniversalProfileSize q 2 := by
    rw [← hmin]
    exact minReconstructibleProfileSize_le_minUniversalProfileSize le_rfl (by omega)
  have hhigh : minUniversalProfileSize q 2 ≤ q.choose 2 := by
    have hub := minUniversalProfileSize_le_choose_add_choose_add_one
      (q := q) (c := 2) le_rfl (by omega)
    have hchoose := choose_eq_choose_add_choose_add_choose (q := q) (c := 2) le_rfl (by omega)
    simp only [Nat.sub_self, Nat.choose_zero_right] at hchoose
    omega
  exact ⟨by omega, hmin⟩

/-- For `q ≥ 3`, $T_{\min}(q, q - 1) = t_{\min}(q, q - 1) = 3$. -/
theorem minUniversalProfileSize_sub_one_eq {q : ℕ} (hq : 3 ≤ q) :
    minUniversalProfileSize q (q - 1) = minReconstructibleProfileSize q (q - 1) ∧
      minReconstructibleProfileSize q (q - 1) = 3 := by
  have hmin : minReconstructibleProfileSize q (q - 1) = 3 := by
    rw [minReconstructibleProfileSize_eq_coveringNumber (by omega) (by omega)]
    have hcov := Finset.coveringNumber_sub_one_two
      (V := (Finset.univ : Finset (Fin q))) (by simpa using hq)
    simpa [Finset.card_univ, Fintype.card_fin] using hcov
  have hlow : 3 ≤ minUniversalProfileSize q (q - 1) := by
    rw [← hmin]
    exact minReconstructibleProfileSize_le_minUniversalProfileSize (by omega) (by omega)
  have hhigh : minUniversalProfileSize q (q - 1) ≤ 3 := by
    have hub := minUniversalProfileSize_le_choose_add_choose_add_one
      (q := q) (c := q - 1) (by omega) (by omega)
    have hsub : q - 1 - 1 = q - 2 := by omega
    rw [Nat.choose_self, hsub, Nat.choose_self] at hub
    omega
  exact ⟨by omega, hmin⟩

/-- For `q ≥ 4` and `2 ≤ c ≤ q`, the minimum number of distinct `c`-coloring channels guaranteeing
universal sequence reconstruction is
$T_{\min}(q, c) = \binom{q - 1}{c} + \binom{q - 2}{c - 1} + 1$. -/
theorem minUniversalProfileSize_eq {q c : ℕ} (hq : 4 ≤ q) (hc : 2 ≤ c) (hcq : c ≤ q) :
    minUniversalProfileSize q c = (q - 1).choose c + (q - 2).choose (c - 1) + 1 := by
  set N := (q - 1).choose c + (q - 2).choose (c - 1)
  have hub : minUniversalProfileSize q c ≤ N + 1 :=
    minUniversalProfileSize_le_choose_add_choose_add_one hc hcq
  have hnonempty : {M : ℕ | ∀ (t : ℕ), M ≤ t → ∀ I : Fin t → Finset (Fin q),
      IsColoringProfile c I → IsProfileReconstructible I}.Nonempty :=
    ⟨N + 1, fun _ ht _ hI ↦ isProfileReconstructible_of_choose_add_choose_add_one_le hc hcq ht hI⟩
  have hT_mem := Nat.sInf_mem hnonempty
  let a₀ : Fin q := ⟨0, by omega⟩
  let b₀ : Fin q := ⟨1, by omega⟩
  have hab₀ : a₀ ≠ b₀ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hcard : (coloringsAvoidingPair q c a₀ b₀).card = N :=
    card_coloringsAvoidingPair hc hcq hab₀
  have hcard_eq : Fintype.card (coloringsAvoidingPair q c a₀ b₀) = N := by simpa using hcard
  let e : Fin N ≃ coloringsAvoidingPair q c a₀ b₀ := (Fintype.equivFinOfCardEq hcard_eq).symm
  let I₀ : Fin N → Finset (Fin q) := fun j ↦ (e j).1
  have hI₀ : IsColoringProfile c I₀ := by
    refine ⟨fun j₁ j₂ heq ↦ e.injective (Subtype.ext heq), fun j ↦ ?_⟩
    exact mem_colorings_iff.mp (Finset.mem_filter.mp (e j).2).1
  have hnot_rec : ¬ IsProfileReconstructible I₀ := by
    rw [isProfileReconstructible_iff_distinct_pair_covered (by omega) I₀]
    push Not
    refine ⟨a₀, b₀, hab₀, fun j ha hb ↦ ?_⟩
    exact (Finset.mem_filter.mp (e j).2).2 ⟨ha, hb⟩
  have hlb : N + 1 ≤ minUniversalProfileSize q c := by
    by_contra hlt
    have hle : minUniversalProfileSize q c ≤ N := by omega
    exact hnot_rec (hT_mem N hle I₀ hI₀)
  omega

/-- Concrete non-vacuity and sharpness sanity check at `q = 4`:
`Tmin(4, 2) = 6`, `Tmin(4, 3) = 3`, a `3`-coloring profile of size `3` is reconstructible, and
a `3`-coloring profile of size `2` fails universal reconstructibility. -/
private theorem maxCapacity_nonvacuity_check :
    minUniversalProfileSize 4 2 = 6 ∧
      minUniversalProfileSize 4 3 = 3 ∧
      (let Ipos : Fin 3 → Finset (Fin 4) := ![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}]
       IsColoringProfile 3 Ipos ∧ IsProfileReconstructible Ipos) ∧
      (let Ineg : Fin 2 → Finset (Fin 4) := ![{1, 2, 3}, {0, 2, 3}]
       IsColoringProfile 3 Ineg ∧ ¬ IsProfileReconstructible Ineg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := minUniversalProfileSize_eq (q := 4) (c := 2) (by omega) (by omega) (by omega)
    simpa using h
  · have h := minUniversalProfileSize_eq (q := 4) (c := 3) (by omega) (by omega) (by omega)
    simpa using h
  · dsimp only
    have hI : IsColoringProfile 3 (![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}] : Fin 3 → Finset (Fin 4)) :=
      ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide,
       fun j ↦ by fin_cases j <;> decide⟩
    refine ⟨hI, ?_⟩
    rw [isProfileReconstructible_iff_distinct_pair_covered (by omega)]
    intro a b _
    fin_cases a <;> fin_cases b
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  · dsimp only
    have hI : IsColoringProfile 3 (![{1, 2, 3}, {0, 2, 3}] : Fin 2 → Finset (Fin 4)) :=
      ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide,
       fun j ↦ by fin_cases j <;> decide⟩
    refine ⟨hI, ?_⟩
    rw [isProfileReconstructible_iff_distinct_pair_covered (by omega)]
    push Not
    refine ⟨0, 1, by decide, fun j ha hb ↦ ?_⟩
    fin_cases j <;> revert ha hb <;> decide

end WorstCaseThreshold

end Papers.arxiv_2508_02229
