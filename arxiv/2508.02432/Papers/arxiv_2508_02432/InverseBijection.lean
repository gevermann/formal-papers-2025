module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.InverseAlgorithm

/-!
# Inverse Bijections on Types B and D and Main Theorems

Formalization of Section 4.2 (`main.tex:986-1101`) and the main bijection results
(`main.tex:97-113`) of Kevin Liu, *Descent sets of cyclic permutations in types B and D*
(`arXiv:2508.02432`), under standard Lean axioms:

- Pre-image classification (`\label{lem:preimages_1}`, `\label{lem:preimages_2}`,
  `\label{cor:preimages_2}`).
- Explicit inverses $\Psi_{\mathfrak{C}_{D, n + 1}}$ and
  $\Psi_{\overline{\mathfrak{C}_{D, n + 1}}}$ (`\label{lem:inverses}`).
- Main bijection and descent-set equinumerosity theorems (`\label{thm:main_thm}`,
  `\label{thm:main_cor}`).
-/

public section

namespace Papers.arxiv_2508_02432

private lemma ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma iff_of_not_mem_desSymmDiff {m₁ m₂ : ℕ} {τ₁ : SignedPerm m₁} {τ₂ : SignedPerm m₂}
    {d : ℕ} (h : d ∉ desSymmDiff τ₁ τ₂) : d ∈ descentSet τ₁ ↔ d ∈ descentSet τ₂ := by
  rw [mem_desSymmDiff_iff] at h; tauto

private lemma evalSigned_flipOnePerm_mul_one {n : ℕ} (hn : 1 ≤ n) {σ : SignedPerm n}
    (h1 : (evalSigned σ 1).natAbs = 1) :
    evalSigned (flipOnePerm n * σ) 1 = -evalSigned σ 1 := by
  rw [evalSigned_of_mem le_rfl hn, signedVal_flipOnePerm_mul,
    ← evalSigned_of_mem le_rfl hn, ite_t h1]

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

section PreimagesAndTypeDInverses

private lemma negStat_negPerm_eq {m : ℕ} (σ : SignedPerm m) :
    negStat (negPerm σ) = m - negStat σ := by
  rw [negStat_eq_negCount, negStat_eq_negCount, negCount_negPerm]
private lemma negStat_le {m : ℕ} (σ : SignedPerm m) : negStat σ ≤ m := by
  rw [negStat_eq_negCount, SignedPerm.negCount_def]
  exact (Finset.card_le_univ _).trans (by simp)
private lemma even_negStat_flipOnePerm_mul_iff {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    Even (negStat (flipOnePerm n * σ)) ↔ ¬ Even (negStat σ) := by
  rw [negStat_eq_negCount, negStat_eq_negCount]; exact even_negCount_flipOnePerm_mul_iff hn σ
private lemma mem_cyclicTypeDPerms_iff_even {m : ℕ} (π : SignedPerm m) :
    π ∈ cyclicTypeDPerms m ↔ π ∈ cyclicSignedPerms m ∧ Even (negStat π) := by
  simp [mem_cyclicTypeDPerms_iff, mem_cyclicSignedPerms_iff, SignedPerm.mem_typeDSubgroup_iff,
    negStat_eq_negCount]
private lemma mem_cyclicTypeDComplPerms_iff_not_even {m : ℕ} (π : SignedPerm m) :
    π ∈ cyclicTypeDComplPerms m ↔ π ∈ cyclicSignedPerms m ∧ ¬ Even (negStat π) := by
  simp [mem_cyclicTypeDComplPerms_iff, mem_cyclicSignedPerms_iff, SignedPerm.mem_typeDSubgroup_iff,
    negStat_eq_negCount]
private lemma mem_cyclicSignedPerms_of_pos {n : ℕ} {π : SignedPerm (n + 1)}
    (h : π ∈ cyclicSignedPermsPos n) : π ∈ cyclicSignedPerms (n + 1) :=
  (mem_cyclicSignedPerms_iff π).mpr ((mem_cyclicSignedPermsPos_iff π).mp h).1
private lemma mem_cyclicSignedPerms_of_neg {n : ℕ} {π : SignedPerm (n + 1)}
    (h : π ∈ cyclicSignedPermsNeg n) : π ∈ cyclicSignedPerms (n + 1) :=
  (mem_cyclicSignedPerms_iff π).mpr ((mem_cyclicSignedPermsNeg_iff π).mp h).1
private lemma not_mem_pos_and_neg {n : ℕ} {π : SignedPerm (n + 1)} :
    ¬ (π ∈ cyclicSignedPermsPos n ∧ π ∈ cyclicSignedPermsNeg n) := fun ⟨h1, h2⟩ ↦
  ((mem_cyclicSignedPermsPos_iff π).mp h1).2 ((mem_cyclicSignedPermsNeg_iff π).mp h2).2

private lemma quadrants_of_four {n : ℕ} {π₁ π₂ π₃ π₄ : SignedPerm (n + 1)} {P : Prop}
    (h1p : π₁ ∈ cyclicSignedPermsPos n) (h2p : π₂ ∈ cyclicSignedPermsPos n)
    (h3n : π₃ ∈ cyclicSignedPermsNeg n) (h4n : π₄ ∈ cyclicSignedPermsNeg n)
    (he1 : Even (negStat π₁) ↔ P) (he2 : Even (negStat π₂) ↔ ¬ P)
    (he3 : Even (negStat π₃) ↔ ¬ P) (he4 : Even (negStat π₄) ↔ P) :
    let S : Finset (SignedPerm (n + 1)) := {π₁, π₂, π₃, π₄}
    S.card = 4 ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsPos n ∧ π ∈ cyclicTypeDPerms (n + 1)) ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsPos n ∧ π ∈ cyclicTypeDComplPerms (n + 1)) ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsNeg n ∧ π ∈ cyclicTypeDPerms (n + 1)) ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsNeg n ∧ π ∈ cyclicTypeDComplPerms (n + 1)) := by
  intro S
  have hcard : S.card = 4 := card_four_of_ne
    (fun h ↦ by rw [h] at he1; tauto) (fun h ↦ not_mem_pos_and_neg ⟨h1p, h ▸ h3n⟩)
    (fun h ↦ not_mem_pos_and_neg ⟨h1p, h ▸ h4n⟩) (fun h ↦ not_mem_pos_and_neg ⟨h2p, h ▸ h3n⟩)
    (fun h ↦ not_mem_pos_and_neg ⟨h2p, h ▸ h4n⟩) (fun h ↦ by rw [h] at he3; tauto)
  have hm1 : π₁ ∈ S := by simp [S]
  have hm2 : π₂ ∈ S := by simp [S]
  have hm3 : π₃ ∈ S := by simp [S]
  have hm4 : π₄ ∈ S := by simp [S]
  refine ⟨hcard, ?_⟩
  by_cases hp : P
  · exact ⟨⟨π₁, hm1, h1p, (mem_cyclicTypeDPerms_iff_even _).mpr
        ⟨mem_cyclicSignedPerms_of_pos h1p, he1.mpr hp⟩⟩,
      ⟨π₂, hm2, h2p, (mem_cyclicTypeDComplPerms_iff_not_even _).mpr
        ⟨mem_cyclicSignedPerms_of_pos h2p, fun h ↦ he2.mp h hp⟩⟩,
      ⟨π₄, hm4, h4n, (mem_cyclicTypeDPerms_iff_even _).mpr
        ⟨mem_cyclicSignedPerms_of_neg h4n, he4.mpr hp⟩⟩,
      ⟨π₃, hm3, h3n, (mem_cyclicTypeDComplPerms_iff_not_even _).mpr
        ⟨mem_cyclicSignedPerms_of_neg h3n, fun h ↦ he3.mp h hp⟩⟩⟩
  · exact ⟨⟨π₂, hm2, h2p, (mem_cyclicTypeDPerms_iff_even _).mpr
        ⟨mem_cyclicSignedPerms_of_pos h2p, he2.mpr hp⟩⟩,
      ⟨π₁, hm1, h1p, (mem_cyclicTypeDComplPerms_iff_not_even _).mpr
        ⟨mem_cyclicSignedPerms_of_pos h1p, fun h ↦ hp (he1.mp h)⟩⟩,
      ⟨π₃, hm3, h3n, (mem_cyclicTypeDPerms_iff_even _).mpr
        ⟨mem_cyclicSignedPerms_of_neg h3n, he3.mpr hp⟩⟩,
      ⟨π₄, hm4, h4n, (mem_cyclicTypeDComplPerms_iff_not_even _).mpr
        ⟨mem_cyclicSignedPerms_of_neg h4n, fun h ↦ hp (he4.mp h)⟩⟩⟩

/-- Candidate pre-images of $\{\sigma, (-1)\sigma\}$ under $\Phi$ (`\label{lem:preimages_1}`,
`main.tex:998-1026`). -/
theorem preimages_candidates {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    let π₁ := psi n σ
    let π₂ := psi n (flipOnePerm n * σ)
    let π₃ := negPerm (psi n (negPerm σ))
    let π₄ := negPerm (psi n (negPerm (flipOnePerm n * σ)))
    let S : Finset (SignedPerm (n + 1)) := {π₁, π₂, π₃, π₄}
    (π₁ ∈ cyclicSignedPermsPos n ∧ π₂ ∈ cyclicSignedPermsPos n ∧
      π₃ ∈ cyclicSignedPermsNeg n ∧ π₄ ∈ cyclicSignedPermsNeg n) ∧
    ((Even (negStat π₁) ↔ Even (negStat σ)) ∧
      (Even (negStat π₄) ↔ Even (negStat σ)) ∧
      (Even (negStat π₂) ↔ Even (negStat (flipOnePerm n * σ))) ∧
      (Even (negStat π₃) ↔ Even (negStat (flipOnePerm n * σ)))) ∧
    ((∀ π ∈ cyclicSignedPerms (n + 1),
        (Phi n π = σ ∨ Phi n π = flipOnePerm n * σ) ↔ π ∈ S) ∧
      S.card = 4 ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsPos n ∧ π ∈ cyclicTypeDPerms (n + 1)) ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsPos n ∧ π ∈ cyclicTypeDComplPerms (n + 1)) ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsNeg n ∧ π ∈ cyclicTypeDPerms (n + 1)) ∧
      (∃ π ∈ S, π ∈ cyclicSignedPermsNeg n ∧ π ∈ cyclicTypeDComplPerms (n + 1))) := by
  intro π₁ π₂ π₃ π₄ S
  have h1p : π₁ ∈ cyclicSignedPermsPos n := psi_mem_cyclicSignedPermsPos n σ
  have h2p : π₂ ∈ cyclicSignedPermsPos n := psi_mem_cyclicSignedPermsPos n (flipOnePerm n * σ)
  have h3n : π₃ ∈ cyclicSignedPermsNeg n :=
    (negPerm_mem_cyclicSignedPermsNeg_iff _).mpr (psi_mem_cyclicSignedPermsPos n (negPerm σ))
  have h4n : π₄ ∈ cyclicSignedPermsNeg n :=
    (negPerm_mem_cyclicSignedPermsNeg_iff _).mpr
      (psi_mem_cyclicSignedPermsPos n (negPerm (flipOnePerm n * σ)))
  have hev_neg_psi : ∀ τ : SignedPerm n,
      Even (negStat (negPerm (psi n (negPerm τ)))) ↔ ¬ Even (negStat τ) := fun τ ↦ by
    have hle := negStat_le τ
    have heq : negStat (negPerm (psi n (negPerm τ))) = negStat τ + 1 := by
      rw [negStat_negPerm_eq, negStat_psi_eq, negStat_negPerm_eq]; omega
    rw [heq, Nat.even_add_one]
  have hflip := even_negStat_flipOnePerm_mul_iff hn σ
  have he1 : Even (negStat π₁) ↔ Even (negStat σ) := by rw [negStat_psi_eq]
  have he2 : Even (negStat π₂) ↔ Even (negStat (flipOnePerm n * σ)) := by rw [negStat_psi_eq]
  have he3 : Even (negStat π₃) ↔ Even (negStat (flipOnePerm n * σ)) := by
    rw [hev_neg_psi σ, hflip]
  have he4 : Even (negStat π₄) ↔ Even (negStat σ) := by
    rw [hev_neg_psi (flipOnePerm n * σ), hflip, not_not]
  have hpre : ∀ π ∈ cyclicSignedPerms (n + 1),
      (Phi n π = σ ∨ Phi n π = flipOnePerm n * σ) ↔ π ∈ S := fun π hπ ↦ by
    constructor
    · intro hor
      rcases mem_cyclicSignedPermsPos_or_neg hπ with hpos | hneg
      · rw [Phi_of_mem_pos hpos] at hor
        have hphi : phi n π = σ ∨ phi n π = flipOnePerm n * σ := by
          split_ifs at hor
          · rcases hor with h | h <;> [right; left] <;>
              simpa using congrArg (flipOnePerm n * ·) h
          · exact hor
        rcases hphi with h | h
        · have h' := congrArg (psi n) h; rw [psi_phi_eq hpos] at h'
          rw [h']; exact Finset.mem_insert_self π₁ _
        · have h' := congrArg (psi n) h; rw [psi_phi_eq hpos] at h'
          rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self π₂ _)
      · rw [Phi_of_mem_neg hneg] at hor
        have hpos' := (negPerm_mem_cyclicSignedPermsPos_iff π).mpr hneg
        have hphi : phi n (negPerm π) = negPerm σ ∨
            phi n (negPerm π) = negPerm (flipOnePerm n * σ) := by
          split_ifs at hor
          · rcases hor with h | h <;> [right; left] <;>
              simpa [negPerm_flipOnePerm_mul] using congrArg (fun x ↦ flipOnePerm n * negPerm x) h
          · rcases hor with h | h <;> [left; right] <;> simpa using congrArg negPerm h
        rcases hphi with h | h
        · have h' := congrArg (fun x ↦ negPerm (psi n x)) h
          rw [psi_phi_eq hpos', negPerm_negPerm] at h'
          rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self π₃ _))
        · have h' := congrArg (fun x ↦ negPerm (psi n x)) h
          rw [psi_phi_eq hpos', negPerm_negPerm] at h'
          rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self π₄)))
    · intro hmem; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · rw [Phi_of_mem_pos h1p, phi_psi_eq]; split_ifs <;> simp
      · rw [Phi_of_mem_pos h2p, phi_psi_eq]; split_ifs <;> simp
      · rw [Phi_of_mem_neg h3n, negPerm_negPerm, phi_psi_eq]
        split_ifs <;> simp [negPerm_flipOnePerm_mul]
      · rw [Phi_of_mem_neg h4n, negPerm_negPerm, phi_psi_eq]
        split_ifs <;> simp [negPerm_flipOnePerm_mul]
  exact ⟨⟨h1p, h2p, h3n, h4n⟩, ⟨he1, he4, he2, he3⟩,
    ⟨hpre, quadrants_of_four h1p h2p h3n h4n he1 (he2.trans hflip) (he3.trans hflip) he4⟩⟩

private lemma Phi_psi_of_eval_ne_neg_one {n : ℕ} (hn : 1 ≤ n) {σ : SignedPerm n}
    (hne : evalSigned σ 1 ≠ -1) : Phi n (psi n σ) = σ := by
  have hpos := psi_mem_cyclicSignedPermsPos n σ
  rw [Phi_of_mem_pos hpos]
  have hnot : 0 ∉ desSymmDiff (psi n σ) (phi n (psi n σ)) := fun h ↦
    hne (by have := ((descent0_symmDiff_iff hn hpos).mp h).2; rwa [phi_psi_eq] at this)
  rw [ite_f hnot, phi_psi_eq]

private lemma Phi_psi_of_eval_eq_neg_one {n : ℕ} (hn : 1 ≤ n) {σ : SignedPerm n}
    (heq : evalSigned σ 1 = -1) : Phi n (psi n σ) = flipOnePerm n * σ := by
  have hpos := psi_mem_cyclicSignedPermsPos n σ
  rw [Phi_of_mem_pos hpos, phi_psi_eq]
  have hmem : 0 ∈ desSymmDiff (psi n σ) σ := by
    by_contra hnot
    have h0_sig : 0 ∈ descentSet σ := (zero_mem_descentSet_iff hn σ).mpr (by omega)
    have h0_psi : 0 ∈ descentSet (psi n σ) := (iff_of_not_mem_desSymmDiff hnot).mpr h0_sig
    have hlt := (nodescent0_preserved_phi hpos h0_psi).2.2
    rw [phi_psi_eq] at hlt; omega
  rw [ite_t hmem]

/-- Exact $\Phi$-images of the four candidate pre-images when $\sigma(1) = 1$
(`\label{lem:preimages_2}`, `main.tex:1032-1047`). -/
theorem Phi_preimages_of_eval_one {n : ℕ} (hn : 1 ≤ n) {σ : SignedPerm n}
    (h1 : evalSigned σ 1 = 1) :
    Phi n (psi n σ) = σ ∧
    Phi n (psi n (flipOnePerm n * σ)) = σ ∧
    Phi n (negPerm (psi n (negPerm σ))) = flipOnePerm n * σ ∧
    Phi n (negPerm (psi n (negPerm (flipOnePerm n * σ)))) = flipOnePerm n * σ := by
  have hflip1 : evalSigned (flipOnePerm n * σ) 1 = -1 := by
    rw [evalSigned_flipOnePerm_mul_one hn (by rw [h1]; rfl), h1]
  have hneg1 : evalSigned (negPerm σ) 1 = -1 := by rw [evalSigned_negPerm, h1]
  have hneg_flip1 : evalSigned (negPerm (flipOnePerm n * σ)) 1 = 1 := by
    rw [evalSigned_negPerm, hflip1]; rfl
  have h3n : negPerm (psi n (negPerm σ)) ∈ cyclicSignedPermsNeg n :=
    (negPerm_mem_cyclicSignedPermsNeg_iff _).mpr (psi_mem_cyclicSignedPermsPos n (negPerm σ))
  have h4n : negPerm (psi n (negPerm (flipOnePerm n * σ))) ∈ cyclicSignedPermsNeg n :=
    (negPerm_mem_cyclicSignedPermsNeg_iff _).mpr
      (psi_mem_cyclicSignedPermsPos n (negPerm (flipOnePerm n * σ)))
  refine ⟨Phi_psi_of_eval_ne_neg_one hn (by omega), ?_, ?_, ?_⟩
  · rw [Phi_psi_of_eval_eq_neg_one hn hflip1, mul_flipOnePerm_cancel_left]
  · rw [Phi_negPerm h3n, negPerm_negPerm, Phi_psi_of_eval_eq_neg_one hn hneg1,
      negPerm_flipOnePerm_mul, negPerm_negPerm]
  · rw [Phi_negPerm h4n, negPerm_negPerm, Phi_psi_of_eval_ne_neg_one hn (by omega), negPerm_negPerm]

/-- Exact $\Phi$-images of the four candidate pre-images when $\sigma(1) = -1$
(`\label{cor:preimages_2}`, `main.tex:1051-1057`). -/
theorem Phi_preimages_of_eval_neg_one {n : ℕ} (hn : 1 ≤ n) {σ : SignedPerm n}
    (h1 : evalSigned σ 1 = -1) :
    Phi n (psi n σ) = flipOnePerm n * σ ∧
    Phi n (psi n (flipOnePerm n * σ)) = flipOnePerm n * σ ∧
    Phi n (negPerm (psi n (negPerm σ))) = σ ∧
    Phi n (negPerm (psi n (negPerm (flipOnePerm n * σ)))) = σ := by
  have h1' : evalSigned (flipOnePerm n * σ) 1 = 1 := by
    rw [evalSigned_flipOnePerm_mul_one hn (by rw [h1]; rfl), h1]; rfl
  have h := Phi_preimages_of_eval_one hn h1'
  simp only [mul_flipOnePerm_cancel_left] at h
  exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- `PsiD n` maps $B_n$ into $\mathfrak{C}_{D, n + 1}$. -/
theorem PsiD_mem_cyclicTypeDPerms {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    PsiD n σ ∈ cyclicTypeDPerms (n + 1) := by
  obtain ⟨⟨h1p, h2p, h3n, h4n⟩, ⟨he1, he4, he2, he3⟩, _⟩ := preimages_candidates hn σ
  have hflip := even_negStat_flipOnePerm_mul_iff hn σ
  dsimp only [PsiD]; split_ifs with _ hev _ hev hev <;>
    simp only [decide_eq_true_eq] at hev <;> rw [mem_cyclicTypeDPerms_iff_even]
  · exact ⟨mem_cyclicSignedPerms_of_pos h1p, he1.mpr hev⟩
  · exact ⟨mem_cyclicSignedPerms_of_pos h2p, he2.mpr (hflip.mpr hev)⟩
  · exact ⟨mem_cyclicSignedPerms_of_neg h4n, he4.mpr hev⟩
  · exact ⟨mem_cyclicSignedPerms_of_neg h3n, he3.mpr (hflip.mpr hev)⟩
  · exact ⟨mem_cyclicSignedPerms_of_pos h1p, he1.mpr hev⟩
  · exact ⟨mem_cyclicSignedPerms_of_neg h3n, he3.mpr (hflip.mpr hev)⟩

/-- `PsiDCompl n` maps $B_n$ into $\overline{\mathfrak{C}_{D, n + 1}}$. -/
theorem PsiDCompl_mem_cyclicTypeDComplPerms {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    PsiDCompl n σ ∈ cyclicTypeDComplPerms (n + 1) := by
  obtain ⟨⟨h1p, h2p, h3n, h4n⟩, ⟨he1, he4, he2, he3⟩, _⟩ := preimages_candidates hn σ
  have hflip := even_negStat_flipOnePerm_mul_iff hn σ
  dsimp only [PsiDCompl]; split_ifs with _ hev _ hev hev <;>
    simp only [decide_eq_true_eq] at hev <;> rw [mem_cyclicTypeDComplPerms_iff_not_even]
  · exact ⟨mem_cyclicSignedPerms_of_pos h2p, fun h ↦ hflip.mp (he2.mp h) hev⟩
  · exact ⟨mem_cyclicSignedPerms_of_pos h1p, fun h ↦ hev (he1.mp h)⟩
  · exact ⟨mem_cyclicSignedPerms_of_neg h3n, fun h ↦ hflip.mp (he3.mp h) hev⟩
  · exact ⟨mem_cyclicSignedPerms_of_neg h4n, fun h ↦ hev (he4.mp h)⟩
  · exact ⟨mem_cyclicSignedPerms_of_neg h3n, fun h ↦ hflip.mp (he3.mp h) hev⟩
  · exact ⟨mem_cyclicSignedPerms_of_pos h1p, fun h ↦ hev (he1.mp h)⟩

/-- Right inverse identity $\Phi(\Psi_{\mathfrak{C}_{D, n + 1}}(\sigma)) = \sigma$
(`\label{lem:inverses}`, `main.tex:1080-1098`). -/
theorem Phi_PsiD_eq {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) : Phi n (PsiD n σ) = σ := by
  dsimp only [PsiD]; split_ifs with h1 _ hm1 _ _
  · exact (Phi_preimages_of_eval_one hn h1).1
  · exact (Phi_preimages_of_eval_one hn h1).2.1
  · exact (Phi_preimages_of_eval_neg_one hn hm1).2.2.2
  · exact (Phi_preimages_of_eval_neg_one hn hm1).2.2.1
  · exact Phi_psi_of_eval_ne_neg_one hn hm1
  · have h3n : negPerm (psi n (negPerm σ)) ∈ cyclicSignedPermsNeg n :=
      (negPerm_mem_cyclicSignedPermsNeg_iff _).mpr (psi_mem_cyclicSignedPermsPos n (negPerm σ))
    rw [Phi_negPerm h3n, negPerm_negPerm,
      Phi_psi_of_eval_ne_neg_one hn (by rw [evalSigned_negPerm]; omega), negPerm_negPerm]

/-- Right inverse identity $\Phi(\Psi_{\overline{\mathfrak{C}_{D, n + 1}}}(\sigma)) = \sigma$
(`\label{lem:inverses}`, `main.tex:1080-1098`). -/
theorem Phi_PsiDCompl_eq {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    Phi n (PsiDCompl n σ) = σ := by
  dsimp only [PsiDCompl]; split_ifs with h1 _ hm1 _ _
  · exact (Phi_preimages_of_eval_one hn h1).2.1
  · exact (Phi_preimages_of_eval_one hn h1).1
  · exact (Phi_preimages_of_eval_neg_one hn hm1).2.2.1
  · exact (Phi_preimages_of_eval_neg_one hn hm1).2.2.2
  · have h3n : negPerm (psi n (negPerm σ)) ∈ cyclicSignedPermsNeg n :=
      (negPerm_mem_cyclicSignedPermsNeg_iff _).mpr (psi_mem_cyclicSignedPermsPos n (negPerm σ))
    rw [Phi_negPerm h3n, negPerm_negPerm,
      Phi_psi_of_eval_ne_neg_one hn (by rw [evalSigned_negPerm]; omega), negPerm_negPerm]
  · exact Phi_psi_of_eval_ne_neg_one hn hm1

/-- Left inverse identity $\Psi_{\mathfrak{C}_{D, n + 1}}(\Phi(\pi)) = \pi$ on
$\mathfrak{C}_{D, n + 1}$ (`\label{lem:inverses}`, `main.tex:1080-1098`). -/
theorem PsiD_Phi_eq {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicTypeDPerms (n + 1)) : PsiD n (Phi n π) = π := by
  have hbij : Function.Bijective
      (fun σ : SignedPerm n ↦
        (⟨PsiD n σ, PsiD_mem_cyclicTypeDPerms hn σ⟩ :
          {ρ : SignedPerm (n + 1) // ρ ∈ cyclicTypeDPerms (n + 1)})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ by simpa [Phi_PsiD_eq hn] using congrArg (fun x ↦ Phi n x.1) h,
       by rw [Fintype.card_coe, card_cyclicTypeDPerms_succ, SignedPerm.card_eq]⟩
  obtain ⟨σ, hσ⟩ := hbij.2 ⟨π, hπ⟩
  have h1 : PsiD n σ = π := congrArg Subtype.val hσ
  rw [← h1, Phi_PsiD_eq hn]

/-- Left inverse identity $\Psi_{\overline{\mathfrak{C}_{D, n + 1}}}(\Phi(\pi)) = \pi$ on
$\overline{\mathfrak{C}_{D, n + 1}}$ (`\label{lem:inverses}`, `main.tex:1080-1098`). -/
theorem PsiDCompl_Phi_eq {n : ℕ} (hn : 1 ≤ n) {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicTypeDComplPerms (n + 1)) : PsiDCompl n (Phi n π) = π := by
  have hbij : Function.Bijective
      (fun σ : SignedPerm n ↦
        (⟨PsiDCompl n σ, PsiDCompl_mem_cyclicTypeDComplPerms hn σ⟩ :
          {ρ : SignedPerm (n + 1) // ρ ∈ cyclicTypeDComplPerms (n + 1)})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ by simpa [Phi_PsiDCompl_eq hn] using congrArg (fun x ↦ Phi n x.1) h,
       by rw [Fintype.card_coe, card_cyclicTypeDComplPerms_succ, SignedPerm.card_eq]⟩
  obtain ⟨σ, hσ⟩ := hbij.2 ⟨π, hπ⟩
  have h1 : PsiDCompl n σ = π := congrArg Subtype.val hσ
  rw [← h1, Phi_PsiDCompl_eq hn]

/-- Explicit bijection $\Phi|_{\mathfrak{C}_{D, n + 1}} : \mathfrak{C}_{D, n + 1} \simeq B_n$
with inverse $\Psi_{\mathfrak{C}_{D, n + 1}}$ (`\label{lem:inverses}`). -/
def PhiDEquiv {n : ℕ} (hn : 1 ≤ n) :
    {π : SignedPerm (n + 1) // π ∈ cyclicTypeDPerms (n + 1)} ≃ SignedPerm n where
  toFun π := Phi n π.1
  invFun σ := ⟨PsiD n σ, PsiD_mem_cyclicTypeDPerms hn σ⟩
  left_inv π := Subtype.ext (PsiD_Phi_eq hn π.2)
  right_inv σ := Phi_PsiD_eq hn σ

/-- Explicit bijection
$\Phi|_{\overline{\mathfrak{C}_{D, n + 1}}} : \overline{\mathfrak{C}_{D, n + 1}} \simeq B_n$
with inverse $\Psi_{\overline{\mathfrak{C}_{D, n + 1}}}$ (`\label{lem:inverses}`). -/
def PhiDComplEquiv {n : ℕ} (hn : 1 ≤ n) :
    {π : SignedPerm (n + 1) // π ∈ cyclicTypeDComplPerms (n + 1)} ≃ SignedPerm n where
  toFun π := Phi n π.1
  invFun σ := ⟨PsiDCompl n σ, PsiDCompl_mem_cyclicTypeDComplPerms hn σ⟩
  left_inv π := Subtype.ext (PsiDCompl_Phi_eq hn π.2)
  right_inv σ := Phi_PsiDCompl_eq hn σ

end PreimagesAndTypeDInverses

section MainResults

/-- Main theorem (`\label{thm:main_thm}`, `main.tex:97-103`): for every $n \ge 1$, the explicit
map $\Phi : \mathfrak{C}_{B, n + 1} \to B_n$ preserves descents in $\{0, \dots, n - 1\}$ and
restricts to a bijection on both $\mathfrak{C}_{D, n + 1}$ and
$\overline{\mathfrak{C}_{D, n + 1}}$. -/
theorem main_thm {n : ℕ} (hn : 1 ≤ n) :
    (∀ π ∈ cyclicSignedPerms (n + 1), descentSet π ∩ Finset.range n = descentSet (Phi n π)) ∧
    Set.BijOn (Phi n) (cyclicTypeDPerms (n + 1) : Set (SignedPerm (n + 1))) Set.univ ∧
    Set.BijOn (Phi n) (cyclicTypeDComplPerms (n + 1) : Set (SignedPerm (n + 1))) Set.univ := by
  refine ⟨fun _ hπ ↦ descentSet_Phi hπ, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ trivial, fun a ha b hb hab ↦ ?_, fun σ _ ↦
      ⟨PsiD n σ, PsiD_mem_cyclicTypeDPerms hn σ, Phi_PsiD_eq hn σ⟩⟩
    have := congrArg (PsiD n) hab; rwa [PsiD_Phi_eq hn ha, PsiD_Phi_eq hn hb] at this
  · refine ⟨fun _ _ ↦ trivial, fun a ha b hb hab ↦ ?_, fun σ _ ↦
      ⟨PsiDCompl n σ, PsiDCompl_mem_cyclicTypeDComplPerms hn σ, Phi_PsiDCompl_eq hn σ⟩⟩
    have := congrArg (PsiDCompl n) hab
    rwa [PsiDCompl_Phi_eq hn ha, PsiDCompl_Phi_eq hn hb] at this

/-- Existential phrasing of `\label{thm:main_thm}` (`main.tex:97-103`). -/
theorem main_thm_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ Φ : SignedPerm (n + 1) → SignedPerm n,
      (∀ π ∈ cyclicSignedPerms (n + 1), descentSet π ∩ Finset.range n = descentSet (Φ π)) ∧
      Set.BijOn Φ (cyclicTypeDPerms (n + 1) : Set (SignedPerm (n + 1))) Set.univ ∧
      Set.BijOn Φ (cyclicTypeDComplPerms (n + 1) : Set (SignedPerm (n + 1))) Set.univ :=
  ⟨Phi n, main_thm hn⟩

private lemma card_filter_descentSet_of_inv {n : ℕ} {S : Finset (SignedPerm (n + 1))}
    (hS : ∀ π ∈ S, π ∈ cyclicSignedPerms (n + 1)) (Ψ : SignedPerm n → SignedPerm (n + 1))
    (hmem : ∀ σ, Ψ σ ∈ S) (hl : ∀ π ∈ S, Ψ (Phi n π) = π) (hr : ∀ σ, Phi n (Ψ σ) = σ)
    (I : Finset ℕ) :
    (S.filter (fun π ↦ descentSet π ∩ Finset.range n = I)).card =
      (Finset.univ.filter (fun σ : SignedPerm n ↦ descentSet σ = I)).card := by
  refine Finset.card_bij (fun π _ ↦ Phi n π) ?_ ?_ ?_
  · intro π hπ
    obtain ⟨hm, hdes⟩ := Finset.mem_filter.mp hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (descentSet_Phi (hS π hm)).symm.trans hdes⟩
  · intro a ha b hb hab
    have := congrArg Ψ hab
    rwa [hl a (Finset.mem_filter.mp ha).1, hl b (Finset.mem_filter.mp hb).1] at this
  · intro σ hσ
    refine ⟨Ψ σ, Finset.mem_filter.mpr ⟨hmem σ, ?_⟩, hr σ⟩
    rw [descentSet_Phi (hS _ (hmem σ)), hr σ]; exact (Finset.mem_filter.mp hσ).2

/-- Main corollary (`\label{thm:main_cor}`, `main.tex:105-112`): for every $n \ge 1$ and any
$I \subseteq \mathbb{N}$ (in particular $I \subseteq \{0, \dots, n - 1\}$), the counts of
permutations with descent set $I$ in $B_n$ and restricted descent set $I$ in
$\mathfrak{C}_{D, n + 1}$ and $\overline{\mathfrak{C}_{D, n + 1}}$ are all equal. -/
theorem main_cor {n : ℕ} (hn : 1 ≤ n) (I : Finset ℕ) :
    (Finset.univ.filter (fun σ : SignedPerm n ↦ descentSet σ = I)).card =
      ((cyclicTypeDPerms (n + 1)).filter
        (fun π ↦ descentSet π ∩ Finset.range n = I)).card ∧
    ((cyclicTypeDPerms (n + 1)).filter
        (fun π ↦ descentSet π ∩ Finset.range n = I)).card =
      ((cyclicTypeDComplPerms (n + 1)).filter
        (fun π ↦ descentSet π ∩ Finset.range n = I)).card := by
  have hD := card_filter_descentSet_of_inv
    (fun π h ↦ (mem_cyclicSignedPerms_iff π).mpr ((mem_cyclicTypeDPerms_iff π).mp h).1)
    (PsiD n) (PsiD_mem_cyclicTypeDPerms hn) (fun _ h ↦ PsiD_Phi_eq hn h) (Phi_PsiD_eq hn) I
  have hDc := card_filter_descentSet_of_inv
    (fun π h ↦ (mem_cyclicSignedPerms_iff π).mpr ((mem_cyclicTypeDComplPerms_iff π).mp h).1)
    (PsiDCompl n) (PsiDCompl_mem_cyclicTypeDComplPerms hn)
    (fun _ h ↦ PsiDCompl_Phi_eq hn h) (Phi_PsiDCompl_eq hn) I
  exact ⟨hD.symm, hD.trans hDc.symm⟩

end MainResults

end Papers.arxiv_2508_02432
