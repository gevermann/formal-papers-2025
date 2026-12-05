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

public import «Papers».arxiv_2508_02432.DescentPreservation

/-!
# Reverse Algorithm and Bijection on $\mathfrak{C}_{B, n + 1}^+$

Formalization of Section 4.1 (`main.tex:839-982`) of Kevin Liu, *Descent sets of cyclic
permutations in types B and D* (`arXiv:2508.02432`), under standard Lean axioms:

- Algorithm 2 start and concatenation descent characterization (`\label{lem:alg2start}`,
  `\label{lem:alg2_concatenation}`).
- Reverse swap-predicate preservation and tie-breaking (`\label{lem:sigma_false}`,
  `\label{lem:phi_iteration}`, `\label{lem:phi_iteration2}`).
- Reversal of inner/outer `while` loops and `for` loop, establishing $\phi$ and $\psi$ as
  inverse bijections $\mathfrak{C}_{B, n + 1}^+ \simeq B_n$ (`\label{thm:inverses_no_n}`).
-/

public section

namespace Papers.arxiv_2508_02432

section PrivateHelpers

private lemma ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma mk_mem_allPositions {cs : List (List ℤ)} {i r : ℕ} (hi : i < cs.length)
    (hr : r < (cs.getD i []).length) : (i, r) ∈ allPositions cs :=
  (mem_allPositions_iff cs (i, r)).mpr ⟨hi, hr⟩
private lemma cycle_len_pos {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {k : ℕ}
    (hk : k < cs.length) : 0 < (cs.getD k []).length := by
  simp [List.length_pos_iff, List.getD_eq_getElem?_getD, hk, hcd.1 _ (List.getElem_mem hk)]
private lemma cycle_len_le {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) (j : ℕ) :
    (cs.getD j []).length ≤ n := by
  by_cases hj : j < cs.length
  · rw [show cs.getD j [] = cs[j] by simp [List.getD_eq_getElem?_getD, hj], ← hcd.2.2.1]
    exact List.Sublist.length_le (List.sublist_flatten_of_mem (List.getElem_mem hj))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
private lemma isLastPos_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : IsLastPos cs (i, (cs.getD i []).length - 1) :=
  ⟨mk_mem_allPositions hi (Nat.sub_lt (cycle_len_pos hcd hi) Nat.zero_lt_one),
    by dsimp; have := cycle_len_pos hcd hi; omega⟩
private lemma entryAt_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : entryAt cs (i, (cs.getD i []).length - 1) = cycleLast cs i :=
  entryAt_of_isLastPos (isLastPos_last hcd hi)
private lemma entryAt_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    1 ≤ (entryAt cs p).natAbs ∧ (entryAt cs p).natAbs ≤ n :=
  hcd.2.2.2 _ (by rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp)
private lemma cycleLast_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {i : ℕ} (hi : i < cs.length) : 1 ≤ (cycleLast cs i).natAbs ∧ (cycleLast cs i).natAbs ≤ n :=
  entryAt_last hcd hi ▸ entryAt_natAbs_bds hcd (isLastPos_last hcd hi).1
private lemma evalSigned_entryAt_natAbs {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) : evalSigned (cycleDecompToSignedPerm n cs)
      (entryAt cs p).natAbs = nextAtPos cs p :=
  let hb := entryAt_natAbs_bds hcd hp
  (evalSigned_cycleDecompToSignedPerm hcd hb.1 hb.2).trans (cycleNextVal_entryAt hcd hp)
private lemma inj_pos_of_natAbs_eq' {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ allPositions cs) (hp₂ : p₂ ∈ allPositions cs)
    (heq : (entryAt cs p₁).natAbs = (entryAt cs p₂).natAbs) : p₁ = p₂ :=
  ((List.nodup_map_iff_inj_on (nodup_allPositions cs)).mp
    (by simpa [← map_entryAt_allPositions, List.map_map] using hcd.2.1)) p₁ hp₁ p₂ hp₂ heq
private lemma evalSigned_ne_of_ne' {m : ℕ} (τ : SignedPerm m) {a b : ℕ} (ha1 : 1 ≤ a)
    (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) (hab : a ≠ b) :
    evalSigned τ a ≠ evalSigned τ b := by
  rw [evalSigned_of_mem ha1 ham, evalSigned_of_mem hb1 hbm]; intro heq
  have h := congrArg Int.natAbs heq; simp only [SignedPerm.natAbs_signedVal] at h
  have : a - 1 = b - 1 := congrArg Fin.val (τ.perm.injective (Fin.ext (Nat.succ.inj h))); omega

private lemma mem_descentSet_phi_iff {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) :
    d ∈ descentSet (phi n π) ↔ d ∈ descentSet π := by
  have h := Finset.ext_iff.mp (descentSet_phi_inter_Icc hπ) d
  simpa [Finset.mem_inter, Finset.mem_Icc, hd1, hdn] using h.symm

private lemma iff_of_not_mem_desSymmDiff {m₁ m₂ : ℕ} {τ₁ : SignedPerm m₁} {τ₂ : SignedPerm m₂}
    {d : ℕ} (h : d ∉ desSymmDiff τ₁ τ₂) : d ∈ descentSet τ₁ ↔ d ∈ descentSet τ₂ := by
  rw [mem_desSymmDiff_iff] at h; tauto

private lemma mem_desSymmDiff_transfer {m₁ m₂ m₃ m₄ : ℕ} {a : SignedPerm m₁} {b : SignedPerm m₂}
    {c : SignedPerm m₃} {e : SignedPerm m₄} {d : ℕ} (h1 : d ∈ desSymmDiff a b)
    (h2 : d ∉ desSymmDiff c e) (h3 : d ∈ descentSet b ↔ d ∈ descentSet c) :
    d ∈ desSymmDiff a e := by
  rw [mem_desSymmDiff_iff] at h1 ⊢
  exact h1.trans (not_congr (h3.trans (iff_of_not_mem_desSymmDiff h2)))

private lemma evalSigned_lt_iff_of_descentSet_iff {m₁ m₂ : ℕ} {τ₁ : SignedPerm m₁}
    {τ₂ : SignedPerm m₂} {a b : ℕ} (hdiff : a + 1 = b ∨ b + 1 = a)
    (h1 : min a b < m₁) (h2 : min a b < m₂) (h1a : 1 ≤ a) (h1b : 1 ≤ b)
    (hiff : min a b ∈ descentSet τ₁ ↔ min a b ∈ descentSet τ₂) :
    evalSigned τ₁ a < evalSigned τ₁ b ↔ evalSigned τ₂ a < evalSigned τ₂ b := by
  have hne₁ := evalSigned_ne_of_ne' τ₁ h1a (by omega) h1b (by omega) (by omega)
  have hne₂ := evalSigned_ne_of_ne' τ₂ h1a (by omega) h1b (by omega) (by omega)
  rcases hdiff with rfl | rfl
  · rw [show min a (a + 1) = a by omega] at h1 h2 hiff
    simp only [mem_descentSet_iff, h1, h2, true_and] at hiff; omega
  · rw [show min (b + 1) b = b by omega] at h1 h2 hiff
    simp only [mem_descentSet_iff, h1, h2, true_and] at hiff; omega

private lemma min_mem_desSymmDiff_of_opp_order {m₁ m₂ : ℕ} {τ₁ : SignedPerm m₁}
    {τ₂ : SignedPerm m₂} {a b : ℕ} (hdiff : a + 1 = b ∨ b + 1 = a)
    (h1 : min a b < m₁) (h2 : min a b < m₂)
    (hlt₁ : evalSigned τ₁ a < evalSigned τ₁ b) (hlt₂ : evalSigned τ₂ b < evalSigned τ₂ a) :
    min a b ∈ desSymmDiff τ₁ τ₂ := by
  rw [mem_desSymmDiff_iff]; rcases hdiff with rfl | rfl
  · rw [show min a (a + 1) = a by omega] at h1 h2 ⊢
    simp only [mem_descentSet_iff, h1, h2, true_and]; omega
  · rw [show min (b + 1) b = b by omega] at h1 h2 ⊢
    simp only [mem_descentSet_iff, h1, h2, true_and]; omega

private lemma min_not_mem_desSymmDiff_of_same_order {m₁ m₂ : ℕ} {τ₁ : SignedPerm m₁}
    {τ₂ : SignedPerm m₂} {a b : ℕ} (hdiff : a + 1 = b ∨ b + 1 = a)
    (h1 : min a b < m₁) (h2 : min a b < m₂)
    (hlt₁ : evalSigned τ₁ a < evalSigned τ₁ b) (hlt₂ : evalSigned τ₂ a < evalSigned τ₂ b) :
    min a b ∉ desSymmDiff τ₁ τ₂ := by
  rw [mem_desSymmDiff_iff]; rcases hdiff with rfl | rfl
  · rw [show min a (a + 1) = a by omega] at h1 h2 ⊢
    simp only [mem_descentSet_iff, h1, h2, true_and]; omega
  · rw [show min (b + 1) b = b by omega] at h1 h2 ⊢
    simp only [mem_descentSet_iff, h1, h2, true_and]; omega

private lemma alg1ChooseEps_eq_neg_one_or_one (n : ℕ) (π : SignedPerm (n + 1))
    (cs : List (List ℤ)) (z : ℤ) :
    alg1ChooseEps n π cs z = -1 ∨ alg1ChooseEps n π cs z = 1 := by
  dsimp only [alg1ChooseEps]; split_ifs <;> simp

private lemma alg1ChooseEps_true_of_or {n : ℕ} {π : SignedPerm (n + 1)} {cs : List (List ℤ)}
    {z : ℤ} (hor : (swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs (z - 1).natAbs ||
      swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs (z + 1).natAbs) = true) :
    swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs
      (z + alg1ChooseEps n π cs z).natAbs = true := by
  dsimp only [alg1ChooseEps]; split_ifs with hboth _ hpp
  · exact (Bool.and_eq_true_iff.mp hboth).2
  · rw [show z + (-1 : ℤ) = z - 1 by omega]; exact (Bool.and_eq_true_iff.mp hboth).1
  · exact hpp
  · rw [show z + (-1 : ℤ) = z - 1 by omega]
    exact (Bool.or_eq_true _ _ |>.mp hor).resolve_right hpp

private lemma alg1StartOfFor_succ (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) :
    alg1StartOfFor n π (j + 1) = alg1ForStep n π j (alg1StartOfFor n π j) := by
  simp [alg1StartOfFor, List.range_succ, List.foldl_append]

private lemma alg1While2_mem_alg1IterStates_of_mem_dropLast {n j : ℕ} {π : SignedPerm (n + 1)}
    {cs₀ cs : List (List ℤ)} (hcs : cs ∈ (alg1IterStates n π j cs₀).dropLast) :
    let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
    alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs ∈
      alg1IterStates n π j cs₀ := by
  intro ε; dsimp only [alg1IterStates] at hcs ⊢; split_ifs at hcs ⊢ with hor
  · rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.append_nil] at hcs
    have haux : ∀ (fuel : ℕ) (c : List (List ℤ)),
        cs ∈ (alg1While1Steps n π j ε fuel c).map Prod.fst →
        alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs ∈
          (alg1While1Steps n π j ε fuel c).map Prod.fst ++ [alg1While1 n π j ε fuel c] := by
      intro fuel; induction fuel with
      | zero => intro c hc; simp [alg1While1Steps] at hc
      | succ fuel ih =>
        intro c hc; rw [alg1While1Steps] at hc ⊢; rw [alg1While1]; dsimp only at hc ⊢
        split_ifs at hc ⊢ with hsp
        · rw [List.map_cons] at hc ⊢
          rcases List.mem_cons.mp hc with rfl | htl
          · refine List.mem_cons_of_mem cs ?_
            set c1 := alg1While2 n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
            change c1 ∈ (alg1While1Steps n π j ε fuel c1).map Prod.fst ++
              [alg1While1 n π j ε fuel c1]
            cases fuel with
            | zero => simp [alg1While1Steps, alg1While1]
            | succ f' => rw [alg1While1Steps, alg1While1]; dsimp only; split_ifs <;> simp
          · exact List.mem_cons_of_mem c (ih _ htl)
        · simp at hc
    exact haux n cs₀ hcs
  · simp at hcs

private lemma natAbs_sign_mul_of_pos {w : ℤ} {k : ℕ} (hw : 1 ≤ w.natAbs) :
    (w.sign * (k : ℤ)).natAbs = k := by
  have h1 : w.sign.natAbs = 1 := by
    rcases lt_trichotomy w 0 with h | rfl | h
    · rw [Int.sign_eq_neg_one_of_neg h]; rfl
    · simp at hw
    · rw [Int.sign_eq_one_of_pos h]; rfl
  rw [Int.natAbs_mul, h1, one_mul, Int.natAbs_natCast]

private lemma swapAbsVal_comm_disjoint {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (w : ℤ) :
    swapAbsVal a b (swapAbsVal c d w) = swapAbsVal c d (swapAbsVal a b w) := by
  simp only [swapAbsVal_def]
  by_cases hwa : w.natAbs = a
  · have h1 := natAbs_sign_mul_of_pos (k := b) (hwa.symm ▸ ha)
    rw [ite_f (show w.natAbs ≠ c by omega), ite_f (show w.natAbs ≠ d by omega), ite_t hwa,
      ite_f (show (w.sign * ↑b).natAbs ≠ c by omega),
      ite_f (show (w.sign * ↑b).natAbs ≠ d by omega)]
  · by_cases hwb : w.natAbs = b
    · have h1 := natAbs_sign_mul_of_pos (k := a) (hwb.symm ▸ hb)
      rw [ite_f (show w.natAbs ≠ c by omega), ite_f (show w.natAbs ≠ d by omega), ite_f hwa,
        ite_t hwb, ite_f (show (w.sign * ↑a).natAbs ≠ c by omega),
        ite_f (show (w.sign * ↑a).natAbs ≠ d by omega)]
    · by_cases hwc : w.natAbs = c
      · have h1 := natAbs_sign_mul_of_pos (k := d) (hwc.symm ▸ hc)
        rw [ite_t hwc, ite_f hwa, ite_f hwb, ite_t hwc,
          ite_f (show (w.sign * ↑d).natAbs ≠ a by omega),
          ite_f (show (w.sign * ↑d).natAbs ≠ b by omega)]
      · by_cases hwd : w.natAbs = d
        · have h1 := natAbs_sign_mul_of_pos (k := c) (hwd.symm ▸ hd)
          rw [ite_f hwc, ite_t hwd, ite_f hwa, ite_f hwb, ite_f hwc, ite_t hwd,
            ite_f (show (w.sign * ↑c).natAbs ≠ a by omega),
            ite_f (show (w.sign * ↑c).natAbs ≠ b by omega)]
        · rw [ite_f hwc, ite_f hwd, ite_f hwa, ite_f hwb, ite_f hwc, ite_f hwd]

private lemma swapEntries_comm_disjoint {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (cs : List (List ℤ)) :
    swapEntries (swapEntries cs c d) a b = swapEntries (swapEntries cs a b) c d := by
  simp only [swapEntries_def, List.map_map]
  refine List.map_congr_left fun cyc _ ↦ ?_
  simp only [Function.comp_apply, List.map_map]
  exact List.map_congr_left fun w _ ↦ swapAbsVal_comm_disjoint ha hb hc hd hac had hbc hbd w

private lemma abs_sub_swapAbsVal_le_one' {a b : ℕ} (hd : a + 1 = b ∨ b + 1 = a) (w : ℤ) :
    |swapAbsVal a b w - w| ≤ 1 := by
  simp only [swapAbsVal_def]; split_ifs with h1 h2
  · rcases lt_trichotomy w 0 with hw | rfl | hw
    · rw [Int.sign_eq_neg_one_of_neg hw, abs_le]; omega
    · simp at h1 ⊢
    · rw [Int.sign_eq_one_of_pos hw, abs_le]; omega
  · rcases lt_trichotomy w 0 with hw | rfl | hw
    · rw [Int.sign_eq_neg_one_of_neg hw, abs_le]; omega
    · simp at h2 ⊢
    · rw [Int.sign_eq_one_of_pos hw, abs_le]; omega
  · simp

private lemma concatWithMax_last_cycle_case {n j az ay : ℕ} {cs : List (List ℤ)}
    (hcan : IsCanonicalCycleDecomp n cs) (hj : j < cs.length) (haz : (cycleLast cs j).natAbs = az)
    (hdiff : az + 1 = ay ∨ ay + 1 = az) (hbds : 1 ≤ min az ay ∧ min az ay ≤ n - 1)
    (hmem : min az ay ∈ desSymmDiff (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs])
      (cycleDecompToSignedPerm n cs)) :
    let σ := cycleDecompToSignedPerm n cs
    let π' := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
    ∃ p₂ : ℕ × ℕ, j < p₂.1 ∧ IsNonLastPos cs p₂ ∧ (entryAt cs p₂).natAbs = ay ∧
      evalSigned σ az < evalSigned σ ay ∧ evalSigned σ ay = evalSigned π' ay ∧
      evalSigned π' ay < evalSigned π' az := by
  have hlast_j := isLastPos_last hcan.1 hj
  have haz_in_L : az ∈ cycleLastAbsSet cs := (mem_cycleLastAbsSet_iff cs az).mpr ⟨j, hj, haz⟩
  rcases desSymmDiff_concatWithMax_cases hcan hbds.1 hbds.2 hmem with
    ⟨hdL, hd1L, ⟨p₁, p₂, hl1, hnl2, ha1, ha2, h12⟩, hs, heq, hp⟩ |
    ⟨hdL, hd1L, ⟨p₁, p₂, hl1, hnl2, ha1, ha2, h12⟩, hs, heq, hp⟩
  · have hda : min az ay = az ∧ min az ay + 1 = ay := by
      rcases hdiff with h | h; · exact ⟨by omega, by omega⟩
      · exfalso; rw [show min az ay + 1 = az by omega] at hd1L; exact hd1L haz_in_L
    have hp1_fst : p₁.1 = j := congrArg Prod.fst <|
      inj_pos_of_natAbs_eq' hcan.1 hl1.1 hlast_j.1 (by rw [ha1, hda.1, entryAt_last hcan.1 hj, haz])
    rw [hda.2] at ha2 hs heq hp; rw [hda.1] at hs hp
    exact ⟨p₂, hp1_fst ▸ h12, hnl2, ha2, hs, heq, hp⟩
  · have hda : min az ay + 1 = az ∧ min az ay = ay := by
      rcases hdiff with h | h
      · exfalso; rw [show min az ay = az by omega] at hdL; exact hdL haz_in_L
      · exact ⟨by omega, by omega⟩
    have hp1_fst : p₁.1 = j := congrArg Prod.fst <|
      inj_pos_of_natAbs_eq' hcan.1 hl1.1 hlast_j.1 (by rw [ha1, hda.1, entryAt_last hcan.1 hj, haz])
    rw [hda.1] at hs hp; rw [hda.2] at ha2 hs heq hp
    exact ⟨p₂, hp1_fst ▸ h12, hnl2, ha2, hs, heq, hp⟩

private lemma evalSigned_flipOnePerm_mul_one {n : ℕ} (hn : 1 ≤ n) {σ : SignedPerm n}
    (h1 : (evalSigned σ 1).natAbs = 1) :
    evalSigned (flipOnePerm n * σ) 1 = -evalSigned σ 1 := by
  rw [evalSigned_of_mem le_rfl hn, signedVal_flipOnePerm_mul,
    ← evalSigned_of_mem le_rfl hn, ite_t h1]

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

end PrivateHelpers

section Section4CoreLemmas

/-- Initial cycle decomposition and permutation of Algorithm 2 applied to $\phi(\pi)$
(`\label{lem:alg2start}`, `main.tex:885-887`). -/
theorem canonicalCycleDecomp_phi {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    canonicalCycleDecomp (phi n π) = alg1StartOfFor n π ((alg1InitCycles n π).length - 1) ∧
      cycleDecompToSignedPerm (n + 1) [concatWithMax n (canonicalCycleDecomp (phi n π))] =
        cycleDecompToSignedPerm (n + 1)
          [concatWithMax n (alg1StartOfFor n π ((alg1InitCycles n π).length - 1))] := by
  have h1 : canonicalCycleDecomp (phi n π) =
      alg1StartOfFor n π ((alg1InitCycles n π).length - 1) := by
    rw [← (alg1Cycles_eq_alg1StartOfFor_pred hπ).1]
    exact (eq_canonicalCycleDecomp_of_isCanonicalCycleDecomp
      (isCanonicalCycleDecomp_alg1Cycles hπ) rfl).symm
  exact ⟨h1, by rw [h1]⟩

/-- Symmetric difference $\mathrm{Des}_\Delta(\pi^{(j, i)}, \sigma^{(j, i)})$ on any intermediate
state of iteration `j` of Algorithm 1 (`\label{lem:alg2_concatenation}`, `main.tex:896-902`). -/
theorem desSymmDiff_alg1IterStates_concat {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j < (alg1InitCycles n π).length)
    {cs : List (List ℤ)} (hcs : cs ∈ alg1IterStates n π j (alg1StartOfFor n π j))
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n - 1)
    (hmem : x ∈ desSymmDiff (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs])
      (cycleDecompToSignedPerm n cs)) :
    let π' := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
    let σ' := cycleDecompToSignedPerm n cs
    let L := cycleLastAbsSet cs
    (x ∈ L ∧ x + 1 ∉ L ∧
      (∃ p₁ p₂ : ℕ × ℕ, IsLastPos cs p₁ ∧ IsNonLastPos cs p₂ ∧
        (entryAt cs p₁).natAbs = x ∧ (entryAt cs p₂).natAbs = x + 1 ∧ p₁.1 < p₂.1) ∧
      evalSigned σ' x < evalSigned σ' (x + 1) ∧
      evalSigned σ' (x + 1) = evalSigned π' (x + 1) ∧
      evalSigned π' (x + 1) < evalSigned π' x) ∨
    (x ∉ L ∧ x + 1 ∈ L ∧
      (∃ p₁ p₂ : ℕ × ℕ, IsLastPos cs p₁ ∧ IsNonLastPos cs p₂ ∧
        (entryAt cs p₁).natAbs = x + 1 ∧ (entryAt cs p₂).natAbs = x ∧ p₁.1 < p₂.1) ∧
      evalSigned σ' (x + 1) < evalSigned σ' x ∧
      evalSigned σ' x = evalSigned π' x ∧
      evalSigned π' x < evalSigned π' (x + 1)) :=
  desSymmDiff_concatWithMax_cases (isCanonicalCycleDecomp_mem_alg1IterStates hπ hj hcs) hx1 hxn hmem

private lemma swapPred_concat_false_aux {n j : ℕ} {π : SignedPerm (n + 1)} {τ : SignedPerm n}
    {cs : List (List ℤ)} {sw : Finset ℕ} {ε : ℤ}
    (hπ : π ∈ cyclicSignedPermsPos n) (hτ : ∀ d, 1 ≤ d → d ≤ n - 1 →
      (d ∈ descentSet τ ↔ d ∈ descentSet π))
    (hop : OrderProperties n π (alg1InitCycles n π) j cs sw)
    (hunc : UnchangedOutsideSwapped (alg1InitCycles n π) cs sw)
    (hfb : ForBoundaryInv n j π cs sw) (hcan : IsCanonicalCycleDecomp n cs) (hj : j < cs.length)
    (hfalse : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = false) :
    swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]) τ
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = false := by
  set σ₀ := cycleDecompToSignedPerm n cs
  set π₀ := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
  set az := (cycleLast cs j).natAbs; set ay := (cycleLast cs j + ε).natAbs
  refine Bool.eq_false_iff.mpr fun htrue ↦ ?_
  obtain ⟨hdiff, hbds, hmem⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp htrue
  have hnot_pi_sig : min az ay ∉ desSymmDiff π σ₀ := fun h ↦
    absurd (hfalse ▸ (swapPred_eq_true_iff n π σ₀ az ay).mpr ⟨hdiff, hbds, h⟩) Bool.false_ne_true
  have hmem_pi0_sig := mem_desSymmDiff_transfer hmem hnot_pi_sig (hτ _ hbds.1 hbds.2)
  obtain ⟨p₂, hjp2, hnl2, hp2_abs, hsig_lt, heq_ay, hpi0_lt⟩ :=
    concatWithMax_last_cycle_case hcan hj rfl hdiff hbds hmem_pi0_sig
  have hj1_cs : j + 1 < cs.length :=
    lt_of_le_of_lt hjp2 ((mem_allPositions_iff cs p₂).mp hnl2.1).1
  have hlast_j := isLastPos_last hop.isCycleDecomp hj
  have hpi0_az : evalSigned π₀ az = cycleHead cs (j + 1) := by
    have h := (evalSigned_concatWithMax_at_pos hop.isCycleDecomp hlast_j.1).2 hlast_j
    rw [entryAt_last hop.isCycleDecomp hj, ite_t hj1_cs] at h; exact h
  have hpi_az : evalSigned π az = cycleHead (alg1InitCycles n π) (j + 1) := by
    have h := (evalSigned_pi_cycleLast_of_not_mem_swapped hπ hop hunc hj
      (hfb.last_not_swapped j le_rfl hj)).2
    rw [ite_t (hop.length_eq ▸ hj1_cs)] at h; exact h
  have hay_bds : 1 ≤ ay ∧ ay ≤ n := hp2_abs ▸ entryAt_natAbs_bds hop.isCycleDecomp hnl2.1
  have haz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj
  have hnot_ge : ¬ cycleHead cs (j + 1) ≤ evalSigned σ₀ ay := by
    rw [← hpi0_az, heq_ay]; exact not_le.mpr hpi0_lt
  have hpi_le : evalSigned π ay ≤ evalSigned π az := by
    rw [hpi_az]
    exact not_lt.mp
      ((hop.op_large ay hay_bds.1 hay_bds.2 (j + 1) le_rfl hj1_cs).1.not.mpr hnot_ge)
  have hpi_lt : evalSigned π ay < evalSigned π az :=
    lt_of_le_of_ne hpi_le
      (evalSigned_ne_of_ne' π hay_bds.1 (by omega) haz_bds.1 (by omega) (by omega))
  exact hnot_pi_sig <| by
    have h := min_mem_desSymmDiff_of_opp_order (by omega) (by omega) (by omega) hpi_lt hsig_lt
    rwa [min_comm] at h

/-- Forward-false implies reverse-false at the start of `for`-loop iteration `j`
(`\label{lem:sigma_false}`, `main.tex:906-916`). -/
theorem swapPred_concat_false_of_alg1_false {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j < (alg1InitCycles n π).length)
    {ε : ℤ} :
    ε = -1 ∨ ε = 1 →
    let cs := alg1StartOfFor n π j
    let z := cycleLast cs j
    swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs (z + ε).natAbs = false →
    swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]) (phi n π)
      z.natAbs (z + ε).natAbs = false := by
  intro _ cs z hfalse
  obtain ⟨sw, hop, hunc, hfb⟩ := alg1StartOfFor_invariant hπ (Nat.le_of_lt hj)
  exact swapPred_concat_false_aux hπ (fun _ h1 h2 ↦ mem_descentSet_phi_iff hπ h1 h2) hop hunc hfb
    (isCanonicalCycleDecomp_alg1StartOfFor hπ (Nat.le_of_lt hj)) (hop.length_eq ▸ hj) hfalse

private lemma swapPred_alg2_step_true_aux {n j : ℕ} {π : SignedPerm (n + 1)} {τ : SignedPerm n}
    {initCs cs : List (List ℤ)} {sw : Finset ℕ} {ε : ℤ}
    (hτ : ∀ d, 1 ≤ d → d ≤ n - 1 → (d ∈ descentSet τ ↔ d ∈ descentSet π))
    (hε : ε = -1 ∨ ε = 1) (hop : OrderProperties n π initCs j cs sw)
    (hswp : SwapProperties n π j cs ε)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    let z := cycleLast cs j
    let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs']) τ
      (z + ε).natAbs z.natAbs = true := by
  intro z cs'; dsimp only [cs', alg1While2]; clear cs'
  obtain ⟨hdiff, hbds, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
  obtain ⟨hj_cs, _, _, k, r₀, s, hjk, hk, hnl, hay, hpi_lt, _, _, hs1, _, _, hpairs, _, _,
      hswp_e, hunsw⟩ := alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hcd' := isCycleDecomp_alg1While2WithPairs (n := n) (π := π) (j := j) (fuel := n)
    hop.isCycleDecomp z.natAbs (z + ε).natAbs
  have hlen' := length_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hclen' := length_getD_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hall' := allPositions_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hz'_eq : cycleLast (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1 j = z + ε :=
    cycleLast_alg1While2_eq_add_eps hop hε hsp
  have hev_z : evalSigned (cycleDecompToSignedPerm n
      (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1) z.natAbs =
      evalSigned (cycleDecompToSignedPerm n cs) (z + ε).natAbs :=
    evalSigned_res_z hop hsp
  have hsp_large : ∀ p ∈ allPositions cs, j + 1 < cs.length →
      cycleHead cs (j + 1) ≤ evalSigned (cycleDecompToSignedPerm n cs) (entryAt cs p).natAbs →
      entryAt (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1 p = entryAt cs p ∧
        (entryAt cs p).natAbs ∉
          (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).2.flatMap (fun q ↦ [q.1, q.2]) :=
    hswp.sp_large
  have hpair_bds : ∀ q ∈ (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).2,
      (1 ≤ q.1 ∧ q.1 ≤ n) ∧ (1 ≤ q.2 ∧ q.2 ≤ n) ∧ (q.1 + 1 = q.2 ∨ q.2 + 1 = q.1) :=
    fun _ hq ↦ mem_pairs_alg1While2WithPairs_bounds hq
  revert hpairs hswp_e hunsw hcd' hlen' hclen' hall' hz'_eq hev_z hsp_large hpair_bds
  generalize alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs = res
  intro hpairs hswp_e hunsw hcd' hlen' hclen' hall' hz'_eq hev_z hsp_large hpair_bds
  set σ := cycleDecompToSignedPerm n cs
  set π' := cycleDecompToSignedPerm (n + 1) [concatWithMax n res.1]
  have hj1 : j + 1 < cs.length := Nat.lt_of_le_of_lt hjk hk
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj_cs
  have hay_bds := hay ▸ entryAt_natAbs_bds hop.isCycleDecomp hnl.1
  have hmin_lt_n : min z.natAbs (z + ε).natAbs < n := by
    have h1 := hbds.1; have h2 := hbds.2; have h3 := hz_bds.2
    exact Nat.lt_of_le_of_lt h2 (Nat.sub_lt (by linarith) Nat.zero_lt_one)
  have hmin_lt_n1 : min z.natAbs (z + ε).natAbs < n + 1 := Nat.lt_succ_of_lt hmin_lt_n
  have hphi_lt : evalSigned τ (z + ε).natAbs < evalSigned τ z.natAbs :=
    (evalSigned_lt_iff_of_descentSet_iff hdiff.symm (by rw [min_comm]; exact hmin_lt_n)
      (by rw [min_comm]; exact hmin_lt_n1) hay_bds.1 hz_bds.1
      (by rw [min_comm]; exact hτ _ hbds.1 hbds.2)).mpr hpi_lt
  have hlast_j' := isLastPos_last hcd' (hlen' ▸ hj_cs)
  have hpi'_zpe : evalSigned π' (z + ε).natAbs = cycleHead res.1 (j + 1) := by
    have h := (evalSigned_concatWithMax_at_pos hcd' hlast_j'.1).2 hlast_j'
    rw [entryAt_last hcd' (hlen' ▸ hj_cs), hz'_eq, ite_t (hlen' ▸ hj1)] at h; exact h
  have hnl' : IsNonLastPos res.1 (k, r₀) := ⟨hall' ▸ hnl.1, hclen' k ▸ hnl.2⟩
  have hne_yz : (z + ε).natAbs ≠ z.natAbs :=
    hdiff.elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hkr0_abs : (entryAt res.1 (k, r₀)).natAbs = z.natAbs := by
    have h0 := (hswp_e 0 hs1).2
    simp only [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj_cs, hay] at h0
    have hna := natAbs_swapAbsVal hz_bds.1 hay_bds.1 (entryAt cs (k, r₀))
    rw [hay, ite_f hne_yz, ite_t rfl] at hna
    rw [h0, hna]
  have hpi'_z : evalSigned π' z.natAbs = evalSigned σ (z + ε).natAbs := by
    have h := (evalSigned_concatWithMax_at_pos hcd' hnl'.1).1 hnl'
    rw [hkr0_abs] at h; exact h.trans hev_z
  have hsig_lt_head : evalSigned σ (z + ε).natAbs < cycleHead cs (j + 1) := by
    by_contra hge; push Not at hge
    have hnot_sw := (hsp_large (k, r₀) hnl.1 hj1 (hay.symm ▸ hge)).2
    apply hnot_sw; rw [hay, hpairs, List.mem_flatMap]
    exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hs1), by simp [hay]⟩
  have hhead_ge : cycleHead cs (j + 1) - 1 ≤ cycleHead res.1 (j + 1) := by
    by_cases hhit : ∃ t < s, (j + 1, 0) = (k, r₀ - t)
    · obtain ⟨t, ht, heq⟩ := hhit
      have hsw := (hswp_e t ht).2; rw [← heq] at hsw
      have hpair : ((entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs,
          (entryAt cs (k, r₀ - t)).natAbs) ∈ res.2 :=
        hpairs ▸ List.mem_map_of_mem (List.mem_range.mpr ht)
      have habs := abs_sub_swapAbsVal_le_one' (hpair_bds _ hpair).2.2 (entryAt cs (j + 1, 0))
      dsimp only at habs; rw [← heq, ← hsw] at habs
      change |cycleHead res.1 (j + 1) - cycleHead cs (j + 1)| ≤ 1 at habs
      rw [abs_le] at habs; linarith
    · push Not at hhit
      have hu := (hunsw (j + 1, 0) (mk_mem_allPositions hj1 (cycle_len_pos hop.isCycleDecomp hj1))
        fun t ht ↦ ⟨fun h ↦ Nat.succ_ne_self j (Prod.mk.inj h).1, hhit t ht⟩).1
      change cycleHead res.1 (j + 1) = cycleHead cs (j + 1) at hu; linarith
  have hne_head : evalSigned σ (z + ε).natAbs ≠ cycleHead res.1 (j + 1) := by
    rw [← hev_z]
    have hev := evalSigned_entryAt_natAbs hcd' hnl'.1
    rw [hkr0_abs, nextAtPos_of_isNonLastPos hnl'] at hev
    rw [hev]; intro heq
    have hp_eq := inj_pos_of_natAbs_eq' hcd' (mk_mem_allPositions (hlen' ▸ hk) hnl'.2)
      (mk_mem_allPositions (hlen' ▸ hj1) (cycle_len_pos hcd' (hlen' ▸ hj1)))
      (congrArg Int.natAbs heq)
    exact Nat.succ_ne_zero r₀ (Prod.mk.inj hp_eq).2
  have hpi'_lt : evalSigned π' z.natAbs < evalSigned π' (z + ε).natAbs := by
    rw [hpi'_z, hpi'_zpe]
    exact lt_of_le_of_ne (by linarith) hne_head
  rw [swapPred_eq_true_iff]; refine ⟨hdiff.symm, by rw [min_comm]; exact hbds, ?_⟩
  have h := min_mem_desSymmDiff_of_opp_order hdiff hmin_lt_n1 hmin_lt_n hpi'_lt hphi_lt
  rwa [min_comm] at h

/-- Reverse swap-predicate validity at every step of iteration `j` (`\label{lem:phi_iteration}`,
`main.tex:920-939`). -/
theorem swapPred_alg2_step_true {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j < (alg1InitCycles n π).length)
    {cs : List (List ℤ)} (hcs : cs ∈ (alg1IterStates n π j (alg1StartOfFor n π j)).dropLast) :
    let cs₀ := alg1StartOfFor n π j
    let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
    let z := cycleLast cs j
    let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs']) (phi n π)
      (z + ε).natAbs z.natAbs = true := by
  have hsp := mem_dropLast_alg1IterStates_swapPred hcs
  obtain ⟨⟨_, hop, _⟩, hswp_fn⟩ :=
    orderProperties_and_swapProperties_alg1IterStates hπ hj (List.mem_of_mem_dropLast hcs)
  exact swapPred_alg2_step_true_aux (fun _ h1 h2 ↦ mem_descentSet_phi_iff hπ h1 h2)
    (alg1ChooseEps_eq_neg_one_or_one ..) hop (hswp_fn hsp) hsp

private lemma evalSigned_alg2_tiebreak_aux {n j : ℕ} {π : SignedPerm (n + 1)} {τ : SignedPerm n}
    {initCs cs : List (List ℤ)} {sw : Finset ℕ} {ε : ℤ}
    (hτ : ∀ d, 1 ≤ d → d ≤ n - 1 → (d ∈ descentSet τ ↔ d ∈ descentSet π))
    (hε : ε = -1 ∨ ε = 1) (hop : OrderProperties n π initCs j cs sw)
    (hswp : SwapProperties n π j cs ε)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true)
    (hcan' : IsCanonicalCycleDecomp n
      (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs).1)
    (hlast_f : swapPred n π (cycleDecompToSignedPerm n
        (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs).1)
      (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs = false)
    (halg2_t : swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n
        (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs).1]) τ
      (cycleLast cs j + ε).natAbs (cycleLast cs j + 2 * ε).natAbs = true) :
    let z := cycleLast cs j
    let cs' := (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1
    evalSigned (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs']) z.natAbs <
      evalSigned (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs']) (z + 2 * ε).natAbs := by
  intro z cs'
  obtain ⟨hj_cs, _, _, k, r₀, s, hjk, hk, hnl_y, hay_eq, _, _, _, hs1, _, _, _, _, _,
      hswp_e, _⟩ := alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  have hlen' := length_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hclen' := length_getD_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hall' := allPositions_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hz'_eq : cycleLast (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1 j = z + ε :=
    cycleLast_alg1While2_eq_add_eps hop hε hsp
  have hev_z : evalSigned (cycleDecompToSignedPerm n
      (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1) z.natAbs =
      evalSigned (cycleDecompToSignedPerm n cs) (z + ε).natAbs :=
    evalSigned_res_z hop hsp
  have hsp_right := hswp.sp_right.2
  have hsp_last := hswp.sp_last.1
  have hev_sw : ∀ {w : ℕ},
      w ∈ (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).2.flatMap (fun q ↦ [q.1, q.2]) →
      w ≠ z.natAbs → w ≠ (z + ε).natAbs →
      evalSigned (cycleDecompToSignedPerm n
        (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1) w =
      evalSigned (cycleDecompToSignedPerm n cs) w :=
    fun hm h1 h2 ↦ evalSigned_res_of_mem_sw_ne hop hsp hm h1 h2
  have hev_unsw : ∀ {w : ℕ}, 1 ≤ w → w ≤ n →
      w ∉ (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).2.flatMap (fun q ↦ [q.1, q.2]) →
      |evalSigned (cycleDecompToSignedPerm n
          (alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs).1) w -
        evalSigned (cycleDecompToSignedPerm n cs) w| ≤ 1 :=
    fun h1 h2 hm ↦ abs_sub_evalSigned_res_le_one_of_not_swapped hop hsp h1 h2 hm
  dsimp only [cs']; clear cs'
  revert hcan' hlast_f halg2_t hswp_e hlen' hclen' hall' hz'_eq hev_z hsp_right hsp_last
    hev_sw hev_unsw
  generalize alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs = res
  intro hcan' hlast_f halg2_t hswp_e hlen' hclen' hall' hz'_eq hev_z hsp_right hsp_last
    hev_sw hev_unsw
  set σ := cycleDecompToSignedPerm n cs
  set σ' := cycleDecompToSignedPerm n res.1
  set π' := cycleDecompToSignedPerm (n + 1) [concatWithMax n res.1]
  set ay := (z + ε).natAbs; set aw := (z + 2 * ε).natAbs
  obtain ⟨hdiff_w, hbds_w, hmem_w⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp halg2_t
  have hnot_pi_sig' : min ay aw ∉ desSymmDiff π σ' := fun h ↦
    absurd (hlast_f ▸ (swapPred_eq_true_iff n π σ' ay aw).mpr ⟨hdiff_w, hbds_w, h⟩)
      Bool.false_ne_true
  have hmem_pi'_sig' := mem_desSymmDiff_transfer hmem_w hnot_pi_sig' (hτ _ hbds_w.1 hbds_w.2)
  obtain ⟨pw', hjpw', hnl_w', hpw'_abs, hsig'_lt, heq_pi'_w, _⟩ :=
    concatWithMax_last_cycle_case hcan' (hlen' ▸ hj_cs) (by rw [hz'_eq])
      hdiff_w hbds_w hmem_pi'_sig'
  have hay_bds := hay_eq ▸ entryAt_natAbs_bds hop.isCycleDecomp hnl_y.1
  have haw_bds := hpw'_abs ▸ entryAt_natAbs_bds hcan'.1 hnl_w'.1
  have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp hj_cs
  have hmin_w_lt_n : min ay aw < n :=
    Nat.lt_of_le_of_lt hbds_w.2 (Nat.sub_lt (by linarith [hz_bds.1, hz_bds.2]) Nat.zero_lt_one)
  have hmin_w_lt_n1 : min ay aw < n + 1 := Nat.lt_succ_of_lt hmin_w_lt_n
  have hpi_lt : evalSigned π ay < evalSigned π aw :=
    (evalSigned_lt_iff_of_descentSet_iff hdiff_w hmin_w_lt_n1 hmin_w_lt_n hay_bds.1 haw_bds.1
      (iff_of_not_mem_desSymmDiff hnot_pi_sig')).mpr hsig'_lt
  have hne_zw : aw ≠ z.natAbs := by
    have hsp_bds := ((swapPred_eq_true_iff _ _ _ _ _).mp hsp).2.1
    change (z + 2 * ε).natAbs ≠ z.natAbs
    rcases hε with rfl | rfl <;>
      · intro heq
        have h1 := hz_bds.1; have h2 := hay_bds.1
        clear hcan' hlast_f halg2_t hswp_e hlen' hclen' hall' hz'_eq hev_z hsp_right hsp_last
          hev_sw hev_unsw hnot_pi_sig' hmem_pi'_sig' hpi_lt hsp hsp_bds hnl_y hnl_w' hop hswp
        omega
  obtain ⟨pw, hpw, hpw_abs⟩ :=
    exists_mem_allPositions_of_mem_Icc hop.isCycleDecomp haw_bds.1 haw_bds.2
  have hnl_w : IsNonLastPos cs pw := by
    rcases isLastPos_or_isNonLastPos hpw with hl_w | hnl_w; swap; · exact hnl_w
    exfalso; rcases lt_trichotomy pw.1 j with hlt | heq | hgt
    · have hent := hsp_right pw hpw hlt
      have hp_eq := inj_pos_of_natAbs_eq' hcan'.1 (hall' ▸ hpw) hnl_w'.1
        (by rw [hent, hpw_abs, hpw'_abs])
      rw [hp_eq] at hlt; linarith
    · have hpw_j : pw = (j, (cs.getD j []).length - 1) :=
        Prod.ext heq (by have := hl_w.2; rw [heq] at this; exact Nat.eq_sub_of_add_eq this)
      rw [hpw_j, entryAt_last hop.isCycleDecomp hj_cs] at hpw_abs; exact hne_zw hpw_abs.symm
    · have hent := (hsp_last pw hl_w hgt).1
      have hp_eq := inj_pos_of_natAbs_eq' hcan'.1 (hall' ▸ hpw) hnl_w'.1
        (by rw [hent, hpw_abs, hpw'_abs])
      exact not_isLastPos_and_isNonLastPos ⟨⟨hall' ▸ hpw, hclen' pw.1 ▸ hl_w.2⟩, hp_eq ▸ hnl_w'⟩
  have hmin_w : (min ay aw = ay ∧ min ay aw + 1 = aw) ∨ (min ay aw = aw ∧ min ay aw + 1 = ay) := by
    rcases hdiff_w with h | h
    · exact Or.inl ⟨Nat.min_eq_left (by linarith), by rw [Nat.min_eq_left (by linarith)]; exact h⟩
    · exact Or.inr ⟨Nat.min_eq_right (by linarith), by rw [Nat.min_eq_right (by linarith)]; exact h⟩
  have hnot_pi_sig : min ay aw ∉ desSymmDiff π σ := fun hd_mem ↦ by
    have hcontra : ∀ {p₁ : ℕ × ℕ}, IsLastPos cs p₁ →
        (entryAt cs p₁).natAbs = ay ∨ (entryAt cs p₁).natAbs = aw → False := fun hl1 hor ↦ by
      rcases hor with h | h
      · exact not_isLastPos_and_isNonLastPos
          ⟨hl1, inj_pos_of_natAbs_eq' hop.isCycleDecomp hl1.1 hnl_y.1 (h.trans hay_eq.symm) ▸ hnl_y⟩
      · exact not_isLastPos_and_isNonLastPos
          ⟨hl1, inj_pos_of_natAbs_eq' hop.isCycleDecomp hl1.1 hnl_w.1
            (h.trans hpw_abs.symm) ▸ hnl_w⟩
    rcases hop.op_descents _ hbds_w.1 hbds_w.2 hd_mem with
      ⟨p₁, _, _, hl1, ha1, _, _, _, _, _⟩ | ⟨p₁, _, _, hl1, ha1, _, _, _, _, _⟩
    · exact hcontra hl1 (hmin_w.elim (fun h ↦ Or.inl (ha1.trans h.1))
        (fun h ↦ Or.inr (ha1.trans h.1)))
    · exact hcontra hl1 (hmin_w.elim (fun h ↦ Or.inr (ha1.trans h.2))
        (fun h ↦ Or.inl (ha1.trans h.2)))
  have hsig_lt : evalSigned σ ay < evalSigned σ aw :=
    (evalSigned_lt_iff_of_descentSet_iff hdiff_w hmin_w_lt_n1 hmin_w_lt_n hay_bds.1 haw_bds.1
      (iff_of_not_mem_desSymmDiff hnot_pi_sig)).mp hpi_lt
  have hne_wy : aw ≠ ay := hdiff_w.elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hsig'_w_ge : evalSigned σ aw - 1 ≤ evalSigned σ' aw := by
    by_cases hmem_sw : aw ∈ res.2.flatMap fun q ↦ [q.1, q.2]
    · have heq := hev_sw hmem_sw hne_zw hne_wy
      change evalSigned σ' aw = evalSigned σ aw at heq; linarith
    · have habs := hev_unsw haw_bds.1 haw_bds.2 hmem_sw
      change |evalSigned σ' aw - evalSigned σ aw| ≤ 1 at habs; rw [abs_le] at habs; linarith
  have hsig'_z_lt_w : evalSigned σ' z.natAbs < evalSigned σ' aw := by
    have hz_eq : evalSigned σ' z.natAbs = evalSigned σ ay := hev_z
    have hne := evalSigned_ne_of_ne' σ' hz_bds.1 hz_bds.2 haw_bds.1 haw_bds.2 hne_zw.symm
    exact lt_of_le_of_ne (by linarith) hne
  have hnl_k' : IsNonLastPos res.1 (k, r₀) := ⟨hall' ▸ hnl_y.1, hclen' k ▸ hnl_y.2⟩
  have hne_ay_z : ay ≠ z.natAbs :=
    (((swapPred_eq_true_iff _ _ _ _ _).mp hsp).1).elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hkr0_abs : (entryAt res.1 (k, r₀)).natAbs = z.natAbs := by
    have h0 := (hswp_e 0 hs1).2
    simp only [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj_cs, hay_eq] at h0
    have hna := natAbs_swapAbsVal hz_bds.1 hay_bds.1 (entryAt cs (k, r₀))
    rw [hay_eq, ite_f hne_ay_z, ite_t rfl] at hna
    rw [h0, hna]
  have heq_pi'_z : evalSigned π' z.natAbs = evalSigned σ' z.natAbs := by
    have h := (evalSigned_concatWithMax_at_pos hcan'.1 hnl_k'.1).1 hnl_k'
    rwa [hkr0_abs] at h
  rw [heq_pi'_z, ← heq_pi'_w]; exact hsig'_z_lt_w

/-- Tie-breaking comparison at the final state of iteration `j` (`\label{lem:phi_iteration2}`,
`main.tex:943-959`). -/
theorem evalSigned_alg2_tiebreak {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j < (alg1InitCycles n π).length)
    {cs : List (List ℤ)} (hcs : cs ∈ (alg1IterStates n π j (alg1StartOfFor n π j)).dropLast) :
    let cs₀ := alg1StartOfFor n π j
    let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
    let z := cycleLast cs j
    let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    swapPred n π (cycleDecompToSignedPerm n cs') (z + ε).natAbs (z + 2 * ε).natAbs = false →
    swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs']) (phi n π)
      (z + ε).natAbs (z + 2 * ε).natAbs = true →
    evalSigned (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs']) z.natAbs <
      evalSigned (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs']) (z + 2 * ε).natAbs := by
  intro cs₀ ε z cs' hlast_f halg2_t
  have hsp := mem_dropLast_alg1IterStates_swapPred hcs
  obtain ⟨⟨_, hop, _⟩, hswp_fn⟩ :=
    orderProperties_and_swapProperties_alg1IterStates hπ hj (List.mem_of_mem_dropLast hcs)
  have hcan' := isCanonicalCycleDecomp_mem_alg1IterStates hπ hj
    (alg1While2_mem_alg1IterStates_of_mem_dropLast hcs)
  exact evalSigned_alg2_tiebreak_aux (fun _ h1 h2 ↦ mem_descentSet_phi_iff hπ h1 h2)
    (alg1ChooseEps_eq_neg_one_or_one ..) hop (hswp_fn hsp) hsp hcan' hlast_f halg2_t

end Section4CoreLemmas

section ReverseAlgorithmAndPhiPsiInverses

private lemma foldl_swapEntries_comm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (l : List (ℕ × ℕ)) (cs : List (List ℤ))
    (hdisj : ∀ q ∈ l, 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) :
    swapEntries (l.foldl (fun acc q ↦ swapEntries acc q.1 q.2) cs) a b =
      l.foldl (fun acc q ↦ swapEntries acc q.1 q.2) (swapEntries cs a b) := by
  induction l generalizing cs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq1, hq2, ha1, ha2, hb1, hb2⟩ := hdisj q List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons,
      ih (swapEntries cs q.1 q.2) fun r hr ↦ hdisj r (List.mem_cons_of_mem q hr),
      swapEntries_comm_disjoint ha hb hq1 hq2 ha1 ha2 hb1 hb2]

private lemma foldl_swapEntries_props {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    (l : List (ℕ × ℕ)) (hbds : ∀ q ∈ l, 1 ≤ q.1 ∧ q.1 ≤ n ∧ 1 ≤ q.2 ∧ q.2 ≤ n) :
    let c := l.foldl (fun acc q ↦ swapEntries acc q.1 q.2) cs
    IsCycleDecomp n c ∧ c.length = cs.length ∧
      (∀ i, (c.getD i []).length = (cs.getD i []).length) ∧
      allPositions c = allPositions cs := by
  induction l generalizing cs with
  | nil => exact ⟨hcd, rfl, fun _ ↦ rfl, rfl⟩
  | cons q qs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hbds q List.mem_cons_self
    obtain ⟨hc, hl, hcl, hall⟩ := ih (hcd.swapEntries ⟨h1, h2⟩ ⟨h3, h4⟩)
      fun r hr ↦ hbds r (List.mem_cons_of_mem q hr)
    refine ⟨hc, hl.trans (length_swapEntries cs q.1 q.2), fun i ↦ (hcl i).trans ?_,
      hall.trans (allPositions_swapEntries cs q.1 q.2)⟩
    simp [swapEntries_def, List.getD_eq_getElem?_getD]; cases cs[i]? <;> simp

private lemma entryAt_foldl_swapEntries_of_not_mem {cs : List (List ℤ)} {p : ℕ × ℕ}
    (l : List (ℕ × ℕ)) (hbds : ∀ q ∈ l, 1 ≤ q.1 ∧ 1 ≤ q.2)
    (hnot : ∀ q ∈ l, (entryAt cs p).natAbs ≠ q.1 ∧ (entryAt cs p).natAbs ≠ q.2) :
    entryAt (l.foldl (fun acc q ↦ swapEntries acc q.1 q.2) cs) p = entryAt cs p := by
  induction l generalizing cs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨h1, h2⟩ := hbds q List.mem_cons_self; obtain ⟨hn1, hn2⟩ := hnot q List.mem_cons_self
    have hent : entryAt (swapEntries cs q.1 q.2) p = entryAt cs p := by
      rw [entryAt_swapEntries h1 h2, swapAbsVal_def, ite_f hn1, ite_f hn2]
    rw [List.foldl_cons, ih (fun r hr ↦ hbds r (List.mem_cons_of_mem q hr))
      (fun r hr ↦ hent.symm ▸ hnot r (List.mem_cons_of_mem q hr)), hent]

private lemma entryAt_foldl_swapEntries_of_unique_pair {cs : List (List ℤ)} {p : ℕ × ℕ}
    (q₀ : ℕ × ℕ) (hq₀1 : 1 ≤ q₀.1) (hq₀2 : 1 ≤ q₀.2)
    (hmem : (entryAt cs p).natAbs = q₀.1 ∨ (entryAt cs p).natAbs = q₀.2)
    (l : List (ℕ × ℕ)) (hbds : ∀ q ∈ l, 1 ≤ q.1 ∧ 1 ≤ q.2)
    (hdisj : ∀ q ∈ l, q₀.1 ≠ q.1 ∧ q₀.1 ≠ q.2 ∧ q₀.2 ≠ q.1 ∧ q₀.2 ≠ q.2) :
    entryAt ((q₀ :: l).foldl (fun acc q ↦ swapEntries acc q.1 q.2) cs) p =
      swapAbsVal q₀.1 q₀.2 (entryAt cs p) := by
  rw [List.foldl_cons]
  have hent : entryAt (swapEntries cs q₀.1 q₀.2) p = swapAbsVal q₀.1 q₀.2 (entryAt cs p) :=
    entryAt_swapEntries hq₀1 hq₀2 cs p
  have habs : (entryAt (swapEntries cs q₀.1 q₀.2) p).natAbs = q₀.1 ∨
      (entryAt (swapEntries cs q₀.1 q₀.2) p).natAbs = q₀.2 := by
    rw [hent, natAbs_swapAbsVal hq₀1 hq₀2]
    rcases hmem with h | h
    · rw [ite_t h]; exact Or.inr rfl
    · by_cases h1 : (entryAt cs p).natAbs = q₀.1
      · rw [ite_t h1]; exact Or.inr rfl
      · rw [ite_f h1, ite_t h]; exact Or.inl rfl
  rw [entryAt_foldl_swapEntries_of_not_mem l hbds fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hdisj q hq
    rcases habs with heq | heq <;> rw [heq] <;> exact ⟨‹_›, ‹_›⟩, hent]

private lemma alg2While2_stop_pred_false {n j k r₁ r₂ : ℕ} {π : SignedPerm (n + 1)}
    {τ : SignedPerm n} {initCs cs : List (List ℤ)} {sw : Finset ℕ}
    (hτ : ∀ d, 1 ≤ d → d ≤ n - 1 → (d ∈ descentSet τ ↔ d ∈ descentSet π))
    (hop : OrderProperties n π initCs j cs sw) (hcan : IsCanonicalCycleDecomp n cs)
    (hj_cs : j < cs.length) (hk : k < cs.length) (hjk : j < k)
    (hr₁ : r₁ < (cs.getD j []).length) (hr₂ : r₂ < (cs.getD k []).length) (hr₁0 : r₁ ≠ 0) :
    swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]) τ
      (prevAtPos cs (j, r₁)).natAbs (prevAtPos cs (k, r₂)).natAbs = false := by
  set ax' := (prevAtPos cs (j, r₁)).natAbs
  set ay' := (prevAtPos cs (k, r₂)).natAbs
  refine Bool.eq_false_iff.mpr fun htr ↦ ?_
  obtain ⟨hdiff', hbds', hmem'⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp htr
  have hpx'_nl : IsNonLastPos cs (j, r₁ - 1) :=
    ⟨mk_mem_allPositions hj_cs (by omega), by dsimp; omega⟩
  have hpx'_abs : (entryAt cs (j, r₁ - 1)).natAbs = ax' := by
    simp only [ax', prevAtPos, ite_f hr₁0]; rfl
  obtain ⟨py', hpy', hpy'_fst, hpy'_abs⟩ :
      ∃ py' ∈ allPositions cs, py'.1 = k ∧ (entryAt cs py').natAbs = ay' := by
    by_cases hrk0 : r₂ = 0
    · exact ⟨(k, (cs.getD k []).length - 1), (isLastPos_last hop.isCycleDecomp hk).1,
        rfl, by simp only [ay', prevAtPos, ite_t hrk0]; rfl⟩
    · exact ⟨(k, r₂ - 1), mk_mem_allPositions hk (by omega), rfl,
        by simp only [ay', prevAtPos, ite_f hrk0]; rfl⟩
  have hnot_last : ∀ {p₁ p₂ : ℕ × ℕ}, IsLastPos cs p₁ → IsNonLastPos cs p₂ → p₁.1 < p₂.1 →
      ((entryAt cs p₁).natAbs = ax' ∧ (entryAt cs p₂).natAbs = ay' ∨
       (entryAt cs p₁).natAbs = ay' ∧ (entryAt cs p₂).natAbs = ax') → False := by
    rintro p₁ p₂ hl1 hnl2 h12 (⟨h1, _⟩ | ⟨h1, h2⟩)
    · exact not_isLastPos_and_isNonLastPos
        ⟨hl1, inj_pos_of_natAbs_eq' hop.isCycleDecomp hl1.1 hpx'_nl.1
          (h1.trans hpx'_abs.symm) ▸ hpx'_nl⟩
    · have hp1 := inj_pos_of_natAbs_eq' hop.isCycleDecomp hl1.1 hpy' (h1.trans hpy'_abs.symm)
      have hp2 := inj_pos_of_natAbs_eq' hop.isCycleDecomp hnl2.1 hpx'_nl.1 (h2.trans hpx'_abs.symm)
      rw [hp1, hp2, hpy'_fst] at h12; omega
  have hmin : (min ax' ay' = ax' ∧ min ax' ay' + 1 = ay') ∨
      (min ax' ay' = ay' ∧ min ax' ay' + 1 = ax') := by
    rcases hdiff' with h | h
    · exact Or.inl ⟨Nat.min_eq_left (by omega), by rw [Nat.min_eq_left (by omega)]; exact h⟩
    · exact Or.inr ⟨Nat.min_eq_right (by omega), by rw [Nat.min_eq_right (by omega)]; exact h⟩
  have hnot_pi_sig : min ax' ay' ∉ desSymmDiff π (cycleDecompToSignedPerm n cs) := fun hm ↦ by
    rcases hop.op_descents _ hbds'.1 hbds'.2 hm with
      ⟨p₁, p₂, _, hl1, ha1, h12, hnl2, ha2, _, _⟩ | ⟨p₁, p₂, _, hl1, ha1, h12, hnl2, ha2, _, _⟩
    · rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_last hl1 hnl2 h12 (Or.inl ⟨ha1.trans h1, ha2.trans h2⟩)
      · exact hnot_last hl1 hnl2 h12 (Or.inr ⟨ha1.trans h1, ha2.trans h2⟩)
    · rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_last hl1 hnl2 h12 (Or.inr ⟨ha1.trans h2, ha2.trans h1⟩)
      · exact hnot_last hl1 hnl2 h12 (Or.inl ⟨ha1.trans h2, ha2.trans h1⟩)
  have hnot_c_sig : min ax' ay' ∉ desSymmDiff
      (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs])
      (cycleDecompToSignedPerm n cs) := fun hm ↦ by
    rcases desSymmDiff_concatWithMax_cases hcan hbds'.1 hbds'.2 hm with
      ⟨_, _, ⟨p₁, p₂, hl1, hnl2, ha1, ha2, h12⟩, _, _, _⟩ |
      ⟨_, _, ⟨p₁, p₂, hl1, hnl2, ha1, ha2, h12⟩, _, _, _⟩
    · rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_last hl1 hnl2 h12 (Or.inl ⟨ha1.trans h1, ha2.trans h2⟩)
      · exact hnot_last hl1 hnl2 h12 (Or.inr ⟨ha1.trans h1, ha2.trans h2⟩)
    · rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_last hl1 hnl2 h12 (Or.inr ⟨ha1.trans h2, ha2.trans h1⟩)
      · exact hnot_last hl1 hnl2 h12 (Or.inl ⟨ha1.trans h2, ha2.trans h1⟩)
  exact hnot_c_sig (mem_desSymmDiff_transfer hmem' hnot_pi_sig (hτ _ hbds'.1 hbds'.2))

private lemma alg2While2_reverses_alg1While2_aux {n j : ℕ} {π : SignedPerm (n + 1)}
    {τ : SignedPerm n} {initCs cs : List (List ℤ)} {sw : Finset ℕ} {ε : ℤ}
    (hτ : ∀ d, 1 ≤ d → d ≤ n - 1 → (d ∈ descentSet τ ↔ d ∈ descentSet π))
    (hε : ε = -1 ∨ ε = 1) (hop : OrderProperties n π initCs j cs sw)
    (hswp : SwapProperties n π j cs ε) (hcan : IsCanonicalCycleDecomp n cs)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    let z := cycleLast cs j
    let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    alg2While2 n τ j n cs' (z + ε).natAbs z.natAbs = cs := by
  intro z cs'
  obtain ⟨hj_cs, hlj_le, _, k, r₀, s, hjk, hk, hnl, hay, _, _, _, hs1, hs_lj, hs_r0, hpairs,
      hcont, _, _, _⟩ := alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
  set lj := (cs.getD j []).length
  have hr₀_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
  let a : ℕ → ℕ := fun u ↦ (entryAt cs (j, lj - 1 - u)).natAbs
  let b : ℕ → ℕ := fun u ↦ (entryAt cs (k, r₀ - u)).natAbs
  let pairsFrom : ℕ → List (ℕ × ℕ) := fun t ↦ ((List.range s).drop t).map fun u ↦ (a u, b u)
  let c : ℕ → List (List ℤ) := fun t ↦ (pairsFrom t).foldl (fun acc q ↦ swapEntries acc q.1 q.2) cs
  have ha_bds : ∀ u < s, 1 ≤ a u ∧ a u ≤ n := fun u hu ↦
    entryAt_natAbs_bds hop.isCycleDecomp (mk_mem_allPositions hj_cs (by omega))
  have hb_bds : ∀ u < s, 1 ≤ b u ∧ b u ≤ n := fun u hu ↦
    entryAt_natAbs_bds hop.isCycleDecomp (mk_mem_allPositions hk (by omega))
  have hab_ne : ∀ u < s, ∀ v < s, a u ≠ b v := fun u hu v hv heq ↦ by
    have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp
      (mk_mem_allPositions hj_cs (by omega)) (mk_mem_allPositions hk (by omega)) heq)).1; omega
  have ha_inj : ∀ u < s, ∀ v < s, a u = a v → u = v := fun u hu v hv heq ↦ by
    have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp
      (mk_mem_allPositions hj_cs (by omega)) (mk_mem_allPositions hj_cs (by omega)) heq)).2; omega
  have hb_inj : ∀ u < s, ∀ v < s, b u = b v → u = v := fun u hu v hv heq ↦ by
    have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp
      (mk_mem_allPositions hk (by omega)) (mk_mem_allPositions hk (by omega)) heq)).2; omega
  have hpairs_cons : ∀ t < s, pairsFrom t = (a t, b t) :: pairsFrom (t + 1) := fun t ht ↦ by
    simp only [pairsFrom, List.drop_eq_getElem_cons (show t < (List.range s).length by simp; omega),
      List.getElem_range, List.map_cons]
  have hc0 : c 0 = cs' := by
    change ((List.range s).map fun u ↦ (a u, b u)).foldl _ cs = _
    rw [← hpairs, ← fst_alg1While2WithPairs_eq_foldl]; rfl
  have hcs_eq : c s = cs := by
    change (((List.range s).drop s).map _).foldl _ cs = cs
    rw [List.drop_eq_nil_of_le (by simp)]; rfl
  have hpairs_bds : ∀ t, ∀ q ∈ pairsFrom t, 1 ≤ q.1 ∧ q.1 ≤ n ∧ 1 ≤ q.2 ∧ q.2 ≤ n := by
    intro t q hq; rw [List.mem_map] at hq; obtain ⟨u, hu, rfl⟩ := hq
    have hu' : u < s := List.mem_range.mp (List.mem_of_mem_drop hu)
    exact ⟨(ha_bds u hu').1, (ha_bds u hu').2, (hb_bds u hu').1, (hb_bds u hu').2⟩
  have hprops : ∀ t, IsCycleDecomp n (c t) ∧ (c t).length = cs.length ∧
      (∀ i, ((c t).getD i []).length = (cs.getD i []).length) ∧
      allPositions (c t) = allPositions cs := fun t ↦
    foldl_swapEntries_props hop.isCycleDecomp (pairsFrom t) (hpairs_bds t)
  have hdisj_from : ∀ t < s, ∀ q ∈ pairsFrom (t + 1),
      a t ≠ q.1 ∧ a t ≠ q.2 ∧ b t ≠ q.1 ∧ b t ≠ q.2 := by
    intro t ht q hq; rw [List.mem_map] at hq; obtain ⟨u, hu, rfl⟩ := hq
    have hu_lt : u < s := List.mem_range.mp (List.mem_of_mem_drop hu)
    have htu : t < u := by
      obtain ⟨idx, _, heq⟩ := List.mem_iff_getElem.mp hu
      simp only [List.getElem_drop, List.getElem_range] at heq; omega
    exact ⟨fun h ↦ by have := ha_inj t ht u hu_lt h; omega, hab_ne t ht u hu_lt,
      (hab_ne u hu_lt t ht).symm, fun h ↦ by have := hb_inj t ht u hu_lt h; omega⟩
  have hswap_step : ∀ t < s, swapEntries (c t) (b t) (a t) = c (t + 1) := fun t ht ↦ by
    dsimp only [c]; rw [hpairs_cons t ht, List.foldl_cons]
    rw [foldl_swapEntries_comm (hb_bds t ht).1 (ha_bds t ht).1 (pairsFrom (t + 1)) _
      fun q hq ↦ let ⟨h1, h2, h3, h4⟩ := hdisj_from t ht q hq
        let ⟨hb1, _, hb2, _⟩ := hpairs_bds (t + 1) q hq; ⟨hb1, hb2, h3, h4, h1, h2⟩,
      swapEntries_comm _ (b t) (a t), swapEntries_swapEntries (ha_bds t ht).1 (hb_bds t ht).1]
  have hent_sw : ∀ t < s,
      (entryAt (c t) (j, lj - 1 - t)).natAbs = b t ∧
      (entryAt (c t) (k, r₀ - t)).natAbs = a t := fun t ht ↦ by
    have h1 := entryAt_foldl_swapEntries_of_unique_pair (a t, b t) (ha_bds t ht).1 (hb_bds t ht).1
      (Or.inl rfl : (entryAt cs (j, lj - 1 - t)).natAbs = a t ∨ _) (pairsFrom (t + 1))
      (fun q hq ↦ let ⟨h1, _, h2, _⟩ := hpairs_bds (t + 1) q hq; ⟨h1, h2⟩) (hdisj_from t ht)
    have h2 := entryAt_foldl_swapEntries_of_unique_pair (a t, b t) (ha_bds t ht).1 (hb_bds t ht).1
      (Or.inr rfl : _ ∨ (entryAt cs (k, r₀ - t)).natAbs = b t) (pairsFrom (t + 1))
      (fun q hq ↦ let ⟨h1, _, h2, _⟩ := hpairs_bds (t + 1) q hq; ⟨h1, h2⟩) (hdisj_from t ht)
    rw [← hpairs_cons t ht] at h1 h2; change entryAt (c t) _ = _ at h1 h2
    refine ⟨?_, ?_⟩
    · rw [h1, natAbs_swapAbsVal (ha_bds t ht).1 (hb_bds t ht).1]; simp [a]
    · rw [h2, natAbs_swapAbsVal (ha_bds t ht).1 (hb_bds t ht).1,
        ite_f (hab_ne t ht t ht).symm, ite_t rfl]
  have hent_unsw : ∀ t ≤ s, ∀ p ∈ allPositions cs,
      (∀ u, t ≤ u → u < s → p ≠ (j, lj - 1 - u) ∧ p ≠ (k, r₀ - u)) →
      entryAt (c t) p = entryAt cs p := fun t _ p hp hne ↦
    entryAt_foldl_swapEntries_of_not_mem (pairsFrom t)
      (fun q hq ↦ let ⟨h1, _, h2, _⟩ := hpairs_bds t q hq; ⟨h1, h2⟩) fun q hq ↦ by
        rw [List.mem_map] at hq; obtain ⟨u, hu, rfl⟩ := hq
        have hu_lt : u < s := List.mem_range.mp (List.mem_of_mem_drop hu)
        have htu : t ≤ u := by
          obtain ⟨idx, _, heq⟩ := List.mem_iff_getElem.mp hu
          simp only [List.getElem_drop, List.getElem_range] at heq; omega
        exact ⟨fun h ↦ (hne u htu hu_lt).1
          (inj_pos_of_natAbs_eq' hop.isCycleDecomp hp (mk_mem_allPositions hj_cs (by omega)) h),
          fun h ↦ (hne u htu hu_lt).2
          (inj_pos_of_natAbs_eq' hop.isCycleDecomp hp (mk_mem_allPositions hk (by omega)) h)⟩
  have hsp_t : ∀ t < s, swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n (c t)])
      τ (b t) (a t) = true := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [hc0]; dsimp only [a, b]; rw [Nat.sub_zero, Nat.sub_zero,
        entryAt_last hop.isCycleDecomp hj_cs, hay]
      exact swapPred_alg2_step_true_aux hτ hε hop hswp hsp
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      obtain ⟨_, _, _, hdiff_t⟩ := hcont (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at hdiff_t
      have hcd_t := (hprops t).1; have hcl_t := (hprops t).2.2.1; have hall_t := (hprops t).2.2.2
      have hpx_nl : IsNonLastPos cs (j, lj - 1 - t) :=
        ⟨mk_mem_allPositions hj_cs (by omega), by dsimp; omega⟩
      have hpy_nl : IsNonLastPos cs (k, r₀ - t) :=
        ⟨mk_mem_allPositions hk (by omega), by dsimp; omega⟩
      have hpx_nl_t : IsNonLastPos (c t) (j, lj - 1 - t) :=
        ⟨hall_t ▸ hpx_nl.1, hcl_t j ▸ hpx_nl.2⟩
      have hpy_nl_t : IsNonLastPos (c t) (k, r₀ - t) :=
        ⟨hall_t ▸ hpy_nl.1, hcl_t k ▸ hpy_nl.2⟩
      have hnx : entryAt (c t) (j, lj - 1 - t + 1) = entryAt cs (j, lj - 1 - t + 1) :=
        hent_unsw t (le_of_lt ht) (j, lj - 1 - t + 1) (mk_mem_allPositions hj_cs (by omega))
          fun u htu _ ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega,
            fun h ↦ by have := (Prod.mk.inj h).1; omega⟩
      have hny : entryAt (c t) (k, r₀ - t + 1) = entryAt cs (k, r₀ - t + 1) :=
        hent_unsw t (le_of_lt ht) (k, r₀ - t + 1) (mk_mem_allPositions hk (by omega))
          fun u htu _ ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega,
            fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
      set π_t := cycleDecompToSignedPerm (n + 1) [concatWithMax n (c t)]
      set σ := cycleDecompToSignedPerm n cs
      have hev_bt : evalSigned π_t (b t) = evalSigned σ (a t) := by
        have h1 := (evalSigned_concatWithMax_at_pos hcd_t hpx_nl_t.1).1 hpx_nl_t
        rw [(hent_sw t ht).1] at h1
        rw [h1, ← (hent_sw t ht).1, evalSigned_entryAt_natAbs hcd_t hpx_nl_t.1,
          nextAtPos_of_isNonLastPos hpx_nl_t, hnx, ← nextAtPos_of_isNonLastPos hpx_nl,
          ← evalSigned_entryAt_natAbs hop.isCycleDecomp hpx_nl.1]
      have hev_at : evalSigned π_t (a t) = evalSigned σ (b t) := by
        have h1 := (evalSigned_concatWithMax_at_pos hcd_t hpy_nl_t.1).1 hpy_nl_t
        rw [(hent_sw t ht).2] at h1
        rw [h1, ← (hent_sw t ht).2, evalSigned_entryAt_natAbs hcd_t hpy_nl_t.1,
          nextAtPos_of_isNonLastPos hpy_nl_t, hny, ← nextAtPos_of_isNonLastPos hpy_nl,
          ← evalSigned_entryAt_natAbs hop.isCycleDecomp hpy_nl.1]
      have hdiff_ab : a t + 1 = b t ∨ b t + 1 = a t := hdiff_t
      have hmin_bds : 1 ≤ min (b t) (a t) ∧ min (b t) (a t) ≤ n - 1 := by
        have := ha_bds t ht; have := hb_bds t ht; omega
      have hnot_pi_sig : min (b t) (a t) ∉ desSymmDiff π σ := fun hmem ↦ by
        have hcontra : ∀ {p₁ : ℕ × ℕ}, IsLastPos cs p₁ →
            (entryAt cs p₁).natAbs = a t ∨ (entryAt cs p₁).natAbs = b t → False := fun hl1 hor ↦ by
          rcases hor with h | h
          · exact not_isLastPos_and_isNonLastPos
              ⟨hl1, inj_pos_of_natAbs_eq' hop.isCycleDecomp hl1.1 hpx_nl.1 h ▸ hpx_nl⟩
          · exact not_isLastPos_and_isNonLastPos
              ⟨hl1, inj_pos_of_natAbs_eq' hop.isCycleDecomp hl1.1 hpy_nl.1 h ▸ hpy_nl⟩
        rcases hop.op_descents _ hmin_bds.1 hmin_bds.2 hmem with
          ⟨p₁, _, _, hl1, ha1, _, _, _, _, _⟩ | ⟨p₁, _, _, hl1, ha1, _, _, _, _, _⟩ <;>
          exact hcontra hl1 (by omega)
      have hne_sig := evalSigned_ne_of_ne' σ (ha_bds t ht).1 (ha_bds t ht).2
        (hb_bds t ht).1 (hb_bds t ht).2 (hab_ne t ht t ht)
      have hmem_pi_t_sig : min (b t) (a t) ∈ desSymmDiff π_t σ := by
        rcases lt_or_gt_of_ne hne_sig with hlt | hlt
        · exact min_mem_desSymmDiff_of_opp_order (by omega) (by omega) (by omega)
            (hev_bt.symm ▸ hev_at.symm ▸ hlt) hlt
        · have h := min_mem_desSymmDiff_of_opp_order (by omega) (by omega) (by omega)
            (hev_bt.symm ▸ hev_at.symm ▸ hlt) hlt
          rwa [min_comm] at h
      rw [swapPred_eq_true_iff]; refine ⟨by omega, hmin_bds, ?_⟩
      exact (mem_desSymmDiff_iff π_t τ _).mpr <|
        ((mem_desSymmDiff_iff π_t σ _).mp hmem_pi_t_sig).trans
          (not_congr ((iff_of_not_mem_desSymmDiff hnot_pi_sig).symm.trans
            (hτ _ hmin_bds.1 hmin_bds.2).symm))
  have hmain : ∀ (rem : ℕ) (t fuel : ℕ), t < s → rem = s - t → rem + 1 ≤ fuel →
      alg2While2 n τ j fuel (c t) (b t) (a t) = cs := by
    intro rem; induction rem with
    | zero => intro t _ ht hrem; omega
    | succ rem ih =>
      intro t fuel ht hrem hfuel
      obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      rw [alg2While2, ite_f (hab_ne t ht t ht).symm, ite_t (hsp_t t ht)]
      have hcd_t := (hprops t).1; have hall_t := (hprops t).2.2.2
      have hpx_t : (j, lj - 1 - t) ∈ allPositions (c t) :=
        hall_t ▸ mk_mem_allPositions hj_cs (by omega)
      have hpy_t : (k, r₀ - t) ∈ allPositions (c t) :=
        hall_t ▸ mk_mem_allPositions hk (by omega)
      have hfp_x : findPos? (c t) (b t) = some (j, lj - 1 - t) :=
        (hent_sw t ht).1 ▸ findPos?_entryAt_of_mem hcd_t hpx_t
      have hfp_y : findPos? (c t) (a t) = some (k, r₀ - t) :=
        (hent_sw t ht).2 ▸ findPos?_entryAt_of_mem hcd_t hpy_t
      dsimp only; rw [hswap_step t ht]
      have hfirst_iff : b t = (cycleHead (c t) j).natAbs ∨ a t = (cycleHead (c t) j).natAbs ↔
          lj - 1 - t = 0 := by
        have hhead_pos : (j, 0) ∈ allPositions (c t) :=
          hall_t ▸ mk_mem_allPositions hj_cs (cycle_len_pos hop.isCycleDecomp hj_cs)
        constructor
        · rintro (h | h)
          · exact (Prod.mk.inj (inj_pos_of_natAbs_eq' hcd_t hpx_t hhead_pos
              ((hent_sw t ht).1.trans h))).2
          · exfalso; have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hcd_t hpy_t hhead_pos
              ((hent_sw t ht).2.trans h))).1; omega
        · intro h0; left; rw [← (hent_sw t ht).1, h0]; rfl
      by_cases ht1 : t + 1 < s
      · obtain ⟨hrj, hrk, _, _⟩ := hcont t ht1
        rw [ite_f (fun h ↦ by have := hfirst_iff.mp h; omega), hfp_x, hfp_y]; dsimp only
        have hprev_x : (prevAtPos (c (t + 1)) (j, lj - 1 - t)).natAbs = b (t + 1) := by
          simp only [prevAtPos, ite_f (Nat.ne_of_gt hrj)]
          change (entryAt (c (t + 1)) (j, lj - 1 - t - 1)).natAbs = b (t + 1)
          rw [show lj - 1 - t - 1 = lj - 1 - (t + 1) by omega]; exact (hent_sw (t + 1) ht1).1
        have hprev_y : (prevAtPos (c (t + 1)) (k, r₀ - t)).natAbs = a (t + 1) := by
          simp only [prevAtPos, ite_f (Nat.ne_of_gt hrk)]
          change (entryAt (c (t + 1)) (k, r₀ - t - 1)).natAbs = a (t + 1)
          rw [show r₀ - t - 1 = r₀ - (t + 1) by omega]; exact (hent_sw (t + 1) ht1).2
        rw [hprev_x, hprev_y]; exact ih (t + 1) fuel' ht1 (by omega) (by omega)
      · have hts : t + 1 = s := by omega
        rw [hts, hcs_eq]
        by_cases h0 : lj - 1 - t = 0
        · rw [ite_t (hfirst_iff.mpr h0)]
        · rw [ite_f (fun h ↦ h0 (hfirst_iff.mp h)), hfp_x, hfp_y]; dsimp only
          obtain ⟨fuel'', rfl⟩ : ∃ f'', fuel' = f'' + 1 := ⟨fuel' - 1, by omega⟩
          rw [alg2While2]; dsimp only
          set ax' := (prevAtPos cs (j, lj - 1 - t)).natAbs
          set ay' := (prevAtPos cs (k, r₀ - t)).natAbs
          by_cases heq : ax' = ay'; · rw [ite_t heq]
          rw [ite_f heq]
          have hsp_end : swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs])
              τ ax' ay' = false :=
            alg2While2_stop_pred_false hτ hop hcan hj_cs hk hjk
              (by omega) (by omega) h0
          rw [hsp_end]; rfl
  have h0 := hmain s 0 n hs1 (Nat.sub_zero s).symm (by omega)
  rw [hc0] at h0; dsimp only [a, b] at h0
  rwa [Nat.sub_zero, Nat.sub_zero, entryAt_last hop.isCycleDecomp hj_cs, hay] at h0

/-- Algorithm 2's inner `while` loop `alg2While2` exactly reverses `alg1While2`. -/
theorem alg2While2_reverses_alg1While2 {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j < (alg1InitCycles n π).length)
    {cs : List (List ℤ)} (hcs : cs ∈ (alg1IterStates n π j (alg1StartOfFor n π j)).dropLast) :
    let cs₀ := alg1StartOfFor n π j
    let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
    let z := cycleLast cs j
    let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    alg2While2 n (phi n π) j n cs' (z + ε).natAbs z.natAbs = cs := by
  have hsp := mem_dropLast_alg1IterStates_swapPred hcs
  obtain ⟨⟨_, hop, _⟩, hswp_fn⟩ :=
    orderProperties_and_swapProperties_alg1IterStates hπ hj (List.mem_of_mem_dropLast hcs)
  exact alg2While2_reverses_alg1While2_aux (fun _ h1 h2 ↦ mem_descentSet_phi_iff hπ h1 h2)
    (alg1ChooseEps_eq_neg_one_or_one ..) hop (hswp_fn hsp)
    (isCanonicalCycleDecomp_mem_alg1IterStates hπ hj (List.mem_of_mem_dropLast hcs)) hsp

private lemma alg2While1_reverses_alg1While1_aux {n j : ℕ} {π : SignedPerm (n + 1)}
    {τ : SignedPerm n} {ε : ℤ} (hτ : ∀ d, 1 ≤ d → d ≤ n - 1 →
      (d ∈ descentSet τ ↔ d ∈ descentSet π)) (hε : ε = -1 ∨ ε = 1)
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j < (alg1InitCycles n π).length)
    (hε_eq : ε = alg1ChooseEps n π (alg1StartOfFor n π j) (cycleLast (alg1StartOfFor n π j) j)) :
    ∀ (fuel : ℕ) (c : List (List ℤ)) (fuel2 : ℕ),
      (∀ x ∈ (alg1While1Steps n π j ε fuel c).map Prod.fst,
        x ∈ (alg1IterStates n π j (alg1StartOfFor n π j)).dropLast) →
      ((alg1While1Steps n π j ε fuel c).map Prod.fst).length ≤ fuel2 →
      alg2While1 n τ j (-ε) fuel2 (alg1While1 n π j ε fuel c) =
        alg2While1 n τ j (-ε)
          (fuel2 - ((alg1While1Steps n π j ε fuel c).map Prod.fst).length) c := by
  intro fuel; induction fuel with
  | zero => intro c fuel2 _ _; simp [alg1While1, alg1While1Steps]
  | succ fuel ih =>
    intro c fuel2 hsub hfuel2
    rw [alg1While1Steps] at hsub hfuel2 ⊢; rw [alg1While1]
    dsimp only at hsub hfuel2 ⊢; split_ifs at hsub hfuel2 ⊢ with hsp
    · set z := cycleLast c j
      set c1 := (alg1While2WithPairs n π j n c z.natAbs (z + ε).natAbs).1
      rw [List.map_cons] at hsub hfuel2 ⊢; rw [List.length_cons] at hfuel2 ⊢
      have hc_drop : c ∈ (alg1IterStates n π j (alg1StartOfFor n π j)).dropLast :=
        hsub c List.mem_cons_self
      change alg2While1 n τ j (-ε) fuel2 (alg1While1 n π j ε fuel c1) = _
      rw [ih c1 fuel2 (fun x hx ↦ hsub x (List.mem_cons_of_mem c hx)) (by omega)]
      set L := ((alg1While1Steps n π j ε fuel c1).map Prod.fst).length
      rw [show fuel2 - L = (fuel2 - (L + 1)) + 1 by omega, alg2While1]; dsimp only
      obtain ⟨⟨_, hop, _⟩, hswp_fn⟩ :=
        orderProperties_and_swapProperties_alg1IterStates hπ hj (List.mem_of_mem_dropLast hc_drop)
      have hswp : SwapProperties n π j c ε := hε_eq ▸ hswp_fn (hε_eq ▸ hsp)
      have hcan :=
        isCanonicalCycleDecomp_mem_alg1IterStates hπ hj (List.mem_of_mem_dropLast hc_drop)
      have hz1 : cycleLast c1 j = z + ε := cycleLast_alg1While2_eq_add_eps hop hε hsp
      have hback : z + ε + -ε = z := by omega
      have htr : swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n c1]) τ
          (z + ε).natAbs z.natAbs = true := swapPred_alg2_step_true_aux hτ hε hop hswp hsp
      have hrev : alg2While2 n τ j n c1 (z + ε).natAbs z.natAbs = c :=
        alg2While2_reverses_alg1While2_aux hτ hε hop hswp hcan hsp
      rw [hz1, hback, ite_t htr, hrev]
    · simp

private lemma alg1While1Steps_len_and_last {n j : ℕ} {π : SignedPerm (n + 1)} {ε : ℤ}
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j < (alg1InitCycles n π).length)
    (hε : ε = -1 ∨ ε = 1) :
    ∀ (fuel : ℕ) (c : List (List ℤ)),
      (∀ x ∈ (alg1While1Steps n π j ε fuel c).map Prod.fst,
        x ∈ (alg1IterStates n π j (alg1StartOfFor n π j)).dropLast) →
      (∀ hne : (alg1While1Steps n π j ε fuel c).map Prod.fst ≠ [],
        let c_last := ((alg1While1Steps n π j ε fuel c).map Prod.fst).getLast hne
        alg1While1 n π j ε fuel c =
          alg1While2 n π j n c_last (cycleLast c_last j).natAbs
            (cycleLast c_last j + ε).natAbs) ∧
      ((alg1While1Steps n π j ε fuel c).map Prod.fst).length ≤
        whileFuelPot n (cycleLast c j) ε := by
  intro fuel; induction fuel with
  | zero => intro c _; exact ⟨fun h ↦ absurd rfl h, by simp [alg1While1Steps]⟩
  | succ fuel ih =>
    intro c hsub; set z := cycleLast c j
    rw [alg1While1Steps] at hsub ⊢; rw [alg1While1]
    dsimp only at hsub ⊢; split_ifs at hsub ⊢ with hsp
    · set c1 := (alg1While2WithPairs n π j n c z.natAbs (z + ε).natAbs).1
      simp only [List.map_cons] at hsub ⊢
      have hc_drop : c ∈ (alg1IterStates n π j (alg1StartOfFor n π j)).dropLast :=
        hsub c List.mem_cons_self
      obtain ⟨⟨_, hop, _⟩, _⟩ :=
        orderProperties_and_swapProperties_alg1IterStates hπ hj (List.mem_of_mem_dropLast hc_drop)
      have hz_bds := cycleLast_natAbs_bds hop.isCycleDecomp (hop.length_eq ▸ hj)
      have hpot : whileFuelPot n (z + ε) ε + 1 = whileFuelPot n z ε :=
        (whileFuelPot_step_of_swapPred hε hz_bds.1 hz_bds.2 hsp).2.2.1
      have hz1 : cycleLast c1 j = z + ε := cycleLast_alg1While2_eq_add_eps hop hε hsp
      obtain ⟨hlast1, hlen1⟩ := ih c1 fun x hx ↦ hsub x (List.mem_cons_of_mem c hx)
      refine ⟨fun _ ↦ ?_, by rw [List.length_cons]; rw [hz1] at hlen1; omega⟩
      by_cases htl : (alg1While1Steps n π j ε fuel c1).map Prod.fst = []
      · simp only [htl, List.getLast_singleton]
        change alg1While1 n π j ε fuel c1 = c1
        cases fuel with
        | zero => rfl
        | succ f' =>
          rw [alg1While1Steps] at htl; rw [alg1While1]; dsimp only at htl ⊢
          split_ifs at htl ⊢; · simp at htl
          · rfl
      · rw [List.getLast_cons htl]; exact hlast1 htl
    · exact ⟨fun h ↦ absurd (by simp) h, by simp⟩

/-- Each `for`-loop iteration `j` of Algorithm 2 reverses iteration `j` of Algorithm 1. -/
theorem alg2ForStep_reverses_alg1ForStep {n j : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (hj : j + 1 < (alg1InitCycles n π).length) :
    alg2ForStep n (phi n π) j (alg1StartOfFor n π (j + 1)) = alg1StartOfFor n π j := by
  have hτ : ∀ d, 1 ≤ d → d ≤ n - 1 → (d ∈ descentSet (phi n π) ↔ d ∈ descentSet π) :=
    fun _ h1 h2 ↦ mem_descentSet_phi_iff hπ h1 h2
  have hj_lt : j < (alg1InitCycles n π).length := by omega
  set cs₀ := alg1StartOfFor n π j; set σ₀ := cycleDecompToSignedPerm n cs₀
  set z₀ := cycleLast cs₀ j
  rw [alg1StartOfFor_succ]; change alg2ForStep n (phi n π) j (alg1ForStep n π j cs₀) = cs₀
  dsimp only [alg1ForStep]
  by_cases hor : (swapPred n π σ₀ z₀.natAbs (z₀ - 1).natAbs ||
      swapPred n π σ₀ z₀.natAbs (z₀ + 1).natAbs) = true
  · change alg2ForStep n (phi n π) j (if (swapPred n π σ₀ z₀.natAbs (z₀ - 1).natAbs ||
        swapPred n π σ₀ z₀.natAbs (z₀ + 1).natAbs) = true then
      alg1While1 n π j (alg1ChooseEps n π cs₀ z₀) n cs₀ else cs₀) = cs₀
    rw [ite_t hor]
    set ε := alg1ChooseEps n π cs₀ z₀
    set cs_fin := alg1While1 n π j ε n cs₀
    set π_fin := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs_fin]
    have hε : ε = -1 ∨ ε = 1 := alg1ChooseEps_eq_neg_one_or_one n π cs₀ z₀
    have hsp₀ : swapPred n π σ₀ z₀.natAbs (z₀ + ε).natAbs = true := alg1ChooseEps_true_of_or hor
    have hdrop_eq : (alg1IterStates n π j cs₀).dropLast =
        (alg1While1Steps n π j ε n cs₀).map Prod.fst := by
      dsimp only [alg1IterStates]; rw [ite_t hor,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil]
    have hsteps_ne : (alg1While1Steps n π j ε n cs₀).map Prod.fst ≠ [] := by
      cases n with
      | zero => simp only [swapPred_eq_true_iff] at hsp₀; omega
      | succ n' => rw [alg1While1Steps]; dsimp only; rw [ite_t hsp₀]; simp
    obtain ⟨hlast_eq, hlen_le⟩ := alg1While1Steps_len_and_last hπ hj_lt hε n cs₀
      (fun x hx ↦ hdrop_eq ▸ hx)
    obtain ⟨sw₀, hop₀, hunc₀, hfb₀⟩ := alg1StartOfFor_invariant hπ (Nat.le_of_lt hj_lt)
    have hz₀_bds := cycleLast_natAbs_bds hop₀.isCycleDecomp (hop₀.length_eq ▸ hj_lt)
    have hlen_lt : ((alg1While1Steps n π j ε n cs₀).map Prod.fst).length < n :=
      lt_of_le_of_lt hlen_le (whileFuelPot_step_of_swapPred hε hz₀_bds.1 hz₀_bds.2 hsp₀).2.2.2
    set c_last := ((alg1While1Steps n π j ε n cs₀).map Prod.fst).getLast hsteps_ne
    have hcl_drop : c_last ∈ (alg1IterStates n π j cs₀).dropLast :=
      hdrop_eq ▸ List.getLast_mem hsteps_ne
    have hfin_step : cs_fin = (alg1While2WithPairs n π j n c_last
        (cycleLast c_last j).natAbs (cycleLast c_last j + ε).natAbs).1 := hlast_eq hsteps_ne
    obtain ⟨⟨_, hop_l, _⟩, hswp_l_fn⟩ :=
      orderProperties_and_swapProperties_alg1IterStates hπ hj_lt (List.mem_of_mem_dropLast hcl_drop)
    have hsp_l : swapPred n π (cycleDecompToSignedPerm n c_last)
        (cycleLast c_last j).natAbs (cycleLast c_last j + ε).natAbs = true :=
      mem_dropLast_alg1IterStates_swapPred hcl_drop
    have hswp_l : SwapProperties n π j c_last ε := hswp_l_fn hsp_l
    set zl := cycleLast c_last j
    have hz_fin : cycleLast cs_fin j = zl + ε :=
      hfin_step ▸ cycleLast_alg1While2_eq_add_eps hop_l hε hsp_l
    have halg2_neg : swapPred n π_fin (phi n π) (zl + ε).natAbs zl.natAbs = true := by
      have h := swapPred_alg2_step_true_aux hτ hε hop_l hswp_l hsp_l
      dsimp only [alg1While2] at h; rwa [← hfin_step] at h
    have hterm_fin : swapPred n π (cycleDecompToSignedPerm n cs_fin)
        (zl + ε).natAbs (zl + 2 * ε).natAbs = false := by
      have ht := (alg1While1_terminates hπ (hop₀.length_eq ▸ hj_lt) hop₀ hunc₀ hfb₀).2.1
      change swapPred n π (cycleDecompToSignedPerm n cs_fin)
        (cycleLast cs_fin j).natAbs (cycleLast cs_fin j + ε).natAbs = false at ht
      rwa [hz_fin, show zl + ε + ε = zl + 2 * ε by omega] at ht
    have hcan_fin : IsCanonicalCycleDecomp n cs_fin :=
      hfin_step ▸ isCanonicalCycleDecomp_mem_alg1IterStates hπ hj_lt
        (alg1While2_mem_alg1IterStates_of_mem_dropLast hcl_drop)
    have htb_step : swapPred n π_fin (phi n π) (zl + ε).natAbs (zl + 2 * ε).natAbs = true →
        evalSigned π_fin zl.natAbs < evalSigned π_fin (zl + 2 * ε).natAbs := fun htr ↦ by
      have h := evalSigned_alg2_tiebreak_aux hτ hε hop_l hswp_l hsp_l
        (hfin_step ▸ hcan_fin) (hfin_step ▸ hterm_fin) (hfin_step ▸ htr)
      dsimp only at h; rwa [← hfin_step] at h
    have hchoose : alg2ChooseEps n (phi n π) cs_fin (cycleLast cs_fin j) = -ε ∧
        (swapPred n π_fin (phi n π) (cycleLast cs_fin j).natAbs (cycleLast cs_fin j - 1).natAbs ||
         swapPred n π_fin (phi n π) (cycleLast cs_fin j).natAbs (cycleLast cs_fin j + 1).natAbs) =
        true := by
      dsimp only [alg2ChooseEps]; change (if _ then _ else _) = -ε ∧ _
      rw [hz_fin]
      rcases hε with hε_eq | hε_eq
      · rw [hε_eq] at halg2_neg htb_step ⊢
        rw [show zl + (-1 : ℤ) + 1 = zl by omega,
          show zl + (-1 : ℤ) - 1 = zl + 2 * (-1 : ℤ) by omega, halg2_neg]
        refine ⟨?_, by simp⟩
        by_cases hother : swapPred n π_fin (phi n π) (zl + (-1 : ℤ)).natAbs
            (zl + 2 * (-1 : ℤ)).natAbs = true
        · rw [hother, Bool.and_self, ite_t rfl, ite_t (htb_step hother)]; rfl
        · rw [Bool.eq_false_iff.mpr hother, Bool.false_and, ite_f Bool.false_ne_true, ite_t rfl]
          rfl
      · rw [hε_eq] at halg2_neg htb_step ⊢
        rw [show zl + (1 : ℤ) - 1 = zl by omega,
          show zl + (1 : ℤ) + 1 = zl + 2 * (1 : ℤ) by omega, halg2_neg]
        refine ⟨?_, by simp⟩
        by_cases hother : swapPred n π_fin (phi n π) (zl + (1 : ℤ)).natAbs
            (zl + 2 * (1 : ℤ)).natAbs = true
        · rw [hother, Bool.and_self, ite_t rfl, ite_f (not_lt.mpr (le_of_lt (htb_step hother)))]
        · rw [Bool.eq_false_iff.mpr hother, Bool.and_false, ite_f Bool.false_ne_true,
            ite_f Bool.false_ne_true]
    dsimp only [alg2ForStep]; rw [ite_t hchoose.2, hchoose.1]
    rw [alg2While1_reverses_alg1While1_aux hτ hε hπ hj_lt rfl n cs₀ n
      (fun x hx ↦ hdrop_eq ▸ hx) (le_of_lt hlen_lt)]
    set rem := n - ((alg1While1Steps n π j ε n cs₀).map Prod.fst).length
    obtain ⟨r', hr'⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
    rw [hr', alg2While1]; dsimp only
    have hstop : swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs₀])
        (phi n π) z₀.natAbs (z₀ + -ε).natAbs = false := by
      by_cases hspm : swapPred n π σ₀ z₀.natAbs (z₀ - ε).natAbs = false
      · exact swapPred_concat_false_aux hπ hτ hop₀ hunc₀ hfb₀
          (isCanonicalCycleDecomp_alg1StartOfFor hπ (Nat.le_of_lt hj_lt))
          (hop₀.length_eq ▸ hj_lt) (by simpa [sub_eq_add_neg] using hspm)
      · have hspm_t : swapPred n π σ₀ z₀.natAbs (z₀ - ε).natAbs = true :=
          Bool.eq_true_of_not_eq_false hspm
        rw [show z₀ + -ε = z₀ - ε by omega]
        have hlt_sig : evalSigned σ₀ (z₀ - ε).natAbs < evalSigned σ₀ (z₀ + ε).natAbs := by
          rcases hε with hε_eq | hε_eq
          · have hpm' : swapPred n π σ₀ z₀.natAbs (z₀ - 1).natAbs = true := by
              rw [show z₀ - 1 = z₀ + ε by omega]; exact hsp₀
            have hpp' : swapPred n π σ₀ z₀.natAbs (z₀ + 1).natAbs = true := by
              rw [show z₀ + 1 = z₀ - ε by omega]; exact hspm_t
            have h := evalSigned_zme_lt_zpe_of_forBoundaryInv hπ hop₀ hunc₀ hfb₀ hpm' hpp'
            change evalSigned σ₀ (z₀ - ε).natAbs < evalSigned σ₀ (z₀ + ε).natAbs at h; exact h
          · have hpm' : swapPred n π σ₀ z₀.natAbs (z₀ - 1).natAbs = true := by
              rw [show z₀ - 1 = z₀ - ε by omega]; exact hspm_t
            have hpp' : swapPred n π σ₀ z₀.natAbs (z₀ + 1).natAbs = true := by
              rw [show z₀ + 1 = z₀ + ε by omega]; exact hsp₀
            exact evalSigned_zme_lt_zpe_of_forBoundaryInv hπ hop₀ hunc₀ hfb₀ hpm' hpp'
        obtain ⟨_, _, _, k₁, r₁, _, _, _, hnl₁, hay₁, _, _, _, hs1₁, _, _, hpairs₁, _, _, _, _⟩ :=
          alg1While2WithPairs_chain hop₀ hsp₀ (cycle_len_le hop₀.isCycleDecomp j)
        obtain ⟨_, _, _, k₂, r₂, _, _, _, hnl₂, hay₂, hpi_lt₂, _, _, _, _, _, _, _, _, _, _⟩ :=
          alg1While2WithPairs_chain hop₀ hspm_t (cycle_len_le hop₀.isCycleDecomp j)
        have hswp₀ : SwapProperties n π j cs₀ ε :=
          (orderProperties_and_swapProperties_alg1IterStates hπ hj_lt
            (head_alg1IterStates n π j cs₀ ▸ List.head_mem _)).2 hsp₀
        have hj1_cs₀ : j + 1 < cs₀.length := hop₀.length_eq ▸ hj
        have hsig_lt_head : evalSigned σ₀ (z₀ + ε).natAbs < cycleHead cs₀ (j + 1) := by
          by_contra hge; push Not at hge
          have hnot_sw := (hswp₀.sp_large (k₁, r₁) hnl₁.1 hj1_cs₀ (hay₁.symm ▸ hge)).2
          apply hnot_sw; rw [hay₁, hpairs₁, List.mem_flatMap]
          exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hs1₁), by simp [hay₁]⟩
        set π₀ := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs₀]
        have hlast_j0 := isLastPos_last hop₀.isCycleDecomp (hop₀.length_eq ▸ hj_lt)
        have hpi0_z : evalSigned π₀ z₀.natAbs = cycleHead cs₀ (j + 1) := by
          have h := (evalSigned_concatWithMax_at_pos hop₀.isCycleDecomp hlast_j0.1).2 hlast_j0
          rw [entryAt_last hop₀.isCycleDecomp (hop₀.length_eq ▸ hj_lt), ite_t hj1_cs₀] at h; exact h
        have hpi0_zme : evalSigned π₀ (z₀ - ε).natAbs = evalSigned σ₀ (z₀ - ε).natAbs := by
          have h := (evalSigned_concatWithMax_at_pos hop₀.isCycleDecomp hnl₂.1).1 hnl₂
          rwa [hay₂] at h
        obtain ⟨hdiff_m, hbds_m, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hspm_t
        have hay₂_bds := hay₂ ▸ entryAt_natAbs_bds hop₀.isCycleDecomp hnl₂.1
        have hmin_lt_n : min (z₀ - ε).natAbs z₀.natAbs < n := by
          rw [min_comm]; have := hbds_m.1; have := hbds_m.2; omega
        have hphi_lt : evalSigned (phi n π) (z₀ - ε).natAbs < evalSigned (phi n π) z₀.natAbs :=
          (evalSigned_lt_iff_of_descentSet_iff (by omega) hmin_lt_n (by omega)
            hay₂_bds.1 hz₀_bds.1 (by rw [min_comm]; exact hτ _ hbds_m.1 hbds_m.2)).mpr hpi_lt₂
        have hpi0_lt : evalSigned π₀ (z₀ - ε).natAbs < evalSigned π₀ z₀.natAbs := by
          rw [hpi0_zme, hpi0_z]; omega
        refine Bool.eq_false_iff.mpr fun htr ↦ ?_
        have hm := ((swapPred_eq_true_iff _ _ _ _ _).mp htr).2.2
        have hnot := min_not_mem_desSymmDiff_of_same_order (by omega) (by omega) hmin_lt_n
          hpi0_lt hphi_lt
        rw [min_comm] at hnot; exact hnot hm
    change (if swapPred n (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs₀])
        (phi n π) z₀.natAbs (z₀ + -ε).natAbs = true then _ else cs₀) = cs₀
    rw [hstop]; rfl
  · change alg2ForStep n (phi n π) j (if (swapPred n π σ₀ z₀.natAbs (z₀ - 1).natAbs ||
        swapPred n π σ₀ z₀.natAbs (z₀ + 1).natAbs) = true then
      alg1While1 n π j (alg1ChooseEps n π cs₀ z₀) n cs₀ else cs₀) = cs₀
    rw [ite_f hor]
    obtain ⟨hpm_f, hpp_f⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hor)
    have h1 := swapPred_concat_false_of_alg1_false hπ hj_lt (Or.inl rfl)
      (by simpa [sub_eq_add_neg] using hpm_f)
    have h2 := swapPred_concat_false_of_alg1_false hπ hj_lt (Or.inr rfl) hpp_f
    dsimp only [alg2ForStep]
    rw [show cycleLast cs₀ j - 1 = cycleLast cs₀ j + (-1 : ℤ) by omega, h1, h2]; rfl

private lemma foldl_alg2ForStep_reverses {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) : ∀ k ≤ (alg1InitCycles n π).length - 1,
    ((List.range k).reverse).foldl (fun cs j ↦ alg2ForStep n (phi n π) j cs)
      (alg1StartOfFor n π k) = alg1StartOfFor n π 0 := by
  intro k; induction k with
  | zero => intro _; rw [List.range_zero, List.reverse_nil, List.foldl_nil]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, alg2ForStep_reverses_alg1ForStep hπ (by omega), ih (by omega)]

/-- Left inverse identity $\psi(\phi(\pi)) = \pi$ (`\label{thm:inverses_no_n}`,
`main.tex:965-982`). -/
theorem psi_phi_eq {n : ℕ} {π : SignedPerm (n + 1)} (hπ : π ∈ cyclicSignedPermsPos n) :
    psi n (phi n π) = π := by
  have halg2 : alg2Cycles n (phi n π) = alg1InitCycles n π := by
    rw [alg2Cycles]
    set m := (alg1InitCycles n π).length
    have hstart := (canonicalCycleDecomp_phi hπ).1
    have hlen : (alg1StartOfFor n π (m - 1)).length = m :=
      (orderProperties_alg1StartOfFor hπ (Nat.sub_le m 1)).1.length_eq
    rw [hstart, hlen, foldl_alg2ForStep_reverses hπ (m - 1) le_rfl]
    simp [alg1StartOfFor]
  rw [psi, halg2, (isCanonicalCycleDecomp_alg1InitCycles hπ).2,
    cycleDecompToSignedPerm_singleCycleWithLastMax hπ]

private theorem phi_bijective_on_pos (n : ℕ) :
    Function.Bijective (fun p : {π : SignedPerm (n + 1) // π ∈ cyclicSignedPermsPos n} ↦
      phi n p.1) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ Subtype.ext ?_, ?_⟩
  · have := congrArg (psi n) h; rwa [psi_phi_eq a.2, psi_phi_eq b.2] at this
  · rw [Fintype.card_coe, card_cyclicSignedPermsPos, SignedPerm.card_eq]

/-- Algorithm 2 produces elements of $\mathfrak{C}_{B, n + 1}^+$. -/
theorem psi_mem_cyclicSignedPermsPos (n : ℕ) (σ : SignedPerm n) :
    psi n σ ∈ cyclicSignedPermsPos n := by
  obtain ⟨⟨π, hπ⟩, rfl⟩ := (phi_bijective_on_pos n).2 σ; rwa [psi_phi_eq hπ]

/-- Right inverse identity $\phi(\psi(\sigma)) = \sigma$ (`\label{thm:inverses_no_n}`). -/
theorem phi_psi_eq (n : ℕ) (σ : SignedPerm n) : phi n (psi n σ) = σ := by
  obtain ⟨⟨π, hπ⟩, rfl⟩ := (phi_bijective_on_pos n).2 σ; rw [psi_phi_eq hπ]

/-- Algorithm 2 preserves `negStat`: `negStat (psi n σ) = negStat σ`. -/
theorem negStat_psi_eq (n : ℕ) (σ : SignedPerm n) : negStat (psi n σ) = negStat σ := by
  obtain ⟨⟨π, hπ⟩, rfl⟩ := (phi_bijective_on_pos n).2 σ; rw [psi_phi_eq hπ, negStat_phi_eq hπ]

/-- Explicit bijection $\phi : \mathfrak{C}_{B, n + 1}^+ \simeq B_n$ with inverse $\psi$
(`\label{thm:inverses_no_n}`). -/
def phiEquiv (n : ℕ) : {π : SignedPerm (n + 1) // π ∈ cyclicSignedPermsPos n} ≃ SignedPerm n where
  toFun π := phi n π.1
  invFun σ := ⟨psi n σ, psi_mem_cyclicSignedPermsPos n σ⟩
  left_inv π := Subtype.ext (psi_phi_eq π.2)
  right_inv σ := phi_psi_eq n σ

end ReverseAlgorithmAndPhiPsiInverses

end Papers.arxiv_2508_02432
