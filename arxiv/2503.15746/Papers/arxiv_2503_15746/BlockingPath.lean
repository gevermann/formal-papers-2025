module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15746.SafeBlocks

/-!
# Polluted Modified Bootstrap Percolation: Valid Block Paths and Blocking Walls

This module defines the Section 2 blocking-path geometry (`main.tex:481-502`) and builds the
`IsBlockingWall` and finite `IsBlockingWallSeg` structures from safe-block paths:
- Valid bi-infinite block paths (`IsValidBlockPath`), turn indices (`IsTurnIndex`), and the
  canonical turn-index enumeration `turnIndexSeq`.
- Sets `aboveBlocking` ($A$) and `blockingStructure`.
- Abstract bi-infinite and finite blocking walls (`IsBlockingWall`, `IsBlockingWallSeg`),
  together with `exists_isBlockingWall_of_isValidBlockPath` and
  `exists_isBlockingWallSeg_of_validPath`.
-/

public section

namespace Papers.arxiv_2503_15746

/-! ### Valid block paths, turn indices, and blocking-region geometry (`main.tex:481-492`) -/

/-- Valid bi-infinite block path (`main.tex:483-490`): each step is `(1, 0)` or `(0, 1)`, and no
three consecutive steps occur in the same direction. -/
def IsValidBlockPath (z : ℤ → ℤ × ℤ) : Prop :=
  (∀ i : ℤ, z (i + 1) - z i = (1, 0) ∨ z (i + 1) - z i = (0, 1)) ∧
  ∀ i : ℤ, ¬ (z (i + 1) - z i = z (i + 2) - z (i + 1) ∧
    z (i + 2) - z (i + 1) = z (i + 3) - z (i + 2))

lemma isValidBlockPath_def (z : ℤ → ℤ × ℤ) :
    IsValidBlockPath z ↔
      (∀ i : ℤ, z (i + 1) - z i = (1, 0) ∨ z (i + 1) - z i = (0, 1)) ∧
      ∀ i : ℤ, ¬ (z (i + 1) - z i = z (i + 2) - z (i + 1) ∧
        z (i + 2) - z (i + 1) = z (i + 3) - z (i + 2)) := by rfl

/-- A path index `i` is a turn index if `z (i + 1) - z i = (0, 1)` and
`z i - z (i - 1) = (1, 0)` (last box of a horizontal segment, `main.tex:491`). -/
def IsTurnIndex (z : ℤ → ℤ × ℤ) (i : ℤ) : Prop :=
  z i - z (i - 1) = (1, 0) ∧ z (i + 1) - z i = (0, 1)

lemma isTurnIndex_def (z : ℤ → ℤ × ℤ) (i : ℤ) :
    IsTurnIndex z i ↔ z i - z (i - 1) = (1, 0) ∧ z (i + 1) - z i = (0, 1) := by rfl

private lemma isValidBlockPath_step_of_two {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) {k : ℤ}
    {d₁ d₂ : ℤ × ℤ} (hd : d₁ ≠ d₂) (hd₁ : d₁ = (1, 0) ∨ d₁ = (0, 1))
    (hd₂ : d₂ = (1, 0) ∨ d₂ = (0, 1))
    (h1 : z (k + 1) - z k = d₁) (h2 : z (k + 2) - z (k + 1) = d₁) :
    z (k + 3) - z (k + 2) = d₂ := by
  have h3 := hz.1 (k + 2)
  rw [show k + 2 + 1 = k + 3 by omega] at h3
  rcases h3 with h | h
  · rcases hd₁ with rfl | rfl
    · exfalso; exact hz.2 k ⟨h1.trans h2.symm, h2.trans h.symm⟩
    · rcases hd₂ with rfl | rfl
      · exact h
      · exact absurd rfl hd
  · rcases hd₁ with rfl | rfl
    · rcases hd₂ with rfl | rfl
      · exact absurd rfl hd
      · exact h
    · exfalso; exact hz.2 k ⟨h1.trans h2.symm, h2.trans h.symm⟩

private lemma isValidBlockPath_exists_turn_between {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z)
    (i : ℤ) : ∃ j : ℤ, i ≤ j ∧ j ≤ i + 4 ∧ IsTurnIndex z j := by
  have step (k : ℤ) : z (k + 1) - z k = (1, 0) ∨ z (k + 1) - z k = (0, 1) := hz.1 k
  have turn (a : ℤ) (h1 : z (a + 1) - z a = (1, 0)) (h2 : z (a + 2) - z (a + 1) = (0, 1)) :
      IsTurnIndex z (a + 1) :=
    ⟨by rwa [show a + 1 - 1 = a by omega], by rwa [show a + 1 + 1 = a + 2 by omega]⟩
  have hn1 (k : ℤ) : z (k + 2) - z (k + 1) = (1, 0) ∨ z (k + 2) - z (k + 1) = (0, 1) := by
    simpa [add_assoc] using step (k + 1)
  have hn2 (k : ℤ) : z (k + 3) - z (k + 2) = (1, 0) ∨ z (k + 3) - z (k + 2) = (0, 1) := by
    simpa [add_assoc] using step (k + 2)
  have hn3 (k : ℤ) : z (k + 4) - z (k + 3) = (1, 0) ∨ z (k + 4) - z (k + 3) = (0, 1) := by
    simpa [add_assoc] using step (k + 3)
  rcases step i with h0 | h0
  · rcases hn1 i with h1 | h1
    · have h2 := isValidBlockPath_step_of_two hz (by decide) (Or.inl rfl) (Or.inr rfl) h0 h1
      refine ⟨i + 2, by omega, by omega, ?_⟩
      have ht := turn (i + 1) (by simpa [add_assoc] using h1) (by simpa [add_assoc] using h2)
      rwa [show i + 1 + 1 = i + 2 by omega] at ht
    · exact ⟨i + 1, by omega, by omega, turn i h0 h1⟩
  · rcases hn1 i with h1 | h1
    · rcases hn2 i with h2 | h2
      · have h3 := isValidBlockPath_step_of_two hz (k := i + 1) (by decide) (Or.inl rfl)
          (Or.inr rfl) (by simpa [add_assoc] using h1) (by simpa [add_assoc] using h2)
        refine ⟨i + 3, by omega, by omega, ?_⟩
        simpa [add_assoc] using
          turn (i + 2) (by simpa [add_assoc] using h2) (by simpa [add_assoc] using h3)
      · refine ⟨i + 2, by omega, by omega, ?_⟩
        simpa [add_assoc] using
          turn (i + 1) (by simpa [add_assoc] using h1) (by simpa [add_assoc] using h2)
    · have h2 := isValidBlockPath_step_of_two hz (by decide) (Or.inr rfl) (Or.inl rfl) h0 h1
      rcases hn3 i with h3 | h3
      · have h4 := isValidBlockPath_step_of_two hz (k := i + 2) (by decide) (Or.inl rfl)
          (Or.inr rfl) (by simpa [add_assoc] using h2) (by simpa [add_assoc] using h3)
        refine ⟨i + 4, by omega, by omega, ?_⟩
        simpa [add_assoc] using
          turn (i + 3) (by simpa [add_assoc] using h3) (by simpa [add_assoc] using h4)
      · refine ⟨i + 3, by omega, by omega, ?_⟩
        simpa [add_assoc] using
          turn (i + 2) (by simpa [add_assoc] using h2) (by simpa [add_assoc] using h3)

private noncomputable def nextTurnSet (z : ℤ → ℤ × ℤ) (i : ℤ) : Finset ℤ := by
  classical exact (Finset.Icc (i + 1) (i + 5)).filter fun j ↦ IsTurnIndex z j

private lemma nextTurnSet_nonempty {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) (i : ℤ) :
    (nextTurnSet z i).Nonempty := by
  classical
  obtain ⟨j, hj1, _, hjt⟩ := isValidBlockPath_exists_turn_between hz (i + 1)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hjt⟩⟩

/-- The smallest turn index strictly greater than `i` along a valid block path `z`. -/
noncomputable def nextTurn (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) (i : ℤ) : ℤ :=
  (nextTurnSet z i).min' (nextTurnSet_nonempty hz i)

lemma nextTurn_spec {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) (i : ℤ) :
    i < nextTurn z hz i ∧ nextTurn z hz i ≤ i + 5 ∧ IsTurnIndex z (nextTurn z hz i) ∧
      ∀ j, i < j → j < nextTurn z hz i → ¬ IsTurnIndex z j := by
  classical
  change i < (nextTurnSet z i).min' (nextTurnSet_nonempty hz i) ∧
    (nextTurnSet z i).min' (nextTurnSet_nonempty hz i) ≤ i + 5 ∧
    IsTurnIndex z ((nextTurnSet z i).min' (nextTurnSet_nonempty hz i)) ∧
    ∀ j, i < j → j < (nextTurnSet z i).min' (nextTurnSet_nonempty hz i) → ¬ IsTurnIndex z j
  have hmem := Finset.mem_filter.mp (Finset.min'_mem (nextTurnSet z i) (nextTurnSet_nonempty hz i))
  have hIcc := Finset.mem_Icc.mp hmem.1
  refine ⟨by omega, hIcc.2, hmem.2, fun j hj1 hj2 hjt ↦ ?_⟩
  have hle : (nextTurnSet z i).min' (nextTurnSet_nonempty hz i) ≤ j :=
    Finset.min'_le (nextTurnSet z i) j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hjt⟩)
  omega

private noncomputable def prevTurnSet (z : ℤ → ℤ × ℤ) (i : ℤ) : Finset ℤ := by
  classical exact (Finset.Icc (i - 5) (i - 1)).filter fun j ↦ IsTurnIndex z j

private lemma prevTurnSet_nonempty {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) (i : ℤ) :
    (prevTurnSet z i).Nonempty := by
  classical
  obtain ⟨j, hj1, _, hjt⟩ := isValidBlockPath_exists_turn_between hz (i - 5)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hjt⟩⟩

private noncomputable def prevTurn (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) (i : ℤ) : ℤ :=
  (prevTurnSet z i).max' (prevTurnSet_nonempty hz i)

private lemma prevTurn_spec {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) (i : ℤ) :
    prevTurn z hz i < i ∧ i - 5 ≤ prevTurn z hz i ∧ IsTurnIndex z (prevTurn z hz i) ∧
      ∀ j, prevTurn z hz i < j → j < i → ¬ IsTurnIndex z j := by
  classical
  change (prevTurnSet z i).max' (prevTurnSet_nonempty hz i) < i ∧
    i - 5 ≤ (prevTurnSet z i).max' (prevTurnSet_nonempty hz i) ∧
    IsTurnIndex z ((prevTurnSet z i).max' (prevTurnSet_nonempty hz i)) ∧
    ∀ j, (prevTurnSet z i).max' (prevTurnSet_nonempty hz i) < j → j < i → ¬ IsTurnIndex z j
  have hmem := Finset.mem_filter.mp (Finset.max'_mem (prevTurnSet z i) (prevTurnSet_nonempty hz i))
  have hIcc := Finset.mem_Icc.mp hmem.1
  refine ⟨by omega, hIcc.1, hmem.2, fun j hj1 hj2 hjt ↦ ?_⟩
  have hle : j ≤ (prevTurnSet z i).max' (prevTurnSet_nonempty hz i) :=
    Finset.le_max' (prevTurnSet z i) j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hjt⟩)
  omega

private noncomputable def turnSeqNat (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) : ℕ → ℤ
  | 0 => nextTurn z hz (-1)
  | n + 1 => nextTurn z hz (turnSeqNat z hz n)

private noncomputable def turnSeqNeg (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) : ℕ → ℤ
  | 0 => nextTurn z hz (-1)
  | n + 1 => prevTurn z hz (turnSeqNeg z hz n)

/-- Canonical `ℤ`-indexed turn sequence of `z`. -/
noncomputable def turnIndexSeq (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) : ℤ → ℤ
  | Int.ofNat n => turnSeqNat z hz n
  | Int.negSucc n => prevTurn z hz (turnSeqNeg z hz n)

lemma turnIndexSeq_zero_eq_nextTurn (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) :
    turnIndexSeq z hz 0 = nextTurn z hz (-1) := by rfl

lemma turnIndexSeq_succ_step (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) (r : ℤ) :
    turnIndexSeq z hz (r + 1) = nextTurn z hz (turnIndexSeq z hz r) ∧
      IsTurnIndex z (turnIndexSeq z hz r) := by
  have hnat (n : ℕ) : IsTurnIndex z (turnSeqNat z hz n) := by
    cases n <;> exact (nextTurn_spec hz _).2.2.1
  have hneg (n : ℕ) : IsTurnIndex z (turnSeqNeg z hz n) := by
    cases n with
    | zero => exact (nextTurn_spec hz (-1)).2.2.1
    | succ n => exact (prevTurn_spec hz _).2.2.1
  have hnext_prev (a : ℤ) (ha : IsTurnIndex z a) : nextTurn z hz (prevTurn z hz a) = a := by
    have hp := prevTurn_spec hz a; have hn := nextTurn_spec hz (prevTurn z hz a)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hp.2.2.2 _ hn.1 hlt hn.2.2.1
    · exact hn.2.2.2 a hp.1 hgt ha
  cases r with
  | ofNat n => exact ⟨rfl, hnat n⟩
  | negSucc n =>
    cases n with
    | zero => exact ⟨(hnext_prev _ (hneg 0)).symm, (prevTurn_spec hz _).2.2.1⟩
    | succ n =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      exact ⟨(hnext_prev _ (hneg (n + 1))).symm, (prevTurn_spec hz _).2.2.1⟩

private lemma turn_gap_le_two {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) {i j : ℤ}
    (hij : i < j) (hi : IsTurnIndex z i) (hj : IsTurnIndex z j)
    (hno : ∀ t, i < t → t < j → ¬ IsTurnIndex z t) :
    1 ≤ (z j).1 - (z i).1 ∧ (z j).1 - (z i).1 ≤ 2 ∧
    1 ≤ (z j).2 - (z i).2 ∧ (z j).2 - (z i).2 ≤ 2 := by
  have hstep {a b : ℤ} {d : ℤ × ℤ} (h : z b - z a = d) :
      (z b).1 - (z a).1 = d.1 ∧ (z b).2 - (z a).2 = d.2 :=
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hnot_up {a : ℤ} (ha : z a - z (a - 1) = (0, 1)) : ¬ IsTurnIndex z a :=
    fun h ↦ absurd (h.1.symm.trans ha) (by decide)
  have hnot_right {a : ℤ} (ha : z (a + 1) - z a = (1, 0)) : ¬ IsTurnIndex z a :=
    fun h ↦ absurd (h.2.symm.trans ha) (by decide)
  have u01 := hstep hi.2
  have hn1 : z (i + 2) - z (i + 1) = (1, 0) ∨ z (i + 2) - z (i + 1) = (0, 1) := by
    simpa [add_assoc] using hz.1 (i + 1)
  have hn2 : z (i + 3) - z (i + 2) = (1, 0) ∨ z (i + 3) - z (i + 2) = (0, 1) := by
    simpa [add_assoc] using hz.1 (i + 2)
  have hn3 : z (i + 4) - z (i + 3) = (1, 0) ∨ z (i + 4) - z (i + 3) = (0, 1) := by
    simpa [add_assoc] using hz.1 (i + 3)
  rcases hn1 with h2 | h2
  · have u12 := hstep h2
    rcases hn2 with h3 | h3
    · have u23 := hstep h3
      have h4 := isValidBlockPath_step_of_two hz (k := i + 1) (by decide) (Or.inl rfl)
        (Or.inr rfl) (by simpa [add_assoc] using h2) (by simpa [add_assoc] using h3)
      have hjt : IsTurnIndex z (i + 3) :=
        ⟨by simpa [show i + 3 - 1 = i + 2 by omega] using h3,
         by simpa [add_assoc] using h4⟩
      have hji : j ≤ i + 3 := by by_contra hlt; exact hno (i + 3) (by omega) (by omega) hjt
      have hj_eq : j = i + 3 := by
        by_contra hne
        rcases show j = i + 1 ∨ j = i + 2 by omega with rfl | rfl
        · exact hnot_up (by simpa [show i + 1 - 1 = i by omega] using hi.2) hj
        · exact hnot_right (by simpa [add_assoc] using h3) hj
      subst hj_eq; omega
    · have hjt : IsTurnIndex z (i + 2) :=
        ⟨by simpa [show i + 2 - 1 = i + 1 by omega] using h2,
         by simpa [add_assoc] using h3⟩
      have hji : j ≤ i + 2 := by by_contra hlt; exact hno (i + 2) (by omega) (by omega) hjt
      have hj_eq : j = i + 2 := by
        by_contra hne
        rcases show j = i + 1 by omega with rfl
        exact hnot_up (by simpa [show i + 1 - 1 = i by omega] using hi.2) hj
      subst hj_eq; omega
  · have u12 := hstep h2
    have h3 : z (i + 3) - z (i + 2) = (1, 0) := by
      simpa [add_assoc] using isValidBlockPath_step_of_two hz (by decide) (Or.inr rfl)
        (Or.inl rfl) hi.2 (by simpa [add_assoc] using h2)
    have u23 := hstep h3
    rcases hn3 with h4 | h4
    · have u34 := hstep h4
      have h5 := isValidBlockPath_step_of_two hz (k := i + 2) (by decide) (Or.inl rfl)
        (Or.inr rfl) (by simpa [add_assoc] using h3) (by simpa [add_assoc] using h4)
      have hjt : IsTurnIndex z (i + 4) :=
        ⟨by simpa [show i + 4 - 1 = i + 3 by omega] using h4,
         by simpa [add_assoc] using h5⟩
      have hji : j ≤ i + 4 := by by_contra hlt; exact hno (i + 4) (by omega) (by omega) hjt
      have hj_eq : j = i + 4 := by
        by_contra hne
        rcases show j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega with rfl | rfl | rfl
        · exact hnot_up (by simpa [show i + 1 - 1 = i by omega] using hi.2) hj
        · exact hnot_up (by simpa [show i + 2 - 1 = i + 1 by omega] using h2) hj
        · exact hnot_right (by simpa [add_assoc] using h4) hj
      subst hj_eq; omega
    · have hjt : IsTurnIndex z (i + 3) :=
        ⟨by simpa [show i + 3 - 1 = i + 2 by omega] using h3,
         by simpa [add_assoc] using h4⟩
      have hji : j ≤ i + 3 := by by_contra hlt; exact hno (i + 3) (by omega) (by omega) hjt
      have hj_eq : j = i + 3 := by
        by_contra hne
        rcases show j = i + 1 ∨ j = i + 2 by omega with rfl | rfl
        · exact hnot_up (by simpa [show i + 1 - 1 = i by omega] using hi.2) hj
        · exact hnot_up (by simpa [show i + 2 - 1 = i + 1 by omega] using h2) hj
      subst hj_eq; omega

lemma int_strictMono_le {f : ℤ → ℤ} (hf : ∀ r : ℤ, f r < f (r + 1))
    {r₁ r₂ : ℤ} (hle : r₁ ≤ r₂) : f r₁ ≤ f r₂ := by
  have hnat : ∀ k : ℕ, f r₁ ≤ f (r₁ + k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have := hf (r₁ + k)
      rw [show r₁ + ((k + 1 : ℕ) : ℤ) = r₁ + (k : ℤ) + 1 by omega]; omega
  have hres := hnat (Int.toNat (r₂ - r₁))
  rwa [show r₁ + ((Int.toNat (r₂ - r₁) : ℕ) : ℤ) = r₂ by omega] at hres

lemma int_exists_interval_of_strictMono {f : ℤ → ℤ} (hf : ∀ r : ℤ, f r < f (r + 1))
    (x : ℤ) : ∃ r : ℤ, f r ≤ x ∧ x < f (r + 1) := by
  have h1 : ∀ n : ℕ, f 0 + n ≤ f n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => have := hf n; push_cast at ih ⊢; omega
  have h2 : ∀ n : ℕ, f (-(n : ℤ)) ≤ f 0 - n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have := hf (-((n + 1 : ℕ) : ℤ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at this; omega
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℤ, f r ≤ x :=
    ⟨-(Int.natAbs (f 0 - x) : ℤ), by have := h2 (Int.natAbs (f 0 - x)); omega⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℤ, x < f r :=
    ⟨(Int.natAbs (x + 1 - f 0) : ℤ), by have := h1 (Int.natAbs (x + 1 - f 0)); omega⟩
  have hle : r₀ < r₁ := by
    by_contra h; have := int_strictMono_le hf (show r₁ ≤ r₀ by omega); omega
  let n : ℕ := Int.toNat (r₁ - r₀)
  have hstep : ∀ k : ℕ, k ≤ n → x < f (r₀ + k) → ∃ r : ℤ, f r ≤ x ∧ x < f (r + 1) := by
    intro k; induction k with
    | zero => intro _ hlt; simp at hlt; omega
    | succ k ih =>
      intro hk hlt
      by_cases hklt : x < f (r₀ + k)
      · exact ih (by omega) hklt
      · refine ⟨r₀ + k, by omega, ?_⟩
        rwa [show r₀ + (k : ℤ) + 1 = r₀ + ((k + 1 : ℕ) : ℤ) by omega]
  have hr₁' : x < f (r₀ + n) := by
    simpa only [n, show r₀ + ((Int.toNat (r₁ - r₀) : ℕ) : ℤ) = r₁ by omega] using hr₁
  exact hstep n le_rfl hr₁'

lemma turnIndexSeq_gap {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) (r : ℤ) :
    1 ≤ (z (turnIndexSeq z hz (r + 1))).1 - (z (turnIndexSeq z hz r)).1 ∧
    (z (turnIndexSeq z hz (r + 1))).1 - (z (turnIndexSeq z hz r)).1 ≤ 2 ∧
    1 ≤ (z (turnIndexSeq z hz (r + 1))).2 - (z (turnIndexSeq z hz r)).2 ∧
    (z (turnIndexSeq z hz (r + 1))).2 - (z (turnIndexSeq z hz r)).2 ≤ 2 := by
  let t := turnIndexSeq z hz
  have hs := turnIndexSeq_succ_step z hz r
  have hn := nextTurn_spec hz (t r)
  have htr1 : t (r + 1) = nextTurn z hz (t r) := hs.1
  have htr1_turn : IsTurnIndex z (t (r + 1)) := (turnIndexSeq_succ_step z hz (r + 1)).2
  change 1 ≤ (z (t (r + 1))).1 - (z (t r)).1 ∧ (z (t (r + 1))).1 - (z (t r)).1 ≤ 2 ∧
    1 ≤ (z (t (r + 1))).2 - (z (t r)).2 ∧ (z (t (r + 1))).2 - (z (t r)).2 ≤ 2
  rw [htr1] at htr1_turn ⊢
  exact turn_gap_le_two hz hn.1 hs.2 htr1_turn hn.2.2.2

lemma turnIndexSeq_mono {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) :
    ∀ r : ℤ, turnIndexSeq z hz r < turnIndexSeq z hz (r + 1) := by
  intro r
  rw [(turnIndexSeq_succ_step z hz r).1]
  exact (nextTurn_spec hz _).1

/-- Region $A \subset \mathbb{Z}^2$ strictly above the blocking structure determined by turn-block
corners `(x_w r, y_w r, y_c r)` (`main.tex:491`, Figure 3). -/
def aboveBlocking (x_w y_w y_c : ℤ → ℤ) : Set (ℤ × ℤ) :=
  {u | ∃ r : ℤ, (x_w r < u.1 ∧ u.1 < x_w (r + 1) ∧ y_w r < u.2) ∨
    (u.1 = x_w r ∧ y_c r < u.2)}

lemma mem_aboveBlocking_iff {x_w y_w y_c : ℤ → ℤ} {u : ℤ × ℤ} :
    u ∈ aboveBlocking x_w y_w y_c ↔
      ∃ r : ℤ, (x_w r < u.1 ∧ u.1 < x_w (r + 1) ∧ y_w r < u.2) ∨
        (u.1 = x_w r ∧ y_c r < u.2) := by rfl

/-- The blocking structure core sites along the staircase below $A$ (`main.tex:491`). -/
def blockingStructure (x_w y_w y_c : ℤ → ℤ) : Set (ℤ × ℤ) :=
  {u | ∃ r : ℤ, (x_w r ≤ u.1 ∧ u.1 ≤ x_w (r + 1) ∧ u.2 = y_w r) ∨
    (u.1 = x_w (r + 1) ∧ y_w r ≤ u.2 ∧ u.2 ≤ y_c (r + 1))}

lemma mem_blockingStructure_iff {x_w y_w y_c : ℤ → ℤ} {u : ℤ × ℤ} :
    u ∈ blockingStructure x_w y_w y_c ↔
      ∃ r : ℤ, (x_w r ≤ u.1 ∧ u.1 ≤ x_w (r + 1) ∧ u.2 = y_w r) ∨
        (u.1 = x_w (r + 1) ∧ y_w r ≤ u.2 ∧ u.2 ≤ y_c (r + 1)) := by rfl

/-! ### Exported blocking-wall structures and extraction from safe block paths -/

/-- Abstract bi-infinite blocking wall: turn columns `x_w`, plateau heights `y_w`, closed cap
heights `y_c`, and `m`-width vertical and horizontal unoccupied corridors. -/
structure IsBlockingWall (m : ℕ) (ξ₀ : (ℤ × ℤ) → SiteState) (x_w y_w y_c : ℤ → ℤ) : Prop where
  hm : Odd m
  hm5 : 5 ≤ m
  closed_cap : ∀ r : ℤ, ξ₀ (x_w r, y_c r) = .closed
  x_step : ∀ r : ℤ, x_w r + (m : ℤ) ≤ x_w (r + 1)
  y_step : ∀ r : ℤ, y_w r + (m : ℤ) < y_w (r + 1)
  y_lt_yc : ∀ r : ℤ, y_w r < y_c r
  vert_unocc : ∀ r : ℤ, ∀ w : ℤ × ℤ,
    (w.1 - x_w r).natAbs ≤ m / 2 →
    y_w (r - 1) - (m / 2 : ℕ) ≤ w.2 → w.2 ≤ y_c r →
    ξ₀ w ≠ .occupied
  horiz_unocc : ∀ r : ℤ, ∀ w : ℤ × ℤ,
    x_w r - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ x_w (r + 1) + (m / 2 : ℕ) →
    (w.2 - y_w r).natAbs ≤ m / 2 →
    ξ₀ w ≠ .occupied

/-- Finite blocking-wall segment indexed on `0 ≤ r ≤ R` with left plateau height `y_init`. -/
structure IsBlockingWallSeg (m : ℕ) (ξ₀ : (ℤ × ℤ) → SiteState) (R : ℕ)
    (x_w y_w y_c : ℕ → ℤ) (y_init : ℤ) : Prop where
  hm : Odd m
  hm5 : 5 ≤ m
  closed_cap : ∀ r ≤ R, ξ₀ (x_w r, y_c r) = .closed
  x_step : ∀ r < R, x_w r + (m : ℤ) ≤ x_w (r + 1)
  y_step : ∀ r < R, y_w r + (m : ℤ) < y_w (r + 1)
  y_lt_yc : ∀ r ≤ R, y_w r < y_c r
  y_init_lt_yc0 : y_init < y_c 0
  vert_unocc : ∀ r ≤ R, ∀ w : ℤ × ℤ,
    (w.1 - x_w r).natAbs ≤ m / 2 →
    (if r = 0 then y_init else y_w (r - 1)) - (m / 2 : ℕ) ≤ w.2 → w.2 ≤ y_c r →
    ξ₀ w ≠ .occupied
  horiz_unocc : ∀ r < R, ∀ w : ℤ × ℤ,
    x_w r - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ x_w (r + 1) + (m / 2 : ℕ) →
    (w.2 - y_w r).natAbs ≤ m / 2 →
    ξ₀ w ≠ .occupied

private lemma vertProtRect_contains_corridor {m k : ℕ} (hm : Odd m) {ε δ p : ℝ}
    (hHV : 3 * blockHeight m ε p ≤ vertProtHeight k ε p)
    {z_cur x_cur : ℤ × ℤ} {y_H_cur : ℤ} {ξ₀ : (ℤ × ℤ) → SiteState}
    (hw : IsSafeBlockWith m k ε δ p z_cur x_cur y_H_cur ξ₀)
    {y_prev : ℤ} (hy_prev : (blockHeight m ε p : ℤ) * (z_cur.2 - 2) + (m / 2 : ℕ) ≤ y_prev)
    {w : ℤ × ℤ} (hwx : (w.1 - x_cur.1).natAbs ≤ m / 2)
    (hwy_lo : y_prev - (m / 2 : ℕ) ≤ w.2) (hwy_hi : w.2 ≤ x_cur.2) :
    ξ₀ w ≠ .occupied := by
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hm with ⟨s, rfl⟩; omega
  have h2N : 2 * (blockHeight m ε p / 2) = blockHeight m ε p :=
    two_mul_blockHeight_div_two m ε p
  have hu := hw.mem_upper
  rw [blockUpperHalf_def, mem_rectFinset_iff] at hu
  have hx_lt_N : x_cur.2 < (blockHeight m ε p : ℤ) * z_cur.2 + (blockHeight m ε p : ℤ) := by
    have : x_cur.2 < (blockHeight m ε p : ℤ) * z_cur.2 +
        (blockHeight m ε p / 2 : ℕ) + (blockHeight m ε p / 2 : ℕ) := hu.2.2
    omega
  have hHV_z : (3 * blockHeight m ε p : ℤ) ≤ (vertProtHeight k ε p : ℤ) := by
    exact_mod_cast hHV
  have hwV : w ∈ vertProtRect m k ε p z_cur x_cur := by
    rw [vertProtRect_def, mem_rectFinset_iff]
    refine ⟨⟨by omega, by omega⟩, ⟨?_, by omega⟩⟩
    nlinarith [show (0 : ℤ) ≤ (blockHeight m ε p : ℤ) by positivity]
  exact hw.s2_unocc w hwV

private lemma horizProtRect_contains_corridor {m k : ℕ} (hm : Odd m) (hk3 : 3 ≤ k)
    {ε δ p : ℝ} {z_cur x_cur : ℤ × ℤ} {y_H_cur : ℤ} {ξ₀ : (ℤ × ℤ) → SiteState}
    (hw : IsSafeBlockWith m k ε δ p z_cur x_cur y_H_cur ξ₀)
    {x_next : ℤ} (hx_next : x_next < (blockWidth δ p : ℤ) * (z_cur.1 + 3) - (m / 2 : ℕ))
    {w : ℤ × ℤ} (hwx_lo : x_cur.1 - (m / 2 : ℕ) ≤ w.1)
    (hwx_hi : w.1 ≤ x_next + (m / 2 : ℕ))
    (hwy : (w.2 - (y_H_cur + (m / 2 : ℕ))).natAbs ≤ m / 2) :
    ξ₀ w ≠ .occupied := by
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hm with ⟨s, rfl⟩; omega
  have hs2h := hw.s2_horiz
  have hWH_ge : 3 * blockWidth δ p ≤ horizProtWidth k δ p := by
    rw [horizProtWidth_def]
    exact Nat.mul_le_mul_right _ hk3
  have hwW : w ∈ horizProtRect m k δ p z_cur y_H_cur := by
    rw [horizProtRect_def, mem_rectFinset_iff]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩
    have hWH_z : (3 * blockWidth δ p : ℤ) ≤ (horizProtWidth k δ p : ℤ) := by
      exact_mod_cast hWH_ge
    nlinarith [show (0 : ℤ) ≤ (blockWidth δ p : ℤ) by positivity]
  exact hw.s3_unocc w hwW

private lemma safeBlock_turn_step_bounds {m k : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) {ε δ p : ℝ}
    {z₀ z₁ : ℤ × ℤ} {x₀ x₁ : ℤ × ℤ} {y₀ y₁ : ℤ} {ξ₀ : (ℤ × ℤ) → SiteState}
    (hgap : 1 ≤ z₁.1 - z₀.1 ∧ z₁.1 - z₀.1 ≤ 2 ∧ 1 ≤ z₁.2 - z₀.2 ∧ z₁.2 - z₀.2 ≤ 2)
    (hw₀ : IsSafeBlockWith m k ε δ p z₀ x₀ y₀ ξ₀)
    (hw₁ : IsSafeBlockWith m k ε δ p z₁ x₁ y₁ ξ₀) :
    x₀.1 + (m : ℤ) ≤ x₁.1 ∧ (y₀ + (m / 2 : ℕ)) + (m : ℤ) < (y₁ + (m / 2 : ℕ)) := by
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hm with ⟨s, rfl⟩; omega
  have h2N : 2 * (blockHeight m ε p / 2) = blockHeight m ε p :=
    two_mul_blockHeight_div_two m ε p
  have hs0 := hw₀.s2_horiz; have hs1 := hw₁.s2_horiz
  have hv0 := hw₀.s3_vert; have hv1 := hw₁.s3_vert
  constructor
  · have hM_step : (blockWidth δ p : ℤ) * z₀.1 + (blockWidth δ p : ℤ) ≤
        (blockWidth δ p : ℤ) * z₁.1 := by
      nlinarith [show (0 : ℤ) ≤ (blockWidth δ p : ℤ) by positivity]
    omega
  · have hN_step : (blockHeight m ε p : ℤ) * z₀.2 + (blockHeight m ε p : ℤ) ≤
        (blockHeight m ε p : ℤ) * z₁.2 := by
      nlinarith [show (0 : ℤ) ≤ (blockHeight m ε p : ℤ) by positivity]
    omega

/-- Extract an `IsBlockingWall` from a bi-infinite valid block path of safe blocks. -/
theorem exists_isBlockingWall_of_isValidBlockPath {m k : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hk3 : 3 ≤ k)
    {ε δ p : ℝ} (hHV : 3 * blockHeight m ε p ≤ vertProtHeight k ε p)
    {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z) {ξ₀ : (ℤ × ℤ) → SiteState}
    (hsafe : ∀ i : ℤ, IsSafeBlock m k ε δ p (z i) ξ₀) :
    ∃ x_w y_w y_c : ℤ → ℤ, IsBlockingWall m ξ₀ x_w y_w y_c := by
  classical
  let t := turnIndexSeq z hz
  have hxw (i : ℤ) : ∃ x : ℤ × ℤ, ∃ y_H : ℤ, IsSafeBlockWith m k ε δ p (z i) x y_H ξ₀ :=
    isSafeBlock_iff.mp (hsafe i)
  let x_pt : ℤ → ℤ × ℤ := fun r ↦ Classical.choose (hxw (t r))
  let y_H : ℤ → ℤ := fun r ↦ Classical.choose (Classical.choose_spec (hxw (t r)))
  have hw (r : ℤ) : IsSafeBlockWith m k ε δ p (z (t r)) (x_pt r) (y_H r) ξ₀ :=
    Classical.choose_spec (Classical.choose_spec (hxw (t r)))
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hm with ⟨s, rfl⟩; omega
  let x_w : ℤ → ℤ := fun r ↦ (x_pt r).1
  let y_w : ℤ → ℤ := fun r ↦ y_H r + (h : ℤ)
  let y_c : ℤ → ℤ := fun r ↦ (x_pt r).2
  refine ⟨x_w, y_w, y_c, ⟨hm, hm5, fun r ↦ (hw r).s1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun r ↦ (safeBlock_turn_step_bounds hm hm5 (turnIndexSeq_gap hz r) (hw r) (hw (r + 1))).1
  · exact fun r ↦ (safeBlock_turn_step_bounds hm hm5 (turnIndexSeq_gap hz r) (hw r) (hw (r + 1))).2
  · intro r
    have h1 := (hw r).s3_vert; have h2 := (hw r).mem_upper
    rw [blockUpperHalf_def, mem_rectFinset_iff] at h2
    dsimp only [y_w, y_c]
    omega
  · intro r w hwx hwy_lo hwy_hi
    have hgap : (z (t r)).2 - (z (t (r - 1))).2 ≤ 2 := by
      simpa [show r - 1 + 1 = r by omega] using (turnIndexSeq_gap hz (r - 1)).2.2.2
    have hprev := (hw (r - 1)).s3_vert
    have hy_prev : (blockHeight m ε p : ℤ) * ((z (t r)).2 - 2) + (h : ℤ) ≤ y_w (r - 1) := by
      dsimp only [y_w]
      nlinarith [show (0 : ℤ) ≤ (blockHeight m ε p : ℤ) by positivity]
    exact vertProtRect_contains_corridor hm hHV (hw r) hy_prev hwx hwy_lo hwy_hi
  · intro r w hwx_lo hwx_hi hwy
    have hgap : (z (t (r + 1))).1 - (z (t r)).1 ≤ 2 := (turnIndexSeq_gap hz r).2.1
    have hnext := (hw (r + 1)).s2_horiz
    have hx_next : x_w (r + 1) < (blockWidth δ p : ℤ) * ((z (t r)).1 + 3) - (h : ℤ) := by
      dsimp only [x_w]
      nlinarith [show (0 : ℤ) ≤ (blockWidth δ p : ℤ) by positivity]
    exact horizProtRect_contains_corridor hm hk3 (hw r) hx_next hwx_lo hwx_hi hwy

/-- Extract an `IsBlockingWallSeg` on `[r_lo, r_hi]` together with turn-block bounds from a
safe prefix of an `IsValidBlockPath`. -/
theorem exists_isBlockingWallSeg_of_validPath {m k : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hk3 : 3 ≤ k)
    {ε δ p : ℝ} (hHV : 3 * blockHeight m ε p ≤ vertProtHeight k ε p)
    {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z)
    {r_lo r_hi : ℤ} (hr : r_lo ≤ r_hi)
    {ξ₀ : (ℤ × ℤ) → SiteState}
    (hsafe : ∀ i : ℤ, turnIndexSeq z hz r_lo ≤ i → i ≤ turnIndexSeq z hz r_hi →
      IsSafeBlock m k ε δ p (z i) ξ₀)
    (y_init : ℤ)
    (hy_init_lo : (blockHeight m ε p : ℤ) * ((z (turnIndexSeq z hz r_lo)).2 - 2) +
      (m / 2 : ℕ) ≤ y_init)
    (hy_init_hi : y_init < (blockHeight m ε p : ℤ) * (z (turnIndexSeq z hz r_lo)).2 +
      (blockHeight m ε p / 2 : ℕ)) :
    ∃ x_w y_w y_c : ℕ → ℤ,
      let R := (r_hi - r_lo).toNat
      IsBlockingWallSeg m ξ₀ R x_w y_w y_c y_init ∧
      (∀ r ≤ R,
        (blockWidth δ p : ℤ) * (z (turnIndexSeq z hz (r_lo + r))).1 + (m / 2 : ℕ) ≤ x_w r ∧
        x_w r + (m / 2 : ℕ) <
          (blockWidth δ p : ℤ) * (z (turnIndexSeq z hz (r_lo + r))).1 + (blockWidth δ p : ℤ) ∧
        (blockHeight m ε p : ℤ) * (z (turnIndexSeq z hz (r_lo + r))).2 + (m / 2 : ℕ) ≤ y_w r ∧
        y_w r + (m / 2 : ℕ) <
          (blockHeight m ε p : ℤ) * (z (turnIndexSeq z hz (r_lo + r))).2 +
            (blockHeight m ε p / 2 : ℕ) ∧
        (blockHeight m ε p : ℤ) * (z (turnIndexSeq z hz (r_lo + r))).2 +
          (blockHeight m ε p / 2 : ℕ) ≤ y_c r ∧
        y_c r < (blockHeight m ε p : ℤ) * ((z (turnIndexSeq z hz (r_lo + r))).2 + 1)) := by
  classical
  let t := turnIndexSeq z hz
  let R := (r_hi - r_lo).toNat
  have hmono_t : ∀ {a b : ℤ}, a ≤ b → t a ≤ t b := int_strictMono_le (turnIndexSeq_mono hz)
  have hsafe_r (r : ℕ) (hrR : r ≤ R) :
      ∃ x : ℤ × ℤ, ∃ y_H : ℤ, IsSafeBlockWith m k ε δ p (z (t (r_lo + r))) x y_H ξ₀ :=
    isSafeBlock_iff.mp (hsafe (t (r_lo + r)) (hmono_t (by omega)) (hmono_t (by omega)))
  let x_pt : ℕ → ℤ × ℤ := fun r ↦ if h : r ≤ R then Classical.choose (hsafe_r r h) else (0, 0)
  let y_H : ℕ → ℤ := fun r ↦
    if h : r ≤ R then Classical.choose (Classical.choose_spec (hsafe_r r h)) else 0
  have hw {r : ℕ} (hrR : r ≤ R) :
      IsSafeBlockWith m k ε δ p (z (t (r_lo + r))) (x_pt r) (y_H r) ξ₀ := by
    simp only [x_pt, y_H, hrR, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hsafe_r r hrR))
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hm with ⟨s, rfl⟩; omega
  let x_w : ℕ → ℤ := fun r ↦ (x_pt r).1
  let y_w : ℕ → ℤ := fun r ↦ y_H r + (h : ℤ)
  let y_c : ℕ → ℤ := fun r ↦ (x_pt r).2
  have h2N : 2 * (blockHeight m ε p / 2) = blockHeight m ε p :=
    two_mul_blockHeight_div_two m ε p
  refine ⟨x_w, y_w, y_c, ⟨hm, hm5, fun r hrR ↦ (hw hrR).s1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hrR
    have hgap := turnIndexSeq_gap hz (r_lo + r)
    rw [show r_lo + (r : ℤ) + 1 = r_lo + ((r + 1 : ℕ) : ℤ) by omega] at hgap
    exact (safeBlock_turn_step_bounds hm hm5 hgap (hw hrR.le) (hw hrR)).1
  · intro r hrR
    have hgap := turnIndexSeq_gap hz (r_lo + r)
    rw [show r_lo + (r : ℤ) + 1 = r_lo + ((r + 1 : ℕ) : ℤ) by omega] at hgap
    exact (safeBlock_turn_step_bounds hm hm5 hgap (hw hrR.le) (hw hrR)).2
  · intro r hrR
    have h1 := (hw hrR).s3_vert; have h2 := (hw hrR).mem_upper
    rw [blockUpperHalf_def, mem_rectFinset_iff] at h2
    dsimp only [y_w, y_c]
    omega
  · have h2 := (hw (Nat.zero_le R)).mem_upper
    rw [blockUpperHalf_def, mem_rectFinset_iff] at h2
    simp only [Nat.cast_zero, add_zero] at h2
    exact lt_of_lt_of_le hy_init_hi h2.2.1
  · intro r hrR w hwx hwy_lo hwy_hi
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [↓reduceIte] at hwy_lo
      have h0 := hw hrR
      simp only [Nat.cast_zero, add_zero] at h0
      exact vertProtRect_contains_corridor hm hHV h0 hy_init_lo hwx hwy_lo hwy_hi
    · have hne0 : r ≠ 0 := hrpos.ne'
      simp only [hne0, ↓reduceIte] at hwy_lo
      have hgap := turnIndexSeq_gap hz (r_lo + ((r - 1 : ℕ) : ℤ))
      rw [show r_lo + ((r - 1 : ℕ) : ℤ) + 1 = r_lo + (r : ℤ) by omega] at hgap
      have hprev := (hw (by omega : r - 1 ≤ R)).s3_vert
      have hy_prev : (blockHeight m ε p : ℤ) * ((z (t (r_lo + (r : ℤ)))).2 - 2) + (h : ℤ) ≤
          y_w (r - 1) := by
        dsimp only [y_w]
        nlinarith [show (0 : ℤ) ≤ (blockHeight m ε p : ℤ) by positivity]
      exact vertProtRect_contains_corridor hm hHV (hw hrR) hy_prev hwx hwy_lo hwy_hi
  · intro r hrR w hwx_lo hwx_hi hwy
    have hgap := turnIndexSeq_gap hz (r_lo + r)
    rw [show r_lo + (r : ℤ) + 1 = r_lo + ((r + 1 : ℕ) : ℤ) by omega] at hgap
    have hnext := (hw hrR).s2_horiz
    have hx_next : x_w (r + 1) < (blockWidth δ p : ℤ) * ((z (t (r_lo + r))).1 + 3) - (h : ℤ) := by
      dsimp only [x_w]
      nlinarith [show (0 : ℤ) ≤ (blockWidth δ p : ℤ) by positivity]
    exact horizProtRect_contains_corridor hm hk3 (hw hrR.le) hx_next hwx_lo hwx_hi hwy
  · intro r hrR
    have hs2 := (hw hrR).s2_horiz
    have hs3 := (hw hrR).s3_vert
    have hu := (hw hrR).mem_upper
    rw [blockUpperHalf_def, mem_rectFinset_iff] at hu
    dsimp only [x_w, y_w, y_c, t] at *
    refine ⟨by omega, by omega, by omega, by omega, hu.2.1, ?_⟩
    rw [mul_add, mul_one]
    omega

end Papers.arxiv_2503_15746
