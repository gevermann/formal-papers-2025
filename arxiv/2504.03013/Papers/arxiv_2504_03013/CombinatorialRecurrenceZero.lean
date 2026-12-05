module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013 (v1), https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.AvoidanceCounts
public import Papers.arxiv_2504_03013.CombinatorialRecurrence
public import Papers.arxiv_2504_03013.WordDefs

/-!
# Combinatorial Proofs of `\eqref{analtrecq=0}` and Corollary 3.1 (Section 6)

This module formalizes the $q = 0$ sign-reversing involution proof of `\eqref{analtrecq=0}` and
the direct subtraction proofs of Corollary 3.1 from Section 6 of
`main.tex` (`arXiv:2504.03013v1`):
- `EndsOnlyArithProg` ($\mathcal{D}_n^{(j)}$), the decomposition bijection `\eqref{formofpi}`
  (`endsOnlyArithProgUnionEquiv`), and the sign-reversing involution `signedArithInvolution` on
  `SignedArithPair` ($\mathcal{E}_n$), yielding `wordAscPoly_zero_alt_recurrence_comb`;
- direct `Fin.snoc` last-letter subtraction proofs of Corollary 3.1 for $k \in \{3, 4, 5\}$ and
  $s = 2$ (`card_avoids13_eq_fib_comb`, `card_avoids13And24_eq_seqA007070_comb`, and
  `card_avoids5_2_eq_seqA200676_comb`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

/-! ## Combinatorial proof of `\eqref{analtrecq=0}` via sign-reversing involution -/

/-- The subset $\mathcal{D}_n^{(j)} \subseteq \mathcal{A}_n$ of words ending in an arithmetic
progression of exact length `j + 1` with common difference `s` and containing no other occurrences
of $a(a + s)$. -/
def EndsOnlyArithProg (s j : ℕ) {k n : ℕ} (w : Word k n) : Prop :=
  EndsWithArithProg s j w ∧ ¬ EndsWithArithProg s (j + 1) w ∧ ascDiffCount s w = j

theorem endsOnlyArithProg_def (s j : ℕ) {k n : ℕ} (w : Word k n) :
    EndsOnlyArithProg s j w =
      (EndsWithArithProg s j w ∧ ¬ EndsWithArithProg s (j + 1) w ∧ ascDiffCount s w = j) :=
  (rfl)

instance (s j k n : ℕ) : DecidablePred (@EndsOnlyArithProg s j k n) := fun w ↦
  decidable_of_iff
    (EndsWithArithProg s j w ∧ ¬ EndsWithArithProg s (j + 1) w ∧ ascDiffCount s w = j)
    (by rw [endsOnlyArithProg_def])

theorem endsOnlyArithProg_zero_iff (s : ℕ) {k n : ℕ} (hn : 1 ≤ n) (w : Word k n) :
    EndsOnlyArithProg s 0 w ↔ ascDiffCount s w = 0 := by
  rw [endsOnlyArithProg_def, endsWithArithProg_zero_iff]
  constructor
  · exact fun h ↦ h.2.2
  · intro h0
    refine ⟨hn, fun h1 ↦ ?_, h0⟩
    have := h1.le_ascDiffCount
    omega

/-- Decomposition bijection `\eqref{formofpi}`: words in $\mathcal{D}_n^{(j)} \cup
\mathcal{D}_n^{(j+1)}$ correspond bijectively to pairs $(\pi', u) \in \mathcal{D}_{n-j-1} \times
\mathrm{Fin}(k - js)$. -/
def endsOnlyArithProgUnionEquiv (s j k n : ℕ) (hn : j + 1 ≤ n) :
    { w : Word k n // EndsOnlyArithProg s j w ∨ EndsOnlyArithProg s (j + 1) w } ≃
      { w' : Word k (n - j - 1) // ascDiffCount s w' = 0 } × Fin (k - j * s) where
  toFun w :=
    have hj : EndsWithArithProg s j w.1 :=
      w.2.elim (fun h ↦ h.1) (fun h ↦ h.1.of_succ)
    let p := endsWithArithProgEquiv s j k n hn ⟨w.1, hj⟩
    (⟨p.1, by
      have hcnt := ascDiffCount_of_endsWithArithProg hn ⟨w.1, hj⟩
      rcases w.2 with h0 | h1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0.2.1), h0.2.2] at hcnt
        change j = ascDiffCount s p.1 + j + 0 at hcnt
        omega
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1.1 h), h1.2.2] at hcnt
        change j + 1 = ascDiffCount s p.1 + j + 1 at hcnt
        omega⟩, p.2)
  invFun p :=
    let w := (endsWithArithProgEquiv s j k n hn).symm (p.1.1, p.2)
    ⟨w.1, by
      have hcnt := ascDiffCount_of_endsWithArithProg hn w
      have hp1 : (endsWithArithProgEquiv s j k n hn w).1 = p.1.1 := by
        simp [w]
      rw [hp1, p.1.2, zero_add] at hcnt
      by_cases hsucc : EndsWithArithProg s (j + 1) w.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h)] at hcnt
        refine Or.inr ⟨hsucc, fun h2 ↦ ?_, hcnt⟩
        have := h2.le_ascDiffCount
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc), add_zero] at hcnt
        exact Or.inl ⟨w.2, hsucc, hcnt⟩⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    have hj : EndsWithArithProg s j w.1 :=
      w.2.elim (fun h ↦ h.1) (fun h ↦ h.1.of_succ)
    exact congrArg Subtype.val ((endsWithArithProgEquiv s j k n hn).symm_apply_apply ⟨w.1, hj⟩)
  right_inv p := by
    have hr := (endsWithArithProgEquiv s j k n hn).apply_symm_apply (p.1.1, p.2)
    ext i
    · exact congrArg (fun q : Word k (n - j - 1) × Fin (k - j * s) ↦ (q.1 i).1) hr
    · exact congrArg (fun q : Word k (n - j - 1) × Fin (k - j * s) ↦ q.2.1) hr

/-- The signed pair set $\mathcal{E}_n = \bigcup_{j=0}^{k''} \mathcal{E}_n^{(j)}$ for the
sign-reversing involution proof of `\eqref{analtrecq=0}`. -/
@[ext]
structure SignedArithPair (k s n k'' : ℕ) where
  /-- The underlying $k$-ary word of length $n$. -/
  w : Word k n
  /-- Exact trailing arithmetic-progression index $j \in \{0, \dots, k''\}$. -/
  j : Fin (k'' + 1)
  /-- Auxiliary sign index $i \in \{j - 1, j\}$ (with $i = 0$ when $j = 0$). -/
  i : Fin (k'' + 1)
  /-- Membership of `w` in $\mathcal{D}_n^{(j)}$. -/
  hw : EndsOnlyArithProg s j.1 w
  /-- Allowed values of $i$ relative to $j$. -/
  hi : (j.1 = 0 ∧ i.1 = 0) ∨ (1 ≤ j.1 ∧ (i.1 = j.1 - 1 ∨ i.1 = j.1))
  deriving DecidableEq

instance (k s n k'' : ℕ) : Fintype (SignedArithPair k s n k'') :=
  Fintype.ofEquiv
    { t : Word k n × Fin (k'' + 1) × Fin (k'' + 1) //
      EndsOnlyArithProg s t.2.1.1 t.1 ∧
        ((t.2.1.1 = 0 ∧ t.2.2.1 = 0) ∨
          (1 ≤ t.2.1.1 ∧ (t.2.2.1 = t.2.1.1 - 1 ∨ t.2.2.1 = t.2.1.1))) }
    { toFun := fun t ↦ ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2⟩
      invFun := fun p ↦ ⟨(p.w, p.j, p.i), p.hw, p.hi⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Sign $(-1)^i$ of a member $\rho = (\lambda, i) \in \mathcal{E}_n$. -/
def signedArithSign {k s n k'' : ℕ} (p : SignedArithPair k s n k'') : ℤ :=
  (-1 : ℤ) ^ p.i.1

theorem signedArithSign_def {k s n k'' : ℕ} (p : SignedArithPair k s n k'') :
    signedArithSign p = (-1 : ℤ) ^ p.i.1 :=
  (rfl)

/-- Sign-reversing involution on $\mathcal{E}_n$: flips $i$ between $j - 1$ and $j$ when $j > 0$,
and fixes $\mathcal{E}_n^{(0)}$. -/
def signedArithInvolution {k s n k'' : ℕ} (p : SignedArithPair k s n k'') :
    SignedArithPair k s n k'' where
  w := p.w
  j := p.j
  i := if p.j.1 = 0 then p.i
       else if p.i.1 = p.j.1 then ⟨p.j.1 - 1, by omega⟩
       else p.j
  hw := p.hw
  hi := by
    rcases p.hi with ⟨hj0, hi0⟩ | ⟨hj1, hcase⟩
    · left; exact ⟨hj0, by simp [hj0, hi0]⟩
    · right
      have hne0 : p.j.1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      rcases hcase with hprev | hcurr
      · have hne : p.i.1 ≠ p.j.1 := by omega
        simp only [hne, ↓reduceIte]
        exact ⟨hj1, Or.inr (by simp)⟩
      · simp only [hcurr, ↓reduceIte]
        exact ⟨hj1, Or.inl (by simp)⟩

theorem signedArithInvolution_involutive (k s n k'' : ℕ) :
    Function.Involutive (@signedArithInvolution k s n k'') := by
  intro p
  ext
  · rfl
  · rfl
  · simp only [signedArithInvolution]
    rcases p.hi with ⟨hj0, hi0⟩ | ⟨hj1, hcase⟩
    · simp [hj0]
    · have hne0 : p.j.1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      rcases hcase with hprev | hcurr
      · have hne : p.i.1 ≠ p.j.1 := by omega
        simp only [hne, ↓reduceIte]
        omega
      · have hne : p.j.1 - 1 ≠ p.j.1 := by omega
        simp only [hcurr, ↓reduceIte, hne]

theorem signedArithInvolution_eq_self_iff {k s n k'' : ℕ} (p : SignedArithPair k s n k'') :
    signedArithInvolution p = p ↔ p.j.1 = 0 := by
  constructor
  · intro h
    have hi := congrArg (fun q : SignedArithPair k s n k'' ↦ q.i.1) h
    simp only [signedArithInvolution] at hi
    rcases p.hi with ⟨hj0, _⟩ | ⟨hj1, hcase⟩
    · exact hj0
    · have hne0 : p.j.1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hi
      rcases hcase with hprev | hcurr
      · have hne : p.i.1 ≠ p.j.1 := by omega
        simp only [hne, ↓reduceIte] at hi
        omega
      · simp only [hcurr, ↓reduceIte] at hi
        omega
  · intro hj0
    ext
    · rfl
    · rfl
    · simp [signedArithInvolution, hj0]

theorem signedArithInvolution_neg_sign_of_not_fixed {k s n k'' : ℕ}
    {p : SignedArithPair k s n k''} (h : signedArithInvolution p ≠ p) :
    signedArithSign (signedArithInvolution p) = -signedArithSign p := by
  have hjne : p.j.1 ≠ 0 := fun hj0 ↦ h ((signedArithInvolution_eq_self_iff p).mpr hj0)
  rw [signedArithSign_def, signedArithSign_def]
  simp only [signedArithInvolution, hjne, ↓reduceIte]
  rcases p.hi with ⟨hj0, _⟩ | ⟨hj1, hcase⟩
  · exact absurd hj0 hjne
  · rcases hcase with hprev | hcurr
    · have hne : p.i.1 ≠ p.j.1 := by omega
      simp only [hne, ↓reduceIte]
      have hj : p.j.1 = p.i.1 + 1 := by omega
      rw [hj, pow_succ]
      ring
    · simp only [hcurr, ↓reduceIte]
      have hj : p.j.1 = (p.j.1 - 1) + 1 := by omega
      conv_rhs => rw [hj, pow_succ]
      ring

/-- The fixed points of `signedArithInvolution` correspond bijectively to words in
$\mathcal{D}_n$ (`ascDiffCount s w = 0`), each with positive sign $+1$. -/
def signedArithFixedEquiv (k s n k'' : ℕ) (hn : 1 ≤ n) :
    { p : SignedArithPair k s n k'' // signedArithInvolution p = p } ≃
      { w : Word k n // ascDiffCount s w = 0 } where
  toFun p :=
    ⟨p.1.w, by
      have hj0 : p.1.j.1 = 0 := (signedArithInvolution_eq_self_iff p.1).mp p.2
      have hw := p.1.hw
      rw [hj0] at hw
      exact (endsOnlyArithProg_zero_iff s hn p.1.w).mp hw⟩
  invFun w :=
    ⟨⟨w.1, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩,
      (endsOnlyArithProg_zero_iff s hn w.1).mpr w.2, Or.inl ⟨rfl, rfl⟩⟩,
      (signedArithInvolution_eq_self_iff _).mpr rfl⟩
  left_inv p := by
    apply Subtype.ext
    have hj0 : p.1.j.1 = 0 := (signedArithInvolution_eq_self_iff p.1).mp p.2
    have hi0 : p.1.i.1 = 0 := by
      rcases p.1.hi with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · omega
    ext
    · rfl
    · exact hj0.symm
    · exact hi0.symm
  right_inv _ := rfl

private def signedArithFiberEquiv {k s k' k'' n : ℕ}
    (hk's : k' ≤ s) (hk : k = k' + s * k'') (i : Fin (k'' + 1)) :
    { p : SignedArithPair k s n k'' // p.i = i } ≃
      { w : Word k n // EndsOnlyArithProg s i.1 w ∨ EndsOnlyArithProg s (i.1 + 1) w } where
  toFun p :=
    ⟨p.1.w, by
      have hip : p.1.i.1 = i.1 := congrArg Fin.val p.2
      rcases p.1.hi with ⟨hj0, hi0⟩ | ⟨hj1, hcase⟩
      · have hi' : i.1 = 0 := by omega
        have hw := p.1.hw
        rw [hj0, ← hi'] at hw
        exact Or.inl hw
      · rcases hcase with hprev | hcurr
        · have hj' : p.1.j.1 = i.1 + 1 := by omega
          have hw := p.1.hw
          rw [hj'] at hw
          exact Or.inr hw
        · have hj' : p.1.j.1 = i.1 := by omega
          have hw := p.1.hw
          rw [hj'] at hw
          exact Or.inl hw⟩
  invFun w :=
    if h : EndsOnlyArithProg s i.1 w.1 then
      ⟨⟨w.1, i, i, h, by
          by_cases hi0 : i.1 = 0
          · exact Or.inl ⟨hi0, hi0⟩
          · exact Or.inr ⟨by omega, Or.inr rfl⟩⟩, rfl⟩
    else
      have h1 : EndsOnlyArithProg s (i.1 + 1) w.1 := w.2.resolve_left h
      have hlt : i.1 + 1 < k'' + 1 := by
        by_contra hge
        have htop : k'' + 1 ≤ i.1 + 1 := by omega
        exact not_endsWithArithProg_of_mul_ge (by nlinarith) w.1 h1.1
      ⟨⟨w.1, ⟨i.1 + 1, hlt⟩, i, h1, Or.inr ⟨Nat.succ_pos _, Or.inl (by simp)⟩⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    ext
    · dsimp only
      split_ifs <;> rfl
    · dsimp only
      have hip : p.1.i.1 = i.1 := congrArg Fin.val p.2
      by_cases h : EndsOnlyArithProg s i.1 p.1.w
      · simp only [h, ↓reduceDIte]
        have hcnt1 := p.1.hw.2.2
        have hcnt2 := h.2.2
        omega
      · simp only [h, ↓reduceDIte]
        rcases p.1.hi with ⟨hj0, hi0⟩ | ⟨hj1, hcase⟩
        · exfalso
          apply h
          have hi' : i.1 = 0 := by omega
          have hw := p.1.hw
          rwa [hj0, ← hi'] at hw
        · rcases hcase with hprev | hcurr
          · omega
          · exfalso
            apply h
            have hj' : p.1.j.1 = i.1 := by omega
            have hw := p.1.hw
            rwa [hj'] at hw
    · dsimp only
      split_ifs <;> exact (congrArg Fin.val p.2).symm
  right_inv w := by
    apply Subtype.ext
    dsimp only
    split_ifs <;> rfl

/-- Combinatorial proof of the $q = 0$ recurrence `\eqref{analtrecq=0}` over any commutative ring
`R`, proved directly via the sign-reversing involution `signedArithInvolution` on
`SignedArithPair` ($\mathcal{E}_n$) and the decomposition bijection `\eqref{formofpi}`. -/
theorem wordAscPoly_zero_alt_recurrence_comb {R : Type*} [CommRing R] {k s k' k'' n : ℕ}
    (hk's : k' ≤ s) (hk : k = k' + s * k'') (hn : k'' + 1 ≤ n) :
    wordAscPoly R k s n 0 =
      ∑ i ∈ Finset.range (k'' + 1),
        (-1 : R) ^ i * ((k : R) - (i : R) * (s : R)) * wordAscPoly R k s (n - i - 1) 0 := by
  have hZ :
      (wordAscPoly ℕ k s n 0 : ℤ) =
        ∑ i ∈ Finset.range (k'' + 1),
          (-1 : ℤ) ^ i * ((k : ℤ) - (i : ℤ) * (s : ℤ)) *
            (wordAscPoly ℕ k s (n - i - 1) 0 : ℤ) := by
    have hway1 :
        (∑ p : SignedArithPair k s n k'', signedArithSign p) =
          (wordAscPoly ℕ k s n 0 : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : SignedArithPair k s n k'' ↦ signedArithInvolution p = p)]
      have hcancel :
          (∑ p ∈ Finset.univ.filter
              (fun p : SignedArithPair k s n k'' ↦ ¬ signedArithInvolution p = p),
            signedArithSign p) = 0 := by
        refine Finset.sum_involution (fun p _ ↦ signedArithInvolution p) ?_ ?_ ?_ ?_
        · intro p hp
          rw [signedArithInvolution_neg_sign_of_not_fixed (Finset.mem_filter.mp hp).2,
            add_neg_cancel]
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro heq
          apply hp
          simpa [signedArithInvolution_involutive k s n k'' p] using
            congrArg signedArithInvolution heq
        · intro p _
          exact signedArithInvolution_involutive k s n k'' p
      have hfixed :
          (∑ p ∈ Finset.univ.filter
              (fun p : SignedArithPair k s n k'' ↦ signedArithInvolution p = p),
            signedArithSign p) =
          (wordAscPoly ℕ k s n 0 : ℤ) := by
        have h1 : ∀ p ∈ Finset.univ.filter
              (fun p : SignedArithPair k s n k'' ↦ signedArithInvolution p = p),
            signedArithSign p = 1 := by
          intro p hp
          have hj0 : p.j.1 = 0 :=
            (signedArithInvolution_eq_self_iff p).mp (Finset.mem_filter.mp hp).2
          have hi0 : p.i.1 = 0 := by
            rcases p.hi with ⟨_, h⟩ | ⟨h1, _⟩
            · exact h
            · omega
          rw [signedArithSign_def, hi0, pow_zero]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Fintype.card_subtype, Fintype.card_congr (signedArithFixedEquiv k s n k'' (by omega)),
          Fintype.card_subtype, ← wordAscPoly_zero_eq_card]
      rw [hfixed, hcancel, add_zero]
    have hway2 :
        (∑ p : SignedArithPair k s n k'', signedArithSign p) =
          ∑ i ∈ Finset.range (k'' + 1),
            (-1 : ℤ) ^ i * ((k : ℤ) - (i : ℤ) * (s : ℤ)) *
              (wordAscPoly ℕ k s (n - i - 1) 0 : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : SignedArithPair k s n k'' ↦ p.i)
        (fun _ _ ↦ Finset.mem_univ _), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun ii _ ↦ ?_
      have hconst : ∀ p ∈ Finset.univ.filter (fun p : SignedArithPair k s n k'' ↦ p.i = ii),
          signedArithSign p = (-1 : ℤ) ^ ii.1 := by
        intro p hp
        rw [signedArithSign_def, (Finset.mem_filter.mp hp).2]
      have hcard_fiber :
          (Finset.univ.filter (fun p : SignedArithPair k s n k'' ↦ p.i = ii)).card =
            (k - ii.1 * s) * wordAscPoly ℕ k s (n - ii.1 - 1) 0 := by
        rw [← Fintype.card_subtype,
          Fintype.card_congr (signedArithFiberEquiv hk's hk ii),
          Fintype.card_congr (endsOnlyArithProgUnionEquiv s ii.1 k n (by omega)),
          Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, ← wordAscPoly_zero_eq_card,
          mul_comm]
      have hle_is : ii.1 * s ≤ k := by have := ii.isLt; nlinarith
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_fiber,
        Nat.cast_mul, Nat.cast_sub hle_is, Nat.cast_mul]
      ring
    exact hway1.symm.trans hway2
  have hcast := congrArg (Int.cast (R := R)) hZ
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sub,
    Int.cast_natCast] at hcast
  simp only [wordAscPoly_zero_cast] at hcast
  exact hcast

/-! ## Direct combinatorial proofs of Corollary 3.1 -/

private theorem card_avoid_end_eq_of_lt {k s n : ℕ} (a : Fin k) (ha : a.1 < s) :
    (Finset.univ.filter fun w : Word k (n + 1) ↦
      ascDiffCount s w = 0 ∧ w (Fin.last n) = a).card =
      (Finset.univ.filter fun w : Word k n ↦ ascDiffCount s w = 0).card := by
  refine (Finset.card_bij (fun u _ ↦ Fin.snoc u a) ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last, and_true] at hu ⊢
    cases n with
    | zero => simp
    | succ m =>
      rw [ascDiffCount_snoc, hu, ite_eq_right_iff.mpr (by omega)]
  · intro u₁ _ u₂ _ h
    funext i
    simpa using congrFun h i.castSucc
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨Fin.init w, ?_, by rw [← hw.2, Fin.snoc_init_self]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases n with
    | zero => simp
    | succ m =>
      have hsn : ascDiffCount s (Fin.snoc (Fin.init w) (w (Fin.last (m + 1)))) = 0 := by
        rw [Fin.snoc_init_self]
        exact hw.1
      rw [ascDiffCount_snoc] at hsn
      omega

private theorem card_avoid_end_eq_sub {k s n : ℕ} (a : Fin k) (ha : s ≤ a.1) :
    (Finset.univ.filter fun w : Word k (n + 2) ↦
      ascDiffCount s w = 0 ∧ w (Fin.last (n + 1)) = a).card +
      (Finset.univ.filter fun w : Word k (n + 1) ↦
        ascDiffCount s w = 0 ∧ w (Fin.last n) = ⟨a.1 - s, by omega⟩).card =
      (Finset.univ.filter fun w : Word k (n + 1) ↦ ascDiffCount s w = 0).card := by
  let b : Fin k := ⟨a.1 - s, by omega⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun u : Word k (n + 1) ↦ ascDiffCount s u = 0 ∧ u (Fin.last n) ≠ b)
      (Finset.univ.filter fun u : Word k (n + 1) ↦ ascDiffCount s u = 0 ∧ u (Fin.last n) = b) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2
  have hunion :
      (Finset.univ.filter fun u : Word k (n + 1) ↦ ascDiffCount s u = 0 ∧ u (Fin.last n) ≠ b) ∪
      (Finset.univ.filter fun u : Word k (n + 1) ↦ ascDiffCount s u = 0 ∧ u (Fin.last n) = b) =
      Finset.univ.filter fun u : Word k (n + 1) ↦ ascDiffCount s u = 0 := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hbij :
      (Finset.univ.filter fun w : Word k (n + 2) ↦
        ascDiffCount s w = 0 ∧ w (Fin.last (n + 1)) = a).card =
      (Finset.univ.filter fun u : Word k (n + 1) ↦
        ascDiffCount s u = 0 ∧ u (Fin.last n) ≠ b).card := by
    refine (Finset.card_bij (fun u _ ↦ Fin.snoc u a) ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last, and_true] at hu ⊢
      have hne : ¬ ((a : ℕ) = (u (Fin.last n) : ℕ) + s) := fun heq ↦
        hu.2 (Fin.ext (by simp only [b]; omega))
      rw [ascDiffCount_snoc, hu.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    · intro u₁ _ u₂ _ h
      funext i
      simpa using congrFun h i.castSucc
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨Fin.init w, ?_, by rw [← hw.2, Fin.snoc_init_self]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsn : ascDiffCount s (Fin.snoc (Fin.init w) a) = 0 := by
        rw [← hw.2, Fin.snoc_init_self]; exact hw.1
      rw [ascDiffCount_snoc] at hsn
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hcond : (a : ℕ) = (Fin.init w (Fin.last n) : ℕ) + s := by
        rw [heq]; simp only [b]; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hsn
      omega
  rw [hbij, ← Finset.card_union_of_disjoint hdisj, hunion]

private theorem sum_card_avoid_end (k s n : ℕ) :
    (∑ a : Fin k,
      (Finset.univ.filter fun w : Word k (n + 1) ↦
        ascDiffCount s w = 0 ∧ w (Fin.last n) = a).card) =
      (Finset.univ.filter fun w : Word k (n + 1) ↦ ascDiffCount s w = 0).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter fun w : Word k (n + 1) ↦ ascDiffCount s w = 0)
    (Finset.univ : Finset (Fin k))
    (fun w ↦ w (Fin.last n))
  simp only [Finset.mem_univ, Finset.filter_filter, and_true] at h
  exact h

private theorem card_avoid_zero (k s : ℕ) :
    (Finset.univ.filter fun w : Word k 0 ↦ ascDiffCount s w = 0).card = 1 := by
  rw [Finset.filter_true_of_mem (fun w _ ↦ ascDiffCount_zero s w), Finset.card_univ]
  change Fintype.card (Fin 0 → Fin k) = 1
  simp

private theorem card_avoid_one (k s : ℕ) :
    (Finset.univ.filter fun w : Word k 1 ↦ ascDiffCount s w = 0).card = k := by
  rw [Finset.filter_true_of_mem (fun w _ ↦ ascDiffCount_one s w), Finset.card_univ]
  change Fintype.card (Fin 1 → Fin k) = k
  simp

/-- Direct subtraction recurrence for $k = 3, s = 2$ (Section 6, Proof of Corollary 3.1):
$u_{n+2} = 3 u_{n+1} - u_n$. -/
theorem card_avoids13_recurrence (n : ℕ) :
    (Finset.univ.filter fun w : Word 3 (n + 2) ↦ ascDiffCount 2 w = 0).card =
      3 * (Finset.univ.filter fun w : Word 3 (n + 1) ↦ ascDiffCount 2 w = 0).card -
        (Finset.univ.filter fun w : Word 3 n ↦ ascDiffCount 2 w = 0).card := by
  let u (m : ℕ) := (Finset.univ.filter fun w : Word 3 m ↦ ascDiffCount 2 w = 0).card
  let e (m : ℕ) (a : Fin 3) :=
    (Finset.univ.filter fun w : Word 3 (m + 1) ↦ ascDiffCount 2 w = 0 ∧ w (Fin.last m) = a).card
  have hsum : e (n + 1) 0 + e (n + 1) 1 + e (n + 1) 2 = u (n + 2) := by
    simpa [u, e, Fin.sum_univ_three] using sum_card_avoid_end 3 2 (n + 1)
  have h0 : e (n + 1) 0 = u (n + 1) := card_avoid_end_eq_of_lt (k := 3) (s := 2) 0 (by decide)
  have h1 : e (n + 1) 1 = u (n + 1) := card_avoid_end_eq_of_lt (k := 3) (s := 2) 1 (by decide)
  have h2 : e (n + 1) 2 + e n 0 = u (n + 1) :=
    card_avoid_end_eq_sub (k := 3) (s := 2) (n := n) 2 (by decide)
  have h20 : e n 0 = u n := card_avoid_end_eq_of_lt (k := 3) (s := 2) 0 (by decide)
  change u (n + 2) = 3 * u (n + 1) - u n
  omega

/-- Direct combinatorial proof of Corollary 3.1, $k = 3, s = 2$:
$a_n^{(3,2)}(0) = F_{2n+2}$. -/
theorem card_avoids13_eq_fib_comb (n : ℕ) :
    (Finset.univ.filter fun w : Word 3 n ↦ ascDiffCount 2 w = 0).card = Nat.fib (2 * n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [card_avoid_zero]; decide
  | one => rw [card_avoid_one]; decide
  | more m ih0 ih1 =>
    rw [card_avoids13_recurrence m, ih1, ih0]
    have h1 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := Nat.fib_add_two
    have h2 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := Nat.fib_add_two
    have h3 : Nat.fib (2 * m + 6) = Nat.fib (2 * m + 4) + Nat.fib (2 * m + 5) := Nat.fib_add_two
    rw [show 2 * (m + 2) + 2 = 2 * m + 6 by omega, show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
    omega

/-- Direct subtraction recurrence for $k = 4, s = 2$ (Section 6, Proof of Corollary 3.1):
$u_{n+2} = 4 u_{n+1} - 2 u_n$. -/
theorem card_avoids13And24_recurrence (n : ℕ) :
    (Finset.univ.filter fun w : Word 4 (n + 2) ↦ ascDiffCount 2 w = 0).card =
      4 * (Finset.univ.filter fun w : Word 4 (n + 1) ↦ ascDiffCount 2 w = 0).card -
        2 * (Finset.univ.filter fun w : Word 4 n ↦ ascDiffCount 2 w = 0).card := by
  let u (m : ℕ) := (Finset.univ.filter fun w : Word 4 m ↦ ascDiffCount 2 w = 0).card
  let e (m : ℕ) (a : Fin 4) :=
    (Finset.univ.filter fun w : Word 4 (m + 1) ↦ ascDiffCount 2 w = 0 ∧ w (Fin.last m) = a).card
  have hsum : e (n + 1) 0 + e (n + 1) 1 + e (n + 1) 2 + e (n + 1) 3 = u (n + 2) := by
    simpa [u, e, Fin.sum_univ_four] using sum_card_avoid_end 4 2 (n + 1)
  have h0 : e (n + 1) 0 = u (n + 1) := card_avoid_end_eq_of_lt (k := 4) (s := 2) 0 (by decide)
  have h1 : e (n + 1) 1 = u (n + 1) := card_avoid_end_eq_of_lt (k := 4) (s := 2) 1 (by decide)
  have h2 : e (n + 1) 2 + e n 0 = u (n + 1) :=
    card_avoid_end_eq_sub (k := 4) (s := 2) (n := n) 2 (by decide)
  have h3 : e (n + 1) 3 + e n 1 = u (n + 1) :=
    card_avoid_end_eq_sub (k := 4) (s := 2) (n := n) 3 (by decide)
  have h20 : e n 0 = u n := card_avoid_end_eq_of_lt (k := 4) (s := 2) 0 (by decide)
  have h31 : e n 1 = u n := card_avoid_end_eq_of_lt (k := 4) (s := 2) 1 (by decide)
  change u (n + 2) = 4 * u (n + 1) - 2 * u n
  omega

/-- Direct combinatorial proof of Corollary 3.1, $k = 4, s = 2$:
$a_n^{(4,2)}(0) = \mathrm{A007070}(n)$. -/
theorem card_avoids13And24_eq_seqA007070_comb (n : ℕ) :
    (Finset.univ.filter fun w : Word 4 n ↦ ascDiffCount 2 w = 0).card = seqA007070 n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [card_avoid_zero]; simp
  | one => rw [card_avoid_one]; simp
  | more m ih0 ih1 =>
    rw [card_avoids13And24_recurrence m, ih1, ih0, seqA007070_add_two]

/-- Direct subtraction recurrence for $k = 5, s = 2$ (Section 6, Proof of Corollary 3.1):
$u_{n+3} = 5 u_{n+2} - 3 u_{n+1} + u_n$. -/
theorem card_avoids5_2_recurrence (n : ℕ) :
    (Finset.univ.filter fun w : Word 5 (n + 3) ↦ ascDiffCount 2 w = 0).card =
      5 * (Finset.univ.filter fun w : Word 5 (n + 2) ↦ ascDiffCount 2 w = 0).card -
        3 * (Finset.univ.filter fun w : Word 5 (n + 1) ↦ ascDiffCount 2 w = 0).card +
        (Finset.univ.filter fun w : Word 5 n ↦ ascDiffCount 2 w = 0).card := by
  let u (m : ℕ) := (Finset.univ.filter fun w : Word 5 m ↦ ascDiffCount 2 w = 0).card
  let e (m : ℕ) (a : Fin 5) :=
    (Finset.univ.filter fun w : Word 5 (m + 1) ↦ ascDiffCount 2 w = 0 ∧ w (Fin.last m) = a).card
  have hsum :
      e (n + 2) 0 + e (n + 2) 1 + e (n + 2) 2 + e (n + 2) 3 + e (n + 2) 4 = u (n + 3) := by
    simpa [u, e, Fin.sum_univ_five] using sum_card_avoid_end 5 2 (n + 2)
  have h0 : e (n + 2) 0 = u (n + 2) := card_avoid_end_eq_of_lt (k := 5) (s := 2) 0 (by decide)
  have h1 : e (n + 2) 1 = u (n + 2) := card_avoid_end_eq_of_lt (k := 5) (s := 2) 1 (by decide)
  have h2 : e (n + 2) 2 + e (n + 1) 0 = u (n + 2) :=
    card_avoid_end_eq_sub (k := 5) (s := 2) (n := n + 1) 2 (by decide)
  have h3 : e (n + 2) 3 + e (n + 1) 1 = u (n + 2) :=
    card_avoid_end_eq_sub (k := 5) (s := 2) (n := n + 1) 3 (by decide)
  have h4 : e (n + 2) 4 + e (n + 1) 2 = u (n + 2) :=
    card_avoid_end_eq_sub (k := 5) (s := 2) (n := n + 1) 4 (by decide)
  have h20 : e (n + 1) 0 = u (n + 1) := card_avoid_end_eq_of_lt (k := 5) (s := 2) 0 (by decide)
  have h31 : e (n + 1) 1 = u (n + 1) := card_avoid_end_eq_of_lt (k := 5) (s := 2) 1 (by decide)
  have h42 : e (n + 1) 2 + e n 0 = u (n + 1) :=
    card_avoid_end_eq_sub (k := 5) (s := 2) (n := n) 2 (by decide)
  have h420 : e n 0 = u n := card_avoid_end_eq_of_lt (k := 5) (s := 2) 0 (by decide)
  change u (n + 3) = 5 * u (n + 2) - 3 * u (n + 1) + u n
  omega

/-- Direct combinatorial proof of Corollary 3.1, $k = 5, s = 2$:
$a_n^{(5,2)}(0) = \mathrm{A200676}(n + 3)$. -/
theorem card_avoids5_2_eq_seqA200676_comb (n : ℕ) :
    (Finset.univ.filter fun w : Word 5 n ↦ ascDiffCount 2 w = 0).card = seqA200676 (n + 3) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => rw [card_avoid_zero]; simp
    | 1 => rw [card_avoid_one]; simp
    | 2 =>
      let u (t : ℕ) := (Finset.univ.filter fun w : Word 5 t ↦ ascDiffCount 2 w = 0).card
      let e (t : ℕ) (a : Fin 5) :=
        (Finset.univ.filter fun w : Word 5 (t + 1) ↦
          ascDiffCount 2 w = 0 ∧ w (Fin.last t) = a).card
      have h1_end : ∀ a : Fin 5, e 0 a = 1 := by
        intro a
        have hsing : (Finset.univ.filter fun w : Word 5 1 ↦
            ascDiffCount 2 w = 0 ∧ w (Fin.last 0) = a) = {fun _ ↦ a} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            ascDiffCount_one, true_and]
          constructor
          · intro h; funext i; fin_cases i; exact h
          · rintro rfl; rfl
        exact (congrArg Finset.card hsing).trans (Finset.card_singleton _)
      have hu1 : u 1 = 5 := card_avoid_one 5 2
      have hsum : e 1 0 + e 1 1 + e 1 2 + e 1 3 + e 1 4 = u 2 := by
        simpa [u, e, Fin.sum_univ_five] using sum_card_avoid_end 5 2 1
      have h0 : e 1 0 = u 1 := card_avoid_end_eq_of_lt (k := 5) (s := 2) 0 (by decide)
      have h1 : e 1 1 = u 1 := card_avoid_end_eq_of_lt (k := 5) (s := 2) 1 (by decide)
      have h2 : e 1 2 + e 0 0 = u 1 :=
        card_avoid_end_eq_sub (k := 5) (s := 2) (n := 0) 2 (by decide)
      have h3 : e 1 3 + e 0 1 = u 1 :=
        card_avoid_end_eq_sub (k := 5) (s := 2) (n := 0) 3 (by decide)
      have h4 : e 1 4 + e 0 2 = u 1 :=
        card_avoid_end_eq_sub (k := 5) (s := 2) (n := 0) 4 (by decide)
      have h00 := h1_end 0
      have h01 := h1_end 1
      have h02 := h1_end 2
      have hs5 : seqA200676 (2 + 3) = 22 := by simp
      change u 2 = seqA200676 (2 + 3)
      omega
    | r + 3 =>
      rw [card_avoids5_2_recurrence r, ih (r + 2) (by omega), ih (r + 1) (by omega),
        ih r (by omega), show r + 3 + 3 = r + 6 by omega, show r + 2 + 3 = r + 5 by omega,
        show r + 1 + 3 = r + 4 by omega, seqA200676_add_six]

end Papers.arxiv_2504_03013
