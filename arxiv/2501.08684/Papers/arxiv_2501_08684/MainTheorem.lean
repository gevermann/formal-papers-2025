module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Wolnik, Anna Nenca, Pedro Paulo
   Balbi, Bernard De Baets, "Cellular automata can really solve the parity problem",
   arXiv:2501.08684, https://arxiv.org/abs/2501.08684. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08684.Defs
public import Papers.arxiv_2501_08684.ParityAndFixedPoints
public import Papers.arxiv_2501_08684.SwitchDynamics
public import Papers.arxiv_2501_08684.OrderedBlocks

/-!
# Main Theorem: The Corrected BFO Rule Solves the Parity Problem

This module combines the parity conservation and fixed-point theorems (`ParityAndFixedPoints`),
the switch monotonicity and AT-pair dynamics (`SwitchDynamics`), and the non-persistence of ordered
blocks (`OrderedBlocks`) to prove the main theorem: the corrected radius-4 BFO cellular automaton
solves the parity problem on all odd-length cyclic configurations. It also formalizes the
Section 4 constant-switch characterizations and verifies the period-13 failure of the original
unreflected BFO rule on `0001110101001` from Figure 1.

## Main declarations

* `Papers.arxiv_2501_08684.constantSwitches_no_forbidden_patterns`,
  `Papers.arxiv_2501_08684.constantSwitches_alwaysNoForbidden`: constant-switch orbits avoid
  all forbidden AT domains and merging `T₁,₂`/`T₃,₄` pairs.
* `Papers.arxiv_2501_08684.thm_5_12`: full constant-switch domain exclusion and ordered-block
  persistence theorem.
* `Papers.arxiv_2501_08684.lem_alter`, `Papers.arxiv_2501_08684.lem_D56`,
  `Papers.arxiv_2501_08684.lem_longer`, `Papers.arxiv_2501_08684.prop_snakes`,
  `Papers.arxiv_2501_08684.cor_snakes`: constant-switch (`X_s`) versions of the Section 4
  ordered-block results.
* `Papers.arxiv_2501_08684.constantSwitches_iff_isHomogeneous`: a configuration on an odd-length
  cyclic grid has constant switch count along its orbit iff it is homogeneous.
* `Papers.arxiv_2501_08684.bfo_eventually_isHomogeneous`: every odd-length cyclic configuration
  reaches a homogeneous configuration in finite time under `bfoRule`.
* `Papers.arxiv_2501_08684.bfo_solves_parity_problem`: the corrected BFO rule solves the parity
  problem (`SolvesParityProblem 4 bfoLocalRule`).
* `Papers.arxiv_2501_08684.origBfoLocalRule`,
  `Papers.arxiv_2501_08684.not_solvesParityProblem_origBfoLocalRule`: the original BFO rule
  does not solve the parity problem, witnessed by its period-13 orbit on `0001110101001`.

## Source correspondence

Corresponds to Section 4 and Section 2 of
`cellular_automata_can_really_solve_the_parity_problem_ver2.tex` (`arXiv:2501.08684`):

- Proposition `\label{thm:5-12}`: `thm_5_12`.
- Lemma `\label{lem:alter}`: `lem_alter`.
- Lemma `\label{lem:D56}`: `lem_D56`.
- Lemma `\label{lem:longer}`: `lem_longer`.
- Proposition `\label{lem:snakes}`: `prop_snakes`.
- Corollary `\label{cor:snakes}`: `cor_snakes`.
- Main Theorem `\label{main}`: `bfo_eventually_isHomogeneous`, `bfo_solves_parity_problem`.
- Figure `\label{fig:ts-diagram}` (right column) and Section 5 transition-count remark:
  `origBfoLocalRule`, `origBfo_period_13_fig1`, `not_solvesParityProblem_origBfoLocalRule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_08684

/-! ### Constant-switch characterizations and Section 4 results -/

section ConstantSwitchResults

/-- A configuration with constant switch count avoids all forbidden domains `D₅,₆ʳ`, `D₇,₈`,
`D₉,₁₀ʳ`, `D₉,₁₂ʳ` as well as merging `T₁,₂` and `T₃,₄` pairs. -/
theorem constantSwitches_no_forbidden_patterns {n : ℕ} [NeZero n] {x : Config n}
    (hx : ConstantSwitches x) : NoForbiddenPatterns x := by
  have hx' := (constantSwitches_def x).mp hx
  have h1 : switchCount (bfoRule x) = switchCount x := by
    simpa [Function.iterate_one] using hx' 1
  have h2 : switchCount ((bfoRule)^[2] x) = switchCount x := hx' 2
  have hd := (bfo_switch_dynamics x).2
  rw [noForbiddenPatterns_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hlt := hd (Or.inl ⟨p, hp⟩)
    omega
  · intro p hp
    rcases (hasD78_iff_hasD78r_or_hasD78b x p).mp hp with hr | hb
    · have hlt := hd (Or.inr (Or.inl ⟨p, hr⟩))
      omega
    · have hlt2 := ((lem_t7t8 x p).2.2 hb).2
      omega
  · intro p hp
    have hlt := hd (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))
    omega
  · intro p hp
    have hlt := hd (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩))))
    omega
  · intro p hp
    have hlt := hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))))
    omega
  · intro p hp
    have hlt := hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp⟩)))))
    omega

/-- Every configuration in `X_s` (`ConstantSwitches`) avoids forbidden patterns at every iterate
along its forward orbit. -/
theorem constantSwitches_alwaysNoForbidden {n : ℕ} [NeZero n] {x : Config n}
    (hx : ConstantSwitches x) : AlwaysNoForbidden x :=
  (alwaysNoForbidden_def x).mpr fun t ↦
    constantSwitches_no_forbidden_patterns (constantSwitches_bfoRule_iterate t hx)

/-- If `x` has constant switch count, then `x` avoids `D₅,₆ʳ`, `D₇,₈`, `D₉,₁₀ʳ`, `D₉,₁₂ʳ`, and
merging `T₁,₂`/`T₃,₄` actions, and every ordered block in `x` persists in an ordered block of
`bfoRule x`. -/
theorem thm_5_12 {n : ℕ} [NeZero n] {x : Config n} (hx : ConstantSwitches x) :
    NoForbiddenPatterns x ∧
      ∀ i : ZMod n, ∀ k : ℕ, IsOrderedBlock x i k →
        ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
          IsOrderedBlock (bfoRule x) (i - (2 * a : ℕ)) (k + a + b) := by
  have hnf := constantSwitches_no_forbidden_patterns hx
  exact ⟨hnf, fun i k hob ↦ orderedBlock_step hnf hob⟩

/-- If `x` has constant switch count on an odd-length grid, then `x` does not contain `010101`.
-/
theorem lem_alter {n : ℕ} [NeZero n] (hn : Odd n) {x : Config n} (hx : ConstantSwitches x)
    (i : ZMod n) :
    ¬ (x i = false ∧ x (i + 1) = true ∧ x (i + 2) = false ∧
      x (i + 3) = true ∧ x (i + 4) = false ∧ x (i + 5) = true) :=
  no_010101_of_noForbidden hn (constantSwitches_no_forbidden_patterns hx) i

/-- In a constant-switch configuration, an ordered block cannot contain `001100`, and a maximal
ordered block cannot end with `0011`. -/
theorem lem_D56 {n : ℕ} [NeZero n] {x : Config n} (hx : ConstantSwitches x)
    {i : ZMod n} {k : ℕ} :
    (IsOrderedBlock x i k →
      ∀ d : ℕ, d + 5 ≤ 2 * k + 1 →
        ¬ (x (i + (d : ℕ)) = false ∧ x (i + (d + 1 : ℕ)) = false ∧
          x (i + (d + 2 : ℕ)) = true ∧ x (i + (d + 3 : ℕ)) = true ∧
          x (i + (d + 4 : ℕ)) = false ∧ x (i + (d + 5 : ℕ)) = false)) ∧
    (IsMaximalOrderedBlock x i k →
      ¬ (x (i + (2 * k - 2 : ℕ)) = false ∧ x (i + (2 * k - 1 : ℕ)) = false ∧
        x (i + (2 * k : ℕ)) = true ∧ x (i + (2 * k + 1 : ℕ)) = true)) := by
  have hnf := constantSwitches_no_forbidden_patterns hx
  refine ⟨fun _ d _ h ↦ ?_, fun hmax ↦ maximalOrderedBlock_not_end_0011 hnf hmax⟩
  apply no_001100_of_noForbidden hnf (i + (d : ℕ))
  simpa only [add_assoc, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h

/-- If a maximal ordered block in a constant-switch configuration ends with `11`, then `bfoRule x`
contains a strictly longer ordered block. -/
theorem lem_longer {n : ℕ} [NeZero n] {x : Config n} (hx : ConstantSwitches x)
    {i : ZMod n} {k : ℕ} (hmax : IsMaximalOrderedBlock x i k)
    (h1 : x (i + (2 * k : ℕ)) = true) (h2 : x (i + (2 * k + 1 : ℕ)) = true) :
    ∃ i' : ZMod n, ∃ k' : ℕ, k < k' ∧ IsOrderedBlock (bfoRule x) i' k' :=
  maximalOrderedBlock_not_end_11_step (constantSwitches_no_forbidden_patterns hx) hmax h1 h2

/-- A constant-switch configuration on an odd-length grid contains no ordered blocks. -/
theorem prop_snakes {n : ℕ} [NeZero n] (hn : Odd n) {x : Config n} (hx : ConstantSwitches x) :
    ∀ (i : ZMod n) (k : ℕ), ¬ IsOrderedBlock x i k :=
  no_orderedBlock_of_alwaysNoForbidden hn (constantSwitches_alwaysNoForbidden hx)

/-- A constant-switch configuration on an odd-length grid contains none of `D₅,₆ᵇ`, `D₉,₁₀ᵇ`,
`D₉,₁₀ʳᵇ`, `D₉,₁₁`, or `D₉,₁₂ᵇ`. -/
theorem cor_snakes {n : ℕ} [NeZero n] (hn : Odd n) {x : Config n} (hx : ConstantSwitches x)
    (p : ZMod n) :
    ¬ HasD56b x p ∧ ¬ HasD910b x p ∧ ¬ HasD910rb x p ∧ ¬ HasD911 x p ∧ ¬ HasD912b x p :=
  no_forbidden_box_domains_of_alwaysNoForbidden hn (constantSwitches_alwaysNoForbidden hx) p

end ConstantSwitchResults

/-! ### Proof of the main theorem -/

section MainProof

private lemma bfoRule_constConfig {n : ℕ} (b : Bool) :
    bfoRule (constConfig n b) = constConfig n b := by
  funext i
  rw [bfoRule_eq_iff, bfoFlip_def]
  simp only [at1_cyclicWindow, at2_cyclicWindow, at3_cyclicWindow, at4_cyclicWindow,
    at5_cyclicWindow, at6_cyclicWindow, at7_cyclicWindow, at8_cyclicWindow,
    at9_cyclicWindow, at10_cyclicWindow, at11_cyclicWindow, at12_cyclicWindow,
    constConfig_apply]
  cases b <;> rfl

private lemma bfoRule_iterate_of_isHomogeneous {n : ℕ} {x : Config n}
    (hx : IsHomogeneous x) (t : ℕ) : (bfoRule)^[t] x = x := by
  have hfix : bfoRule x = x := by
    rcases hx with rfl | rfl <;> exact bfoRule_constConfig _
  induction t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]

private lemma at5_through_at12_false_of_constantSwitches {n : ℕ} [NeZero n] (hn : Odd n)
    {y : Config n} (hy : ConstantSwitches y) (i : ZMod n) :
    at5 (cyclicWindow 4 y i) = false ∧ at6 (cyclicWindow 4 y i) = false ∧
      at7 (cyclicWindow 4 y i) = false ∧ at8 (cyclicWindow 4 y i) = false ∧
      at9 (cyclicWindow 4 y i) = false ∧ at10 (cyclicWindow 4 y i) = false ∧
      at11 (cyclicWindow 4 y i) = false ∧ at12 (cyclicWindow 4 y i) = false := by
  have hnf := (noForbiddenPatterns_def y).mp (constantSwitches_no_forbidden_patterns hy)
  have hcor := cor_snakes hn hy
  have noD56 : ∀ p : ZMod n, ¬ HasD56 y p := fun p h ↦ by
    rcases (hasD56_iff_hasD56r_or_hasD56b y p).mp h with hr | hb
    · exact hnf.1 p hr
    · exact (hcor p).1 hb
  have noD78 : ∀ p : ZMod n, ¬ HasD78 y p := hnf.2.1
  have noD910 : ∀ p : ZMod n, ¬ HasD910 y p := fun p h ↦ by
    rcases (hasD910_iff_variants y p).mp h with hr | hb | hrb
    · exact hnf.2.2.1 p hr
    · exact (hcor p).2.1 hb
    · exact (hcor p).2.2.1 hrb
  have noD911 : ∀ p : ZMod n, ¬ HasD911 y p := fun p h ↦ (hcor p).2.2.2.1 h
  have noD912 : ∀ p : ZMod n, ¬ HasD912 y p := fun p h ↦ by
    rcases (hasD912_iff_hasD912r_or_hasD912b y p).mp h with hr | hb
    · exact hnf.2.2.2.1 p hr
    · exact (hcor p).2.2.2.2 hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at5_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    exact noD56 (i - 1) ⟨htrue.1.1.1, by simpa [sub_add_cancel] using htrue.1.1.2,
      by rw [show i - 1 + 2 = i + 1 by ring]; exact htrue.1.2,
      by rw [show i - 1 + 3 = i + 2 by ring]; exact htrue.2⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at6_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    exact noD56 (i - 2) ⟨htrue.1.1.1,
      by rw [show i - 2 + 1 = i - 1 by ring]; exact htrue.1.1.2,
      by rw [show i - 2 + 2 = i by ring]; exact htrue.1.2,
      by rw [show i - 2 + 3 = i + 1 by ring]; exact htrue.2⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at7_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    exact noD78 (i - 3) ⟨htrue.1.1.1,
      by rw [show i - 3 + 1 = i - 2 by ring]; exact htrue.1.1.2,
      by rw [show i - 3 + 2 = i - 1 by ring]; exact htrue.1.2,
      by rw [show i - 3 + 3 = i by ring]; exact htrue.2.1.1,
      by rw [show i - 3 + 4 = i + 1 by ring]; exact htrue.2.1.2,
      by rw [show i - 3 + 5 = i + 2 by ring]; exact htrue.2.2⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at8_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    exact noD78 (i - 2) ⟨htrue.1.1.1,
      by rw [show i - 2 + 1 = i - 1 by ring]; exact htrue.1.1.2,
      by rw [show i - 2 + 2 = i by ring]; exact htrue.1.2,
      by rw [show i - 2 + 3 = i + 1 by ring]; exact htrue.2.1.1,
      by rw [show i - 2 + 4 = i + 2 by ring]; exact htrue.2.1.2,
      by rw [show i - 2 + 5 = i + 3 by ring]; exact htrue.2.2⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at9_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    cases hy4 : y (i + 4) with
    | false =>
      exact noD910 (i - 1) ⟨htrue.1.1.1, by simpa [sub_add_cancel] using htrue.1.1.2,
        by rw [show i - 1 + 2 = i + 1 by ring]; exact htrue.1.2,
        by rw [show i - 1 + 3 = i + 2 by ring]; exact htrue.2.1,
        by rw [show i - 1 + 4 = i + 3 by ring]; exact htrue.2.2,
        by rw [show i - 1 + 5 = i + 4 by ring]; exact hy4⟩
    | true =>
      cases hy5 : y (i + 5) with
      | true =>
        exact noD911 (i - 1) ⟨htrue.1.1.1, by simpa [sub_add_cancel] using htrue.1.1.2,
          by rw [show i - 1 + 2 = i + 1 by ring]; exact htrue.1.2,
          by rw [show i - 1 + 3 = i + 2 by ring]; exact htrue.2.1,
          by rw [show i - 1 + 4 = i + 3 by ring]; exact htrue.2.2,
          by rw [show i - 1 + 5 = i + 4 by ring]; exact hy4,
          by rw [show i - 1 + 6 = i + 5 by ring]; exact hy5⟩
      | false =>
        exact noD912 (i - 1) ⟨htrue.1.1.1, by simpa [sub_add_cancel] using htrue.1.1.2,
          by rw [show i - 1 + 2 = i + 1 by ring]; exact htrue.1.2,
          by rw [show i - 1 + 3 = i + 2 by ring]; exact htrue.2.1,
          by rw [show i - 1 + 4 = i + 3 by ring]; exact htrue.2.2,
          by rw [show i - 1 + 5 = i + 4 by ring]; exact hy4,
          by rw [show i - 1 + 6 = i + 5 by ring]; exact hy5⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at10_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    exact noD910 (i - 4) ⟨htrue.1.1.1,
      by rw [show i - 4 + 1 = i - 3 by ring]; exact htrue.1.1.2,
      by rw [show i - 4 + 2 = i - 2 by ring]; exact htrue.1.2,
      by rw [show i - 4 + 3 = i - 1 by ring]; exact htrue.2.1.1,
      by rw [show i - 4 + 4 = i by ring]; exact htrue.2.1.2,
      by rw [show i - 4 + 5 = i + 1 by ring]; exact htrue.2.2⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at11_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    exact noD911 (i - 4) ⟨htrue.1.1.1,
      by rw [show i - 4 + 1 = i - 3 by ring]; exact htrue.1.1.2,
      by rw [show i - 4 + 2 = i - 2 by ring]; exact htrue.1.2,
      by rw [show i - 4 + 3 = i - 1 by ring]; exact htrue.2.1.1.1,
      by rw [show i - 4 + 4 = i by ring]; exact htrue.2.1.1.2,
      by rw [show i - 4 + 5 = i + 1 by ring]; exact htrue.2.1.2,
      by rw [show i - 4 + 6 = i + 2 by ring]; exact htrue.2.2⟩
  · by_contra h; have htrue := Bool.eq_true_of_not_eq_false h
    rw [at12_cyclicWindow] at htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    exact noD912 (i - 2) ⟨htrue.1.1.1,
      by rw [show i - 2 + 1 = i - 1 by ring]; exact htrue.1.1.2,
      by rw [show i - 2 + 2 = i by ring]; exact htrue.1.2,
      by rw [show i - 2 + 3 = i + 1 by ring]; exact htrue.2.1.1.1,
      by rw [show i - 2 + 4 = i + 2 by ring]; exact htrue.2.1.1.2,
      by rw [show i - 2 + 5 = i + 3 by ring]; exact htrue.2.1.2,
      by rw [show i - 2 + 6 = i + 4 by ring]; exact htrue.2.2⟩

private def onesCount {n : ℕ} [NeZero n] (x : Config n) : ℕ :=
  (Finset.univ.filter fun i : ZMod n ↦ x i = true).card

private lemma onesCount_le {n : ℕ} [NeZero n] (x : Config n) : onesCount x ≤ n := by
  simpa [onesCount, ZMod.card] using
    Finset.card_filter_le (Finset.univ : Finset (ZMod n)) (fun i ↦ x i = true)

private lemma onesCount_lt_of_constantSwitches {n : ℕ} [NeZero n] (hn : Odd n)
    {y : Config n} (hy : ConstantSwitches y) (hnot : ¬ IsHomogeneous y) :
    onesCount y < onesCount (bfoRule y) := by
  have hmono : ∀ j : ZMod n, y j = true → bfoRule y j = true := by
    intro j hj
    by_contra hyj
    have hfl := bfoRule_eq_false_of_true hj (Bool.eq_false_of_not_eq_true hyj)
    have hat := at5_through_at12_false_of_constantSwitches hn hy j
    rcases hfl with h | h | h | h | h | h | h
    · rw [hat.1] at h; cases h
    · rw [hat.2.1] at h; cases h
    · rw [hat.2.2.2.1] at h; cases h
    · rw [hat.2.2.2.2.1] at h; cases h
    · rw [hat.2.2.2.2.2.1] at h; cases h
    · rw [hat.2.2.2.2.2.2.1] at h; cases h
    · rw [hat.2.2.2.2.2.2.2] at h; cases h
  rcases exists_bfoRule_ne_of_not_isHomogeneous hn hnot with ⟨i, hi⟩
  have hyi_false : y i = false := by
    cases hyi : y i
    · rfl
    · exact absurd (hmono i hyi) (by rw [hyi] at hi; exact hi)
  have hyi_true : bfoRule y i = true := by
    cases hby : bfoRule y i
    · exact absurd hby (by rw [hyi_false] at hi; exact hi)
    · rfl
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hmono j hj.2⟩
  · intro heq
    have hmem : i ∈ Finset.univ.filter fun j : ZMod n ↦ bfoRule y j = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi_true⟩
    rw [← heq, Finset.mem_filter] at hmem
    rw [hyi_false] at hmem
    cases hmem.2

private lemma antitone_nat_eventually_const {f : ℕ → ℕ} (hf : Antitone f) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, f t = f t₀ := by
  classical
  let s : Set ℕ := Set.range f
  have hm_spec : ∃ t₀, f t₀ = Nat.find (⟨f 0, 0, rfl⟩ : ∃ v, v ∈ s) :=
    Nat.find_spec (⟨f 0, 0, rfl⟩ : ∃ v, v ∈ s)
  rcases hm_spec with ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hle : f t ≤ f t₀ := hf ht
  have hge : Nat.find (⟨f 0, 0, rfl⟩ : ∃ v, v ∈ s) ≤ f t := Nat.find_min' _ ⟨t, rfl⟩
  omega

/-- On an odd-length cyclic grid, `x` has constant switch count along its `bfoRule` orbit if
and only if `x` is homogeneous. -/
theorem constantSwitches_iff_isHomogeneous {n : ℕ} [NeZero n] (hn : Odd n) (x : Config n) :
    ConstantSwitches x ↔ IsHomogeneous x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hnot
    have hx' := (constantSwitches_def x).mp hx
    have hall_not : ∀ k : ℕ, ¬ IsHomogeneous ((bfoRule)^[k] x) := by
      intro k hk
      have hsw0 : switchCount ((bfoRule)^[k] x) = 0 :=
        (isHomogeneous_iff_switchCount_eq_zero _).mp hk
      rw [hx' k] at hsw0
      exact hnot ((isHomogeneous_iff_switchCount_eq_zero x).mpr hsw0)
    have hinc : ∀ k : ℕ, onesCount ((bfoRule)^[k] x) < onesCount ((bfoRule)^[k + 1] x) := by
      intro k
      rw [Function.iterate_succ_apply']
      exact onesCount_lt_of_constantSwitches hn (constantSwitches_bfoRule_iterate k hx) (hall_not k)
    have hge : ∀ k : ℕ, k ≤ onesCount ((bfoRule)^[k] x) := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hinc k))
    have hbad := hge (n + 1)
    have hle := onesCount_le ((bfoRule)^[n + 1] x)
    omega
  · rw [constantSwitches_def]
    intro t
    rw [bfoRule_iterate_of_isHomogeneous hx t]

/-- Every odd-length cyclic configuration reaches a homogeneous configuration in finite time under
`bfoRule` and stays there for all subsequent steps. -/
theorem bfo_eventually_isHomogeneous {n : ℕ} [NeZero n] (hn : Odd n) (x : Config n) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, IsHomogeneous ((bfoRule)^[t] x) := by
  have hanti : Antitone (fun t ↦ switchCount ((bfoRule)^[t] x)) :=
    switchCount_bfoRule_iterate_antitone x
  rcases antitone_nat_eventually_const hanti with ⟨t₀, ht₀⟩
  have hcs : ConstantSwitches ((bfoRule)^[t₀] x) := by
    rw [constantSwitches_def]
    intro k
    rw [← Function.iterate_add_apply]
    exact ht₀ (k + t₀) (Nat.le_add_left t₀ k)
  have hhom : IsHomogeneous ((bfoRule)^[t₀] x) :=
    (constantSwitches_iff_isHomogeneous hn _).mp hcs
  refine ⟨t₀, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Function.iterate_add_apply, bfoRule_iterate_of_isHomogeneous hhom k]
  exact hhom

/-- **Main Theorem**: The corrected radius-4 BFO cellular automaton solves the parity problem on
all odd-length cyclic grids. -/
theorem bfo_solves_parity_problem : SolvesParityProblem 4 bfoLocalRule := by
  intro n _ hn x
  rcases bfo_eventually_isHomogeneous hn x with ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hhom := ht₀ t ht
  have hpar := parityBool_bfoRule_iterate t x
  have hrule : cyclicCA 4 bfoLocalRule (n := n) = bfoRule := funext fun y ↦ (bfoRule_def y).symm
  rw [hrule]
  rcases hhom with h0 | h1
  · rw [h0] at hpar ⊢
    rw [parityBool_constConfig_of_odd hn false] at hpar
    rw [← hpar]
  · rw [h1] at hpar ⊢
    rw [parityBool_constConfig_of_odd hn true] at hpar
    rw [← hpar]

end MainProof

/-! ### Counterexample to the original unreflected BFO rule (Figure 1) -/

section OriginalBFO

/-- Original unreflected active transition `T₇` from Betel–de Oliveira–Flocchini:
`[• • 0 1 0 1 0 0 •]`. -/
def origAt7 (w : Fin 9 → Bool) : Bool :=
  (!w 2 && w 3 && !w 4) && (w 5 && !w 6 && !w 7)

/-- Original unreflected active transition `T₈` from Betel–de Oliveira–Flocchini:
`[• 0 1 0 1 0 0 • •]`. -/
def origAt8 (w : Fin 9 → Bool) : Bool :=
  (!w 1 && w 2 && !w 3) && (w 4 && !w 5 && !w 6)

/-- Whether any active transition of the original unreflected BFO rule fires on `w`. -/
def origBfoFlip (w : Fin 9 → Bool) : Bool :=
  at1 w || at2 w || at3 w || at4 w || at5 w || at6 w ||
  origAt7 w || origAt8 w || at9 w || at10 w || at11 w || at12 w

/-- The original unreflected radius-4 BFO local rule. -/
def origBfoLocalRule (w : Fin 9 → Bool) : Bool :=
  xor (w 4) (origBfoFlip w)

/-- The global original unreflected BFO rule on `n`-cell cyclic configurations. -/
def origBfoRule {n : ℕ} (x : Config n) : Config n :=
  cyclicCA 4 origBfoLocalRule x

/-- Definitional expansion of `origAt7`. -/
theorem origAt7_def (w : Fin 9 → Bool) :
    origAt7 w = ((!w 2 && w 3 && !w 4) && (w 5 && !w 6 && !w 7)) := rfl

/-- Definitional expansion of `origAt8`. -/
theorem origAt8_def (w : Fin 9 → Bool) :
    origAt8 w = ((!w 1 && w 2 && !w 3) && (w 4 && !w 5 && !w 6)) := rfl

/-- Definitional expansion of `origBfoFlip`. -/
theorem origBfoFlip_def (w : Fin 9 → Bool) :
    origBfoFlip w = (at1 w || at2 w || at3 w || at4 w || at5 w || at6 w ||
      origAt7 w || origAt8 w || at9 w || at10 w || at11 w || at12 w) := rfl

/-- Definitional expansion of `origBfoLocalRule`. -/
theorem origBfoLocalRule_def (w : Fin 9 → Bool) :
    origBfoLocalRule w = xor (w 4) (origBfoFlip w) := rfl

/-- Definitional expansion of `origBfoRule`. -/
theorem origBfoRule_def {n : ℕ} (x : Config n) :
    origBfoRule x = cyclicCA 4 origBfoLocalRule x := rfl

/-- Figure 1 right column: on the 13-cell configuration `0001110101001`, the original BFO rule
returns to `0001110101001` after 13 steps. -/
theorem origBfo_period_13_fig1 :
    let x₀ := ofBitList 13 [false, false, false, true, true, true, false, true, false, true,
      false, false, true]
    (origBfoRule)^[13] x₀ = x₀ := by
  intro x₀
  have h1 : origBfoRule x₀ = ofBitList 13 [true, true, false, true, false, true, false, false,
      true, false, false, false, true] := by decide
  have h2 : (origBfoRule)^[2] x₀ = ofBitList 13 [false, true, false, false, true, false, false,
      false, true, true, true, false, true] := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1]; decide
  have h3 : (origBfoRule)^[3] x₀ = ofBitList 13 [true, false, false, false, true, true, true,
      false, true, false, true, false, false] := by
    rw [Function.iterate_succ_apply', h2]; decide
  have h4 : (origBfoRule)^[4] x₀ = ofBitList 13 [true, true, true, false, true, false, true,
      false, false, true, false, false, false] := by
    rw [Function.iterate_succ_apply', h3]; decide
  have h5 : (origBfoRule)^[5] x₀ = ofBitList 13 [true, false, true, false, false, true, false,
      false, false, true, true, true, false] := by
    rw [Function.iterate_succ_apply', h4]; decide
  have h6 : (origBfoRule)^[6] x₀ = ofBitList 13 [false, true, false, false, false, true, true,
      true, false, true, false, true, false] := by
    rw [Function.iterate_succ_apply', h5]; decide
  have h7 : (origBfoRule)^[7] x₀ = ofBitList 13 [false, true, true, true, false, true, false,
      true, false, false, true, false, false] := by
    rw [Function.iterate_succ_apply', h6]; decide
  have h8 : (origBfoRule)^[8] x₀ = ofBitList 13 [false, true, false, true, false, false, true,
      false, false, false, true, true, true] := by
    rw [Function.iterate_succ_apply', h7]; decide
  have h9 : (origBfoRule)^[9] x₀ = ofBitList 13 [false, false, true, false, false, false, true,
      true, true, false, true, false, true] := by
    rw [Function.iterate_succ_apply', h8]; decide
  have h10 : (origBfoRule)^[10] x₀ = ofBitList 13 [false, false, true, true, true, false, true,
      false, true, false, false, true, false] := by
    rw [Function.iterate_succ_apply', h9]; decide
  have h11 : (origBfoRule)^[11] x₀ = ofBitList 13 [true, false, true, false, true, false, false,
      true, false, false, false, true, true] := by
    rw [Function.iterate_succ_apply', h10]; decide
  have h12 : (origBfoRule)^[12] x₀ = ofBitList 13 [true, false, false, true, false, false, false,
      true, true, true, false, true, false] := by
    rw [Function.iterate_succ_apply', h11]; decide
  rw [Function.iterate_succ_apply', h12]
  decide

/-- The original unreflected BFO rule does not solve the parity problem. -/
theorem not_solvesParityProblem_origBfoLocalRule :
    ¬ SolvesParityProblem 4 origBfoLocalRule := by
  intro hsol
  let x₀ : Config 13 := ofBitList 13 [false, false, false, true, true, true, false, true,
    false, true, false, false, true]
  rcases hsol 13 (by decide) x₀ with ⟨t₀, ht₀⟩
  have hper : ∀ k : ℕ, (origBfoRule)^[13 * k] x₀ = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
      exact origBfo_period_13_fig1
  have ht := ht₀ (13 * (t₀ + 1)) (by omega)
  change (origBfoRule)^[13 * (t₀ + 1)] x₀ = constConfig 13 (parityBool x₀) at ht
  rw [hper (t₀ + 1)] at ht
  have h0 : x₀ 0 = false := by decide
  have h3 : x₀ 3 = true := by decide
  have hc0 := congrFun ht 0
  have hc3 := congrFun ht 3
  rw [constConfig_apply] at hc0 hc3
  rw [h0] at hc0
  rw [h3] at hc3
  rw [← hc0] at hc3
  cases hc3

end OriginalBFO

end Papers.arxiv_2501_08684
