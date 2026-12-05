module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/
public import Papers.arxiv_2503_04487.NumerationSystems
public import Papers.arxiv_2503_04487.Simplification

/-!
# Main Characterization of Positional Dumont–Thomas Numeration Systems

This module formalizes the main positionality theorem for Dumont–Thomas complement numeration
systems over `ℤ` (`isPositionalInt_dtRepInt_iff`), the column-`-2` refinement (`letterSetE` and
`SatisfiesConditionC`), the technical cropping lemmas (`exists_cropped_left_baseLetterSetE` and
`exists_cropped_right_baseLetterSetE`), and the canonical weight sequences (`mainWeightU`,
`mainWeightV`), all proved under standard Lean axioms following Kreczman, Labbé, and Stipulanti
(`arXiv:2503.04487`).

## Main declarations

* **Letter sets `E_j`, column `-2`, and condition `C`**: `baseLetterSetE`, `ColMinusTwoSameParent`,
  `colMinusTwoSameParent_iff_admissible`, `ColMinusTwoSameParent.iterWord_suffix`, `letterSetE`,
  `letterSetE_subset_nonFinalLetters`, `SatisfiesConditionC`, `mainWeightU`, `mainWeightV`,
  `modEq_sub_mod`, `mainWeightU_eq_of_mem_letterSetE`.
* **Technical cropping lemma**:
  `exists_cropped_left_baseLetterSetE`, `exists_cropped_right_baseLetterSetE`.
* **Main theorem**:
  `forward_weights_of_evalPosInt`, `evalPosInt_mainWeight_dtRepInt`, `isPositionalInt_dtRepInt_iff`.

## Source correspondence

Corresponds to `paper-long.tex`:
* `\label{def:E_j}`: `baseLetterSetE`.
* `\label{def:C-2}` and `\label{eq: condition C}`: `ColMinusTwoSameParent`, `letterSetE`,
  `SatisfiesConditionC`.
* `\label{lem: technical on c in Ej}`: `exists_cropped_left_baseLetterSetE`,
  `exists_cropped_right_baseLetterSetE`.
* `\label{thm: main}` and Remark 3.9 (lines 1155–1159): `mainWeightU`, `mainWeightV`,
  `forward_weights_of_evalPosInt`, `evalPosInt_mainWeight_dtRepInt`, `isPositionalInt_dtRepInt_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04487

/-! ### 1. Letter Sets `E_j`, Column `-2`, Condition `(C)`, and Canonical Weights -/

section LetterSets

variable {A : Type*}

/-- Base letter set `E_j` before the column-`-2` modification: letters `c : A` occurring as the
last letter of `m₀` in a nonempty `a`- or `b`-admissible sequence of length `k ≡ j [MOD p]`
(excluding sequences reaching the rightmost boundary `μ^k(b)` when `b`-admissible). -/
def baseLetterSetE (μ : WordMorphism A) (b a : A) (p j : ℕ) : Set A :=
  {c : A | ∃ seq : List (List A × A), 1 ≤ seq.length ∧ seq.length ≡ j [MOD p] ∧
    (∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c]) ∧
    (IsLetterAdmissible μ a seq ∨ (IsLetterAdmissible μ b seq ∧
      admissibleEval μ seq ++ [admissibleHeadLetter b seq] ≠ μ.iterWord b seq.length))}

/-- Definitional unfolding of `baseLetterSetE`. -/
theorem baseLetterSetE_def (μ : WordMorphism A) (b a : A) (p j : ℕ) :
    baseLetterSetE μ b a p j = {c : A | ∃ seq : List (List A × A), 1 ≤ seq.length ∧
      seq.length ≡ j [MOD p] ∧ (∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c]) ∧
      (IsLetterAdmissible μ a seq ∨ (IsLetterAdmissible μ b seq ∧
        admissibleEval μ seq ++ [admissibleHeadLetter b seq] ≠ μ.iterWord b seq.length))} := rfl

/-- Membership characterization for `baseLetterSetE`. -/
@[simp, grind =]
theorem mem_baseLetterSetE_iff {μ : WordMorphism A} {b a : A} {p j : ℕ} {c : A} :
    c ∈ baseLetterSetE μ b a p j ↔ ∃ seq : List (List A × A), 1 ≤ seq.length ∧
      seq.length ≡ j [MOD p] ∧ (∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c]) ∧
      (IsLetterAdmissible μ a seq ∨ (IsLetterAdmissible μ b seq ∧
        admissibleEval μ seq ++ [admissibleHeadLetter b seq] ≠ μ.iterWord b seq.length)) := Iff.rfl

/-- Column-`-2` same-parent condition on level `j` (`1 ≤ j`) in `𝒯_{μ,b|a}`: `c` in column `-2`
and `d` in column `-1` of `μ^j(b)` share a common parent `x` on level `j - 1`. -/
def ColMinusTwoSameParent (μ : WordMorphism A) (b : A) (j : ℕ) (c d : A) : Prop :=
  1 ≤ j ∧ ∃ (x : A) (pref init : List A),
    μ.iterWord b (j - 1) = pref ++ [x] ∧ μ.mapLetter x = init ++ [c, d]

/-- Definitional unfolding of `ColMinusTwoSameParent`. -/
theorem colMinusTwoSameParent_def (μ : WordMorphism A) (b : A) (j : ℕ) (c d : A) :
    ColMinusTwoSameParent μ b j c d = (1 ≤ j ∧ ∃ (x : A) (pref init : List A),
      μ.iterWord b (j - 1) = pref ++ [x] ∧ μ.mapLetter x = init ++ [c, d]) := rfl

/-- When `ColMinusTwoSameParent μ b j c d` holds, `μ^j(b)` ends with `[c, d]`. -/
theorem ColMinusTwoSameParent.iterWord_suffix {μ : WordMorphism A} {b : A} {j : ℕ} {c d : A}
    (h : ColMinusTwoSameParent μ b j c d) :
    ∃ fullPref : List A, μ.iterWord b j = fullPref ++ [c, d] := by
  obtain ⟨hj, x, pref, init, hprev, hx⟩ := h; refine ⟨μ.expand pref ++ init, ?_⟩
  conv_lhs => rw [← Nat.sub_add_cancel hj, μ.iterWord_succ, hprev]
  rw [WordMorphism.expand_append, WordMorphism.expand_singleton, hx, List.append_assoc]

/-- Uniqueness of `(c, d)` in `ColMinusTwoSameParent μ b j c d` for fixed `μ`, `b`, and `j`. -/
theorem ColMinusTwoSameParent.unique {μ : WordMorphism A} {b : A} {j : ℕ} {c₁ d₁ c₂ d₂ : A}
    (h₁ : ColMinusTwoSameParent μ b j c₁ d₁) (h₂ : ColMinusTwoSameParent μ b j c₂ d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  obtain ⟨p₁, hp₁⟩ := h₁.iterWord_suffix; obtain ⟨p₂, hp₂⟩ := h₂.iterWord_suffix
  have heq := hp₁.symm.trans hp₂
  have hlen : p₁.length = p₂.length := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  have hp_eq : p₁ = p₂ := by
    have ht := congrArg (List.take p₁.length) heq
    rwa [List.take_left' rfl, hlen, List.take_left' rfl] at ht
  subst hp_eq; have hcd := List.append_cancel_left heq; simp only [List.cons.injEq] at hcd
  exact ⟨hcd.1, hcd.2.1⟩

/-- Characterization of `ColMinusTwoSameParent` via `b`-admissible sequences reaching the
rightmost column `-1` of `μ^j(b)`. -/
theorem colMinusTwoSameParent_iff_admissible {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b : A} {j : ℕ} {c d : A} :
    ColMinusTwoSameParent μ b j c d ↔ 1 ≤ j ∧ ∃ seq : List (List A × A), seq.length = j ∧
      IsLetterAdmissible μ b seq ∧
      admissibleEval μ seq ++ [admissibleHeadLetter b seq] = μ.iterWord b j ∧
      admissibleHeadLetter b seq = d ∧ ∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c] := by
  have hne := hμ.isNonerasing; constructor
  · rintro ⟨hj, x, pref, init, hprev, hx⟩
    have hpref_ne : pref ≠ μ.iterWord b (j - 1) := fun heq ↦ by
      have hlen := congrArg List.length (heq ▸ hprev); simp at hlen
    obtain ⟨rest, ⟨hlen_r, hadm_r, heval_r⟩, _⟩ :=
      hμ.existsUnique_letterAdmissible_of_properPrefix (j - 1) b ⟨[x], hprev.symm⟩ hpref_ne
    have hhead_r : admissibleHeadLetter b rest = x := by
      have hpr := admissibleEval_append_singleton_prefix_iterWord μ b rest hadm_r
      rw [heval_r, hlen_r, hprev] at hpr
      have hg := hpr.getElem
        (by simp : pref.length < (pref ++ [admissibleHeadLetter b rest]).length)
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using hg
    refine ⟨hj, (init ++ [c], d) :: rest, by simp [hlen_r, hj], ?_, ?_, rfl,
      (init ++ [c], d), rest, init, rfl, rfl⟩
    · rw [isLetterAdmissible_cons, hhead_r]
      exact ⟨⟨[], by simpa [List.append_assoc] using hx.symm⟩, hadm_r⟩
    · rw [admissibleEval_cons, admissibleHeadLetter_cons, heval_r]
      conv_rhs => rw [← Nat.sub_add_cancel hj, μ.iterWord_succ, hprev]
      rw [WordMorphism.expand_append, WordMorphism.expand_singleton, hx]; simp [List.append_assoc]
  · rintro ⟨hj, seq, hlen, hadm, heval, rfl, p₀, rest, init, rfl, hp₀⟩
    obtain ⟨m₀, a₀⟩ := p₀; dsimp only at hp₀; subst hp₀
    simp only [admissibleHeadLetter_cons] at heval
    obtain ⟨hpref_m, hadm_r⟩ := (isLetterAdmissible_cons μ b (init ++ [c], a₀) rest).1 hadm
    have hlen_r : rest.length = j - 1 := by simp only [List.length_cons] at hlen; omega
    let x := admissibleHeadLetter b rest; let pref := admissibleEval μ rest
    obtain ⟨s₂, hs₂⟩ := admissibleEval_append_singleton_prefix_iterWord μ b rest hadm_r
    rw [hlen_r] at hs₂; obtain ⟨s₁, hs₁⟩ := hpref_m
    have heq_j : μ.expand pref ++ (init ++ [c, a₀]) =
        μ.expand pref ++ (init ++ [c, a₀] ++ s₁) ++ μ.expand s₂ := by
      have h1 : μ.iterWord b j = μ.expand (pref ++ [x] ++ s₂) := by
        rw [← Nat.sub_add_cancel hj, μ.iterWord_succ, ← hs₂]
      rw [WordMorphism.expand_append, WordMorphism.expand_append,
        WordMorphism.expand_singleton, ← hs₁] at h1
      rw [admissibleEval_cons] at heval; simpa [pref, List.append_assoc] using heval.trans h1
    have hlen_eq := congrArg List.length heq_j
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
    have hs₁_nil : s₁ = [] := List.length_eq_zero_iff.1 (by omega)
    have hs₂_nil : s₂ = [] := by
      by_contra hne_s₂; have hpos := hne.length_expand_pos_of_ne_nil hne_s₂
      rw [List.length_eq_zero_iff.1 (by omega : (μ.expand s₂).length = 0)] at hpos; simp at hpos
    subst hs₁_nil hs₂_nil; exact ⟨hj, x, pref, init, by simpa [pref, x] using hs₂.symm,
      by simpa [List.append_assoc] using hs₁.symm⟩

/-- The modified letter set `E_j`: `baseLetterSetE μ b a p j` together with any letter `c`
appearing in column `-2` on level `j < p` with same-parent sibling `d` in column `-1` satisfying
`1 < |μ^{p - j}(d)|`. -/
def letterSetE (μ : WordMorphism A) (b a : A) (p j : ℕ) : Set A :=
  baseLetterSetE μ b a p j ∪ {c : A | j < p ∧ ∃ d : A, ColMinusTwoSameParent μ b j c d ∧
    1 < (μ.iterWord d (p - j)).length}

/-- Definitional unfolding of `letterSetE`. -/
theorem letterSetE_def (μ : WordMorphism A) (b a : A) (p j : ℕ) :
    letterSetE μ b a p j = baseLetterSetE μ b a p j ∪ {c : A | j < p ∧
      ∃ d : A, ColMinusTwoSameParent μ b j c d ∧ 1 < (μ.iterWord d (p - j)).length} := rfl

/-- Membership characterization for `letterSetE`. -/
@[simp, grind =]
theorem mem_letterSetE_iff {μ : WordMorphism A} {b a : A} {p j : ℕ} {c : A} :
    c ∈ letterSetE μ b a p j ↔ c ∈ baseLetterSetE μ b a p j ∨
      (j < p ∧ ∃ d : A, ColMinusTwoSameParent μ b j c d ∧
        1 < (μ.iterWord d (p - j)).length) := Iff.rfl

/-- Every letter in `letterSetE μ b a p j` is a non-final letter of `μ`. -/
theorem letterSetE_subset_nonFinalLetters (μ : WordMorphism A) (b a : A) (p j : ℕ) :
    letterSetE μ b a p j ⊆ nonFinalLetters μ := by
  intro c hc
  rcases hc with ⟨seq, _, _, ⟨p₀, rest, init, rfl, hp₀⟩, hadm⟩ | ⟨_, d, ⟨_, x, _, init, _, hx⟩, _⟩
  · rcases hadm with ha | ⟨hb, _⟩
    · obtain ⟨s, hs⟩ := ((isLetterAdmissible_cons μ a p₀ rest).1 ha).1
      exact ⟨admissibleHeadLetter a rest, init, [p₀.2] ++ s, List.cons_ne_nil _ _,
        by simpa [hp₀, List.append_assoc] using hs.symm⟩
    · obtain ⟨s, hs⟩ := ((isLetterAdmissible_cons μ b p₀ rest).1 hb).1
      exact ⟨admissibleHeadLetter b rest, init, [p₀.2] ++ s, List.cons_ne_nil _ _,
        by simpa [hp₀, List.append_assoc] using hs.symm⟩
  · exact ⟨x, init, [d], List.cons_ne_nil _ _, by simpa [List.append_assoc] using hx⟩

/-- Condition `(C)` for column `-2` on levels `j ≤ r < p` where `|μ^{p - j}(d)| = 1`. -/
def SatisfiesConditionC (μ : WordMorphism A) (b a : A) (p r : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ r → r < p → ∀ c d : A, ColMinusTwoSameParent μ b j c d →
    (μ.iterWord d (p - j)).length = 1 → ∀ e ∈ letterSetE μ b a p j,
      (μ.iterWord c (r - j)).length = (μ.iterWord e (r - j)).length

/-- Definitional unfolding of `SatisfiesConditionC`. -/
theorem satisfiesConditionC_def (μ : WordMorphism A) (b a : A) (p r : ℕ) :
    SatisfiesConditionC μ b a p r = (∀ j : ℕ, j ≤ r → r < p → ∀ c d : A,
      ColMinusTwoSameParent μ b j c d → (μ.iterWord d (p - j)).length = 1 →
      ∀ e ∈ letterSetE μ b a p j, (μ.iterWord c (r - j)).length = (μ.iterWord e (r - j)).length) :=
  rfl

/-- Characterization of `SatisfiesConditionC`. -/
@[simp, grind =]
theorem satisfiesConditionC_iff {μ : WordMorphism A} {b a : A} {p r : ℕ} :
    SatisfiesConditionC μ b a p r ↔ ∀ j : ℕ, j ≤ r → r < p → ∀ c d : A,
      ColMinusTwoSameParent μ b j c d → (μ.iterWord d (p - j)).length = 1 →
      ∀ e ∈ letterSetE μ b a p j, (μ.iterWord c (r - j)).length = (μ.iterWord e (r - j)).length :=
  Iff.rfl

/-- Auxiliary weight lookup at residue `j` and depth `ℓ` for `mainWeightU`. -/
noncomputable def mainWeightUAt (μ : WordMorphism A) (b a : A) (p r j ℓ : ℕ) : ℕ :=
  @dite ℕ (letterSetE μ b a p j).Nonempty (Classical.propDecidable _)
    (fun hE ↦ (μ.iterWord hE.some ℓ).length)
    (fun _ ↦ @dite ℕ (ℓ = r - j ∧ j ≤ r ∧ r < p ∧ ∃ c d : A,
      ColMinusTwoSameParent μ b j c d ∧ (μ.iterWord d (p - j)).length = 1)
      (Classical.propDecidable _) (fun hC ↦ (μ.iterWord hC.2.2.2.choose ℓ).length) (fun _ ↦ 0))

/-- Canonical first weight sequence `(U_ℓ)_{ℓ ∈ ℕ}` for `dtRepInt` at period `p` and residue
`r`. -/
noncomputable def mainWeightU (μ : WordMorphism A) (b a : A) (p r ℓ : ℕ) : ℕ :=
  mainWeightUAt μ b a p r ((r + p - ℓ % p) % p) ℓ

/-- Canonical second weight sequence `V_ℓ = |μ^ℓ(b)|`. -/
def mainWeightV (μ : WordMorphism A) (b : A) (ℓ : ℕ) : ℕ := (μ.iterWord b ℓ).length

/-- Definitional unfolding of `mainWeightV`. -/
theorem mainWeightV_def (μ : WordMorphism A) (b : A) (ℓ : ℕ) :
    mainWeightV μ b ℓ = (μ.iterWord b ℓ).length := rfl

private lemma mod_unique_j {p r ℓ j : ℕ} (hr : r < p) (hj : j < p) (hmod : ℓ + j ≡ r [MOD p]) :
    (r + p - ℓ % p) % p = j := by
  have hℓp : ℓ % p < p := Nat.mod_lt ℓ (by omega)
  have hmod' : (ℓ % p + j) % p = r := by
    have h1 : (ℓ + j) % p = r % p := hmod
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr] at h1; rw [← h1, Nat.add_mod, Nat.mod_mod]
  rw [← hmod']; by_cases hle : ℓ % p + j < p
  · rw [Nat.mod_eq_of_lt hle, show ℓ % p + j + p - ℓ % p = p + j by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · have hsub : (ℓ % p + j) % p = ℓ % p + j - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub, show ℓ % p + j - p + p - ℓ % p = j by omega, Nat.mod_eq_of_lt hj]

/-- Modular residue identity `ℓ + (r + p - ℓ % p) % p ≡ r [MOD p]` for `1 ≤ p`. -/
theorem modEq_sub_mod {p r ℓ : ℕ} (hp : 1 ≤ p) :
    ℓ + (r + p - ℓ % p) % p ≡ r [MOD p] := by
  have hℓp : ℓ % p < p := Nat.mod_lt ℓ hp
  simp only [Nat.ModEq]
  calc (ℓ + (r + p - ℓ % p) % p) % p
      = (ℓ + (r + p - ℓ % p)) % p := Nat.add_mod_mod _ _ _
    _ = (ℓ % p + (r + p - ℓ % p)) % p := (Nat.mod_add_mod _ _ _).symm
    _ = (r + p) % p := by rw [show ℓ % p + (r + p - ℓ % p) = r + p by omega]
    _ = r % p := Nat.add_mod_right r p

/-- When `c ↦ |μ^ℓ(c)|` is constant on `letterSetE μ b a p j` (`ℓ + j ≡ r [MOD p]`), `mainWeightU`
evaluates to `|μ^ℓ(c)|` for every `c ∈ letterSetE μ b a p j`. -/
theorem mainWeightU_eq_of_mem_letterSetE {μ : WordMorphism A} {b a : A} {p r ℓ j : ℕ}
    (hr : r < p) (hj : j < p) (hmod : ℓ + j ≡ r [MOD p])
    (hconst : ∀ j' < p, ∀ ℓ' : ℕ, ℓ' + j' ≡ r [MOD p] → ∀ c ∈ letterSetE μ b a p j',
      ∀ e ∈ letterSetE μ b a p j', (μ.iterWord c ℓ').length = (μ.iterWord e ℓ').length)
    {c : A} (hc : c ∈ letterSetE μ b a p j) :
    mainWeightU μ b a p r ℓ = (μ.iterWord c ℓ).length := by
  rw [mainWeightU, mod_unique_j hr hj hmod]; dsimp only [mainWeightUAt]
  have hE : (letterSetE μ b a p j).Nonempty := ⟨c, hc⟩
  rw [dite_eq_left hE]; exact hconst j hj ℓ hmod hE.some hE.some_mem c hc

private lemma mainWeightU_eq_of_colMinusTwoSameParent {μ : WordMorphism A} {b a : A}
    {p r j : ℕ} (hj : j ≤ r) (hr : r < p) {c d : A}
    (hcol : ColMinusTwoSameParent μ b j c d) (hd : (μ.iterWord d (p - j)).length = 1)
    (hC : SatisfiesConditionC μ b a p r) :
    mainWeightU μ b a p r (r - j) = (μ.iterWord c (r - j)).length := by
  rw [mainWeightU, mod_unique_j hr (j := j) (by omega) (by rw [Nat.sub_add_cancel hj])]
  dsimp only [mainWeightUAt]
  split_ifs with hE hcond
  · exact (hC j hj hr c d hcol hd hE.some hE.some_mem).symm
  · obtain ⟨_, hcol', _⟩ := hcond.2.2.2.choose_spec
    rw [(hcol.unique hcol').1]
  · exact absurd ⟨rfl, hj, hr, c, d, hcol, hd⟩ hcond

end LetterSets

/-! ### 2. Technical Cropping Lemma -/

section CroppingLemma

variable {A : Type*}

private lemma bot_props_of_take {p j : ℕ} (hp : 1 ≤ p) {c : A} {seq : List (List A × A)}
    (hp_le : p ≤ seq.length) (hmod : seq.length ≡ j [MOD p])
    (hc : ∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c])
    (hbot_ne : seq.take (seq.length - p) ≠ []) :
    let bot := seq.take (seq.length - p)
    bot.length < seq.length ∧ 1 ≤ bot.length ∧ bot.length ≡ j [MOD p] ∧
      ∃ p₀ rest init, bot = p₀ :: rest ∧ p₀.1 = init ++ [c] := by
  have hbot_len : (seq.take (seq.length - p)).length = seq.length - p := by
    rw [List.length_take]; omega
  have hbot_pos : 1 ≤ (seq.take (seq.length - p)).length := List.length_pos_of_ne_nil hbot_ne
  refine ⟨by omega, hbot_pos, ?_, ?_⟩
  · have h1 : ((seq.take (seq.length - p)).length + p) % p = j % p := by
      rw [show (seq.take (seq.length - p)).length + p = seq.length by omega]; exact hmod
    rwa [Nat.add_mod_right] at h1
  · obtain ⟨p₀, rest, init, rfl, hp₀⟩ := hc
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (p₀ :: rest).length - p ≠ 0)
    exact ⟨p₀, rest.take m, init, by rw [hm, List.take_succ_cons], hp₀⟩

/-- Technical cropping lemma for `b`-admissible witnesses in `baseLetterSetE`:
if `[b] <:+ μ^p(b)`, any `b`-admissible witness for `c ∈ baseLetterSetE` can be cropped to
satisfy `p ≤ seq'.length → admissibleEval μ (admissibleTopBlock p seq') ++
[admissibleHeadLetter b (admissibleTopBlock p seq')] ≠ μ.iterWord b p`. -/
theorem exists_cropped_left_baseLetterSetE {μ : WordMorphism A} {b : A} {p j : ℕ}
    (hp : 1 ≤ p) (hsuff : [b] <:+ μ.iterWord b p) {c : A}
    (seq : List (List A × A)) (hlen : 1 ≤ seq.length) (hmod : seq.length ≡ j [MOD p])
    (hc : ∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c]) (hadm : IsLetterAdmissible μ b seq)
    (hne_full : admissibleEval μ seq ++ [admissibleHeadLetter b seq] ≠ μ.iterWord b seq.length) :
    ∃ seq' : List (List A × A), 1 ≤ seq'.length ∧ seq'.length ≡ j [MOD p] ∧
      (∃ p₀ rest init, seq' = p₀ :: rest ∧ p₀.1 = init ++ [c]) ∧ IsLetterAdmissible μ b seq' ∧
      admissibleEval μ seq' ++ [admissibleHeadLetter b seq'] ≠ μ.iterWord b seq'.length ∧
      (p ≤ seq'.length → admissibleEval μ (admissibleTopBlock p seq') ++
        [admissibleHeadLetter b (admissibleTopBlock p seq')] ≠ μ.iterWord b p) := by
  induction hn : seq.length using Nat.strong_induction_on generalizing seq with
  | ind n ih =>
    subst hn; by_cases htop : p ≤ seq.length → admissibleEval μ (admissibleTopBlock p seq) ++
        [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p
    · exact ⟨seq, hlen, hmod, hc, hadm, hne_full, htop⟩
    · push Not at htop; obtain ⟨hp_le, htop_eq⟩ := htop
      let bot := seq.take (seq.length - p); let top := admissibleTopBlock p seq
      have hsplit : bot ++ top = seq := take_append_admissibleTopBlock p seq
      have htop_len : top.length = p := length_admissibleTopBlock_of_le hp_le
      have hbot_ne : bot ≠ [] := fun hbot_nil ↦ by
        have hlen_p : seq.length = p := by
          have := congrArg List.length hbot_nil
          simp only [bot, List.length_take, List.length_nil] at this; omega
        have htop_seq : admissibleTopBlock p seq = seq := by
          rw [admissibleTopBlock_def, hlen_p, Nat.sub_self, List.drop_zero]
        rw [htop_seq, ← hlen_p] at htop_eq; exact hne_full htop_eq
      obtain ⟨hbot_lt, hbot_pos, hbot_mod, hbot_hc⟩ := bot_props_of_take hp hp_le hmod hc hbot_ne
      have hhead_top : admissibleHeadLetter b top = b := by
        have hlast := congrArg List.getLast? htop_eq; rw [List.getLast?_concat] at hlast
        obtain ⟨pref, hpref⟩ := hsuff; rw [← hpref, List.getLast?_concat] at hlast
        exact Option.some.inj hlast
      have hbot_adm : IsLetterAdmissible μ b bot := by
        have h := ((isLetterAdmissible_append μ b bot top).1 (hsplit ▸ hadm)).2
        rwa [hhead_top] at h
      have hbot_ne_full :
          admissibleEval μ bot ++ [admissibleHeadLetter b bot] ≠ μ.iterWord b bot.length := by
        intro hbot_eq_full
        have hhead_seq : admissibleHeadLetter b seq = admissibleHeadLetter b bot := by
          obtain ⟨p₀, rest', _, hbot_cons, _⟩ := hbot_hc
          change bot = p₀ :: rest' at hbot_cons
          have hseq_cons : seq = p₀ :: (rest' ++ top) := by
            rw [← hsplit, hbot_cons, List.cons_append]
          rw [hseq_cons, hbot_cons]; rfl
        refine hne_full ?_
        rw [hhead_seq]
        conv_lhs =>
          rw [← hsplit, admissibleEval_append, List.append_assoc, hbot_eq_full,
            WordMorphism.iterWord_def, ← WordMorphism.expand_append, ← hhead_top, htop_eq]
        rw [← iterWord_add,
          show bot.length + p = seq.length by rw [← htop_len, ← List.length_append, hsplit]]
      exact ih bot.length hbot_lt bot hbot_pos hbot_mod hbot_hc hbot_adm hbot_ne_full rfl

/-- Technical cropping lemma for `a`-admissible witnesses in `baseLetterSetE`:
if `[a] <+: μ^p(a)`, any `a`-admissible witness for `c ∈ baseLetterSetE` can be cropped to
satisfy `p ≤ seq'.length → admissibleTopConcat p seq' ≠ []`. -/
theorem exists_cropped_right_baseLetterSetE {μ : WordMorphism A} {a : A} {p j : ℕ}
    (hp : 1 ≤ p) (hpref : [a] <+: μ.iterWord a p) {c : A}
    (seq : List (List A × A)) (hlen : 1 ≤ seq.length) (hmod : seq.length ≡ j [MOD p])
    (hc : ∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c])
    (hadm : IsLetterAdmissible μ a seq) :
    ∃ seq' : List (List A × A), 1 ≤ seq'.length ∧ seq'.length ≡ j [MOD p] ∧
      (∃ p₀ rest init, seq' = p₀ :: rest ∧ p₀.1 = init ++ [c]) ∧ IsLetterAdmissible μ a seq' ∧
      (p ≤ seq'.length → admissibleTopConcat p seq' ≠ []) := by
  induction hn : seq.length using Nat.strong_induction_on generalizing seq with
  | ind n ih =>
    subst hn; by_cases htop : p ≤ seq.length → admissibleTopConcat p seq ≠ []
    · exact ⟨seq, hlen, hmod, hc, hadm, htop⟩
    · push Not at htop; obtain ⟨hp_le, htop_nil⟩ := htop
      let bot := seq.take (seq.length - p); let top := admissibleTopBlock p seq
      have hsplit : bot ++ top = seq := take_append_admissibleTopBlock p seq
      have htop_len : top.length = p := length_admissibleTopBlock_of_le hp_le
      have htop_all_nil : ∀ x ∈ top, x.1 = [] := (admissibleTopConcat_eq_nil_iff p seq).1 htop_nil
      have hbot_ne : bot ≠ [] := fun hbot_nil ↦ by
        have hlen_p : seq.length = p := by
          have := congrArg List.length hbot_nil
          simp only [bot, List.length_take, List.length_nil] at this; omega
        have htop_seq : top = seq := by
          dsimp only [top]; rw [admissibleTopBlock_def, hlen_p, Nat.sub_self, List.drop_zero]
        obtain ⟨p₀, rest, init, rfl, hp₀⟩ := hc
        have hp₀_nil := htop_all_nil p₀ (htop_seq ▸ List.mem_cons_self); rw [hp₀] at hp₀_nil
        exact List.append_ne_nil_of_right_ne_nil init (List.cons_ne_nil c []) hp₀_nil
      obtain ⟨hbot_lt, hbot_pos, hbot_mod, hbot_hc⟩ := bot_props_of_take hp hp_le hmod hc hbot_ne
      have heval_top : admissibleEval μ top = [] := by
        have haux : ∀ l : List (List A × A), (∀ x ∈ l, x.1 = []) → admissibleEval μ l = [] := by
          intro l hl; induction l with | nil => rfl | cons q rs ih_l =>
            rw [admissibleEval_cons, ih_l (fun x hx ↦ hl x (List.mem_cons_of_mem q hx)),
              WordMorphism.expand_nil, List.nil_append, hl q List.mem_cons_self]
        exact haux top htop_all_nil
      have hadm_split := (isLetterAdmissible_append μ a bot top).1 (hsplit ▸ hadm)
      have hhead_top : admissibleHeadLetter a top = a := by
        have hpr := admissibleEval_append_singleton_prefix_iterWord μ a top hadm_split.1
        rw [heval_top, htop_len, List.nil_append] at hpr
        have h1 := hpr.getElem (by simp : 0 < [admissibleHeadLetter a top].length)
        have h2 := hpref.getElem (by simp : 0 < [a].length)
        simp only [List.getElem_singleton] at h1 h2; exact h1.trans h2.symm
      have hbot_adm : IsLetterAdmissible μ a bot := by
        have h := hadm_split.2; rwa [hhead_top] at h
      exact ih bot.length hbot_lt bot hbot_pos hbot_mod hbot_hc hbot_adm rfl

end CroppingLemma

/-! ### 3. Main Theorem -/

section MainTheorem

variable {A : Type*}

private noncomputable def zeroBot (μ : WordMorphism A) (hne : IsNonerasing μ) :
    A → ℕ → List (List A × A)
  | _, 0 => []
  | x, ℓ + 1 =>
    zeroBot μ hne ((μ.mapLetter x).head (hne x)) ℓ ++ [([], (μ.mapLetter x).head (hne x))]

private lemma zeroBot_length (μ : WordMorphism A) (hne : IsNonerasing μ) (x : A) (ℓ : ℕ) :
    (zeroBot μ hne x ℓ).length = ℓ := by
  induction ℓ generalizing x with | zero => rfl | succ ℓ ih => simp [zeroBot, ih]

private lemma singleton_head_prefix {w : List A} (hw : w ≠ []) : [w.head hw] <+: w := by
  cases w with | nil => exact absurd rfl hw | cons y ys => exact ⟨ys, rfl⟩

private lemma zeroBot_isLetterAdmissible (μ : WordMorphism A) (hne : IsNonerasing μ)
    (x : A) (ℓ : ℕ) : IsLetterAdmissible μ x (zeroBot μ hne x ℓ) := by
  induction ℓ generalizing x with
  | zero => simp [zeroBot]
  | succ ℓ ih =>
    simp only [zeroBot, isLetterAdmissible_append_singleton, List.nil_append]
    exact ⟨singleton_head_prefix (hne x), ih _⟩

private lemma zeroBot_admissibleEval (μ : WordMorphism A) (hne : IsNonerasing μ)
    (x : A) (ℓ : ℕ) : admissibleEval μ (zeroBot μ hne x ℓ) = [] := by
  induction ℓ generalizing x with
  | zero => rfl | succ ℓ ih => simp [zeroBot, admissibleEval_append_singleton, ih]

private lemma zeroBot_admissibleDigits (μ : WordMorphism A) (hne : IsNonerasing μ)
    (x : A) (ℓ : ℕ) : admissibleDigits (zeroBot μ hne x ℓ) = List.replicate ℓ 0 := by
  induction ℓ generalizing x with
  | zero => rfl
  | succ ℓ ih => simp [zeroBot, admissibleDigits_append_singleton, ih, List.replicate_succ]

private lemma zeroBot_drop (μ : WordMorphism A) (hne : IsNonerasing μ) (x : A)
    {ℓ m : ℕ} (hm : m ≤ ℓ) : (zeroBot μ hne x ℓ).drop (ℓ - m) = zeroBot μ hne x m := by
  induction m generalizing ℓ x with
  | zero => rw [Nat.sub_zero, List.drop_of_length_le (by rw [zeroBot_length])]; rfl
  | succ m ihm =>
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    have hlen : (zeroBot μ hne ((μ.mapLetter x).head (hne x)) ℓ').length = ℓ' :=
      zeroBot_length μ hne _ ℓ'
    dsimp only [zeroBot]; rw [show ℓ' + 1 - (m + 1) = ℓ' - m by omega,
      List.drop_append_of_le_length (by omega), ihm _ (by omega)]

private lemma admissibleEval_eq_nil_of_forall {μ : WordMorphism A} {l : List (List A × A)}
    (hl : ∀ x ∈ l, x.1 = []) : admissibleEval μ l = [] := by
  induction l with | nil => rfl | cons q rs ih =>
    rw [admissibleEval_cons, ih (fun x hx ↦ hl x (List.mem_cons_of_mem q hx)),
      WordMorphism.expand_nil, List.nil_append, hl q List.mem_cons_self]

private lemma admissibleDigits_eq_replicate_of_forall {l : List (List A × A)}
    (hl : ∀ x ∈ l, x.1 = []) : admissibleDigits l = List.replicate l.length 0 := by
  induction l with | nil => rfl | cons q rs ih =>
    rw [admissibleDigits_cons, ih (fun x hx ↦ hl x (List.mem_cons_of_mem q hx)),
      hl q List.mem_cons_self, List.length_nil, List.length_cons, ← List.replicate_succ']

private lemma dtRepInt_of_right_admissible {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p)
    {S : List (List A × A)} (hmod : S.length ≡ r [MOD p]) (hadm : IsLetterAdmissible μ a S)
    (htop : p ≤ S.length → admissibleTopConcat p S ≠ []) :
    dtRepInt μ hμ b a p u hu hseed r hr ((admissibleEval μ S).length : ℤ) =
      0 :: admissibleDigits S := by
  have huR := (isTwoSidedPeriodicPt_iff_halves.1 hu).2
  have hinf := huR.infPrefix_iterWord_of_modEq hμ.isNonerasing hseed.2.1 hmod
  obtain ⟨s, hs⟩ := admissibleEval_append_singleton_prefix_iterWord μ a S hadm
  obtain ⟨t, ht⟩ : admissibleEval μ S <+: μ.iterWord a S.length :=
    ⟨[admissibleHeadLetter a S] ++ s, by simpa [List.append_assoc] using hs⟩
  have htake := congrArg (List.take (admissibleEval μ S).length) hinf
  rw [List.infPrefix_take, Nat.min_eq_left (admissibleEval_length_lt_iterWord μ a hadm).le] at htake
  have hseq := dtRepRightSeq_unique hμ hu hseed hr hmod hadm htop
    (by rw [htake, ← ht, List.take_left' rfl])
  rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ (Int.natCast_nonneg _), Int.toNat_natCast, ← hseq]

private lemma dtRepInt_of_left_admissible {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p)
    {S : List (List A × A)} (hmod : S.length ≡ r [MOD p]) (hadm : IsLetterAdmissible μ b S)
    (htop : p ≤ S.length → admissibleEval μ (admissibleTopBlock p S) ++
        [admissibleHeadLetter b (admissibleTopBlock p S)] ≠ μ.iterWord b p) :
    let n : ℤ := ((admissibleEval μ S).length : ℤ) - ((μ.iterWord b S.length).length : ℤ)
    n < 0 ∧ dtRepInt μ hμ b a p u hu hseed r hr n = 1 :: admissibleDigits S := by
  have hlt := admissibleEval_length_lt_iterWord μ b hadm
  set n : ℤ := ((admissibleEval μ S).length : ℤ) - ((μ.iterWord b S.length).length : ℤ)
  refine ⟨by omega, ?_⟩
  have hsuff := (isTwoSidedPeriodicPt_iff_halves.1 hu).1.leftSuffix_iterWord_of_modEq
    hμ.isNonerasing hseed.1 hmod
  have hbound : -((μ.iterWord b S.length).length : ℤ) ≤ n := by omega
  have htoNat : ((μ.iterWord b S.length).length : ℤ) + n = (admissibleEval μ S).length := by omega
  obtain ⟨s, hs⟩ := admissibleEval_append_singleton_prefix_iterWord μ b S hadm
  obtain ⟨t, ht⟩ : admissibleEval μ S <+: μ.iterWord b S.length :=
    ⟨[admissibleHeadLetter b S] ++ s, by simpa [List.append_assoc] using hs⟩
  have hseq := dtRepLeftSeq_unique hμ hu hseed hr (by omega : n ≤ -1) hmod hadm htop ⟨hbound, by
    rw [leftInterval_neg_eq_take_leftSuffix _ _ (by omega : n ≤ -1) hbound, hsuff, htoNat,
      Int.toNat_natCast, ← ht, List.take_left' rfl]⟩
  rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ (by omega : n < 0), ← hseq]

private lemma admissibleTopBlock_zeroBot_append_of_le {μ : WordMorphism A} (hne : IsNonerasing μ)
    {p : ℕ} (x : A) {ℓ : ℕ} {seq : List (List A × A)} (hp : p ≤ seq.length) :
    admissibleTopBlock p (zeroBot μ hne x ℓ ++ seq) = admissibleTopBlock p seq := by
  rw [admissibleTopBlock_def, admissibleTopBlock_def, List.length_append, List.drop_append,
    zeroBot_length, List.drop_of_length_le (by rw [zeroBot_length]; omega), List.nil_append]
  congr 1; omega

private lemma admissibleTopBlock_zeroBot_append_of_lt {μ : WordMorphism A} (hne : IsNonerasing μ)
    {p : ℕ} (x : A) {ℓ : ℕ} {seq : List (List A × A)} (hlt : seq.length < p)
    (hle : p ≤ ℓ + seq.length) :
    admissibleTopBlock p (zeroBot μ hne x ℓ ++ seq) = zeroBot μ hne x (p - seq.length) ++ seq := by
  rw [admissibleTopBlock_def, List.length_append, zeroBot_length,
    List.drop_append_of_le_length (by rw [zeroBot_length]; omega),
    show ℓ + seq.length - p = ℓ - (p - seq.length) by omega, zeroBot_drop μ hne x (by omega)]

private lemma evalPosNat_append_replicate_zero (U : ℕ → ℕ) (w : List ℕ) (t ℓ : ℕ) :
    evalPosNat U (w ++ [t] ++ List.replicate ℓ 0) =
      evalPosNat (fun i ↦ U (i + (ℓ + 1))) w + t * U ℓ := by
  rw [List.append_assoc, evalPosNat_append, evalPosNat_append]
  simp only [List.length_append, List.length_singleton, List.length_replicate, evalPosNat_cons,
    evalPosNat_nil, evalPosNat_replicate_zero, add_zero]; ac_rfl

private lemma zeroBot_left_top_ne {μ : WordMorphism A} (hne : IsNonerasing μ) {b : A} {p : ℕ}
    {S : List (List A × A)} (hSadm : IsLetterAdmissible μ b S) (x : A) (ℓ : ℕ)
    (hSlt : S.length < p → (admissibleEval μ S).length + 1 < (μ.iterWord b S.length).length ∨
      1 < (μ.iterWord (admissibleHeadLetter b S) (p - S.length)).length)
    (hSge : p ≤ S.length → admissibleEval μ (admissibleTopBlock p S) ++
      [admissibleHeadLetter b (admissibleTopBlock p S)] ≠ μ.iterWord b p) :
    p ≤ (zeroBot μ hne x ℓ ++ S).length → admissibleEval μ (admissibleTopBlock p
      (zeroBot μ hne x ℓ ++ S)) ++ [admissibleHeadLetter b (admissibleTopBlock p
      (zeroBot μ hne x ℓ ++ S))] ≠ μ.iterWord b p := by
  intro hp_le heq_p; by_cases hpk : p ≤ S.length
  · rw [admissibleTopBlock_zeroBot_append_of_le hne x hpk] at heq_p; exact hSge hpk heq_p
  · have hk_lt : S.length < p := by omega
    rw [admissibleTopBlock_zeroBot_append_of_lt hne x hk_lt (by simpa [zeroBot_length] using hp_le)]
      at heq_p
    set m := p - S.length
    have hlen_lhs : (admissibleEval μ (zeroBot μ hne x m ++ S) ++
        [admissibleHeadLetter b (zeroBot μ hne x m ++ S)]).length =
        ((μ.pow m).expand (admissibleEval μ S)).length + 1 := by
      rw [admissibleEval_append, zeroBot_length, zeroBot_admissibleEval, List.append_nil,
        List.length_append, List.length_singleton]
    obtain ⟨s, hs⟩ := admissibleEval_append_singleton_prefix_iterWord μ b S hSadm
    have htot := congrArg (fun w ↦ ((μ.pow m).expand w).length) hs
    simp only [WordMorphism.expand_append, WordMorphism.expand_singleton,
      ← WordMorphism.iterWord_eq_mapLetter_pow, List.length_append] at htot
    rw [← iterWord_add, show m + S.length = p by omega] at htot
    have heq_len := congrArg List.length heq_p; rw [hlen_lhs] at heq_len
    rcases hSlt hk_lt with _ | _
    · have hrem_ne : s ≠ [] := fun hnil ↦ by
        rw [hnil, List.append_nil] at hs; have := congrArg List.length hs
        simp only [List.length_append, List.length_singleton] at this; omega
      have h1 : 1 ≤ (μ.iterWord (admissibleHeadLetter b S) m).length :=
        (hne.pow m).length_expand_pos_of_ne_nil (List.cons_ne_nil _ _)
      have h2 : 1 ≤ ((μ.pow m).expand s).length := (hne.pow m).length_expand_pos_of_ne_nil hrem_ne
      omega
    · omega

private lemma zeroBot_pair_props {μ : WordMorphism A} (hne : IsNonerasing μ) (U : ℕ → ℕ)
    (x : A) (init : List A) (c d₀ : A) (rest : List (List A × A)) (ℓ : ℕ)
    (hadm : IsLetterAdmissible μ x ((init ++ [c], d₀) :: rest)) :
    let seq' := zeroBot μ hne d₀ ℓ ++ ((init ++ [c], d₀) :: rest)
    let seq'' := zeroBot μ hne c ℓ ++ ((init, c) :: rest)
    seq'.length = seq''.length ∧ IsLetterAdmissible μ x seq' ∧ IsLetterAdmissible μ x seq'' ∧
    (admissibleEval μ seq').length = (admissibleEval μ seq'').length + (μ.iterWord c ℓ).length ∧
    (admissibleDigits seq').length = (admissibleDigits seq'').length ∧
    evalPosNat U (admissibleDigits seq') = evalPosNat U (admissibleDigits seq'') + U ℓ := by
  have hadm_split := (isLetterAdmissible_cons μ x (init ++ [c], d₀) rest).1 hadm
  have hc_pref : init ++ [c] <+: μ.mapLetter (admissibleHeadLetter x rest) := by
    rcases hadm_split.1 with ⟨s, hs⟩; exact ⟨[d₀] ++ s, by simpa [List.append_assoc] using hs⟩
  have hadm_base'' : IsLetterAdmissible μ x ((init, c) :: rest) :=
    (isLetterAdmissible_cons μ x (init, c) rest).2 ⟨hc_pref, hadm_split.2⟩
  refine ⟨by simp [zeroBot_length], (isLetterAdmissible_append μ x _ _).2
      ⟨hadm, by simpa [admissibleHeadLetter_cons] using zeroBot_isLetterAdmissible μ hne d₀ ℓ⟩,
    (isLetterAdmissible_append μ x _ _).2 ⟨hadm_base'',
      by simpa [admissibleHeadLetter_cons] using zeroBot_isLetterAdmissible μ hne c ℓ⟩,
    ?_, by simp [zeroBot_length], ?_⟩
  · rw [admissibleEval_append, zeroBot_length, zeroBot_admissibleEval, List.append_nil,
      admissibleEval_append, zeroBot_length, zeroBot_admissibleEval, List.append_nil,
      show admissibleEval μ ((init ++ [c], d₀) :: rest) =
        admissibleEval μ ((init, c) :: rest) ++ [c] by
          simp [admissibleEval_cons, List.append_assoc],
      WordMorphism.expand_append, WordMorphism.expand_singleton,
      ← WordMorphism.iterWord_eq_mapLetter_pow, List.length_append]
  · rw [admissibleDigits_append, zeroBot_admissibleDigits, admissibleDigits_cons,
      admissibleDigits_append, zeroBot_admissibleDigits, admissibleDigits_cons]
    dsimp only
    rw [List.length_append, List.length_singleton, evalPosNat_append_replicate_zero,
      evalPosNat_append_replicate_zero]; ring

private lemma diff_evalPosInt_left_pair {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r ℓ : ℕ} (hr : r < p) {U V : ℕ → ℕ}
    (hUV : ∀ n : ℤ, evalPosInt U V (dtRepInt μ hμ b a p u hu hseed r hr n) = n)
    {init : List A} {c d₀ : A} {rest : List (List A × A)}
    (hmod : ((init ++ [c], d₀) :: rest).length + ℓ ≡ r [MOD p])
    (hadm : IsLetterAdmissible μ b ((init ++ [c], d₀) :: rest))
    (htop' : p ≤ (zeroBot μ hμ.isNonerasing d₀ ℓ ++ ((init ++ [c], d₀) :: rest)).length →
      admissibleEval μ (admissibleTopBlock p (zeroBot μ hμ.isNonerasing d₀ ℓ ++
        ((init ++ [c], d₀) :: rest))) ++ [admissibleHeadLetter b (admissibleTopBlock p
        (zeroBot μ hμ.isNonerasing d₀ ℓ ++ ((init ++ [c], d₀) :: rest)))] ≠ μ.iterWord b p)
    (htop'' : p ≤ (zeroBot μ hμ.isNonerasing c ℓ ++ ((init, c) :: rest)).length →
      admissibleEval μ (admissibleTopBlock p (zeroBot μ hμ.isNonerasing c ℓ ++
        ((init, c) :: rest))) ++ [admissibleHeadLetter b (admissibleTopBlock p
        (zeroBot μ hμ.isNonerasing c ℓ ++ ((init, c) :: rest)))] ≠ μ.iterWord b p) :
    U ℓ = (μ.iterWord c ℓ).length := by
  have hne := hμ.isNonerasing
  obtain ⟨hlen_eq, hadm', hadm'', heval_diff, hlen_dig, hnat_diff⟩ :=
    zeroBot_pair_props hne U b init c d₀ rest ℓ hadm
  have hmod' : (zeroBot μ hne d₀ ℓ ++ ((init ++ [c], d₀) :: rest)).length ≡ r [MOD p] := by
    simpa [zeroBot_length, Nat.add_comm] using hmod
  have hrep' := dtRepInt_of_left_admissible hμ hu hseed hr hmod' hadm' htop'
  have hrep'' := dtRepInt_of_left_admissible hμ hu hseed hr (hlen_eq ▸ hmod') hadm'' htop''
  have hev1 := hUV ((admissibleEval μ (zeroBot μ hne d₀ ℓ ++ ((init ++ [c], d₀) :: rest))).length -
    (μ.iterWord b (zeroBot μ hne d₀ ℓ ++ ((init ++ [c], d₀) :: rest)).length).length)
  have hev2 := hUV ((admissibleEval μ (zeroBot μ hne c ℓ ++ ((init, c) :: rest))).length -
    (μ.iterWord b (zeroBot μ hne c ℓ ++ ((init, c) :: rest)).length).length)
  rw [hrep'.2] at hev1; rw [hrep''.2] at hev2
  simp only [evalPosInt_one_cons] at hev1 hev2
  rw [hlen_dig, hlen_eq] at hev1; omega

private lemma diff_evalPosInt_right_pair {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r ℓ : ℕ} (hr : r < p) {U V : ℕ → ℕ}
    (hUV : ∀ n : ℤ, evalPosInt U V (dtRepInt μ hμ b a p u hu hseed r hr n) = n)
    {init : List A} {c d₀ : A} {rest : List (List A × A)}
    (hmod : ((init ++ [c], d₀) :: rest).length + ℓ ≡ r [MOD p])
    (hadm : IsLetterAdmissible μ a ((init ++ [c], d₀) :: rest))
    (htop' : p ≤ (zeroBot μ hμ.isNonerasing d₀ ℓ ++ ((init ++ [c], d₀) :: rest)).length →
      admissibleTopConcat p (zeroBot μ hμ.isNonerasing d₀ ℓ ++ ((init ++ [c], d₀) :: rest)) ≠ [])
    (htop'' : p ≤ (zeroBot μ hμ.isNonerasing c ℓ ++ ((init, c) :: rest)).length →
      admissibleTopConcat p (zeroBot μ hμ.isNonerasing c ℓ ++ ((init, c) :: rest)) ≠ []) :
    U ℓ = (μ.iterWord c ℓ).length := by
  have hne := hμ.isNonerasing
  obtain ⟨hlen_eq, hadm', hadm'', heval_diff, _, hnat_diff⟩ :=
    zeroBot_pair_props hne U a init c d₀ rest ℓ hadm
  have hmod' : (zeroBot μ hne d₀ ℓ ++ ((init ++ [c], d₀) :: rest)).length ≡ r [MOD p] := by
    simpa [zeroBot_length, Nat.add_comm] using hmod
  have hrep' := dtRepInt_of_right_admissible hμ hu hseed hr hmod' hadm' htop'
  have hrep'' := dtRepInt_of_right_admissible hμ hu hseed hr (hlen_eq ▸ hmod') hadm'' htop''
  have hev1 := hUV ((admissibleEval μ (zeroBot μ hne d₀ ℓ ++
    ((init ++ [c], d₀) :: rest))).length : ℤ)
  have hev2 := hUV ((admissibleEval μ (zeroBot μ hne c ℓ ++ ((init, c) :: rest))).length : ℤ)
  rw [hrep'] at hev1; rw [hrep''] at hev2; simp only [evalPosInt_zero_cons] at hev1 hev2; omega

/-- Forward weight-identification direction of the main theorem:
if `U, V` evaluate `dtRepInt` back to `n` for every `n : ℤ`, then for every `j < p` and `ℓ` with
`ℓ + j ≡ r [MOD p]`, every `c ∈ letterSetE μ b a p j` satisfies `U ℓ = |μ^ℓ(c)|`; and for
every `j ≤ r < p` with `ColMinusTwoSameParent μ b j c d` and `|μ^{p - j}(d)| = 1`, we have
`U (r - j) = |μ^{r - j}(c)|`, hence `SatisfiesConditionC μ b a p r`. -/
theorem forward_weights_of_evalPosInt {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) {U V : ℕ → ℕ}
    (hUV : ∀ n : ℤ, evalPosInt U V (dtRepInt μ hμ b a p u hu hseed r hr n) = n) :
    (∀ j < p, ∀ ℓ : ℕ, ℓ + j ≡ r [MOD p] → ∀ c ∈ letterSetE μ b a p j,
      U ℓ = (μ.iterWord c ℓ).length) ∧
    (∀ j ≤ r, ∀ c d : A, ColMinusTwoSameParent μ b j c d →
      (μ.iterWord d (p - j)).length = 1 → U (r - j) = (μ.iterWord c (r - j)).length) ∧
    SatisfiesConditionC μ b a p r := by
  have hne := hμ.isNonerasing; have huLR := isTwoSidedPeriodicPt_iff_halves.1 hu
  have hsuff_b : [b] <:+ μ.iterWord b p := huLR.1.singleton_suffix_iterWord hne hseed.1
  have hpref_a : [a] <+: μ.iterWord a p := huLR.2.singleton_prefix_iterWord hne hseed.2.1
  have hE : ∀ j < p, ∀ ℓ : ℕ, ℓ + j ≡ r [MOD p] → ∀ c ∈ letterSetE μ b a p j,
      U ℓ = (μ.iterWord c ℓ).length := by
    intro j hj ℓ hmod c hc
    have hb_branch : ∀ (seq : List (List A × A)), seq.length ≡ j [MOD p] →
        (∃ p₀ rest init, seq = p₀ :: rest ∧ p₀.1 = init ++ [c]) → IsLetterAdmissible μ b seq →
        (p ≤ seq.length → admissibleEval μ (admissibleTopBlock p seq) ++
          [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p) →
        (seq.length < p → admissibleEval μ seq ++ [admissibleHeadLetter b seq] = μ.iterWord b
          seq.length → 1 < (μ.iterWord (admissibleHeadLetter b seq) (p - seq.length)).length) →
        U ℓ = (μ.iterWord c ℓ).length := by
      rintro seq hseq_mod ⟨p₀, rest, init, rfl, hp₀⟩ hadm htop_gt hlt_p
      obtain ⟨m₀, d₀⟩ := p₀; dsimp only at hp₀; subst hp₀
      set k := ((init ++ [c], d₀) :: rest).length
      have hadm_split := (isLetterAdmissible_cons μ b (init ++ [c], d₀) rest).1 hadm
      have hc_pref : init ++ [c] <+: μ.mapLetter (admissibleHeadLetter b rest) := by
        rcases hadm_split.1 with ⟨s, hs⟩; exact ⟨[d₀] ++ s, by simpa [List.append_assoc] using hs⟩
      have hadm_base'' : IsLetterAdmissible μ b ((init, c) :: rest) :=
        (isLetterAdmissible_cons μ b (init, c) rest).2 ⟨hc_pref, hadm_split.2⟩
      have hlen_same : ((init, c) :: rest).length = k := rfl
      refine diff_evalPosInt_left_pair hμ hu hseed hr hUV
        ((Nat.ModEq.add_right ℓ hseq_mod).trans (by rwa [Nat.add_comm])) hadm ?_ ?_
      · refine zeroBot_left_top_ne hne hadm d₀ ℓ (fun hkp ↦ ?_) htop_gt
        by_cases heq_k : admissibleEval μ ((init ++ [c], d₀) :: rest) ++ [d₀] = μ.iterWord b k
        · exact Or.inr (hlt_p hkp heq_k)
        · obtain ⟨s, hs⟩ := admissibleEval_append_singleton_prefix_iterWord μ b
            ((init ++ [c], d₀) :: rest) hadm
          have hs_ne : s ≠ [] := fun hnil ↦ by
            rw [hnil, List.append_nil] at hs; exact heq_k (by simpa [k] using hs)
          have hlen_hs := congrArg List.length hs
          simp only [List.length_append, List.length_singleton, admissibleHeadLetter_cons]
            at hlen_hs
          have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne; exact Or.inl (by omega)
      · refine zeroBot_left_top_ne hne hadm_base'' c ℓ (fun _ ↦ Or.inl ?_) (fun hpk heq_p ↦ ?_)
        · have hlt_eval := admissibleEval_length_lt_iterWord μ b hadm
          change (admissibleEval μ ((init ++ [c], d₀) :: rest)).length <
            (μ.iterWord b k).length at hlt_eval
          have hlen_c := congrArg List.length
            (show admissibleEval μ ((init, c) :: rest) ++ [c] =
              admissibleEval μ ((init ++ [c], d₀) :: rest) by
                simp [admissibleEval_cons, List.append_assoc])
          simp only [List.length_append, List.length_singleton] at hlen_c
          rw [hlen_same]; omega
        · by_cases heq_kp : k = p
          · have htop_eq : admissibleTopBlock p ((init, c) :: rest) = (init, c) :: rest := by
              rw [admissibleTopBlock_def, hlen_same, heq_kp, Nat.sub_self, List.drop_zero]
            rw [htop_eq] at heq_p; have hlt_eval := admissibleEval_length_lt_iterWord μ b hadm
            change (admissibleEval μ ((init ++ [c], d₀) :: rest)).length <
              (μ.iterWord b k).length at hlt_eval
            rw [heq_kp] at hlt_eval
            have hlen_c := congrArg List.length
              (show admissibleEval μ ((init, c) :: rest) ++ [c] =
                admissibleEval μ ((init ++ [c], d₀) :: rest) by
                  simp [admissibleEval_cons, List.append_assoc])
            have hlen_eq := congrArg List.length heq_p
            simp only [List.length_append, List.length_singleton] at hlen_c hlen_eq; omega
          · rw [hlen_same] at hpk
            have hp_lt_k : p < k := by omega
            have htop_is_eq : admissibleTopBlock p ((init, c) :: rest) =
                admissibleTopBlock p ((init ++ [c], d₀) :: rest) := by
              rw [admissibleTopBlock_def, admissibleTopBlock_def, hlen_same]
              change ((init, c) :: rest).drop (k - p) = ((init ++ [c], d₀) :: rest).drop (k - p)
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - p ≠ 0)
              rw [hm, List.drop_succ_cons, List.drop_succ_cons]
            rw [htop_is_eq] at heq_p; exact htop_gt hpk heq_p
    rcases hc with ⟨seq, hlen, hseq_mod, hc_wit, hadm⟩ | ⟨_, _, hcol, _⟩
    · rcases hadm with ha_adm | ⟨hb_adm, hne_full⟩
      · obtain ⟨seq', _, hmod', ⟨p₀, rest, init, rfl, hp₀⟩, ha_adm', htop'⟩ :=
          exists_cropped_right_baseLetterSetE hu.1 hpref_a seq hlen hseq_mod hc_wit ha_adm
        obtain ⟨m₀, d₀⟩ := p₀; dsimp only at hp₀; subst hp₀
        set k := ((init ++ [c], d₀) :: rest).length
        by_cases hzero : (∀ x ∈ rest, x.1 = []) ∧ init = []
        · obtain ⟨hrest_nil, rfl⟩ := hzero
          let seq' := zeroBot μ hne d₀ ℓ ++ (([c], d₀) :: rest)
          have hmod_s' : seq'.length ≡ r [MOD p] := by
            rw [List.length_append, zeroBot_length]
            exact (Nat.ModEq.add_left ℓ hmod').trans hmod
          have hadm_s' : IsLetterAdmissible μ a seq' := (isLetterAdmissible_append μ a _ _).2
            ⟨ha_adm',
              by simpa [admissibleHeadLetter_cons] using zeroBot_isLetterAdmissible μ hne d₀ ℓ⟩
          have htop_s' : p ≤ seq'.length → admissibleTopConcat p seq' ≠ [] := fun hp_le hnil ↦ by
            have htop_all := (admissibleTopConcat_eq_nil_iff p seq').1 hnil
            by_cases hpk : p ≤ k
            · rw [admissibleTopBlock_zeroBot_append_of_le hne d₀
                (show p ≤ (([c], d₀) :: rest).length from hpk)] at htop_all
              exact htop' hpk ((admissibleTopConcat_eq_nil_iff p _).2 htop_all)
            · rw [admissibleTopBlock_zeroBot_append_of_lt hne d₀
                (show (([c], d₀) :: rest).length < p by simp [k] at hpk; omega)
                (by simpa [seq', zeroBot_length] using hp_le)] at htop_all
              exact absurd (htop_all ([c], d₀) (List.mem_append_right _ List.mem_cons_self))
                (by simp)
          have hrep' := dtRepInt_of_right_admissible hμ hu hseed hr hmod_s' hadm_s' htop_s'
          have heval_s' : admissibleEval μ seq' = μ.iterWord c ℓ := by
            rw [admissibleEval_append, zeroBot_length, zeroBot_admissibleEval, List.append_nil,
              admissibleEval_cons, admissibleEval_eq_nil_of_forall hrest_nil,
              WordMorphism.expand_nil, List.nil_append, WordMorphism.iterWord_def,
              WordMorphism.expand_singleton]
          have hdig_s' : admissibleDigits seq' =
              List.replicate rest.length 0 ++ [1] ++ List.replicate ℓ 0 := by
            rw [admissibleDigits_append, zeroBot_admissibleDigits, admissibleDigits_cons,
              admissibleDigits_eq_replicate_of_forall hrest_nil, List.length_singleton,
              List.append_assoc]
          have hev := hUV ((admissibleEval μ seq').length : ℤ)
          rw [hrep', heval_s', hdig_s', evalPosInt_zero_cons, evalPosNat_append_replicate_zero,
            evalPosNat_replicate_zero, zero_add, one_mul] at hev
          exact Int.ofNat.inj hev
        · refine diff_evalPosInt_right_pair hμ hu hseed hr hUV
            ((Nat.ModEq.add_right ℓ hmod').trans (by rwa [Nat.add_comm])) ha_adm' ?_ ?_
          · intro hp_le hnil; have htop_all := (admissibleTopConcat_eq_nil_iff p _).1 hnil
            by_cases hpk : p ≤ k
            · rw [admissibleTopBlock_zeroBot_append_of_le hne d₀ hpk] at htop_all
              exact htop' hpk ((admissibleTopConcat_eq_nil_iff p _).2 htop_all)
            · rw [admissibleTopBlock_zeroBot_append_of_lt hne d₀ (by omega)
                (by simpa [zeroBot_length] using hp_le)] at htop_all
              exact List.append_ne_nil_of_right_ne_nil init (List.cons_ne_nil c [])
                (htop_all (init ++ [c], d₀) (List.mem_append_right _ List.mem_cons_self))
          · intro hp_le hnil; have htop_all := (admissibleTopConcat_eq_nil_iff p _).1 hnil
            have hlen_c : ((init, c) :: rest).length = k := rfl
            by_cases hpk : p ≤ k
            · by_cases heq_kp : p = k
              · rw [admissibleTopBlock_zeroBot_append_of_le hne c (hlen_c ▸ hpk),
                  show admissibleTopBlock p ((init, c) :: rest) = (init, c) :: rest by
                    rw [admissibleTopBlock_def, hlen_c, heq_kp, Nat.sub_self, List.drop_zero]]
                  at htop_all
                exact hzero ⟨fun x hx ↦ htop_all x (List.mem_cons_of_mem _ hx),
                  htop_all (init, c) List.mem_cons_self⟩
              · have hp_lt_k : p < k := by omega
                have htop_eq_drop : admissibleTopBlock p ((init, c) :: rest) =
                    admissibleTopBlock p ((init ++ [c], d₀) :: rest) := by
                  rw [admissibleTopBlock_def, admissibleTopBlock_def, hlen_c]
                  change ((init, c) :: rest).drop (k - p) = ((init ++ [c], d₀) :: rest).drop (k - p)
                  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - p ≠ 0)
                  rw [hm, List.drop_succ_cons, List.drop_succ_cons]
                rw [admissibleTopBlock_zeroBot_append_of_le hne c (hlen_c ▸ hpk), htop_eq_drop]
                  at htop_all
                exact htop' hpk ((admissibleTopConcat_eq_nil_iff p _).2 htop_all)
            · rw [admissibleTopBlock_zeroBot_append_of_lt hne c (by rw [hlen_c]; omega)
                (by simpa [zeroBot_length] using hp_le)] at htop_all
              exact hzero ⟨fun x hx ↦
                htop_all x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)),
                htop_all (init, c) (List.mem_append_right _ List.mem_cons_self)⟩
      · obtain ⟨seq', _, hmod', hc', hadm', hne_full', htop'⟩ :=
          exists_cropped_left_baseLetterSetE hu.1 hsuff_b seq hlen hseq_mod hc_wit hb_adm hne_full
        exact hb_branch seq' hmod' hc' hadm' htop' (fun _ heq ↦ absurd heq hne_full')
    · obtain ⟨_, seq, hseq_len, hadm, _, hhead, p₀, rest, init, hseq_eq, hp₀⟩ :=
        (colMinusTwoSameParent_iff_admissible hμ).1 hcol
      refine hb_branch seq (by rw [hseq_len]) ⟨p₀, rest, init, hseq_eq, hp₀⟩
        hadm (fun hpk ↦ absurd hpk (by omega)) (fun _ _ ↦ by rwa [hhead, hseq_len])
  have hC_val : ∀ j ≤ r, ∀ c d : A, ColMinusTwoSameParent μ b j c d →
      (μ.iterWord d (p - j)).length = 1 → U (r - j) = (μ.iterWord c (r - j)).length := by
    intro j hj c d hcol _
    obtain ⟨_, seq, hseq_len, hadm, _, hhead, p₀, rest, init, rfl, hp₀⟩ :=
      (colMinusTwoSameParent_iff_admissible hμ).1 hcol
    obtain ⟨m₀, d₀⟩ := p₀; dsimp only at hp₀ hhead; subst hp₀ hhead
    refine diff_evalPosInt_left_pair hμ hu hseed hr hUV
      (by rw [hseq_len, Nat.add_sub_cancel' hj]) hadm
      (fun h ↦ by simp [zeroBot_length, hseq_len] at h; omega)
      (fun h ↦ by simp [zeroBot_length] at h; simp only [List.length_cons] at hseq_len; omega)
  refine ⟨hE, hC_val, ?_⟩; intro j hj _ c d hcol hd_len e he
  have h1 := hC_val j hj c d hcol hd_len
  have h2 := hE j (by omega) (r - j) (by rw [Nat.sub_add_cancel hj]) e he; omega

private lemma evalPosNat_admissibleDigits_eq_length_admissibleEval {μ : WordMorphism A}
    {U : ℕ → ℕ} {seq : List (List A × A)}
    (hmatch : ∀ i : Fin seq.length, ∀ c ∈ (seq[i.1]).1, U i.1 = (μ.iterWord c i.1).length) :
    evalPosNat U (admissibleDigits seq) = (admissibleEval μ seq).length := by
  induction seq using List.reverseRecOn with
  | nil => simp
  | append_singleton rest p ih =>
    obtain ⟨m, a⟩ := p
    have hrest : ∀ i : Fin rest.length, ∀ c ∈ (rest[i.1]).1,
        U i.1 = (μ.iterWord c i.1).length := fun i c hc ↦ by
      have hm := hmatch ⟨i.1, by simp⟩ c; rw [List.getElem_append_left i.2] at hm; exact hm hc
    have htop : ∀ c ∈ m, U rest.length = (μ.iterWord c rest.length).length := fun c hc ↦ by
      have hm := hmatch ⟨rest.length, by simp⟩ c
      rw [List.getElem_append_right le_rfl] at hm
      exact hm (by simpa only [Nat.sub_self, List.getElem_singleton] using hc)
    have hexp_len : ∀ w : List A, (∀ c ∈ w, U rest.length = (μ.iterWord c rest.length).length) →
        ((μ.pow rest.length).expand w).length = w.length * U rest.length := fun w hw ↦ by
      induction w with | nil => simp | cons z zs ihw =>
        rw [WordMorphism.expand_cons, List.length_append, List.length_cons,
          ← WordMorphism.iterWord_eq_mapLetter_pow, ← hw z List.mem_cons_self,
          ihw (fun y hy ↦ hw y (List.mem_cons_of_mem z hy)), Nat.succ_mul, Nat.add_comm]
    rw [admissibleDigits_append_singleton, evalPosNat_cons, length_admissibleDigits,
      ih hrest, admissibleEval_append_singleton, List.length_append, hexp_len m htop]

private lemma isLetterAdmissible_drop {μ : WordMorphism A} {x : A} {seq : List (List A × A)}
    (hadm : IsLetterAdmissible μ x seq) (i : ℕ) : IsLetterAdmissible μ x (seq.drop i) := by
  induction i generalizing seq with | zero => simpa using hadm | succ i ih =>
    cases seq with | nil => simp | cons p rest =>
      rw [List.drop_succ_cons]; exact ih ((isLetterAdmissible_cons μ x p rest).1 hadm).2

private lemma subseq_mem_baseLetterSetE_of_prefix_ne {μ : WordMorphism A} {b a x : A}
    {p : ℕ} {seq : List (List A × A)} (hseq_adm : IsLetterAdmissible μ x seq)
    {i : ℕ} (hi : i < seq.length) {pref_c suff_c : List A} {c : A}
    (hsplit_i : (seq[i]).1 = pref_c ++ [c] ++ suff_c)
    (hx : x = a ∨ (x = b ∧ (suff_c ≠ [] ∨
      (let d_c := if h : suff_c = [] then (seq[i]).2 else suff_c.head h
       let subseq := (pref_c ++ [c], d_c) :: seq.drop (i + 1)
       admissibleEval μ subseq ++ [d_c] ≠ μ.iterWord b subseq.length))))
    {j : ℕ} (hmod_j : seq.length - i ≡ j [MOD p]) : c ∈ baseLetterSetE μ b a p j := by
  let d_c : A := if h : suff_c = [] then (seq[i]).2 else suff_c.head h
  let subseq : List (List A × A) := (pref_c ++ [c], d_c) :: seq.drop (i + 1)
  have hsub_len : subseq.length = seq.length - i := by
    simp only [subseq, List.length_cons, List.length_drop]; omega
  have hadm_drop : IsLetterAdmissible μ x (seq.drop i) := isLetterAdmissible_drop hseq_adm i
  rw [List.drop_eq_getElem_cons hi] at hadm_drop
  obtain ⟨hi_pref, hdrop_adm⟩ := (isLetterAdmissible_cons μ x seq[i] (seq.drop (i + 1))).1 hadm_drop
  have hsub_pref : (pref_c ++ [c]) ++ [d_c] <+:
      μ.mapLetter (admissibleHeadLetter x (seq.drop (i + 1))) := by
    dsimp only [d_c]; split_ifs with hsuff
    · subst hsuff; simpa [hsplit_i, List.append_assoc] using hi_pref
    · obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hsuff
      have hhead_eq : suff_c.head hsuff = y := by simp [hy]
      rw [hhead_eq]; rcases hi_pref with ⟨t, ht⟩
      refine ⟨ys ++ [(seq[i]).2] ++ t, ?_⟩
      rw [hsplit_i, hy] at ht; simpa [List.append_assoc] using ht
  have hsub_adm : IsLetterAdmissible μ x subseq :=
    (isLetterAdmissible_cons μ x (pref_c ++ [c], d_c) (seq.drop (i + 1))).2 ⟨hsub_pref, hdrop_adm⟩
  refine ⟨subseq, by simp [subseq], by rwa [hsub_len],
    ⟨(pref_c ++ [c], d_c), seq.drop (i + 1), pref_c, rfl, rfl⟩, ?_⟩
  rcases hx with rfl | ⟨hxb, hb⟩
  · exact Or.inl hsub_adm
  · refine Or.inr ⟨hxb ▸ hsub_adm, ?_⟩
    rcases hb with hsuff_ne | hne_sub
    · intro heq; obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hsuff_ne
      have hd_eq : d_c = y := by dsimp only [d_c]; rw [dite_eq_right hsuff_ne]; simp [hy]
      have hpref_sub : (pref_c ++ [c]) ++ [y] ++ (ys ++ [(seq[i]).2]) <+:
          μ.mapLetter (admissibleHeadLetter x (seq.drop (i + 1))) := by
        rw [hsplit_i, hy] at hi_pref; simpa [List.append_assoc] using hi_pref
      have hpr := admissibleEval_append_singleton_prefix_iterWord μ x (seq.drop (i + 1)) hdrop_adm
      rw [List.length_drop, show seq.length - (i + 1) = subseq.length - 1 by omega] at hpr
      have hpr_exp := μ.expand_prefix_of_prefix hpr
      rw [WordMorphism.expand_append, WordMorphism.expand_singleton, ← μ.iterWord_succ,
        show subseq.length - 1 + 1 = subseq.length by omega] at hpr_exp
      have heval_sub : admissibleEval μ subseq ++ [admissibleHeadLetter b subseq] =
          μ.expand (admissibleEval μ (seq.drop (i + 1))) ++ (pref_c ++ [c] ++ [y]) := by
        simp [subseq, admissibleEval_cons, hd_eq, List.append_assoc]
      rw [heq, ← hxb] at heval_sub
      have hcat : μ.expand (admissibleEval μ (seq.drop (i + 1))) ++
          ((pref_c ++ [c]) ++ [y] ++ (ys ++ [(seq[i]).2])) <+:
          μ.expand (admissibleEval μ (seq.drop (i + 1))) ++
            μ.mapLetter (admissibleHeadLetter x (seq.drop (i + 1))) :=
        (List.prefix_append_right_inj _).2 hpref_sub
      have hle_tot := (hcat.trans hpr_exp).length_le
      have hlen_eq := congrArg List.length heval_sub
      simp only [List.length_append, List.length_cons, List.length_nil] at hle_tot hlen_eq; omega
    · rwa [admissibleHeadLetter_cons]

private lemma length_iterWord_le_sub_of_top_ne_full {μ : WordMorphism A} (hne : IsNonerasing μ)
    {b : A} {p : ℕ} {S : List (List A × A)} (hS_len : p ≤ S.length)
    (hadm : IsLetterAdmissible μ b S) (htop_ne : admissibleEval μ (admissibleTopBlock p S) ++
      [admissibleHeadLetter b (admissibleTopBlock p S)] ≠ μ.iterWord b p) :
    (admissibleEval μ S).length + 1 < (μ.iterWord b S.length).length := by
  let bot := S.take (S.length - p); let top := admissibleTopBlock p S
  have hsplit : bot ++ top = S := take_append_admissibleTopBlock p S
  have htop_len : top.length = p := length_admissibleTopBlock_of_le hS_len
  have hbot_len : bot.length = S.length - p := by simp only [bot, List.length_take]; omega
  obtain ⟨hadm_top, hadm_bot⟩ := (isLetterAdmissible_append μ b bot top).1 (hsplit ▸ hadm)
  obtain ⟨rem, hrem⟩ := admissibleEval_append_singleton_prefix_iterWord μ b top hadm_top
  rw [htop_len] at hrem
  have hrem_ne : rem ≠ [] := fun hnil ↦ by rw [hnil, List.append_nil] at hrem; exact htop_ne hrem
  have hlt_bot := admissibleEval_length_lt_iterWord μ (admissibleHeadLetter b top) hadm_bot
  rw [hbot_len] at hlt_bot
  have hexp_rem : 0 < ((μ.pow (S.length - p)).expand rem).length :=
    (hne.pow (S.length - p)).length_expand_pos_of_ne_nil hrem_ne
  have hiter_eq : μ.iterWord b S.length =
      (μ.pow (S.length - p)).expand (admissibleEval μ top) ++
        μ.iterWord (admissibleHeadLetter b top) (S.length - p) ++
        (μ.pow (S.length - p)).expand rem := by
    conv_lhs => rw [show S.length = (S.length - p) + p by omega, iterWord_add, ← hrem]
    simp only [WordMorphism.expand_append, WordMorphism.expand_singleton,
      ← WordMorphism.iterWord_eq_mapLetter_pow, List.append_assoc]
  have hS_eval : admissibleEval μ S =
      (μ.pow (S.length - p)).expand (admissibleEval μ top) ++ admissibleEval μ bot := by
    conv_lhs => rw [← hsplit, admissibleEval_append, hbot_len]
  have hlen1 := congrArg List.length hiter_eq; have hlen2 := congrArg List.length hS_eval
  simp only [List.length_append] at hlen1 hlen2; omega

/-- Converse evaluation theorem: assuming constancy of `c ↦ |μ^ℓ(c)|` on `letterSetE μ b a p j`
whenever `ℓ + j ≡ r [MOD p]` and `SatisfiesConditionC μ b a p r`, the canonical weights
`mainWeightU` and `mainWeightV` evaluate `dtRepInt ... n` back to `n` for every `n : ℤ`. -/
theorem evalPosInt_mainWeight_dtRepInt {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p)
    (hconst : ∀ j < p, ∀ ℓ : ℕ, ℓ + j ≡ r [MOD p] → ∀ c ∈ letterSetE μ b a p j,
      ∀ e ∈ letterSetE μ b a p j, (μ.iterWord c ℓ).length = (μ.iterWord e ℓ).length)
    (hC : SatisfiesConditionC μ b a p r) (n : ℤ) :
    evalPosInt (mainWeightU μ b a p r) (mainWeightV μ b)
      (dtRepInt μ hμ b a p u hu hseed r hr n) = n := by
  have hp : 1 ≤ p := hu.1; have hne := hμ.isNonerasing
  by_cases hn : 0 ≤ n
  · obtain ⟨hmod, hadm, _, heval⟩ := dtRepRightSeq_spec hμ hu hseed hr n.toNat
    set seq := dtRepRightSeq μ hμ b a p u hu hseed r hr n.toNat
    have hmatch : ∀ i : Fin seq.length, ∀ c ∈ (seq[i.1]).1,
        mainWeightU μ b a p r i.1 = (μ.iterWord c i.1).length := fun i c hc ↦ by
      obtain ⟨pref_c, suff_c, hsplit_i⟩ := List.append_of_mem hc
      rw [← List.singleton_append, ← List.append_assoc] at hsplit_i
      let j := (seq.length - i.1) % p
      have hmod_ij : i.1 + j ≡ r [MOD p] := by
        simp only [Nat.ModEq, j]
        rw [Nat.add_mod_mod, show i.1 + (seq.length - i.1) = seq.length by omega]; exact hmod
      exact mainWeightU_eq_of_mem_letterSetE hr (Nat.mod_lt _ hp) hmod_ij hconst
        (Or.inl (subseq_mem_baseLetterSetE_of_prefix_ne hadm i.isLt hsplit_i (Or.inl rfl)
          (by simp [Nat.ModEq])))
    rw [dtRepInt_nonneg _ _ _ _ _ _ _ _ _ _ hn, evalPosInt_zero_cons,
      evalPosNat_admissibleDigits_eq_length_admissibleEval hmatch, ← heval, List.length_infPrefix]
    omega
  · have hn_lt : n < 0 := by omega
    obtain ⟨hmod, hadm, htop_ne, hbound, heval⟩ :=
      dtRepLeftSeq_spec hμ hu hseed hr (by omega : n ≤ -1)
    let seq := dtRepLeftSeq μ hμ b a p u hu hseed r hr (by omega : n ≤ -1)
    change seq.length ≡ r [MOD p] at hmod; change IsLetterAdmissible μ b seq at hadm
    change (p ≤ seq.length → admissibleEval μ (admissibleTopBlock p seq) ++
      [admissibleHeadLetter b (admissibleTopBlock p seq)] ≠ μ.iterWord b p) at htop_ne
    change -((μ.iterWord b seq.length).length : ℤ) ≤ n at hbound
    change leftInterval ((expandLeftInf μ)^[r] (leftHalf u))
      (-((μ.iterWord b seq.length).length : ℤ)) (n - 1) (by omega) = admissibleEval μ seq at heval
    have hmatch : ∀ i : Fin seq.length, ∀ c ∈ (seq[i.1]).1,
        mainWeightU μ b a p r i.1 = (μ.iterWord c i.1).length := fun i c hc ↦ by
      obtain ⟨pref_c, suff_c, hsplit_i⟩ := List.append_of_mem hc
      rw [← List.singleton_append, ← List.append_assoc] at hsplit_i
      let j := (seq.length - i.1) % p; have hj_lt : j < p := Nat.mod_lt _ hp
      have hj_mod : seq.length - i.1 ≡ j [MOD p] := by simp [j, Nat.ModEq]
      have hmod_ij : i.1 + j ≡ r [MOD p] := by
        simp only [Nat.ModEq, j]
        rw [Nat.add_mod_mod, show i.1 + (seq.length - i.1) = seq.length by omega]; exact hmod
      by_cases hsuff_ne : suff_c ≠ []
      · exact mainWeightU_eq_of_mem_letterSetE hr hj_lt hmod_ij hconst
          (Or.inl (subseq_mem_baseLetterSetE_of_prefix_ne hadm i.isLt hsplit_i
            (Or.inr ⟨rfl, Or.inl hsuff_ne⟩) hj_mod))
      · push Not at hsuff_ne; subst hsuff_ne
        let subseq : List (List A × A) := (pref_c ++ [c], (seq[i.1]).2) :: seq.drop (i.1 + 1)
        by_cases hsub_ne : admissibleEval μ subseq ++ [(seq[i.1]).2] ≠ μ.iterWord b subseq.length
        · exact mainWeightU_eq_of_mem_letterSetE hr hj_lt hmod_ij hconst
            (Or.inl (subseq_mem_baseLetterSetE_of_prefix_ne hadm i.isLt hsplit_i
              (Or.inr ⟨rfl, Or.inr (by simpa [subseq] using hsub_ne)⟩) hj_mod))
        · push Not at hsub_ne
          have hsub_len : subseq.length = seq.length - i.1 := by
            simp only [subseq, List.length_cons, List.length_drop]; omega
          have hsub_drop : subseq = seq.drop i.1 := by
            rw [List.drop_eq_getElem_cons i.isLt]; dsimp only [subseq]
            exact congrArg (· :: seq.drop (i.1 + 1)) (Prod.ext (by simpa using hsplit_i.symm) rfl)
          have hadm_sub : IsLetterAdmissible μ b subseq := by
            rw [hsub_drop]; exact isLetterAdmissible_drop hadm i.1
          have hcol_full : ColMinusTwoSameParent μ b subseq.length c (seq[i.1]).2 := by
            rw [colMinusTwoSameParent_iff_admissible hμ]
            refine ⟨by simp [subseq], subseq, rfl, hadm_sub,
              by simpa [subseq, admissibleHeadLetter_cons] using hsub_ne,
              by simp [subseq], (pref_c ++ [c], (seq[i.1]).2), seq.drop (i.1 + 1), pref_c, rfl, rfl⟩
          have hsub_lt_p : subseq.length < p := by
            by_contra hp_le; push Not at hp_le
            have htop_eq : admissibleTopBlock p subseq = admissibleTopBlock p seq := by
              rw [admissibleTopBlock_def, admissibleTopBlock_def, hsub_drop, List.length_drop,
                List.drop_drop, show i.1 + (seq.length - i.1 - p) = seq.length - p by omega]
            have hlt_sub := length_iterWord_le_sub_of_top_ne_full hne hp_le hadm_sub
              (by rw [htop_eq]; exact htop_ne (by omega))
            have hlen_eq := congrArg List.length hsub_ne
            simp only [List.length_append, List.length_singleton] at hlen_eq; omega
          have hj_eq : j = subseq.length := by
            dsimp only [j]; rw [← hsub_len, Nat.mod_eq_of_lt hsub_lt_p]
          rw [← hj_eq] at hcol_full
          by_cases hd_gt : 1 < (μ.iterWord (seq[i.1]).2 (p - j)).length
          · exact mainWeightU_eq_of_mem_letterSetE hr hj_lt hmod_ij hconst
              (Or.inr ⟨hj_lt, (seq[i.1]).2, hcol_full, hd_gt⟩)
          · have hd_len : (μ.iterWord (seq[i.1]).2 (p - j)).length = 1 := by
              have hpos := hne.length_iterWord_pos (seq[i.1]).2 (p - j); omega
            have hseq_lt_p : seq.length < p := by
              by_contra hpk; push Not at hpk
              let top := admissibleTopBlock p seq
              have htop_len : top.length = p := length_admissibleTopBlock_of_le hpk
              let mid := top.take (i.1 - (seq.length - p))
              have hmid_split : mid ++ subseq = top := by
                rw [hsub_drop]; dsimp only [mid, top]; rw [admissibleTopBlock_def]
                have h1 := List.take_append_drop (i.1 - (seq.length - p))
                  (seq.drop (seq.length - p))
                rwa [List.drop_drop,
                  show seq.length - p + (i.1 - (seq.length - p)) = i.1 by omega] at h1
              have hmid_len : mid.length = p - j := by
                have hlen_m := congrArg List.length hmid_split
                rw [List.length_append, htop_len, hsub_drop, List.length_drop, ← hsub_len,
                  ← hj_eq] at hlen_m; omega
              have htop_adm : IsLetterAdmissible μ b top :=
                ((isLetterAdmissible_append μ b _ top).1
                  ((take_append_admissibleTopBlock p seq) ▸ hadm)).1
              have hmid_adm : IsLetterAdmissible μ (seq[i.1]).2 mid := by
                have h := (isLetterAdmissible_append μ b mid subseq).1 (hmid_split ▸ htop_adm)
                simpa [subseq, admissibleHeadLetter_cons] using h.2
              have hpr_mid := admissibleEval_append_singleton_prefix_iterWord μ (seq[i.1]).2 mid
                hmid_adm
              rw [hmid_len] at hpr_mid
              have hmid_eq : admissibleEval μ mid ++ [admissibleHeadLetter (seq[i.1]).2 mid] =
                  μ.iterWord (seq[i.1]).2 (p - j) := by
                rcases hpr_mid with ⟨rem, hrem⟩
                have hlen_rem := congrArg List.length hrem
                simp only [List.length_append, List.length_singleton, hd_len] at hlen_rem
                have hrem_nil : rem = [] := List.length_eq_zero_iff.1 (by omega)
                rwa [hrem_nil, List.append_nil] at hrem
              have hhead_eq :
                  admissibleHeadLetter b top = admissibleHeadLetter (seq[i.1]).2 mid := by
                rw [← hmid_split, admissibleHeadLetter_append]
                simp [subseq, admissibleHeadLetter_cons]
              have htop_eq_full : admissibleEval μ top ++ [admissibleHeadLetter b top] =
                  μ.iterWord b p := by
                conv_lhs =>
                  rw [hhead_eq, ← hmid_split, admissibleEval_append, hmid_len, List.append_assoc,
                    hmid_eq, WordMorphism.iterWord_def, ← WordMorphism.expand_append]
                have hsub_eq_j : admissibleEval μ subseq ++ [(seq[i.1]).2] = μ.iterWord b j := by
                  rwa [← hj_eq] at hsub_ne
                rw [hsub_eq_j, ← iterWord_add, show p - j + j = p by omega]
              exact htop_ne hpk htop_eq_full
            have hseq_eq_r : seq.length = r := by
              have h1 : seq.length % p = r % p := hmod
              rwa [Nat.mod_eq_of_lt hseq_lt_p, Nat.mod_eq_of_lt hr] at h1
            have hj_le_r : j ≤ r := by rw [hj_eq, hsub_len, ← hseq_eq_r]; omega
            rw [show i.1 = r - j by rw [hj_eq, hsub_len, ← hseq_eq_r]; omega]
            exact mainWeightU_eq_of_colMinusTwoSameParent hj_le_r hr hcol_full hd_len hC
    rw [dtRepInt_neg _ _ _ _ _ _ _ _ _ _ hn_lt, evalPosInt_one_cons, length_admissibleDigits,
      evalPosNat_admissibleDigits_eq_length_admissibleEval hmatch]; dsimp only [mainWeightV]
    have hev_len := congrArg List.length heval
    rw [length_leftInterval_neg _ _ (by omega : n ≤ -1) hbound] at hev_len
    have hcast : ((admissibleEval μ seq).length : ℤ) =
        ((μ.iterWord b seq.length).length : ℤ) + n := by
      rw [← hev_len, Int.toNat_of_nonneg (by omega)]
    change (((admissibleEval μ seq).length : ℤ) - ((μ.iterWord b seq.length).length : ℤ)) = n
    omega

/-- Main positionality characterization for Dumont–Thomas complement numeration systems over `ℤ`:
`dtRepInt μ hμ b a p u hu hseed r hr` is positional if and only if:
1. for every `j < p` and `ℓ : ℕ` with `ℓ + j ≡ r [MOD p]`, the length `|μ^ℓ(c)|` is constant for
   `c ∈ letterSetE μ b a p j`; and
2. `SatisfiesConditionC μ b a p r` holds. -/
theorem isPositionalInt_dtRepInt_iff {A : Type*} {μ : WordMorphism A} (hμ : IsSubstitution μ)
    {b a : A} {p : ℕ} {u : ℤ → A} (hu : IsTwoSidedPeriodicPt μ p u)
    (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) :
    IsPositionalInt (dtRepInt μ hμ b a p u hu hseed r hr) ↔
      (∀ j < p, ∀ ℓ : ℕ, ℓ + j ≡ r [MOD p] → ∀ c ∈ letterSetE μ b a p j,
        ∀ e ∈ letterSetE μ b a p j, (μ.iterWord c ℓ).length = (μ.iterWord e ℓ).length) ∧
      SatisfiesConditionC μ b a p r := by
  constructor
  · rintro ⟨_, U, V, hUV⟩; obtain ⟨hE, _, hC⟩ := forward_weights_of_evalPosInt hμ hu hseed hr hUV
    exact ⟨fun j hj ℓ hmod c hc e he ↦ (hE j hj ℓ hmod c hc).symm.trans (hE j hj ℓ hmod e he), hC⟩
  · rintro ⟨hconst, hC⟩
    exact ⟨⟨maxSubstDigit μ hμ, dtRepInt_digit_le hμ hu hseed hr⟩, mainWeightU μ b a p r,
      mainWeightV μ b, evalPosInt_mainWeight_dtRepInt hμ hu hseed hr hconst hC⟩

end MainTheorem

end Papers.arxiv_2503_04487
