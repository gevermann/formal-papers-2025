module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.Defs
public import Papers.arxiv_2510_15529.QuantumSearch
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Algorithms for the Closest Substring Problem (Section 5)

Formalization of Section 5 of Cudby and Strelchuk (*Parameterized quantum algorithms for closest
string problems*, `arXiv:2510.15529`), quantizing Marx's XP generator algorithm for the Closest
Substring Problem (CSSP) under Hamming distance (`main.tex:144-149, 618-655`):

## Main definitions

* `Papers.arxiv_2510_15529.IsUnanimousAt`: all strings in `G` share the same character at `p`.
* `Papers.arxiv_2510_15529.IsGenerator`: `G` generates `s` (`main.tex:624`).
* `Papers.arxiv_2510_15529.conflictPositions` / `generatorConflict`: conflict count of `G`
  (`main.tex:625`).
* `Papers.arxiv_2510_15529.allSubstrings`: the set `T` of all length-`L` substrings of `S`
  (`main.tex:639`).
* `Papers.arxiv_2510_15529.candGenSet` / `candGenStr` / `csspCandidateOracle`: explicit
  enumeration of candidate generators and generated strings for nested Grover search.

## Main results

* `Papers.arxiv_2510_15529.card_generatedStrings_le`: a nonempty generator `G` generates at
  most `σ ^ (generatorConflict G)` strings (`main.tex:644`).
* `Papers.arxiv_2510_15529.lem_generator`: **Lemma 2 (`lem:generator`, Marx 2005,
  `main.tex:629-636`)** — every solvable Hamming CSSP instance admits a solution `sHat` and a
  nonempty generator `G ⊆ allSubstrings S L` of size `|G| ≤ ⌊log₂ d⌋ + 2` and conflict at most
  `d * (⌊log₂ d⌋ + 2)`.
* `Papers.arxiv_2510_15529.prop_cssp_hamming`: **Proposition 4 (`prop:cssp_hamming`,
  `main.tex:144-149, 638-654`)** — nested Grover search over generators and generated strings
  deciding Hamming CSSP in `Õ(σ^{d (log₂ d + 2) / 2} · (k n)^{log₂(d) / 2} · k² n³)`.

## References

* Josh Cudby and Sergii Strelchuk, *Parameterized quantum algorithms for closest string problems*,
  `arXiv:2510.15529`, Section 5.
* Dániel Marx, *The Closest Substring Problem with small distances*, FOCS 2005 / SIAM J. Comput.
  38(4):1382–1410, 2008.
-/

public section

namespace Papers.arxiv_2510_15529

open Finset

/-! ### Generators and Conflict (`main.tex:623-628`) -/

/-- A set `G` of length-`L` strings is *unanimous* at position `p` if all strings in `G` agree
at `p`. -/
def IsUnanimousAt {L : ℕ} {α : Type*} (G : Finset (Fin L → α)) (p : Fin L) : Prop :=
  ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ p = g₂ p

/-- `G` is a *generator* of `s` if whenever all strings in `G` agree at position `p`, `s` also has
that character at `p` (`main.tex:624`). -/
def IsGenerator {L : ℕ} {α : Type*} (G : Finset (Fin L → α)) (s : Fin L → α) : Prop :=
  ∀ p : Fin L, IsUnanimousAt G p → ∀ g ∈ G, s p = g p

/-- The set of *conflict positions* where the strings of `G` do not all agree (`main.tex:625`). -/
def conflictPositions {L : ℕ} {α : Type*} [DecidableEq α] (G : Finset (Fin L → α)) :
    Finset (Fin L) :=
  univ.filter fun p => ∃ g₁ ∈ G, ∃ g₂ ∈ G, g₁ p ≠ g₂ p

/-- The *conflict* of a generator `G`: the number of positions where the strings of `G` do not
all agree (`main.tex:625`). -/
def generatorConflict {L : ℕ} {α : Type*} [DecidableEq α] (G : Finset (Fin L → α)) : ℕ :=
  (conflictPositions G).card

/-- A position lies outside `conflictPositions G` iff `G` is unanimous at that position. -/
theorem not_mem_conflictPositions_iff {L : ℕ} {α : Type*} [DecidableEq α]
    (G : Finset (Fin L → α)) (p : Fin L) :
    p ∉ conflictPositions G ↔ IsUnanimousAt G p := by
  simp only [conflictPositions, mem_filter, mem_univ, true_and, IsUnanimousAt]
  push Not
  rfl

/-- Every conflict position of `G` must disagree with any reference string `s₀` on at least one
member `g ∈ G`, giving `generatorConflict G ≤ ∑ g ∈ G, hammingDist s₀ g`. -/
theorem generatorConflict_le_sum_hammingDist {L : ℕ} {α : Type*} [DecidableEq α]
    (G : Finset (Fin L → α)) (s₀ : Fin L → α) :
    generatorConflict G ≤ ∑ g ∈ G, hammingDist s₀ g := by
  have hsub : conflictPositions G ⊆
      G.biUnion (fun g => univ.filter fun p : Fin L => s₀ p ≠ g p) := by
    intro p hp
    simp only [conflictPositions, mem_filter, mem_univ, true_and] at hp
    obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := hp
    by_cases h1 : s₀ p = g₁ p
    · refine mem_biUnion.mpr ⟨g₂, hg₂, mem_filter.mpr ⟨mem_univ p, ?_⟩⟩
      rw [h1]; exact hne
    · exact mem_biUnion.mpr ⟨g₁, hg₁, mem_filter.mpr ⟨mem_univ p, h1⟩⟩
  calc generatorConflict G
      = (conflictPositions G).card := rfl
    _ ≤ (G.biUnion fun g => univ.filter fun p : Fin L => s₀ p ≠ g p).card := card_le_card hsub
    _ ≤ ∑ g ∈ G, (univ.filter fun p : Fin L => s₀ p ≠ g p).card := card_biUnion_le
    _ = ∑ g ∈ G, hammingDist s₀ g := sum_congr rfl fun g _ => rfl

/-- The set of all length-`L` strings generated by `G`. -/
def generatedStrings {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (G : Finset (Fin L → α)) : Finset (Fin L → α) :=
  let : DecidablePred (IsGenerator G) := fun s => by
    unfold IsGenerator IsUnanimousAt; infer_instance
  univ.filter (IsGenerator G)

/-- A nonempty generator `G` generates at most `|α| ^ (generatorConflict G)` strings
(`main.tex:644`). -/
theorem card_generatedStrings_le {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {G : Finset (Fin L → α)} (hG : G.Nonempty) :
    (generatedStrings G).card ≤ (Fintype.card α) ^ (generatorConflict G) := by
  obtain ⟨g₀, hg₀⟩ := hG
  let restrict : (Fin L → α) → (conflictPositions G → α) := fun s p => s p.1
  have hinj : Set.InjOn restrict (generatedStrings G : Set (Fin L → α)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hg₁ : IsGenerator G s₁ := by
      simp only [mem_coe, generatedStrings, mem_filter, mem_univ, true_and] at hs₁; exact hs₁
    have hg₂ : IsGenerator G s₂ := by
      simp only [mem_coe, generatedStrings, mem_filter, mem_univ, true_and] at hs₂; exact hs₂
    funext p
    by_cases hp : p ∈ conflictPositions G
    · exact congrFun heq ⟨p, hp⟩
    · have hun : IsUnanimousAt G p := (not_mem_conflictPositions_iff G p).mp hp
      rw [hg₁ p hun g₀ hg₀, hg₂ p hun g₀ hg₀]
  calc (generatedStrings G).card
      = ((generatedStrings G).image restrict).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (conflictPositions G → α)).card := card_le_univ _
    _ = (Fintype.card α) ^ (generatorConflict G) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_coe]; rfl

/-- The set `T` of all length-`L` substrings of the input strings `S : Fin k → (Fin n → α)`
(`main.tex:639`). -/
def allSubstrings {k n : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (L : ℕ) (hLn : L ≤ n) : Finset (Fin L → α) :=
  (univ : Finset (Fin k × Fin (n - L + 1))).image fun p =>
    substringAt (S p.1) p.2.1 (by omega)

/-- Every element of `allSubstrings S L hLn` is a length-`L` substring of some input string `S i`.
-/
theorem mem_allSubstrings_iff {k n L : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (hLn : L ≤ n) (t : Fin L → α) :
    t ∈ allSubstrings S L hLn ↔ ∃ i : Fin k, IsFixedLenSubstring t (S i) := by
  simp only [allSubstrings, mem_image, mem_univ, true_and, Prod.exists, isFixedLenSubstring_iff]
  constructor
  · rintro ⟨i, o, rfl⟩
    exact ⟨i, o.1, by omega, rfl⟩
  · rintro ⟨i, o, ho, rfl⟩
    exact ⟨i, ⟨o, by omega⟩, rfl⟩

/-- Cardinality upper bound `|T| ≤ k * (n - L + 1)` (`main.tex:642`). -/
theorem card_allSubstrings_le {k n L : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (hLn : L ≤ n) :
    (allSubstrings S L hLn).card ≤ k * (n - L + 1) := by
  calc (allSubstrings S L hLn).card
      ≤ (univ : Finset (Fin k × Fin (n - L + 1))).card := card_image_le
    _ = k * (n - L + 1) := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- For `1 ≤ L ≤ n`, `|T| ≤ k * n` (`main.tex:642`). -/
theorem card_allSubstrings_le_mul {k n L : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (hL : 1 ≤ L) (hLn : L ≤ n) :
    (allSubstrings S L hLn).card ≤ k * n :=
  (card_allSubstrings_le S hLn).trans (Nat.mul_le_mul_left k (by omega))

/-! ### Marx's Generator Lemma (`lem:generator`, `main.tex:629-636`) -/

/-- Unanimous positions of `G` where `G` disagrees with `s₀`. -/
private def unanimousWrong {L : ℕ} {α : Type*} [DecidableEq α]
    (G : Finset (Fin L → α)) (s₀ : Fin L → α) : Finset (Fin L) :=
  let : DecidablePred (IsUnanimousAt G) := fun p => by unfold IsUnanimousAt; infer_instance
  univ.filter fun p => IsUnanimousAt G p ∧ ∃ g ∈ G, g p ≠ s₀ p

/-- Halving step in Marx's generator construction: either replacing `s₀` on `unanimousWrong G s₀`
by the unanimous characters of `G` yields a valid CSSP solution generated by `G`, or some closest
input substring `t i` strictly halves the number of unanimous-wrong positions when added to `G`. -/
private theorem generator_halving_step {k n L d : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α))
    (t : Fin k → (Fin L → α)) (ht_sub : ∀ i, IsFixedLenSubstring (t i) (S i))
    (s₀ : Fin L → α) (ht_dist : ∀ i, hammingDist s₀ (t i) ≤ d)
    {G : Finset (Fin L → α)} (hG_ne : G.Nonempty) :
    (∃ sHat : Fin L → α, IsHammingClosestSubstring S d sHat ∧ IsGenerator G sHat) ∨
    ∃ i : Fin k, 2 * (unanimousWrong (insert (t i) G) s₀).card + 1 ≤
      (unanimousWrong G s₀).card := by
  obtain ⟨g₀, hg₀⟩ := hG_ne
  let B := unanimousWrong G s₀
  let s' : Fin L → α := fun p => if p ∈ B then g₀ p else s₀ p
  by_cases hvalid : ∀ i : Fin k, hammingDist s' (t i) ≤ d
  · left
    refine ⟨s', isHammingClosestSubstring_iff.mpr fun i => ⟨t i, ht_sub i, hvalid i⟩,
      fun p hun g hg => ?_⟩
    by_cases hpB : p ∈ B
    · simp only [s', hpB, ↓reduceIte]
      exact hun g₀ hg₀ g hg
    · simp only [s', hpB, ↓reduceIte]
      have hnot : ¬(IsUnanimousAt G p ∧ ∃ g' ∈ G, g' p ≠ s₀ p) := by
        simpa [B, unanimousWrong] using hpB
      have hall : ∀ g' ∈ G, g' p = s₀ p := by
        intro g' hg'
        by_contra hne
        exact hnot ⟨hun, g', hg', hne⟩
      exact (hall g hg).symm
  · push Not at hvalid
    obtain ⟨i, hi⟩ := hvalid
    right
    refine ⟨i, ?_⟩
    have hsplit_s' : hammingDist s' (t i) =
        (B.filter fun p => s' p ≠ t i p).card + (Bᶜ.filter fun p => s' p ≠ t i p).card := by
      unfold hammingDist
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union]
      simp
    have hsplit_s0 : hammingDist s₀ (t i) =
        (B.filter fun p => s₀ p ≠ t i p).card + (Bᶜ.filter fun p => s₀ p ≠ t i p).card := by
      unfold hammingDist
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union]
      simp
    have houtside : (Bᶜ.filter fun p => s' p ≠ t i p) = (Bᶜ.filter fun p => s₀ p ≠ t i p) := by
      ext p
      simp only [mem_filter, mem_compl]
      constructor <;> rintro ⟨hp, hne⟩ <;> exact ⟨hp, by simpa [s', hp] using hne⟩
    have hgt_B : (B.filter fun p => s₀ p ≠ t i p).card < (B.filter fun p => s' p ≠ t i p).card := by
      have := ht_dist i
      rw [hsplit_s', houtside] at hi
      rw [hsplit_s0] at this
      omega
    let A := B.filter fun p => t i p = g₀ p
    have hs'_eq : (B.filter fun p => s' p ≠ t i p).card = B.card - A.card := by
      have hdisj : Disjoint A (B.filter fun p => s' p ≠ t i p) := by
        rw [disjoint_left]
        intro p hpA hpne
        have hpB : p ∈ B := (mem_filter.mp hpA).1
        have htg : t i p = g₀ p := (mem_filter.mp hpA).2
        have hne : s' p ≠ t i p := (mem_filter.mp hpne).2
        exact hne (by simp [s', hpB, htg])
      have hunion : A ∪ (B.filter fun p => s' p ≠ t i p) = B := by
        ext p
        simp only [mem_union, mem_filter, A]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          by_cases htg : t i p = g₀ p
          · exact Or.inl ⟨hp, htg⟩
          · exact Or.inr ⟨hp, by simp [s', hp, Ne.symm htg]⟩
      have hsum := card_union_of_disjoint hdisj
      rw [hunion] at hsum
      omega
    have hs0_ge : A.card ≤ (B.filter fun p => s₀ p ≠ t i p).card := by
      refine card_le_card fun p hpA => ?_
      have hpB : p ∈ B := (mem_filter.mp hpA).1
      have htg : t i p = g₀ p := (mem_filter.mp hpA).2
      have hBprop : IsUnanimousAt G p ∧ ∃ g ∈ G, g p ≠ s₀ p := by
        simpa [B, unanimousWrong] using hpB
      obtain ⟨hun, g, hg, hne⟩ := hBprop
      refine mem_filter.mpr ⟨hpB, ?_⟩
      rw [htg, ← hun g hg g₀ hg₀]
      exact hne.symm
    have hsub_new : unanimousWrong (insert (t i) G) s₀ ⊆ A := by
      intro p hp
      have hp' : IsUnanimousAt (insert (t i) G) p ∧ ∃ g ∈ insert (t i) G, g p ≠ s₀ p := by
        simpa [unanimousWrong] using hp
      obtain ⟨hun, g, hg, hne⟩ := hp'
      have hunG : IsUnanimousAt G p := fun g₁ hg₁ g₂ hg₂ =>
        hun g₁ (mem_insert_of_mem hg₁) g₂ (mem_insert_of_mem hg₂)
      have htg : t i p = g₀ p := hun (t i) (mem_insert_self _ _) g₀ (mem_insert_of_mem hg₀)
      have hg0_ne : g₀ p ≠ s₀ p := by
        have hgg0 : g p = g₀ p := hun g hg g₀ (mem_insert_of_mem hg₀)
        rwa [← hgg0]
      exact mem_filter.mpr ⟨by simpa [B, unanimousWrong] using ⟨hunG, g₀, hg₀, hg0_ne⟩, htg⟩
    have hcard_new : (unanimousWrong (insert (t i) G) s₀).card ≤ A.card := card_le_card hsub_new
    change 2 * (unanimousWrong (insert (t i) G) s₀).card + 1 ≤ B.card
    omega

/-- **Lemma 2 (`lem:generator`, Marx 2005, `main.tex:629-636`)**:
If an instance `(S, L, d)` of the Closest Substring Problem under Hamming distance (with `k > 0`
input strings of length `n ≥ L`) is solvable, then there exists a solution `sHat` and a nonempty
generator `G ⊆ allSubstrings S L hLn` such that:
1. every `g ∈ G` is a length-`L` substring of some input string `S j`,
2. `1 ≤ G.card` and `G.card ≤ Nat.log 2 d + 2`, and
3. `generatorConflict G ≤ d * (Nat.log 2 d + 2)`. -/
theorem lem_generator {k n L d : ℕ} (hk : 0 < k) (hLn : L ≤ n) {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) {s₀ : Fin L → α} (hsol : IsHammingClosestSubstring S d s₀) :
    ∃ (sHat : Fin L → α) (G : Finset (Fin L → α)),
      IsHammingClosestSubstring S d sHat ∧
      IsGenerator G sHat ∧
      G.Nonempty ∧
      G ⊆ allSubstrings S L hLn ∧
      G.card ≤ Nat.log 2 d + 2 ∧
      generatorConflict G ≤ d * (Nat.log 2 d + 2) := by
  classical
  have hpick : ∀ i : Fin k, ∃ t : Fin L → α, IsFixedLenSubstring t (S i) ∧ hammingDist s₀ t ≤ d :=
    fun i => isHammingClosestSubstring_iff.mp hsol i
  choose t ht_sub ht_dist using hpick
  have ht_mem : ∀ i : Fin k, t i ∈ allSubstrings S L hLn := fun i =>
    (mem_allSubstrings_iff S hLn (t i)).mpr ⟨i, ht_sub i⟩
  -- Strong induction on the upper bound `b` on `(unanimousWrong G s₀).card`.
  have hrec : ∀ b : ℕ, ∀ G : Finset (Fin L → α),
      G.Nonempty → G ⊆ allSubstrings S L hLn → (∀ g ∈ G, hammingDist s₀ g ≤ d) →
      (unanimousWrong G s₀).card ≤ b →
      ∃ (sHat : Fin L → α) (G' : Finset (Fin L → α)),
        IsHammingClosestSubstring S d sHat ∧
        IsGenerator G' sHat ∧
        G'.Nonempty ∧
        G' ⊆ allSubstrings S L hLn ∧
        (∀ g ∈ G', hammingDist s₀ g ≤ d) ∧
        G'.card ≤ G.card + (if b = 0 then 0 else Nat.log 2 b + 1) := by
    intro b
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      intro G hG_ne hG_sub hG_dist hb
      rcases generator_halving_step S t ht_sub s₀ ht_dist hG_ne with ⟨sHat, hsHat, hgen⟩ | ⟨i, hi⟩
      · exact ⟨sHat, G, hsHat, hgen, hG_ne, hG_sub, hG_dist, Nat.le_add_right _ _⟩
      · have hb_pos : 0 < b := by omega
        have hlt : b / 2 < b := Nat.div_lt_self hb_pos (by norm_num)
        have hnew_le : (unanimousWrong (insert (t i) G) s₀).card ≤ b / 2 := by omega
        have hG1_ne : (insert (t i) G).Nonempty := insert_nonempty _ _
        have hG1_sub : insert (t i) G ⊆ allSubstrings S L hLn :=
          insert_subset_iff.mpr ⟨ht_mem i, hG_sub⟩
        have hG1_dist : ∀ g ∈ insert (t i) G, hammingDist s₀ g ≤ d := by
          intro g hg
          rcases mem_insert.mp hg with rfl | hgG
          · exact ht_dist i
          · exact hG_dist g hgG
        obtain ⟨sHat, G', hsHat, hgen, hne', hsub', hdist', hcard'⟩ :=
          ih (b / 2) hlt (insert (t i) G) hG1_ne hG1_sub hG1_dist hnew_le
        refine ⟨sHat, G', hsHat, hgen, hne', hsub', hdist', ?_⟩
        have hcard_ins : (insert (t i) G).card ≤ G.card + 1 := card_insert_le _ _
        have hstep_bound : 1 + (if b / 2 = 0 then 0 else Nat.log 2 (b / 2) + 1) ≤
            if b = 0 then 0 else Nat.log 2 b + 1 := by
          have hb0 : b ≠ 0 := hb_pos.ne'
          simp only [hb0, ↓reduceIte]
          by_cases hhalf : b / 2 = 0
          · simp only [hhalf, ↓reduceIte]; omega
          · simp only [hhalf, ↓reduceIte]
            have hge2 : 2 ≤ b := by omega
            have hlog : Nat.log 2 b = Nat.log 2 (b / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by norm_num) hge2
            omega
        omega
  let i0 : Fin k := ⟨0, hk⟩
  let G0 : Finset (Fin L → α) := {t i0}
  have hG0_uw : (unanimousWrong G0 s₀).card ≤ d := by
    have hsub : unanimousWrong G0 s₀ ⊆ univ.filter fun p : Fin L => s₀ p ≠ t i0 p := by
      intro p hp
      have hp' : IsUnanimousAt G0 p ∧ ∃ g ∈ G0, g p ≠ s₀ p := by
        simpa [unanimousWrong] using hp
      obtain ⟨_, g, hg, hne⟩ := hp'
      rw [mem_singleton.mp hg] at hne
      exact mem_filter.mpr ⟨mem_univ p, hne.symm⟩
    calc (unanimousWrong G0 s₀).card
        ≤ (univ.filter fun p : Fin L => s₀ p ≠ t i0 p).card := card_le_card hsub
      _ = hammingDist s₀ (t i0) := rfl
      _ ≤ d := ht_dist i0
  obtain ⟨sHat, G', hsHat, hgen, hne', hsub', hdist', hcard'⟩ :=
    hrec d G0 (singleton_nonempty _) (singleton_subset_iff.mpr (ht_mem i0))
      (fun g hg => (mem_singleton.mp hg) ▸ ht_dist i0) hG0_uw
  have hG'_card : G'.card ≤ Nat.log 2 d + 2 := by
    rw [card_singleton] at hcard'
    split_ifs at hcard' <;> omega
  have hG'_conf : generatorConflict G' ≤ d * (Nat.log 2 d + 2) := by
    calc generatorConflict G'
        ≤ ∑ g ∈ G', hammingDist s₀ g := generatorConflict_le_sum_hammingDist G' s₀
      _ ≤ ∑ _g ∈ G', d := sum_le_sum fun g hg => hdist' g hg
      _ = G'.card * d := by rw [sum_const, smul_eq_mul]
      _ ≤ (Nat.log 2 d + 2) * d := Nat.mul_le_mul_right d hG'_card
      _ = d * (Nat.log 2 d + 2) := Nat.mul_comm _ _
  exact ⟨sHat, G', hsHat, hgen, hne', hsub', hG'_card, hG'_conf⟩

/-! ### Nested Grover Algorithm for Hamming CSSP (`prop:cssp_hamming`, `main.tex:144-149`) -/

/-- The candidate generator set associated to an outer tuple
`idx : Fin (Nat.log 2 d + 2) → Fin k × Fin (n - L + 1)`. -/
def candGenSet {k n L d : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (hLn : L ≤ n)
    (tuple : Fin (Nat.log 2 d + 2) → Fin k × Fin (n - L + 1)) : Finset (Fin L → α) :=
  univ.image fun r => substringAt (S (tuple r).1) (tuple r).2.1 (by omega)

/-- Every `candGenSet` is nonempty (since `Nat.log 2 d + 2 ≥ 2 > 0`) and contained in
`allSubstrings S L hLn`. -/
theorem candGenSet_nonempty_and_subset {k n L d : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (hLn : L ≤ n)
    (tuple : Fin (Nat.log 2 d + 2) → Fin k × Fin (n - L + 1)) :
    (candGenSet S hLn tuple).Nonempty ∧ candGenSet S hLn tuple ⊆ allSubstrings S L hLn := by
  constructor
  · exact ⟨substringAt (S (tuple ⟨0, by omega⟩).1) (tuple ⟨0, by omega⟩).2.1 (by omega),
      mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩⟩
  · intro g hg
    obtain ⟨r, _, rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨tuple r, mem_univ _, rfl⟩

/-- Explicit candidate length-`L` string generated by `tuple` and conflict-position assignment
`assign : Fin (d * (Nat.log 2 d + 2)) → α`: on conflict positions of `G`, assigns characters from
`assign`; on unanimous positions of `G`, copies the unanimous character `tuple 0`. -/
noncomputable def candGenStr {k n L d : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (hLn : L ≤ n)
    (tuple : Fin (Nat.log 2 d + 2) → Fin k × Fin (n - L + 1))
    (assign : Fin (d * (Nat.log 2 d + 2)) → α) : Fin L → α :=
  let G := candGenSet S hLn tuple
  let g₀ := substringAt (S (tuple ⟨0, by omega⟩).1) (tuple ⟨0, by omega⟩).2.1 (by omega)
  let eConf : conflictPositions G ≃ Fin (generatorConflict G) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  fun p =>
    if hp : p ∈ conflictPositions G then
      if hlt : (eConf ⟨p, hp⟩).1 < d * (Nat.log 2 d + 2) then
        assign ⟨(eConf ⟨p, hp⟩).1, hlt⟩
      else g₀ p
    else g₀ p

/-- Completeness and soundness of Marx's generator-plus-assignment search space:
`(S, L, d)` has a Hamming closest substring iff some generator tuple `tuple` (with conflict
`≤ d * (Nat.log 2 d + 2)`) and assignment `assign` produce a valid solution `candGenStr`. -/
theorem cssp_search_space_iff {k n L d : ℕ} (hk : 0 < k) (hLn : L ≤ n)
    {α : Type*} [DecidableEq α] [Nonempty α]
    (S : Fin k → (Fin n → α)) :
    (∃ sHat : Fin L → α, IsHammingClosestSubstring S d sHat) ↔
    ∃ (tuple : Fin (Nat.log 2 d + 2) → Fin k × Fin (n - L + 1))
      (assign : Fin (d * (Nat.log 2 d + 2)) → α),
      generatorConflict (candGenSet S hLn tuple) ≤ d * (Nat.log 2 d + 2) ∧
      IsHammingClosestSubstring S d (candGenStr S hLn tuple assign) := by
  classical
  constructor
  · rintro ⟨s₀, hsol⟩
    obtain ⟨sHat, G, hsHat, hgen, hne, hsub, hcard, hconf⟩ := lem_generator hk hLn S hsol
    -- Represent `G` as the image of a tuple `Fin (Nat.log 2 d + 2) → Fin k × Fin (n - L + 1)`.
    obtain ⟨g₀, hg₀⟩ := hne
    have hpre : ∀ g : G, ∃ p : Fin k × Fin (n - L + 1),
        substringAt (S p.1) p.2.1 (by omega) = g.1 := fun g => by
      have hg_all : g.1 ∈ allSubstrings S L hLn := hsub g.2
      obtain ⟨p, _, hp⟩ := mem_image.mp hg_all
      exact ⟨p, hp⟩
    choose pick hpick using hpre
    let eG : G ≃ Fin G.card := Fintype.equivFinOfCardEq (Fintype.card_coe G)
    let tuple : Fin (Nat.log 2 d + 2) → Fin k × Fin (n - L + 1) := fun r =>
      if hr : r.1 < G.card then pick (eG.symm ⟨r.1, hr⟩) else pick ⟨g₀, hg₀⟩
    have hsub_congr : ∀ {p q : Fin k × Fin (n - L + 1)}, p = q →
        substringAt (L := L) (S p.1) p.2.1 (by omega) =
          substringAt (L := L) (S q.1) q.2.1 (by omega) := by
      rintro p _ rfl; rfl
    have hG_eq : candGenSet S hLn tuple = G := by
      ext g
      simp only [candGenSet, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hr : r.1 < G.card
        · have htr : tuple r = pick (eG.symm ⟨r.1, hr⟩) := by simp [tuple, hr]
          rw [hsub_congr htr, hpick]
          exact (eG.symm ⟨r.1, hr⟩).2
        · have htr : tuple r = pick ⟨g₀, hg₀⟩ := by simp [tuple, hr]
          rw [hsub_congr htr, hpick]
          exact hg₀
      · intro hg
        have hr : (eG ⟨g, hg⟩).1 < Nat.log 2 d + 2 := lt_of_lt_of_le (eG ⟨g, hg⟩).2 hcard
        refine ⟨⟨(eG ⟨g, hg⟩).1, hr⟩, ?_⟩
        have hr' : (eG ⟨g, hg⟩).1 < G.card := (eG ⟨g, hg⟩).2
        have htr : tuple ⟨(eG ⟨g, hg⟩).1, hr⟩ = pick ⟨g, hg⟩ := by
          have heq : (⟨(eG ⟨g, hg⟩).1, hr'⟩ : Fin G.card) = eG ⟨g, hg⟩ := Fin.ext rfl
          simp only [tuple, hr', ↓reduceDIte, heq, Equiv.symm_apply_apply]
        rw [hsub_congr htr, hpick]
    let eConf : conflictPositions (candGenSet S hLn tuple) ≃
        Fin (generatorConflict (candGenSet S hLn tuple)) :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    have hconf' : generatorConflict (candGenSet S hLn tuple) ≤ d * (Nat.log 2 d + 2) := by
      rwa [hG_eq]
    let a₀ : α := Classical.arbitrary α
    let assign : Fin (d * (Nat.log 2 d + 2)) → α := fun idx =>
      if hlt : idx.1 < generatorConflict (candGenSet S hLn tuple) then
        sHat (eConf.symm ⟨idx.1, hlt⟩).1
      else a₀
    have hstr_eq : candGenStr S hLn tuple assign = sHat := by
      funext p
      dsimp only [candGenStr]
      split_ifs with hp hlt
      · have hlt_c : (eConf ⟨p, hp⟩).1 < generatorConflict (candGenSet S hLn tuple) :=
          (eConf ⟨p, hp⟩).2
        change (if hlt' : (eConf ⟨p, hp⟩).1 < generatorConflict (candGenSet S hLn tuple) then
          sHat (eConf.symm ⟨(eConf ⟨p, hp⟩).1, hlt'⟩).1 else a₀) = sHat p
        simp only [hlt_c, ↓reduceDIte]
        have hfin : (⟨(eConf ⟨p, hp⟩).1, hlt_c⟩ :
            Fin (generatorConflict (candGenSet S hLn tuple))) = eConf ⟨p, hp⟩ := Fin.ext rfl
        rw [hfin, Equiv.symm_apply_apply]
      · exact absurd (lt_of_lt_of_le (eConf ⟨p, hp⟩).2 hconf') hlt
      · have hun : IsUnanimousAt G p := by
          rw [← hG_eq]; exact (not_mem_conflictPositions_iff _ p).mp hp
        have hg_mem : substringAt (S (tuple ⟨0, by omega⟩).1)
            (tuple ⟨0, by omega⟩).2.1 (by omega) ∈ candGenSet S hLn tuple :=
          mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
        rw [hG_eq] at hg_mem
        exact (hgen p hun _ hg_mem).symm
    exact ⟨tuple, assign, hconf', hstr_eq ▸ hsHat⟩
  · rintro ⟨tuple, assign, _, hsol⟩
    exact ⟨candGenStr S hLn tuple assign, hsol⟩

/-- Exact real-power scaling identity connecting Marx's nested Grover query-times-check cost to the
headline bound of Proposition 4 (`prop:cssp_hamming`, `main.tex:146-148, 652`). -/
theorem cssp_hamming_runtime_bound {k n L d σ : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) :
    let lMax := Nat.log 2 d + 2
    let cMax := d * lMax
    Real.sqrt ((((k * (n - L + 1)) ^ lMax : ℕ) : ℝ)) *
      Real.sqrt (((σ ^ cMax : ℕ) : ℝ)) * (((k * (n - L + 1) * L : ℕ) : ℝ)) ≤
    (σ : ℝ) ^ ((d * (Nat.log 2 d + 2) : ℝ) / 2) *
      ((k * n : ℝ) ^ ((Nat.log 2 d : ℝ) / 2)) * (k : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
  intro lMax cMax
  have hsub_le : n - L + 1 ≤ n := by omega
  have hkn_le : ((k * (n - L + 1) : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
    have : k * (n - L + 1) ≤ k * n := Nat.mul_le_mul_left k hsub_le
    exact_mod_cast this
  have hchk_le : ((k * (n - L + 1) * L : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
    have h1 : k * (n - L + 1) * L ≤ k * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left k hsub_le) hLn
    calc ((k * (n - L + 1) * L : ℕ) : ℝ)
        ≤ ((k * n * n : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (k : ℝ) * (n : ℝ) ^ 2 := by push_cast; ring
  have hsqrt_rpow : ∀ (x : ℝ) (m : ℕ), 0 ≤ x → Real.sqrt (x ^ m) = x ^ ((m : ℝ) / 2) := by
    intro x m hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    ring_nf
  have h1 : Real.sqrt ((((k * (n - L + 1)) ^ lMax : ℕ) : ℝ)) ≤
      ((k * n : ℝ) ^ ((Nat.log 2 d : ℝ) / 2)) * ((k : ℝ) * (n : ℝ)) := by
    calc Real.sqrt ((((k * (n - L + 1)) ^ lMax : ℕ) : ℝ))
        = Real.sqrt ((((k * (n - L + 1) : ℕ) : ℝ)) ^ lMax) := by push_cast; rfl
      _ ≤ Real.sqrt (((k : ℝ) * (n : ℝ)) ^ lMax) :=
          Real.sqrt_le_sqrt (pow_le_pow_left₀ (Nat.cast_nonneg _) hkn_le lMax)
      _ = ((k : ℝ) * (n : ℝ)) ^ ((lMax : ℝ) / 2) := hsqrt_rpow _ lMax (by positivity)
      _ = ((k : ℝ) * (n : ℝ)) ^ ((Nat.log 2 d : ℝ) / 2) * ((k : ℝ) * (n : ℝ)) := by
          by_cases hkn0 : (k : ℝ) * (n : ℝ) = 0
          · rw [hkn0]
            have hl_ne : ((lMax : ℝ) / 2) ≠ 0 := by
              dsimp only [lMax]; positivity
            rw [Real.zero_rpow hl_ne, mul_zero]
          · have hkn_pos : 0 < (k : ℝ) * (n : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hkn0)
            have hexp : (lMax : ℝ) / 2 = (Nat.log 2 d : ℝ) / 2 + 1 := by
              dsimp only [lMax]; push_cast; ring
            rw [hexp, Real.rpow_add hkn_pos, Real.rpow_one]
  have h2 : Real.sqrt (((σ ^ cMax : ℕ) : ℝ)) = (σ : ℝ) ^ ((d * (Nat.log 2 d + 2) : ℝ) / 2) := by
    have hcast : ((σ ^ cMax : ℕ) : ℝ) = (σ : ℝ) ^ cMax := by push_cast; rfl
    rw [hcast, hsqrt_rpow _ cMax (Nat.cast_nonneg σ)]
    congr 1; dsimp only [cMax, lMax]; push_cast; ring
  rw [h2]
  have hmul1 : Real.sqrt ((((k * (n - L + 1)) ^ lMax : ℕ) : ℝ)) *
      (σ : ℝ) ^ ((d * (Nat.log 2 d + 2) : ℝ) / 2) * ((k * (n - L + 1) * L : ℕ) : ℝ) ≤
      (((k * n : ℝ) ^ ((Nat.log 2 d : ℝ) / 2)) * ((k : ℝ) * (n : ℝ))) *
        (σ : ℝ) ^ ((d * (Nat.log 2 d + 2) : ℝ) / 2) * ((k : ℝ) * (n : ℝ) ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hchk_le (Nat.cast_nonneg _)
      (by positivity)
  linarith [show (((k * n : ℝ) ^ ((Nat.log 2 d : ℝ) / 2)) * ((k : ℝ) * (n : ℝ))) *
      (σ : ℝ) ^ ((d * (Nat.log 2 d + 2) : ℝ) / 2) * ((k : ℝ) * (n : ℝ) ^ 2) =
    (σ : ℝ) ^ ((d * (Nat.log 2 d + 2) : ℝ) / 2) *
      ((k * n : ℝ) ^ ((Nat.log 2 d : ℝ) / 2)) * (k : ℝ) ^ 2 * (n : ℝ) ^ 3 by ring]

/-- **Proposition 4 (`prop:cssp_hamming`, `main.tex:144-149, 638-654`)**:
For every alphabet `α` of size `σ ≥ 1`, `k ≥ 1` input strings of length `n ≥ L ≥ 1`, threshold `d`,
and error tolerance `η > 0`, Marx's generator characterization (`lem_generator`) combined with
nested BBHT Grover search (`grover_unknown_count`) yields:
1. outer and inner `QuantumSearchProtocol`s over the `N_out = (k(n - L + 1))^{⌊log₂ d⌋ + 2}`
   candidate generators and `N_in = σ^{d(⌊log₂ d⌋ + 2)}` generated candidate strings (plus a
   combined `N_out * N_in` protocol directly deciding `∃ sHat, IsHammingClosestSubstring S d sHat`
   with success probability `≥ 1 - η` and zero false positives), and
2. total query-times-verification cost bounded by
   `O(log(1/η) · σ^{d(⌊log₂ d⌋ + 2)/2} · (kn)^{⌊log₂ d⌋/2} · k² n³)` (`Õ(...)`). -/
theorem prop_cssp_hamming {k n L d : ℕ} (hk : 0 < k) (hL : 1 ≤ L) (hLn : L ≤ n)
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 1 ≤ Fintype.card α)
    {η : ℝ} (hη : 0 < η) :
    let lMax := Nat.log 2 d + 2
    let cMax := d * lMax
    let N_out := (k * (n - L + 1)) ^ lMax
    let N_in := (Fintype.card α) ^ cMax
    let checkCost : ℕ := k * (n - L + 1) * L
    (∃ (P_out : QuantumSearchProtocol N_out (Unit × Fin (N_out.sqrt + 2)))
        (P_in : QuantumSearchProtocol N_in (Unit × Fin (N_in.sqrt + 2)))
        (P_all : QuantumSearchProtocol (N_out * N_in) (Unit × Fin ((N_out * N_in).sqrt + 2))),
      P_out.queryBudget ≤ ⌈4 * Real.log (1 / η)⌉₊ * (N_out.sqrt + 4) ∧
      P_in.queryBudget ≤
        ⌈4 * Real.log (1 / (η / (8 * ((P_out.queryBudget : ℝ) + 1))))⌉₊ * (N_in.sqrt + 4) ∧
      P_all.queryBudget ≤ ⌈4 * Real.log (1 / η)⌉₊ * ((N_out * N_in).sqrt + 4) ∧
      (∀ (S : Fin k → (Fin n → α)),
        let eOut : (Fin lMax → Fin k × Fin (n - L + 1)) ≃ Fin N_out :=
          Fintype.equivFinOfCardEq (by
            rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              Fintype.card_fin])
        let eIn : (Fin cMax → α) ≃ Fin N_in :=
          Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin])
        let eAll : (Fin lMax → Fin k × Fin (n - L + 1)) × (Fin cMax → α) ≃ Fin (N_out * N_in) :=
          (Equiv.prodCongr eOut eIn).trans finProdFinEquiv
        let x : Fin (N_out * N_in) → Bool := fun idx =>
          let pair := eAll.symm idx
          @decide (generatorConflict (candGenSet S hLn pair.1) ≤ cMax ∧
              IsHammingClosestSubstring S d (candGenStr S hLn pair.1 pair.2))
            (Classical.propDecidable _)
        ((∃ sHat : Fin L → α, IsHammingClosestSubstring S d sHat) →
          1 - η ≤ P_all.successProb x) ∧
        ((¬∃ sHat : Fin L → α, IsHammingClosestSubstring S d sHat) →
          P_all.successProb x = 0)) ∧
      Real.sqrt (N_out : ℝ) * Real.sqrt (N_in : ℝ) * (checkCost : ℝ) ≤
        ((Fintype.card α : ℝ)) ^ ((d * (Nat.log 2 d + 2) : ℝ) / 2) *
          ((k * n : ℝ) ^ ((Nat.log 2 d : ℝ) / 2)) * (k : ℝ) ^ 2 * (n : ℝ) ^ 3) := by
  classical
  intro lMax cMax N_out N_in checkCost
  have hN_out_pos : 0 < N_out := Nat.pow_pos (Nat.mul_pos hk (by omega))
  have hN_in_pos : 0 < N_in := Nat.pow_pos hα
  have hN_all_pos : 0 < N_out * N_in := Nat.mul_pos hN_out_pos hN_in_pos
  have : Nonempty α := Fintype.card_pos_iff.mp hα
  obtain ⟨P_out, hOut_q, _, _⟩ := grover_unknown_count N_out hN_out_pos hη
  have hη_in : 0 < η / (8 * ((P_out.queryBudget : ℝ) + 1)) := by positivity
  obtain ⟨P_in, hIn_q, _, _⟩ := grover_unknown_count N_in hN_in_pos hη_in
  obtain ⟨P_all, hAll_q, hAll_yes, hAll_no⟩ := grover_unknown_count (N_out * N_in) hN_all_pos hη
  refine ⟨P_out, P_in, P_all, hOut_q, hIn_q, hAll_q, ?_, cssp_hamming_runtime_bound hL hLn⟩
  intro S
  let eOut : (Fin lMax → Fin k × Fin (n - L + 1)) ≃ Fin N_out :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin])
  let eIn : (Fin cMax → α) ≃ Fin N_in :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin])
  let eAll : (Fin lMax → Fin k × Fin (n - L + 1)) × (Fin cMax → α) ≃ Fin (N_out * N_in) :=
    (Equiv.prodCongr eOut eIn).trans finProdFinEquiv
  dsimp only
  constructor
  · intro hsol
    obtain ⟨tuple, assign, hconf, hgood⟩ := (cssp_search_space_iff hk hLn S).mp hsol
    refine hAll_yes _ ⟨eAll (tuple, assign), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨hconf, hgood⟩
  · intro hnosol
    refine hAll_no _ fun idx => ?_
    refine @decide_eq_false _ (Classical.propDecidable _) fun h => hnosol ?_
    exact (cssp_search_space_iff hk hLn S).mpr ⟨_, _, h.1, h.2⟩

end Papers.arxiv_2510_15529
