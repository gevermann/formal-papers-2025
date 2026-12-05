module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_stacs_2025_58.Circuits
public import Papers.lipics_stacs_2025_58.DegreeDecreasing
public import Papers.lipics_stacs_2025_58.Hypergraph
public import Papers.lipics_stacs_2025_58.SymmetryPurification

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Ring

/-!
# Binomial/Multinomial Periodicity, Symmetry-Purified Period Theorem (Theorem 16)

This file formalizes Section 4.3 of `lipics-stacs-2025-58`
(DOI: `10.4230/LIPIcs.STACS.2025.58`):
- Hamming-weight evaluation and finite-interval periodicity (`HasPeriodOn`),
- Periodicity modulo `p` of binomial and multinomial coefficients (Lemma 15),
- Automorphism characterization of symmetry-purified hypergraphs (Fact 17),
- Periodicity `p^{k_p} * q^{k_q}` of `s(G; r)` for `G ∈ sp(V, C)` when `p ≠ q` (Theorem 16), and
- Periodicity `p ^ K` for `D`-bounded pseudo-cliques when `p ^ K > D` (equal-primes case).
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section PeriodicityDefs

/-- Standard Boolean input of Hamming weight `min m n` on `Fin n`: `1^m 0^(n-m)`. -/
@[expose] def hammingInput (n m : ℕ) : Fin n → Bool :=
  fun i ↦ decide (i.1 < m)

theorem hammingInput_eq_true_iff (n m : ℕ) (i : Fin n) :
    hammingInput n m i = true ↔ i.1 < m := by
  simp [hammingInput]

theorem hammingInput_eq (n m : ℕ) (i : Fin n) :
    hammingInput n m i = decide (i.1 < m) := rfl

/-- A function `f : ℕ → α` has period `P ≥ 1` on `{0, ..., n}` if `f (m + P) = f m` whenever
`m + P ≤ n`. -/
@[expose] def HasPeriodOn {α : Type*} (n : ℕ) (f : ℕ → α) (P : ℕ) : Prop :=
  1 ≤ P ∧ ∀ m : ℕ, m + P ≤ n → f (m + P) = f m

namespace HasPeriodOn

theorem const {α : Type*} (n : ℕ) (c : α) {P : ℕ} (hP : 1 ≤ P) :
    HasPeriodOn n (fun _ ↦ c) P := ⟨hP, fun _ _ ↦ rfl⟩

theorem add {α : Type*} [Add α] {n P : ℕ} {f g : ℕ → α}
    (hf : HasPeriodOn n f P) (hg : HasPeriodOn n g P) :
    HasPeriodOn n (fun m ↦ f m + g m) P :=
  ⟨hf.1, fun m hm ↦ by dsimp only; rw [hf.2 m hm, hg.2 m hm]⟩

theorem sub {α : Type*} [Sub α] {n P : ℕ} {f g : ℕ → α}
    (hf : HasPeriodOn n f P) (hg : HasPeriodOn n g P) :
    HasPeriodOn n (fun m ↦ f m - g m) P :=
  ⟨hf.1, fun m hm ↦ by dsimp only; rw [hf.2 m hm, hg.2 m hm]⟩

theorem smul {R α : Type*} [SMul R α] {n P : ℕ} (c : R) {f : ℕ → α}
    (hf : HasPeriodOn n f P) :
    HasPeriodOn n (fun m ↦ c • f m) P :=
  ⟨hf.1, fun m hm ↦ by dsimp only; rw [hf.2 m hm]⟩

theorem mul {α : Type*} [Mul α] {n P : ℕ} {f g : ℕ → α}
    (hf : HasPeriodOn n f P) (hg : HasPeriodOn n g P) :
    HasPeriodOn n (fun m ↦ f m * g m) P :=
  ⟨hf.1, fun m hm ↦ by dsimp only; rw [hf.2 m hm, hg.2 m hm]⟩

theorem finset_sum {ι α : Type*} [AddCommMonoid α] {n P : ℕ} (s : Finset ι)
    (F : ι → ℕ → α) (hP : 1 ≤ P) (hF : ∀ i ∈ s, HasPeriodOn n (F i) P) :
    HasPeriodOn n (fun m ↦ ∑ i ∈ s, F i m) P :=
  ⟨hP, fun m hm ↦ Finset.sum_congr rfl fun i hi ↦ (hF i hi).2 m hm⟩

theorem comp {α β : Type*} {n P : ℕ} (g : α → β) {f : ℕ → α}
    (hf : HasPeriodOn n f P) :
    HasPeriodOn n (fun m ↦ g (f m)) P :=
  ⟨hf.1, fun m hm ↦ by dsimp only; rw [hf.2 m hm]⟩

theorem mul_right {α : Type*} {n P : ℕ} {f : ℕ → α}
    (hf : HasPeriodOn n f P) {Q : ℕ} (hQ : 1 ≤ Q) : HasPeriodOn n f (P * Q) := by
  refine ⟨Nat.mul_pos hf.1 hQ, fun m hm ↦ ?_⟩
  induction Q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simpa using hf.2 m (by simpa using hm)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      have hmul_eq : m + P * (k + 1) = (m + P * k) + P := by ring
      rw [hmul_eq, hf.2 (m + P * k) (by rw [← hmul_eq]; exact hm), ih hk1 (by omega)]

theorem mul_left {α : Type*} {n P : ℕ} {f : ℕ → α}
    (hf : HasPeriodOn n f P) {Q : ℕ} (hQ : 1 ≤ Q) : HasPeriodOn n f (Q * P) := by
  rw [Nat.mul_comm]; exact hf.mul_right hQ

theorem reverse {α : Type*} {n P : ℕ} {f : ℕ → α} (hf : HasPeriodOn n f P) :
    HasPeriodOn n (fun m ↦ f (n - m)) P := by
  refine ⟨hf.1, fun m hm ↦ ?_⟩
  dsimp only
  have heq : n - m = (n - (m + P)) + P := by omega
  conv_rhs => rw [heq]
  exact (hf.2 (n - (m + P)) (by omega)).symm

theorem shift_const {α : Type*} {n P : ℕ} {f : ℕ → α} (hP : 1 ≤ P)
    (hf : ∀ m : ℕ, f (m + P) = f m) : HasPeriodOn n f P := ⟨hP, fun m _ ↦ hf m⟩

theorem congr {α : Type*} {n P : ℕ} {f g : ℕ → α}
    (h : ∀ m ≤ n, f m = g m) (hf : HasPeriodOn n f P) : HasPeriodOn n g P :=
  ⟨hf.1, fun m hm ↦ by rw [← h (m + P) hm, ← h m (by omega), hf.2 m hm]⟩

end HasPeriodOn

/-- `AND_n` has no period `P < n` on `{0, ..., n}` when `n ≥ 1`. -/
theorem and_n_no_period {n P : ℕ} (hn : 1 ≤ n) (hPn : P < n)
    (hf : HasPeriodOn n (fun m ↦ decide (n ≤ m)) P) : False := by
  have h1 : 1 ≤ P := hf.1
  have hm : (n - P) + P ≤ n := by omega
  have heq := hf.2 (n - P) hm
  dsimp only at heq
  have hleft : decide (n ≤ (n - P) + P) = true := by simp [show (n - P) + P = n by omega]
  have hright : decide (n ≤ n - P) = false := by simp; omega
  rw [hleft, hright] at heq
  exact Bool.noConfusion heq

theorem evalAnd_hammingInput_iff_symm {n m : ℕ} (hn : m ≤ n) :
    (∀ i : Fin n, hammingInput n m i = true) ↔ m = n := by
  constructor
  · intro h
    by_contra hne
    have hi := h ⟨m, lt_of_le_of_ne hn hne⟩
    simp [hammingInput] at hi
  · rintro rfl i
    simp [hammingInput, i.2]

end PeriodicityDefs

section BinomialMultinomialPeriodicity

private theorem pow_add_div_mod_eq {p k i m : ℕ} (hp : p.Prime) (hi : i < k) :
    (m + p ^ k) / p ^ i % p = m / p ^ i % p := by
  have hk_eq : k = i + (1 + (k - i - 1)) := by omega
  have hpk : p ^ k = p ^ i * (p * p ^ (k - i - 1)) := by
    conv_lhs => rw [hk_eq, pow_add, pow_add, pow_one]
  rw [hpk, Nat.add_mul_div_left _ _ (pow_pos hp.pos i), Nat.add_mul_mod_self_left]

/-- Periodicity modulo `p` of binomial coefficients `(m choose s)` with period `p ^ k`
whenever `s < p ^ k`. -/
theorem choose_zmod_add_pow {p k s : ℕ} [hp : Fact p.Prime] (hs : s < p ^ k) (m : ℕ) :
    ((Nat.choose (m + p ^ k) s : ℕ) : ZMod p) = ((Nat.choose m s : ℕ) : ZMod p) := by
  have hpp : p.Prime := hp.out
  have hs0 : s / p ^ k = 0 := Nat.div_eq_of_lt hs
  have hm1 := Choose.choose_modEq_choose_mul_prod_range_choose (n := m + p ^ k) (k := s)
    (p := p) k
  have hm2 := Choose.choose_modEq_choose_mul_prod_range_choose (n := m) (k := s) (p := p) k
  rw [hs0, Nat.choose_zero_right, Nat.cast_one, one_mul] at hm1 hm2
  have hprod :
      (∏ i ∈ range k, ((Nat.choose ((m + p ^ k) / p ^ i % p) (s / p ^ i % p) : ℕ) : ℤ)) =
        ∏ i ∈ range k, ((Nat.choose (m / p ^ i % p) (s / p ^ i % p) : ℕ) : ℤ) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [pow_add_div_mod_eq hpp (Finset.mem_range.1 hi)]
  have hmod : ((Nat.choose (m + p ^ k) s : ℕ) : ℤ) ≡ ((Nat.choose m s : ℕ) : ℤ) [ZMOD p] := by
    refine hm1.trans ?_
    simp only [Nat.cast_prod] at hm2 ⊢
    rw [hprod]
    exact hm2.symm
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).2 hmod

theorem choose_zmod_hasPeriodOn {p k s N : ℕ} [hp : Fact p.Prime] (hs : s < p ^ k) :
    HasPeriodOn N (fun m ↦ ((Nat.choose m s : ℕ) : ZMod p)) (p ^ k) :=
  HasPeriodOn.shift_const (Nat.one_le_pow k p hp.out.pos) (choose_zmod_add_pow hs)

/-- Multinomial coefficient on `Option ι` with `none ↦ m - ∑ i, s i` and `some i ↦ s i`
equals `(m.choose (∑ i, s i)) * Nat.multinomial Finset.univ s` when `∑ i, s i ≤ m`. -/
theorem multinomial_option_eq {ι : Type*} [Fintype ι]
    (s : ι → ℕ) {m : ℕ} (hm : ∑ i : ι, s i ≤ m) :
    Nat.multinomial Finset.univ
        (fun x : Option ι ↦ match x with | none => m - ∑ i : ι, s i | some i => s i) =
      m.choose (∑ i : ι, s i) * Nat.multinomial Finset.univ s := by
  classical
  let g : Option ι → ℕ := fun x ↦ match x with | none => m - ∑ i : ι, s i | some i => s i
  change Nat.multinomial Finset.univ g = _
  have huniv : (Finset.univ : Finset (Option ι)) =
      insert none (Finset.univ.image Option.some) := by ext x; cases x <;> simp
  have hnotin : (none : Option ι) ∉ (Finset.univ : Finset ι).image Option.some := by simp
  rw [huniv, Nat.multinomial_insert hnotin]
  have hsum : ∑ x ∈ (Finset.univ : Finset ι).image Option.some, g x = ∑ i : ι, s i :=
    Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)
  have hadd : g none + ∑ x ∈ (Finset.univ : Finset ι).image Option.some, g x = m := by
    rw [hsum]; dsimp only [g]; omega
  dsimp only [g]
  rw [hadd, Nat.choose_symm hm]
  congr 1
  unfold Nat.multinomial
  have hprod : ∏ x ∈ (Finset.univ : Finset ι).image Option.some, Nat.factorial (g x) =
      ∏ i : ι, Nat.factorial (s i) :=
    Finset.prod_image (fun a _ b _ h ↦ Option.some_injective _ h)
  rw [hsum, hprod]

/-- **Lemma 15**: For a prime `p`, fixed `s_0, ..., s_{l-1} : ℕ`, and `p ^ k > ∑ s_i`, the
multinomial coefficient `m choose (s_0, ..., s_{l-1}, m - ∑ s_i)` modulo `p` (extended by `0`
for `m < ∑ s_i`) is periodic with period `p ^ k` on `{0, ..., N}`. -/
theorem lemma_15 {ι : Type*} [Fintype ι] {p k N : ℕ} [Fact p.Prime]
    (s : ι → ℕ) (hk : ∑ i : ι, s i < p ^ k) :
    HasPeriodOn N (fun m ↦
      ((m.choose (∑ i : ι, s i) * Nat.multinomial Finset.univ s : ℕ) : ZMod p)) (p ^ k) := by
  have hch := choose_zmod_hasPeriodOn (p := p) (N := N) hk
  refine ⟨hch.1, fun m hm ↦ ?_⟩
  have hstep : ((Nat.choose (m + p ^ k) (∑ i : ι, s i) : ℕ) : ZMod p) =
      ((Nat.choose m (∑ i : ι, s i) : ℕ) : ZMod p) := hch.2 m hm
  dsimp only
  simp only [Nat.cast_mul, hstep]

end BinomialMultinomialPeriodicity

section OrderedPartitionCount

/-- Ordered partitions of `S : Finset α` indexed by `I : Finset ι` with part sizes `g : ι → ℕ`. -/
@[expose] def orderedPartitions {α ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (S : Finset α) (I : Finset ι) (g : ι → ℕ) : Finset (ι → Finset α) :=
  (Fintype.piFinset fun _ : ι ↦ S.powerset).filter fun P ↦
    (∀ i, i ∈ I → (P i).card = g i) ∧
    (∀ i, i ∉ I → P i = ∅) ∧
    (∀ i j, i ∈ I → j ∈ I → i ≠ j → Disjoint (P i) (P j)) ∧
    I.biUnion P = S

private theorem mem_orderedPartitions_iff {α ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (S : Finset α) (I : Finset ι) (g : ι → ℕ) (P : ι → Finset α) :
    P ∈ orderedPartitions S I g ↔
      (∀ i, i ∈ I → P i ⊆ S ∧ (P i).card = g i) ∧
      (∀ i, i ∉ I → P i = ∅) ∧
      (∀ i j, i ∈ I → j ∈ I → i ≠ j → Disjoint (P i) (P j)) ∧
      I.biUnion P = S := by
  simp only [orderedPartitions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
  constructor
  · rintro ⟨hpi, hc, hn, hd, hb⟩
    exact ⟨fun i hi ↦ ⟨hpi i, hc i hi⟩, hn, hd, hb⟩
  · rintro ⟨h1, hn, hd, hb⟩
    refine ⟨fun i ↦ ?_, fun i hi ↦ (h1 i hi).2, hn, hd, hb⟩
    by_cases hi : i ∈ I
    · exact (h1 i hi).1
    · rw [hn i hi]; exact Finset.empty_subset S

/-- Counting ordered partitions: `#(orderedPartitions S I g) = Nat.multinomial I g` whenever
`∑ i ∈ I, g i = S.card`. -/
theorem card_orderedPartitions_eq_multinomial {α ι : Type*} [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (I : Finset ι) (g : ι → ℕ) :
    ∀ S : Finset α, (∑ i ∈ I, g i = S.card) →
      (orderedPartitions S I g).card = Nat.multinomial I g := by
  induction I using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [Finset.sum_empty] at hS
    have hS0 : S = ∅ := Finset.card_eq_zero.1 hS.symm
    subst hS0
    rw [Nat.multinomial_empty]
    have huniq : orderedPartitions (∅ : Finset α) (∅ : Finset ι) g = {fun _ ↦ ∅} := by
      ext P
      rw [mem_orderedPartitions_iff, Finset.mem_singleton]
      simp only [Finset.notMem_empty, false_implies, implies_true, true_and,
        Finset.biUnion_empty, not_false_eq_true, and_true]
      exact ⟨fun h ↦ funext fun i ↦ h i trivial, fun h i _ ↦ congrFun h i⟩
    rw [huniq, Finset.card_singleton]
  | @insert a I ha ih =>
    intro S hS
    rw [Finset.sum_insert ha] at hS
    let step : Finset α → (ι → Finset α) → (ι → Finset α) :=
      fun X P i ↦ if i = a then X else P i
    have hstep_mem : ∀ X ∈ S.powersetCard (g a), ∀ P ∈ orderedPartitions (S \ X) I g,
        step X P ∈ orderedPartitions S (insert a I) g := by
      intro X hX P hP
      obtain ⟨hXS, hXcard⟩ := Finset.mem_powersetCard.1 hX
      have hP' := (mem_orderedPartitions_iff (S \ X) I g P).1 hP
      rw [mem_orderedPartitions_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hiI
        · simp [step, hXS, hXcard]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hiI)
          simp only [step, hne, ite_false]
          exact ⟨(hP'.1 i hiI).1.trans Finset.sdiff_subset, (hP'.1 i hiI).2⟩
      · have hne : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a I)
        have hiI : i ∉ I := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simp only [step, hne, ite_false]
        exact hP'.2.1 i hiI
      · rcases Finset.mem_insert.1 hi with hia | hiI <;>
          rcases Finset.mem_insert.1 hj with hja | hjI
        · exact absurd (hia.trans hja.symm) hij
        · have hja' : j ≠ a := fun h ↦ ha (h ▸ hjI)
          simp only [step, hia, ite_true, hja', ite_false]
          exact Finset.disjoint_of_subset_right (hP'.1 j hjI).1 disjoint_sdiff_self_right
        · have hia' : i ≠ a := fun h ↦ ha (h ▸ hiI)
          simp only [step, hia', ite_false, hja, ite_true]
          exact Finset.disjoint_of_subset_left (hP'.1 i hiI).1 disjoint_sdiff_self_left
        · have hia' : i ≠ a := fun h ↦ ha (h ▸ hiI)
          have hja' : j ≠ a := fun h ↦ ha (h ▸ hjI)
          simp only [step, hia', hja', ite_false]
          exact hP'.2.2.1 i j hiI hjI hij
      · rw [Finset.biUnion_insert]
        simp only [step, ite_true]
        have hbi : I.biUnion (fun i ↦ if i = a then X else P i) = I.biUnion P :=
          Finset.biUnion_congr rfl fun i hi ↦ by
            have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hia]
        rw [hbi, hP'.2.2.2, Finset.union_sdiff_of_subset hXS]
    have hun : orderedPartitions S (insert a I) g =
        (S.powersetCard (g a)).biUnion fun X ↦ (orderedPartitions (S \ X) I g).image (step X) := by
      ext Q
      rw [Finset.mem_biUnion]
      constructor
      · intro hQ
        have hQ' := (mem_orderedPartitions_iff S (insert a I) g Q).1 hQ
        have hQa := hQ'.1 a (Finset.mem_insert_self a I)
        refine ⟨Q a, Finset.mem_powersetCard.2 hQa,
          Finset.mem_image.2 ⟨fun i ↦ if i ∈ I then Q i else ∅, ?_, ?_⟩⟩
        · rw [mem_orderedPartitions_iff]
          refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [hi], fun i j hi hj hij ↦ ?_, ?_⟩
          · simp only [hi, ite_true]
            have hQi := hQ'.1 i (Finset.mem_insert_of_mem hi)
            have hdisj := hQ'.2.2.1 i a (Finset.mem_insert_of_mem hi)
              (Finset.mem_insert_self a I) (fun h ↦ ha (h ▸ hi))
            exact ⟨Finset.subset_sdiff.2 ⟨hQi.1, hdisj⟩, hQi.2⟩
          · simp only [hi, hj, ite_true]
            exact hQ'.2.2.1 i j (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
          · have hbi : I.biUnion (fun i ↦ if i ∈ I then Q i else ∅) = I.biUnion Q :=
              Finset.biUnion_congr rfl fun i hi ↦ ite_eq_left hi
            rw [hbi]
            ext v
            simp only [Finset.mem_sdiff, Finset.mem_biUnion]
            constructor
            · rintro ⟨i, hiI, hvi⟩
              refine ⟨hQ'.2.2.2 ▸ Finset.mem_biUnion.2 ⟨i, Finset.mem_insert_of_mem hiI, hvi⟩,
                fun hva ↦ ?_⟩
              exact Finset.disjoint_left.1 (hQ'.2.2.1 i a (Finset.mem_insert_of_mem hiI)
                (Finset.mem_insert_self a I) (fun h ↦ ha (h ▸ hiI))) hvi hva
            · rintro ⟨hvS, hva⟩
              rw [← hQ'.2.2.2, Finset.mem_biUnion] at hvS
              obtain ⟨i, hi, hvi⟩ := hvS
              rcases Finset.mem_insert.1 hi with rfl | hiI
              · exact absurd hvi hva
              · exact ⟨i, hiI, hvi⟩
        · funext i
          by_cases hia : i = a
          · subst hia; simp [step]
          · by_cases hiI : i ∈ I
            · simp [step, hia, hiI]
            · simp [step, hia, hiI, hQ'.2.1 i (by simp [hia, hiI])]
      · rintro ⟨X, hX, hQ⟩
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
        exact hstep_mem X hX P hP
    have hdisj_un : ∀ X ∈ S.powersetCard (g a), ∀ Y ∈ S.powersetCard (g a), X ≠ Y →
        Disjoint ((orderedPartitions (S \ X) I g).image (step X))
          ((orderedPartitions (S \ Y) I g).image (step Y)) := by
      intro X _ Y _ hXY
      rw [Finset.disjoint_left]
      rintro Q hQX hQY
      obtain ⟨P₁, _, rfl⟩ := Finset.mem_image.1 hQX
      obtain ⟨P₂, _, heq⟩ := Finset.mem_image.1 hQY
      have hQa := congrFun heq a
      simp only [step, ite_true] at hQa
      exact hXY hQa.symm
    have hinj : ∀ X : Finset α, Set.InjOn (step X) (orderedPartitions (S \ X) I g) := by
      intro X P₁ hP₁ P₂ hP₂ heq
      have hP₁' := (mem_orderedPartitions_iff (S \ X) I g P₁).1 (Finset.mem_coe.1 hP₁)
      have hP₂' := (mem_orderedPartitions_iff (S \ X) I g P₂).1 (Finset.mem_coe.1 hP₂)
      funext i
      by_cases hi : i ∈ I
      · have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        have := congrFun heq i
        simpa [step, hia] using this
      · rw [hP₁'.2.1 i hi, hP₂'.2.1 i hi]
    rw [hun, Finset.card_biUnion hdisj_un]
    have hterm : ∀ X ∈ S.powersetCard (g a),
        ((orderedPartitions (S \ X) I g).image (step X)).card = Nat.multinomial I g := by
      intro X hX
      rw [Finset.card_image_of_injOn (hinj X)]
      obtain ⟨hXS, hXcard⟩ := Finset.mem_powersetCard.1 hX
      refine ih (S \ X) ?_
      rw [Finset.card_sdiff_of_subset hXS, hXcard]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      ← hS, Nat.multinomial_insert ha]

/-- Ordered partitions of `V` with part sizes `l : Option (ZMod p) → ℕ`. -/
structure OrderedPart (V : Type*) [Fintype V] [DecidableEq V]
    {p : ℕ} (l : Option (ZMod p) → ℕ) where
  /-- Disjoint parts indexed by `Option (ZMod p)`. -/
  parts : Option (ZMod p) → Finset V
  /-- Exact cardinality of each part. -/
  card_eq : ∀ x, (parts x).card = l x
  /-- Pairwise disjointness of distinct parts. -/
  pairwise_disjoint : Pairwise (fun x y ↦ Disjoint (parts x) (parts y))

@[ext]
theorem OrderedPart.ext {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {l : Option (ZMod p) → ℕ} {F₁ F₂ : OrderedPart V l} (h : F₁.parts = F₂.parts) :
    F₁ = F₂ := by
  cases F₁; cases F₂; simp only [OrderedPart.mk.injEq]; exact h

theorem OrderedPart.biUnion_eq_univ {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} [NeZero p]
    {l : Option (ZMod p) → ℕ} (hl : ∑ x, l x = Fintype.card V) (F : OrderedPart V l) :
    Finset.univ.biUnion F.parts = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_biUnion (fun x _ y _ hxy ↦ F.pairwise_disjoint hxy)]
  simp only [F.card_eq]
  exact hl

noncomputable instance {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} [NeZero p]
    (l : Option (ZMod p) → ℕ) : Fintype (OrderedPart V l) :=
  Fintype.ofInjective (fun F ↦ F.parts) (fun _ _ h ↦ OrderedPart.ext h)

theorem prefixSet_card {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ v.1 < m).card = m := by
  have hinj : Function.Injective (fun k : Fin m ↦ (⟨k.1, k.2.trans_le hm⟩ : Fin n)) :=
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have him : (Finset.univ : Finset (Fin m)).image
      (fun k : Fin m ↦ (⟨k.1, k.2.trans_le hm⟩ : Fin n)) =
      Finset.univ.filter fun v : Fin n ↦ v.1 < m := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩; exact k.2
    · intro hv; exact ⟨⟨v.1, hv⟩, Fin.ext rfl⟩
  rw [← him, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Counting `F : OrderedPart (Fin n) l` satisfying `|(F (some i)) ∩ A_m| = s i` for all `i`,
when `m ≤ n` and `∀ i, s i ≤ l (some i)`. -/
theorem card_orderedPart_inter_eq {p n m : ℕ} [Fact p.Prime] (hm : m ≤ n)
    (l : Option (ZMod p) → ℕ) (hl : ∑ x, l x = n) (s : ZMod p → ℕ)
    (hs_le : ∀ i : ZMod p, s i ≤ l (some i)) :
    (Finset.univ.filter fun F : OrderedPart (Fin n) l ↦
        ∀ i : ZMod p, ((F.parts (some i)) ∩
          Finset.univ.filter (fun v : Fin n ↦ v.1 < m)).card = s i).card =
      Nat.choose m (∑ i : ZMod p, s i) * Nat.multinomial Finset.univ s *
        (Nat.choose (n - m) (∑ i : ZMod p, (l (some i) - s i)) *
          Nat.multinomial Finset.univ (fun i : ZMod p ↦ l (some i) - s i)) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < m
  let B : Finset (Fin n) := Finset.univ \ A
  have hAcard : A.card = m := prefixSet_card hm
  have hBcard : B.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hAcard]
  have hsl_sum : ∑ i : ZMod p, l (some i) + l none = n := by
    have huniv : (Finset.univ : Finset (Option (ZMod p))) =
        insert none (Finset.univ.image Option.some) := by
      ext x; cases x <;> simp
    rw [huniv, Finset.sum_insert (by simp),
      Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)] at hl
    omega
  by_cases hcond : (∑ i : ZMod p, s i ≤ m) ∧ (∑ i : ZMod p, (l (some i) - s i) ≤ n - m)
  · obtain ⟨hsm, hsB⟩ := hcond
    let f₁ : Option (ZMod p) → ℕ := fun x ↦ match x with
      | none => m - ∑ i : ZMod p, s i
      | some i => s i
    let f₂ : Option (ZMod p) → ℕ := fun x ↦ match x with
      | none => (n - m) - ∑ i : ZMod p, (l (some i) - s i)
      | some i => l (some i) - s i
    have hsum1 : ∑ x : Option (ZMod p), f₁ x = A.card := by
      have huniv : (Finset.univ : Finset (Option (ZMod p))) =
          insert none (Finset.univ.image Option.some) := by
        ext x; cases x <;> simp
      rw [huniv, Finset.sum_insert (by simp),
        Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h), hAcard]
      dsimp only [f₁]; omega
    have hsum2 : ∑ x : Option (ZMod p), f₂ x = B.card := by
      have huniv : (Finset.univ : Finset (Option (ZMod p))) =
          insert none (Finset.univ.image Option.some) := by
        ext x; cases x <;> simp
      rw [huniv, Finset.sum_insert (by simp),
        Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h), hBcard]
      dsimp only [f₂]; omega
    have hc1 := card_orderedPartitions_eq_multinomial Finset.univ f₁ A hsum1
    have hc2 := card_orderedPartitions_eq_multinomial Finset.univ f₂ B hsum2
    have hm1 : Nat.multinomial Finset.univ f₁ =
        m.choose (∑ i : ZMod p, s i) * Nat.multinomial Finset.univ s := by
      dsimp only [f₁]
      convert multinomial_option_eq s hsm
      cases ‹Option (ZMod p)› <;> congr! 1
    have hm2 : Nat.multinomial Finset.univ f₂ =
        (n - m).choose (∑ i : ZMod p, (l (some i) - s i)) *
          Nat.multinomial Finset.univ (fun i : ZMod p ↦ l (some i) - s i) := by
      dsimp only [f₂]
      convert multinomial_option_eq (fun i : ZMod p ↦ l (some i) - s i) hsB
      cases ‹Option (ZMod p)› <;> congr! 1
    rw [hm1] at hc1
    rw [hm2] at hc2
    let target := Finset.univ.filter fun F : OrderedPart (Fin n) l ↦
      ∀ i : ZMod p, ((F.parts (some i)) ∩ A).card = s i
    let pairEquiv : ↥(orderedPartitions A Finset.univ f₁) ×
        ↥(orderedPartitions B Finset.univ f₂) ≃ ↥target :=
      { toFun := fun ⟨P₁, P₂⟩ ↦
          let hP₁ := (mem_orderedPartitions_iff A Finset.univ f₁ P₁.1).1 P₁.2
          let hP₂ := (mem_orderedPartitions_iff B Finset.univ f₂ P₂.1).1 P₂.2
          have hdisjAB : Disjoint A B := disjoint_sdiff_self_right
          have hpart_disj : ∀ x, Disjoint (P₁.1 x) (P₂.1 x) := fun x ↦
            hdisjAB.mono (hP₁.1 x (Finset.mem_univ _)).1 (hP₂.1 x (Finset.mem_univ _)).1
          ⟨{ parts := fun x ↦ P₁.1 x ∪ P₂.1 x
             card_eq := fun x ↦ by
               rw [Finset.card_union_of_disjoint (hpart_disj x),
                 (hP₁.1 x (Finset.mem_univ _)).2, (hP₂.1 x (Finset.mem_univ _)).2]
               cases x with
               | none =>
                 dsimp only [f₁, f₂]
                 have hsum_s_le : ∑ i : ZMod p, s i + ∑ i : ZMod p, (l (some i) - s i) =
                     ∑ i : ZMod p, l (some i) := by
                   rw [← Finset.sum_add_distrib]
                   refine Finset.sum_congr rfl fun i _ ↦ ?_
                   have := hs_le i; omega
                 omega
               | some i =>
                 dsimp only [f₁, f₂]
                 have := hs_le i; omega
             pairwise_disjoint := fun x y hxy ↦ by
               dsimp only
               rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
                 Finset.disjoint_union_right]
               exact ⟨⟨hP₁.2.2.1 x y (Finset.mem_univ _) (Finset.mem_univ _) hxy,
                   hdisjAB.mono (hP₁.1 x (Finset.mem_univ _)).1
                     (hP₂.1 y (Finset.mem_univ _)).1⟩,
                 ⟨hdisjAB.symm.mono (hP₂.1 x (Finset.mem_univ _)).1
                     (hP₁.1 y (Finset.mem_univ _)).1,
                   hP₂.2.2.1 x y (Finset.mem_univ _) (Finset.mem_univ _) hxy⟩⟩ }, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
            have hsubA : P₁.1 (some i) ⊆ A := (hP₁.1 (some i) (Finset.mem_univ _)).1
            have hsubB : P₂.1 (some i) ⊆ B := (hP₂.1 (some i) (Finset.mem_univ _)).1
            have hinter : (P₁.1 (some i) ∪ P₂.1 (some i)) ∩ A = P₁.1 (some i) := by
              rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hsubA,
                Finset.disjoint_iff_inter_eq_empty.1
                  (Finset.disjoint_of_subset_left hsubB hdisjAB.symm),
                Finset.union_empty]
            rw [hinter, (hP₁.1 (some i) (Finset.mem_univ _)).2]⟩
        invFun := fun F ↦
          let hF := (Finset.mem_filter.1 F.2).2
          have hFU : Finset.univ.biUnion F.1.parts = Finset.univ :=
            F.1.biUnion_eq_univ (by simpa using hl)
          ⟨⟨fun x ↦ F.1.parts x ∩ A, by
            rw [mem_orderedPartitions_iff]
            refine ⟨fun x _ ↦ ⟨Finset.inter_subset_right, ?_⟩,
              fun x hx ↦ absurd (Finset.mem_univ x) hx,
              fun x y _ _ hxy ↦ Finset.disjoint_of_subset_left Finset.inter_subset_left
                (Finset.disjoint_of_subset_right Finset.inter_subset_left
                  (F.1.pairwise_disjoint hxy)), ?_⟩
            · cases x with
              | none =>
                dsimp only [f₁]
                have hdisj : ∀ x ∈ (Finset.univ : Finset (Option (ZMod p))),
                    ∀ y ∈ Finset.univ, x ≠ y →
                      Disjoint (F.1.parts x ∩ A) (F.1.parts y ∩ A) :=
                  fun x _ y _ hxy ↦ Finset.disjoint_of_subset_left Finset.inter_subset_left
                    (Finset.disjoint_of_subset_right Finset.inter_subset_left
                      (F.1.pairwise_disjoint hxy))
                have hbi : Finset.univ.biUnion (fun x ↦ F.1.parts x ∩ A) = A := by
                  rw [← Finset.biUnion_inter, hFU, Finset.univ_inter]
                have hsumA : ∑ x : Option (ZMod p), (F.1.parts x ∩ A).card = m := by
                  rw [← Finset.card_biUnion hdisj, hbi, hAcard]
                have huniv : (Finset.univ : Finset (Option (ZMod p))) =
                    insert none (Finset.univ.image Option.some) := by
                  ext z; cases z <;> simp
                rw [huniv, Finset.sum_insert (by simp),
                  Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)] at hsumA
                have hsum_s : ∑ i : ZMod p, (F.1.parts (some i) ∩ A).card = ∑ i : ZMod p, s i :=
                  Finset.sum_congr rfl fun i _ ↦ hF i
                omega
              | some i => exact hF i
            · rw [← Finset.biUnion_inter, hFU, Finset.univ_inter]⟩,
          ⟨fun x ↦ F.1.parts x ∩ B, by
            rw [mem_orderedPartitions_iff]
            refine ⟨fun x _ ↦ ⟨Finset.inter_subset_right, ?_⟩,
              fun x hx ↦ absurd (Finset.mem_univ x) hx,
              fun x y _ _ hxy ↦ Finset.disjoint_of_subset_left Finset.inter_subset_left
                (Finset.disjoint_of_subset_right Finset.inter_subset_left
                  (F.1.pairwise_disjoint hxy)), ?_⟩
            · cases x with
              | none =>
                dsimp only [f₂]
                have hdisj : ∀ x ∈ (Finset.univ : Finset (Option (ZMod p))),
                    ∀ y ∈ Finset.univ, x ≠ y →
                      Disjoint (F.1.parts x ∩ B) (F.1.parts y ∩ B) :=
                  fun x _ y _ hxy ↦ Finset.disjoint_of_subset_left Finset.inter_subset_left
                    (Finset.disjoint_of_subset_right Finset.inter_subset_left
                      (F.1.pairwise_disjoint hxy))
                have hbi : Finset.univ.biUnion (fun x ↦ F.1.parts x ∩ B) = B := by
                  rw [← Finset.biUnion_inter, hFU, Finset.univ_inter]
                have hsumB : ∑ x : Option (ZMod p), (F.1.parts x ∩ B).card = n - m := by
                  rw [← Finset.card_biUnion hdisj, hbi, hBcard]
                have huniv : (Finset.univ : Finset (Option (ZMod p))) =
                    insert none (Finset.univ.image Option.some) := by
                  ext z; cases z <;> simp
                rw [huniv, Finset.sum_insert (by simp),
                  Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)] at hsumB
                have hsum_si : ∑ i : ZMod p, (F.1.parts (some i) ∩ B).card =
                    ∑ i : ZMod p, (l (some i) - s i) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  have hcomp := Finset.card_inter_add_card_sdiff (F.1.parts (some i)) A
                  have hBs : F.1.parts (some i) ∩ B = F.1.parts (some i) \ A := by
                    ext v; simp [B]
                  rw [← hBs, F.1.card_eq (some i), hF i] at hcomp
                  omega
                omega
              | some i =>
                dsimp only [f₂]
                have hcomp := Finset.card_inter_add_card_sdiff (F.1.parts (some i)) A
                have hBs : F.1.parts (some i) ∩ B = F.1.parts (some i) \ A := by
                  ext v; simp [B]
                rw [← hBs, F.1.card_eq (some i), hF i] at hcomp
                omega
            · rw [← Finset.biUnion_inter, hFU, Finset.univ_inter]⟩⟩
        left_inv := fun ⟨P₁, P₂⟩ ↦ by
          have hP₁ := (mem_orderedPartitions_iff A Finset.univ f₁ P₁.1).1 P₁.2
          have hP₂ := (mem_orderedPartitions_iff B Finset.univ f₂ P₂.1).1 P₂.2
          have hdisjAB : Disjoint A B := disjoint_sdiff_self_right
          refine Prod.ext (Subtype.ext (funext fun x ↦ Finset.ext fun v ↦ ?_))
            (Subtype.ext (funext fun x ↦ Finset.ext fun v ↦ ?_))
          · dsimp only
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hv1 | hv2, hvA⟩
              · exact hv1
              · exact absurd hvA (Finset.disjoint_left.1 hdisjAB.symm
                  ((hP₂.1 x (Finset.mem_univ _)).1 hv2))
            · intro hv1; exact ⟨Or.inl hv1, (hP₁.1 x (Finset.mem_univ _)).1 hv1⟩
          · dsimp only
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hv1 | hv2, hvB⟩
              · exact absurd hvB (Finset.disjoint_left.1 hdisjAB
                  ((hP₁.1 x (Finset.mem_univ _)).1 hv1))
              · exact hv2
            · intro hv2; exact ⟨Or.inr hv2, (hP₂.1 x (Finset.mem_univ _)).1 hv2⟩
        right_inv := fun F ↦ by
          apply Subtype.ext
          apply OrderedPart.ext
          funext x
          ext v
          simp only [Finset.mem_union, Finset.mem_inter, B, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          by_cases hv : v ∈ A <;> simp [hv] }
    have hcard := Fintype.card_congr pairEquiv
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard
    rw [← hcard, hc1, hc2]
  · have hemp : Finset.univ.filter (fun F : OrderedPart (Fin n) l ↦
        ∀ i : ZMod p, ((F.parts (some i)) ∩ A).card = s i) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro F hF
      have hF' := (Finset.mem_filter.1 hF).2
      have hdisjA : ∀ i ∈ (Finset.univ : Finset (ZMod p)),
          ∀ j ∈ Finset.univ, i ≠ j →
            Disjoint (F.parts (some i) ∩ A) (F.parts (some j) ∩ A) :=
        fun i _ j _ hij ↦ Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left
            (F.pairwise_disjoint (by simp [hij])))
      have hsubA : (Finset.univ.biUnion fun i : ZMod p ↦ F.parts (some i) ∩ A) ⊆ A := by
        intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨i, _, hvi⟩ := hv
        exact (Finset.mem_inter.1 hvi).2
      have hsm_le : ∑ i : ZMod p, s i ≤ m := by
        calc
          ∑ i : ZMod p, s i = ∑ i : ZMod p, (F.parts (some i) ∩ A).card :=
            Finset.sum_congr rfl fun i _ ↦ (hF' i).symm
          _ = (Finset.univ.biUnion fun i : ZMod p ↦ F.parts (some i) ∩ A).card :=
            (Finset.card_biUnion hdisjA).symm
          _ ≤ A.card := Finset.card_le_card hsubA
          _ = m := hAcard
      have hdisjB : ∀ i ∈ (Finset.univ : Finset (ZMod p)),
          ∀ j ∈ Finset.univ, i ≠ j →
            Disjoint (F.parts (some i) \ A) (F.parts (some j) \ A) :=
        fun i _ j _ hij ↦ Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset
            (F.pairwise_disjoint (by simp [hij])))
      have hsubB : (Finset.univ.biUnion fun i : ZMod p ↦ F.parts (some i) \ A) ⊆ B := by
        intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨i, _, hvi⟩ := hv
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hvi).2⟩
      have hsB_le : ∑ i : ZMod p, (l (some i) - s i) ≤ n - m := by
        calc
          ∑ i : ZMod p, (l (some i) - s i) = ∑ i : ZMod p, (F.parts (some i) \ A).card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcomp := Finset.card_inter_add_card_sdiff (F.parts (some i)) A
            rw [F.card_eq (some i), hF' i] at hcomp
            omega
          _ = (Finset.univ.biUnion fun i : ZMod p ↦ F.parts (some i) \ A).card :=
            (Finset.card_biUnion hdisjB).symm
          _ ≤ B.card := Finset.card_le_card hsubB
          _ = n - m := hBcard
      exact hcond ⟨hsm_le, hsB_le⟩
    rw [hemp, Finset.card_empty]
    rcases not_and_or.1 hcond with h1 | h2
    · have hlt : m < ∑ i : ZMod p, s i := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, zero_mul]
    · have hlt : n - m < ∑ i : ZMod p, (l (some i) - s i) := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, mul_zero]

end OrderedPartitionCount

section Theorem16

/-- Partition piece `L_i = {v ∉ C | G.lam {v} = i}` associated with a symmetry-purified
hypergraph `G ∈ sp(V, C)`. -/
@[expose] noncomputable def spPart {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) (C : Finset V) (x : Option (ZMod p)) : Finset V :=
  match x with
  | none => C
  | some i => Finset.univ.filter fun v : V ↦ v ∉ C ∧ G.lam {v} = i

theorem spPart_pairwise_disjoint {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) (C : Finset V) :
    Pairwise (fun x y ↦ Disjoint (spPart G C x) (spPart G C y)) := by
  intro x y hxy
  rw [Finset.disjoint_left]
  intro v hvx hvy
  cases x with
  | none =>
    cases y with
    | none => exact hxy rfl
    | some j =>
      simp only [spPart, Finset.mem_filter, Finset.mem_univ, true_and] at hvy
      exact hvy.1 hvx
  | some i =>
    cases y with
    | none =>
      simp only [spPart, Finset.mem_filter, Finset.mem_univ, true_and] at hvx
      exact hvx.1 hvy
    | some j =>
      simp only [spPart, Finset.mem_filter, Finset.mem_univ, true_and] at hvx hvy
      exact hxy (congrArg Option.some (hvx.2.symm.trans hvy.2))

theorem sum_card_spPart {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [NeZero p]
    (G : LabeledHypergraph p V) (C : Finset V) :
    ∑ x : Option (ZMod p), (spPart G C x).card = Fintype.card V := by
  rw [← Finset.card_biUnion (fun x _ y _ hxy ↦ spPart_pairwise_disjoint G C hxy)]
  have hU : Finset.univ.biUnion (spPart G C) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ C
    · exact ⟨none, hv⟩
    · exact ⟨some (G.lam {v}), by simp [spPart, hv]⟩
  rw [hU, Finset.card_univ]

theorem sum_card_spPart_some {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [NeZero p]
    (G : LabeledHypergraph p V) (C : Finset V) :
    ∑ i : ZMod p, (spPart G C (some i)).card = Fintype.card V - C.card := by
  have hsum := sum_card_spPart G C
  have huniv : (Finset.univ : Finset (Option (ZMod p))) =
      insert none (Finset.univ.image Option.some) := by
    ext x; cases x <;> simp
  rw [huniv, Finset.sum_insert (by simp),
    Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)] at hsum
  change C.card + ∑ i : ZMod p, (spPart G C (some i)).card = Fintype.card V at hsum
  omega

/-- **Fact 17**: For a symmetry-purified hypergraph `G ∈ sp(V, C)` with maximal `C` satisfying
`|C| > |V| / 2`, `π ∈ Aut(G)` if and only if `π` maps each part `spPart G C x` (`C` and `L_i`)
onto itself. -/
theorem fact_17 {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : LabeledHypergraph p V} {C : Finset V}
    (hsp : IsSymmetryPurified G C)
    (hmax : ∀ D : Finset V, G.IsFullySymmetric D → C ⊆ D → D = C)
    (hbig : Fintype.card V < 2 * C.card) (π : Equiv.Perm V) :
    π ∈ G.autGroup ↔ ∀ x : Option (ZMod p), (spPart G C x).map π.toEmbedding = spPart G C x := by
  constructor
  · intro hπ x
    have hCmap : C.map π.toEmbedding = C :=
      LabeledHypergraph.mem_map_of_mem_autGroup_of_maximal hsp.1.1 hmax hbig hπ
    have hCmem : ∀ v, π v ∈ C ↔ v ∈ C := perm_mem_iff_of_map_eq hCmap
    cases x with
    | none => exact hCmap
    | some i =>
      ext v
      simp only [spPart, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨hwC, hwlam⟩, rfl⟩
        refine ⟨fun h ↦ hwC ((hCmem w).1 h), ?_⟩
        have hlam := (LabeledHypergraph.mem_autGroup_iff_lam.1 hπ) {w}
        simpa using hlam.trans hwlam
      · rintro ⟨hvC, hvlam⟩
        refine ⟨π⁻¹ v, ⟨fun h ↦ hvC (by simpa using (hCmem (π⁻¹ v)).2 h), ?_⟩, by simp⟩
        have hlam := (LabeledHypergraph.mem_autGroup_iff_lam.1 hπ) {π⁻¹ v}
        have hsing : ({π⁻¹ v} : Finset V).map π.toEmbedding = {v} := by ext z; simp
        rw [hsing, hvlam] at hlam
        exact hlam.symm
  · intro hparts
    rw [LabeledHypergraph.mem_autGroup_iff_lam]
    intro e
    have hCmap : C.map π.toEmbedding = C := hparts none
    have hCmem : ∀ v, π v ∈ C ↔ v ∈ C := perm_mem_iff_of_map_eq hCmap
    have hlam_out : ∀ v, v ∉ C → G.lam {π v} = G.lam {v} := by
      intro v hvC
      have hv_part : v ∈ spPart G C (some (G.lam {v})) := by
        simp [spPart, hvC]
      have hmap_part : π v ∈ spPart G C (some (G.lam {v})) := by
        rw [← hparts (some (G.lam {v}))]
        exact Finset.mem_map_of_mem _ hv_part
      simp only [spPart, Finset.mem_filter, Finset.mem_univ, true_and] at hmap_part
      exact hmap_part.2
    have hcase : ∀ f : Finset V, G.lam f ≠ 0 → G.lam (f.map π.toEmbedding) = G.lam f := by
      intro f hf
      rcases hsp.1.2 f hf with hfC | hfCb
      · refine hsp.1.1 (f.map π.toEmbedding) f (Finset.card_map _) ?_
        have hfC' : f.map π.toEmbedding ⊆ C := by
          intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
          exact (hCmem v).2 (hfC hv)
        rw [Finset.sdiff_eq_empty_iff_subset.2 hfC', Finset.sdiff_eq_empty_iff_subset.2 hfC]
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hsp.2 f hf hfCb)
        have hsing : ({v} : Finset V).map π.toEmbedding = {π v} := by ext z; simp
        rw [hsing, hlam_out v (hfCb v (Finset.mem_singleton_self v))]
    by_cases h1 : G.lam e = 0
    · by_cases h2 : G.lam (e.map π.toEmbedding) = 0
      · rw [h1, h2]
      · exfalso
        have he_inv : (e.map π.toEmbedding).map (π⁻¹).toEmbedding = e := by
          rw [Finset.map_map]; ext v; simp
        have hCmap_inv : C.map (π⁻¹).toEmbedding = C := by
          ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (hCmem _).1 (by simpa using hw),
            fun hv ↦ ⟨π v, (hCmem v).2 hv, by simp⟩⟩
        have hlam_inv : ∀ f : Finset V, G.lam f ≠ 0 →
            G.lam (f.map (π⁻¹).toEmbedding) = G.lam f := by
          intro f hf
          rcases hsp.1.2 f hf with hfC | hfCb
          · refine hsp.1.1 (f.map (π⁻¹).toEmbedding) f (Finset.card_map _) ?_
            have hfC' : f.map (π⁻¹).toEmbedding ⊆ C := by
              intro w hw
              obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
              exact (perm_mem_iff_of_map_eq hCmap_inv v).2 (hfC hv)
            rw [Finset.sdiff_eq_empty_iff_subset.2 hfC', Finset.sdiff_eq_empty_iff_subset.2 hfC]
          · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hsp.2 f hf hfCb)
            have hvC : v ∉ C := hfCb v (Finset.mem_singleton_self v)
            have hinvC : π⁻¹ v ∉ C := fun h ↦ hvC (by simpa using (hCmem (π⁻¹ v)).2 h)
            have hsing : ({v} : Finset V).map (π⁻¹).toEmbedding = {π⁻¹ v} := by ext z; simp
            rw [hsing]
            have := hlam_out (π⁻¹ v) hinvC
            simpa using this.symm
        have h4 := hlam_inv (e.map π.toEmbedding) h2
        rw [he_inv, h1] at h4
        exact h2 h4.symm
    · exact hcase e h1

private theorem perm_equiv_orderedPart {p n : ℕ} [NeZero p]
    {G : LabeledHypergraph p (Fin n)} {C : Finset (Fin n)}
    (hsp : IsSymmetryPurified G C)
    (hmax : ∀ D : Finset (Fin n), G.IsFullySymmetric D → C ⊆ D → D = C)
    (hbig : n < 2 * C.card)
    (R : Finset (Equiv.Perm (Fin n)))
    (hcov : ∀ π : Equiv.Perm (Fin n), ∃ τ ∈ R, τ⁻¹ * π ∈ G.autGroup)
    (hinj : ∀ τ₁ ∈ R, ∀ τ₂ ∈ R, τ₁⁻¹ * τ₂ ∈ G.autGroup → τ₁ = τ₂) :
    let l : Option (ZMod p) → ℕ := fun x ↦ (spPart G C x).card
    ∃ Φ : ↥R ≃ OrderedPart (Fin n) l,
      ∀ τ : ↥R, ∀ x : Option (ZMod p), (Φ τ).parts x = (spPart G C x).map τ.1.toEmbedding := by
  classical
  intro l
  let T₀ : OrderedPart (Fin n) l :=
    { parts := spPart G C
      card_eq := fun _ ↦ rfl
      pairwise_disjoint := spPart_pairwise_disjoint G C }
  have hsum : ∑ x, l x = Fintype.card (Fin n) := by simpa using sum_card_spPart G C
  let act : Equiv.Perm (Fin n) → OrderedPart (Fin n) l → OrderedPart (Fin n) l :=
    fun π F ↦
      { parts := fun x ↦ (F.parts x).map π.toEmbedding
        card_eq := fun x ↦ by rw [Finset.card_map, F.card_eq x]
        pairwise_disjoint := fun x y hxy ↦ by
          dsimp only
          rw [Finset.disjoint_map]
          exact F.pairwise_disjoint hxy }
  let toFunR : ↥R → OrderedPart (Fin n) l := fun τ ↦ act τ.1 T₀
  have hbij : Function.Bijective toFunR := by
    constructor
    · intro τ₁ τ₂ heq
      have hparts : ∀ x : Option (ZMod p),
          (spPart G C x).map (τ₁.1⁻¹ * τ₂.1).toEmbedding = spPart G C x := by
        intro x
        have hx := congrArg (fun F : OrderedPart (Fin n) l ↦ F.parts x) heq
        dsimp only [toFunR, act, T₀] at hx
        have hmap := congrArg (fun s : Finset (Fin n) ↦ s.map (τ₁.1⁻¹).toEmbedding) hx
        simp only [Finset.map_map] at hmap
        have hid1 : (spPart G C x).map
            (τ₁.1.toEmbedding.trans (τ₁.1⁻¹).toEmbedding) = spPart G C x := by
          ext v; simp
        rw [hid1] at hmap
        convert hmap.symm using 2
        ext v; simp [Equiv.Perm.mul_def]
      have hmem : τ₁.1⁻¹ * τ₂.1 ∈ G.autGroup :=
        (fact_17 hsp hmax (by simpa using hbig) (τ₁.1⁻¹ * τ₂.1)).2 hparts
      exact Subtype.ext (hinj τ₁.1 τ₁.2 τ₂.1 τ₂.2 hmem)
    · intro F
      have hT₀U : Finset.univ.biUnion T₀.parts = Finset.univ := T₀.biUnion_eq_univ hsum
      have hFU : Finset.univ.biUnion F.parts = Finset.univ := F.biUnion_eq_univ hsum
      let σx : ∀ x : Option (ZMod p), ↥(T₀.parts x) ≃ ↥(F.parts x) :=
        fun x ↦ Finset.equivOfCardEq ((T₀.card_eq x).trans (F.card_eq x).symm)
      have hσ_val : ∀ (x y : Option (ZMod p)) (v : Fin n) (hx : v ∈ T₀.parts x)
          (hy : v ∈ T₀.parts y), y = x → (σx y ⟨v, hy⟩).1 = (σx x ⟨v, hx⟩).1 := by
        rintro x y v hx hy rfl; rfl
      have hσ_symm : ∀ (x y : Option (ZMod p)) (w : Fin n) (hx : w ∈ F.parts x)
          (hy : w ∈ F.parts y), y = x →
          ((σx y).symm ⟨w, hy⟩).1 = ((σx x).symm ⟨w, hx⟩).1 := by
        rintro x y w hx hy rfl; rfl
      have hT₀uniq : ∀ v : Fin n, ∃! x : Option (ZMod p), v ∈ T₀.parts x := by
        intro v
        have hv : v ∈ Finset.univ.biUnion T₀.parts := by rw [hT₀U]; exact Finset.mem_univ v
        obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.1 hv
        exact ⟨x, hvx, fun y hvy ↦ by
          by_contra hne
          exact Finset.disjoint_left.1 (T₀.pairwise_disjoint hne) hvy hvx⟩
      have hFuniq : ∀ v : Fin n, ∃! x : Option (ZMod p), v ∈ F.parts x := by
        intro v
        have hv : v ∈ Finset.univ.biUnion F.parts := by rw [hFU]; exact Finset.mem_univ v
        obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.1 hv
        exact ⟨x, hvx, fun y hvy ↦ by
          by_contra hne
          exact Finset.disjoint_left.1 (F.pairwise_disjoint hne) hvy hvx⟩
      let toF : Fin n → Fin n := fun v ↦ (σx (Classical.choose (hT₀uniq v))
        ⟨v, (Classical.choose_spec (hT₀uniq v)).1⟩).1
      let invF : Fin n → Fin n := fun v ↦ ((σx (Classical.choose (hFuniq v))).symm
        ⟨v, (Classical.choose_spec (hFuniq v)).1⟩).1
      let π : Equiv.Perm (Fin n) :=
        { toFun := toF
          invFun := invF
          left_inv := fun v ↦ by
            let x := Classical.choose (hT₀uniq v)
            have hvx : v ∈ T₀.parts x := (Classical.choose_spec (hT₀uniq v)).1
            have hfx : toF v ∈ F.parts x := (σx x ⟨v, hvx⟩).2
            have hy : Classical.choose (hFuniq (toF v)) = x :=
              ((Classical.choose_spec (hFuniq (toF v))).2 x hfx).symm
            change ((σx (Classical.choose (hFuniq (toF v)))).symm
              ⟨toF v, (Classical.choose_spec (hFuniq (toF v))).1⟩).1 = v
            rw [hσ_symm x _ (toF v) hfx _ hy]
            exact congrArg Subtype.val (Equiv.symm_apply_apply (σx x) ⟨v, hvx⟩)
          right_inv := fun v ↦ by
            let x := Classical.choose (hFuniq v)
            have hvx : v ∈ F.parts x := (Classical.choose_spec (hFuniq v)).1
            have htx : invF v ∈ T₀.parts x := ((σx x).symm ⟨v, hvx⟩).2
            have hy : Classical.choose (hT₀uniq (invF v)) = x :=
              ((Classical.choose_spec (hT₀uniq (invF v))).2 x htx).symm
            change (σx (Classical.choose (hT₀uniq (invF v)))
              ⟨invF v, (Classical.choose_spec (hT₀uniq (invF v))).1⟩).1 = v
            rw [hσ_val x _ (invF v) htx _ hy]
            exact congrArg Subtype.val (Equiv.apply_symm_apply (σx x) ⟨v, hvx⟩) }
      have hactπ : act π T₀ = F := by
        apply OrderedPart.ext
        funext x
        ext w
        simp only [act, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨v, hvx, rfl⟩
          have hy : Classical.choose (hT₀uniq v) = x :=
            ((Classical.choose_spec (hT₀uniq v)).2 x hvx).symm
          change (σx (Classical.choose (hT₀uniq v))
            ⟨v, (Classical.choose_spec (hT₀uniq v)).1⟩).1 ∈ F.parts x
          rw [hσ_val x _ v hvx _ hy]
          exact (σx x ⟨v, hvx⟩).2
        · intro hwx
          refine ⟨π.symm w, ?_, by simp⟩
          have hy : Classical.choose (hFuniq w) = x :=
            ((Classical.choose_spec (hFuniq w)).2 x hwx).symm
          change ((σx (Classical.choose (hFuniq w))).symm
            ⟨w, (Classical.choose_spec (hFuniq w)).1⟩).1 ∈ T₀.parts x
          rw [hσ_symm x _ w hwx _ hy]
          exact ((σx x).symm ⟨w, hwx⟩).2
      obtain ⟨τ, hτR, hτπ⟩ := hcov π
      refine ⟨⟨τ, hτR⟩, ?_⟩
      have hmem : π⁻¹ * τ ∈ G.autGroup := by
        have := G.autGroup.inv_mem hτπ
        simpa [mul_inv_rev] using this
      have hfix := (fact_17 hsp hmax (by simpa using hbig) (π⁻¹ * τ)).1 hmem
      rw [← hactπ]
      apply OrderedPart.ext
      funext x
      have hx := hfix x
      dsimp only [toFunR, act, T₀] at hx ⊢
      have hmap := congrArg (fun s : Finset (Fin n) ↦ s.map π.toEmbedding) hx
      simp only [Finset.map_map] at hmap
      convert hmap using 2
      ext v; simp
  exact ⟨Equiv.ofBijective toFunR hbij, fun _ _ ↦ rfl⟩

/-- Canonical clique weight `t j` for edges of size `j` inside a fully symmetric set `C`. -/
private noncomputable def spCliqueCoeff {p : ℕ} {V : Type*}
    (G : LabeledHypergraph p V) (C : Finset V) (j : ℕ) : ZMod p :=
  @dite (ZMod p) (∃ e : Finset V, e ⊆ C ∧ e.card = j) (Classical.propDecidable _)
    (fun h ↦ G.lam (Classical.choose h)) (fun _ ↦ 0)

private theorem spCliqueCoeff_eq {p : ℕ} {V : Type*} [DecidableEq V]
    {G : LabeledHypergraph p V} {C : Finset V} (hfs : G.IsFullySymmetric C)
    {e : Finset V} (he : e ⊆ C) :
    G.lam e = spCliqueCoeff G C e.card := by
  classical
  have hex : ∃ e' : Finset V, e' ⊆ C ∧ e'.card = e.card := ⟨e, he, rfl⟩
  simp only [spCliqueCoeff, hex, dite_true]
  have hspec := Classical.choose_spec hex
  refine hfs e (Classical.choose hex) hspec.2.symm ?_
  rw [Finset.sdiff_eq_empty_iff_subset.2 he, Finset.sdiff_eq_empty_iff_subset.2 hspec.1]

private theorem eval_perm_sp_eq {p d n m : ℕ} [NeZero p]
    {G : LabeledHypergraph p (Fin n)} {C : Finset (Fin n)}
    (hsp : IsSymmetryPurified G C) (hG_bd : G.IsBounded d)
    (π : Equiv.Perm (Fin n)) :
    (π • G).eval (hammingInput n m) =
      (∑ j ∈ Finset.Icc 1 d, spCliqueCoeff G C j *
          ((Nat.choose ((C.map π.toEmbedding ∩
            Finset.univ.filter (fun v : Fin n ↦ v.1 < m)).card) j : ℕ) : ZMod p)) +
        ∑ i : ZMod p, i *
          (((spPart G C (some i)).map π.toEmbedding ∩
            Finset.univ.filter (fun v : Fin n ↦ v.1 < m)).card : ZMod p) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < m
  let S_C : Finset (Fin n) := C.filter fun v ↦ π v ∈ A
  have hS_C_card : S_C.card = (C.map π.toEmbedding ∩ A).card := by
    refine Finset.card_nbij' (fun v ↦ π v) (fun w ↦ π⁻¹ w) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, S_C, Finset.mem_filter] at hv
      exact Finset.mem_inter.2 ⟨Finset.mem_map_of_mem _ hv.1, hv.2⟩
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply] at hw
      obtain ⟨⟨v, hvC, rfl⟩, hwA⟩ := hw
      simpa [S_C] using ⟨hvC, hwA⟩
    · intro _ _; simp
    · intro _ _; simp
  rw [LabeledHypergraph.perm_smul_eval, LabeledHypergraph.eval_eq_sum]
  dsimp only [Function.comp_apply]
  let supp := Finset.univ.filter fun e : Finset (Fin n) ↦ G.lam e ≠ 0
  have hsupp_split : supp =
      (supp.filter fun e ↦ e ⊆ C) ∪ (supp.filter fun e ↦ ∀ v ∈ e, v ∉ C) := by
    ext e
    simp only [supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      rcases hsp.1.2 e he with h1 | h2
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h2⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hsupp_disj : Disjoint (supp.filter fun e ↦ e ⊆ C)
      (supp.filter fun e ↦ ∀ v ∈ e, v ∉ C) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have he : G.lam e ≠ 0 := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
    have hne : e.Nonempty := by
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hnot
      subst hnot
      exact he G.lam_empty
    obtain ⟨v, hv⟩ := hne
    exact (Finset.mem_filter.1 h2).2 v hv ((Finset.mem_filter.1 h1).2 hv)
  trans ∑ e : Finset (Fin n), if ∀ v ∈ e, π v ∈ A then G.lam e else 0
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : ∀ v ∈ e, hammingInput n m (π v) = true <;>
      by_cases h2 : ∀ v ∈ e, π v ∈ A
    · rw [ite_eq_left h1, ite_eq_left h2]
    · exfalso; exact h2 fun v hv ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hammingInput_eq_true_iff n m (π v)).1 (h1 v hv)⟩
    · exfalso; exact h1 fun v hv ↦ (hammingInput_eq_true_iff n m (π v)).2
        (Finset.mem_filter.1 (h2 v hv)).2
    · rw [ite_eq_right h1, ite_eq_right h2]
  trans (∑ e ∈ supp.filter (fun e ↦ e ⊆ C), if ∀ v ∈ e, π v ∈ A then G.lam e else 0) +
      ∑ e ∈ supp.filter (fun e ↦ ∀ v ∈ e, v ∉ C),
        if ∀ v ∈ e, π v ∈ A then G.lam e else 0
  · rw [← Finset.sum_union hsupp_disj, ← hsupp_split,
      ← Finset.sum_subset (Finset.subset_univ supp)]
    intro e _ he
    have he0 : G.lam e = 0 := by
      by_contra hne
      exact he (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    simp [he0]
  have hC_term : (∑ e ∈ supp.filter (fun e ↦ e ⊆ C),
      if ∀ v ∈ e, π v ∈ A then G.lam e else 0) =
      ∑ j ∈ Finset.Icc 1 d,
        spCliqueCoeff G C j * (((C.map π.toEmbedding ∩ A).card.choose j : ℕ) : ZMod p) := by
    have hall : (∑ e ∈ supp.filter (fun e ↦ e ⊆ C),
        if ∀ v ∈ e, π v ∈ A then G.lam e else 0) =
        ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin n) ↦
            1 ≤ e.card ∧ e.card ≤ d ∧ e ⊆ S_C), spCliqueCoeff G C e.card := by
      have h1 : (∑ e ∈ supp.filter (fun e ↦ e ⊆ C),
          if ∀ v ∈ e, π v ∈ A then G.lam e else 0) =
          ∑ e ∈ (Finset.univ.filter fun e : Finset (Fin n) ↦
            1 ≤ e.card ∧ e.card ≤ d ∧ e ⊆ C ∧ ∀ v ∈ e, π v ∈ A), G.lam e := by
        rw [← Finset.sum_filter]
        refine Finset.sum_subset (fun e he ↦ ?_) (fun e he0 he ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp] at he ⊢
          have hene : 1 ≤ e.card := Finset.card_pos.2 (by
            by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; subst h0
            exact he.1.1 G.lam_empty)
          have hebd : e.card ≤ d := by
            by_contra hlt; push Not at hlt; exact he.1.1 (hG_bd e hlt)
          exact ⟨hene, hebd, he.1.2, he.2⟩
        · have he0' := (Finset.mem_filter.1 he0).2
          by_contra hne
          exact he (Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, he0'.2.2.1⟩, he0'.2.2.2⟩)
      rw [h1]
      refine Finset.sum_congr ?_ fun e he ↦ ?_
      · ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_C]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h1, h2, fun v hv ↦ Finset.mem_filter.2 ⟨h3 hv, h4 v hv⟩⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, fun v hv ↦ (Finset.mem_filter.1 (h3 hv)).1,
            fun v hv ↦ (Finset.mem_filter.1 (h3 hv)).2⟩
      · exact spCliqueCoeff_eq hsp.1.1 fun v hv ↦
          (Finset.mem_filter.1 ((Finset.mem_filter.1 he).2.2.2 hv)).1
    rw [hall]
    have hfib : (∑ e ∈ Finset.univ.filter (fun e : Finset (Fin n) ↦
          1 ≤ e.card ∧ e.card ≤ d ∧ e ⊆ S_C), spCliqueCoeff G C e.card) =
        ∑ j ∈ Finset.Icc 1 d, ∑ e ∈ S_C.powersetCard j, spCliqueCoeff G C j := by
      have hsplit : (Finset.univ.filter fun e : Finset (Fin n) ↦
            1 ≤ e.card ∧ e.card ≤ d ∧ e ⊆ S_C) =
          (Finset.Icc 1 d).biUnion (fun j ↦ S_C.powersetCard j) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨e.card, ⟨h1, h2⟩, h3, rfl⟩
        · rintro ⟨j, ⟨h1, h2⟩, h3, rfl⟩; exact ⟨h1, h2, h3⟩
      rw [hsplit, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_powersetCard.1 he).2]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_powersetCard.1 h1).2.symm.trans (Finset.mem_powersetCard.1 h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm, hS_C_card]
  have hCb_term : (∑ e ∈ supp.filter (fun e ↦ ∀ v ∈ e, v ∉ C),
      if ∀ v ∈ e, π v ∈ A then G.lam e else 0) =
      ∑ i : ZMod p, i * (((spPart G C (some i)).map π.toEmbedding ∩ A).card : ZMod p) := by
    let V_Cb : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v ∉ C ∧ G.lam {v} ≠ 0
    have him : V_Cb.image (fun v ↦ ({v} : Finset (Fin n))) =
        supp.filter (fun e ↦ ∀ v ∈ e, v ∉ C) := by
      ext e
      simp only [Finset.mem_image, V_Cb, Finset.mem_filter, Finset.mem_univ, true_and, supp]
      constructor
      · rintro ⟨v, ⟨hvC, hlam⟩, rfl⟩
        exact ⟨hlam, fun w hw ↦ by rw [Finset.mem_singleton] at hw; exact hw ▸ hvC⟩
      · rintro ⟨hlam, heCb⟩
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hsp.2 e hlam heCb)
        exact ⟨v, ⟨heCb v (Finset.mem_singleton_self v), hlam⟩, rfl⟩
    rw [← him, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    have hV_ext : (∑ v ∈ V_Cb, if ∀ w ∈ ({v} : Finset (Fin n)), π w ∈ A then G.lam {v} else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v ∉ C),
          if π v ∈ A then G.lam {v} else 0 := by
      simp only [Finset.mem_singleton, forall_eq, V_Cb, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hvC : v ∉ C
      · by_cases hlam : G.lam {v} = 0 <;> simp [hvC, hlam]
      · simp [hvC]
    rw [hV_ext]
    have hbi : (Finset.univ.filter fun v : Fin n ↦ v ∉ C) =
        (Finset.univ : Finset (ZMod p)).biUnion (fun i ↦ spPart G C (some i)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, spPart]
      exact ⟨fun hv ↦ ⟨G.lam {v}, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
    rw [hbi, Finset.sum_biUnion (fun i _ j _ hij ↦ spPart_pairwise_disjoint G C (by simp [hij]))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : (∑ v ∈ spPart G C (some i), if π v ∈ A then G.lam {v} else 0) =
        ∑ v ∈ (spPart G C (some i)).filter (fun v ↦ π v ∈ A), i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [spPart, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hv.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    refine Finset.card_nbij' (fun v ↦ π v) (fun w ↦ π⁻¹ w) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      exact Finset.mem_inter.2 ⟨Finset.mem_map_of_mem _ hv.1, hv.2⟩
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply] at hw
      obtain ⟨⟨v, hv, rfl⟩, hwA⟩ := hw
      exact Finset.mem_filter.2 ⟨by simpa using hv, by simpa using hwA⟩
    · intro _ _; simp
    · intro _ _; simp
  exact congrArg₂ (· + ·) hC_term hCb_term

/-- **Theorem 16**: Let `p ≠ q` be primes, `r ∈ 𝔽_p`, and let `G` be an `𝔽_p`-labeled
`d`-hypergraph on `n` vertices that is symmetry purified with respect to a maximal fully
symmetric subset `C` of size `|C| > n / 2`. Then for any `k_p, k_q` satisfying `p ^ k_p > d` and
`q ^ k_q > n - |C|`, `s(G; r)` is periodic on `{0, ..., n}` with period `p ^ k_p * q ^ k_q`. -/
theorem theorem_16 {p q d n k_p k_q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (_hpq : p ≠ q) (G : LabeledHypergraph p (Fin n)) {C : Finset (Fin n)}
    (hsp : IsSymmetryPurified G C)
    (hmax : ∀ D : Finset (Fin n), G.IsFullySymmetric D → C ⊆ D → D = C)
    (hbig : n < 2 * C.card) (hG_bd : G.IsBounded d)
    (hkp : d < p ^ k_p) (hkq : n - C.card < q ^ k_q) (r : ZMod p) :
    HasPeriodOn n (fun m ↦
      (Expr.symClosure G r : Expr p q (Fin n)).eval (hammingInput n m)) (p ^ k_p * q ^ k_q) := by
  classical
  have hp_pos : 1 ≤ p ^ k_p := Nat.one_le_pow _ _ hp.out.pos
  have hq_pos : 1 ≤ q ^ k_q := Nat.one_le_pow _ _ hq.out.pos
  have hP_pos : 1 ≤ p ^ k_p * q ^ k_q := Nat.mul_pos hp_pos hq_pos
  obtain ⟨R, _, hcov, hinj⟩ :=
    subgroup_transversal (⊤ : Subgroup (Equiv.Perm (Fin n))) G.autGroup le_top
  have hcov' : ∀ π : Equiv.Perm (Fin n), ∃ τ ∈ R, τ⁻¹ * π ∈ G.autGroup :=
    fun π ↦ hcov π (Subgroup.mem_top π)
  obtain ⟨Φ, hΦ⟩ := perm_equiv_orderedPart hsp hmax hbig R hcov' hinj
  let l : Option (ZMod p) → ℕ := fun x ↦ (spPart G C x).card
  have hl_sum : ∑ x : Option (ZMod p), l x = n := by simpa using sum_card_spPart G C
  have hl_some_sum : ∑ i : ZMod p, l (some i) = n - C.card := by
    simpa [l] using sum_card_spPart_some G C
  let B : Finset (ZMod p → ℕ) := Fintype.piFinset fun i : ZMod p ↦ Finset.range (l (some i) + 1)
  have hB_mem : ∀ s : ZMod p → ℕ, s ∈ B ↔ ∀ i : ZMod p, s i ≤ l (some i) := by
    intro s
    simp only [B, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  let multCount : (ZMod p → ℕ) → ℕ → ZMod q := fun s m ↦
    ((Nat.choose m (∑ i : ZMod p, s i) * Nat.multinomial Finset.univ s *
      (Nat.choose (n - m) (∑ i : ZMod p, (l (some i) - s i)) *
        Nat.multinomial Finset.univ (fun i : ZMod p ↦ l (some i) - s i)) : ℕ) : ZMod q)
  have hmult_per : ∀ s ∈ B, HasPeriodOn n (multCount s) (q ^ k_q) := by
    intro s hs
    have hs_le := (hB_mem s).1 hs
    have hsum1 : ∑ i : ZMod p, s i < q ^ k_q := by
      have hle : ∑ i : ZMod p, s i ≤ ∑ i : ZMod p, l (some i) :=
        Finset.sum_le_sum fun i _ ↦ hs_le i
      omega
    have hsum2 : ∑ i : ZMod p, (l (some i) - s i) < q ^ k_q := by
      have hle : ∑ i : ZMod p, (l (some i) - s i) ≤ ∑ i : ZMod p, l (some i) :=
        Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _
      omega
    have h1 := lemma_15 (p := q) (N := n) s hsum1
    have h2 := (lemma_15 (p := q) (N := n) (fun i : ZMod p ↦ l (some i) - s i) hsum2).reverse
    simpa only [multCount, Nat.cast_mul] using h1.mul h2
  let K : ℕ := max k_p (n + 1)
  have hK_d : d < p ^ K :=
    lt_of_lt_of_le hkp (Nat.pow_le_pow_right hp.out.pos (le_max_left _ _))
  have hK_n : n - C.card < p ^ K := by
    have h1 : n - C.card < n + 1 := by omega
    have h2 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.out.two_le _
    have h4 : p ^ (n + 1) ≤ p ^ K := Nat.pow_le_pow_right hp.out.pos (le_max_right _ _)
    omega
  let evalFun : ℕ → (ZMod p → ℕ) → Prop := fun a s ↦
    (∑ j ∈ Finset.Icc 1 d, spCliqueCoeff G C j * ((Nat.choose a j : ℕ) : ZMod p)) +
      ∑ i : ZMod p, i * (s i : ZMod p) = r
  let condPrime : ℕ → (ZMod p → ℕ) → Prop := fun m s ↦ evalFun (m - ∑ i : ZMod p, s i) s
  let condStar : ℕ → (ZMod p → ℕ) → Prop := fun m s ↦ evalFun (m + p ^ K - ∑ i : ZMod p, s i) s
  have heval_repr : ∀ m ≤ n,
      (Expr.symClosure G r : Expr p q (Fin n)).eval (hammingInput n m) =
        ∑ s ∈ B, if condStar m s then multCount s m else 0 := by
    intro m hm
    let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < m
    have hAcard : A.card = m := prefixSet_card hm
    have hsym_sum :
        (Expr.symClosure G r : Expr p q (Fin n)).eval (hammingInput n m) =
          ∑ F : OrderedPart (Fin n) l,
            let s : ZMod p → ℕ := fun i ↦ (F.parts (some i) ∩ A).card
            if condPrime m s then (1 : ZMod q) else 0 := by
      rw [Expr.symClosure_eq_sum_transversal G r R hcov' hinj, Expr.eval_finset_sum]
      simp_rw [Expr.eval_single, one_mul, bVal_eq]
      rw [← Finset.sum_coe_sort R]
      refine Fintype.sum_equiv Φ _ _ fun τ ↦ ?_
      have htau_eval :
          (τ.1 • G).eval (hammingInput n m) =
            (∑ j ∈ Finset.Icc 1 d, spCliqueCoeff G C j *
              ((Nat.choose ((A ∩ (Φ τ).parts none).card) j : ℕ) : ZMod p)) +
              ∑ i : ZMod p, i * (((Φ τ).parts (some i) ∩ A).card : ZMod p) := by
        rw [eval_perm_sp_eq hsp hG_bd τ.1]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hΦ τ none, spPart, Finset.inter_comm]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hΦ τ (some i)]
      have hFU : Finset.univ.biUnion (Φ τ).parts = Finset.univ :=
        OrderedPart.biUnion_eq_univ (by simpa using hl_sum) (Φ τ)
      have hdisj : ∀ x ∈ (Finset.univ : Finset (Option (ZMod p))),
          ∀ y ∈ Finset.univ, x ≠ y →
            Disjoint ((Φ τ).parts x ∩ A) ((Φ τ).parts y ∩ A) :=
        fun x _ y _ hxy ↦ Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left
            ((Φ τ).pairwise_disjoint hxy))
      have hsumA : ∑ x : Option (ZMod p), ((Φ τ).parts x ∩ A).card = m := by
        rw [← Finset.card_biUnion hdisj, ← Finset.biUnion_inter, hFU, Finset.univ_inter, hAcard]
      have huniv : (Finset.univ : Finset (Option (ZMod p))) =
          insert none (Finset.univ.image Option.some) := by
        ext z; cases z <;> simp
      rw [huniv, Finset.sum_insert (by simp),
        Finset.sum_image (fun a _ b _ h ↦ Option.some_injective _ h)] at hsumA
      have hsc_eq : ((Φ τ).parts none ∩ A).card =
          m - ∑ i : ZMod p, ((Φ τ).parts (some i) ∩ A).card := by omega
      rw [Finset.inter_comm A ((Φ τ).parts none), hsc_eq] at htau_eval
      rw [htau_eval]
    rw [hsym_sum]
    have hgroup :
        (∑ F : OrderedPart (Fin n) l,
          let s : ZMod p → ℕ := fun i ↦ (F.parts (some i) ∩ A).card
          if condPrime m s then (1 : ZMod q) else 0) =
          ∑ s ∈ B, ∑ F ∈ Finset.univ.filter (fun F : OrderedPart (Fin n) l ↦
              (fun i ↦ (F.parts (some i) ∩ A).card) = s),
            if condPrime m s then (1 : ZMod q) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : OrderedPart (Fin n) l ↦
          fun i ↦ (F.parts (some i) ∩ A).card) (t := B) (s := Finset.univ) ?_]
      · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun F hF ↦ ?_
        have hFeq : (fun i ↦ (F.parts (some i) ∩ A).card) = s := (Finset.mem_filter.1 hF).2
        rw [hFeq]
      · intro F _
        rw [hB_mem]
        intro i
        exact (Finset.card_le_card Finset.inter_subset_left).trans_eq (F.card_eq (some i))
    rw [hgroup]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hc := card_orderedPart_inter_eq hm l hl_sum s ((hB_mem s).1 hs)
    have hfilt_eq : Finset.univ.filter (fun F : OrderedPart (Fin n) l ↦
          (fun i ↦ (F.parts (some i) ∩ A).card) = s) =
        Finset.univ.filter (fun F : OrderedPart (Fin n) l ↦
          ∀ i : ZMod p, (F.parts (some i) ∩ A).card = s i) := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    rw [hfilt_eq]
    have hsum_const : (∑ _F ∈ Finset.univ.filter (fun F : OrderedPart (Fin n) l ↦
          ∀ i : ZMod p, (F.parts (some i) ∩ A).card = s i),
          if condPrime m s then (1 : ZMod q) else 0) =
        if condPrime m s then multCount s m else 0 := by
      by_cases hcnd : condPrime m s
      · rw [ite_eq_left hcnd, ite_eq_left hcnd, Finset.sum_const, nsmul_eq_mul, mul_one]
        simpa [multCount, A] using congrArg (Nat.cast : ℕ → ZMod q) hc
      · simp [hcnd]
    rw [hsum_const]
    by_cases hm_ge : ∑ i : ZMod p, s i ≤ m
    · have hiff : condStar m s ↔ condPrime m s := by
        dsimp only [condStar, condPrime, evalFun]
        have heq_sub : m + p ^ K - ∑ i : ZMod p, s i = (m - ∑ i : ZMod p, s i) + p ^ K := by omega
        have hch : ∀ j ∈ Finset.Icc 1 d,
            ((Nat.choose (m + p ^ K - ∑ i : ZMod p, s i) j : ℕ) : ZMod p) =
              ((Nat.choose (m - ∑ i : ZMod p, s i) j : ℕ) : ZMod p) := by
          intro j hj
          have hj_le : j ≤ d := (Finset.mem_Icc.1 hj).2
          rw [heq_sub]
          exact choose_zmod_add_pow (lt_of_le_of_lt hj_le hK_d) _
        have hsum_eq : (∑ j ∈ Finset.Icc 1 d, spCliqueCoeff G C j *
              ((Nat.choose (m + p ^ K - ∑ i : ZMod p, s i) j : ℕ) : ZMod p)) =
            ∑ j ∈ Finset.Icc 1 d, spCliqueCoeff G C j *
              ((Nat.choose (m - ∑ i : ZMod p, s i) j : ℕ) : ZMod p) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hch j hj]
        rw [hsum_eq]
      simp [hiff]
    · have hch0 : Nat.choose m (∑ i : ZMod p, s i) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have hmc0 : multCount s m = 0 := by
        simp [multCount, hch0]
      simp [hmc0]
  have hcondStar_per : ∀ s ∈ B, ∀ m : ℕ, condStar (m + p ^ k_p) s ↔ condStar m s := by
    intro s hs m
    have hs_le := (hB_mem s).1 hs
    have hsum_le : ∑ i : ZMod p, s i < p ^ K := by
      have hle : ∑ i : ZMod p, s i ≤ ∑ i : ZMod p, l (some i) :=
        Finset.sum_le_sum fun i _ ↦ hs_le i
      omega
    have heq_sub : (m + p ^ k_p) + p ^ K - ∑ i : ZMod p, s i =
        (m + p ^ K - ∑ i : ZMod p, s i) + p ^ k_p := by omega
    dsimp only [condStar, evalFun]
    have hsum_eq : (∑ j ∈ Finset.Icc 1 d, spCliqueCoeff G C j *
          ((Nat.choose ((m + p ^ k_p) + p ^ K - ∑ i : ZMod p, s i) j : ℕ) : ZMod p)) =
        ∑ j ∈ Finset.Icc 1 d, spCliqueCoeff G C j *
          ((Nat.choose (m + p ^ K - ∑ i : ZMod p, s i) j : ℕ) : ZMod p) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ d := (Finset.mem_Icc.1 hj).2
      rw [heq_sub, choose_zmod_add_pow (lt_of_le_of_lt hj_le hkp)]
    rw [hsum_eq]
  have hterm_per : ∀ s ∈ B,
      HasPeriodOn n (fun m ↦ if condStar m s then multCount s m else 0) (p ^ k_p * q ^ k_q) := by
    intro s hs
    have hmul_per := (hmult_per s hs).mul_left hp_pos
    refine ⟨hP_pos, fun m hm ↦ ?_⟩
    have hcond_step : condStar (m + p ^ k_p * q ^ k_q) s ↔ condStar m s := by
      have hstep : ∀ Q : ℕ, condStar (m + p ^ k_p * Q) s ↔ condStar m s := by
        intro Q
        induction Q with
        | zero => simp
        | succ t ih =>
          rw [show m + p ^ k_p * (t + 1) = (m + p ^ k_p * t) + p ^ k_p by ring]
          exact (hcondStar_per s hs _).trans ih
      exact hstep (q ^ k_q)
    dsimp only
    simp only [hcond_step, hmul_per.2 m hm]
  have hsum_per : HasPeriodOn n (fun m ↦ ∑ s ∈ B, if condStar m s then multCount s m else 0)
      (p ^ k_p * q ^ k_q) :=
    HasPeriodOn.finset_sum B (fun s m ↦ if condStar m s then multCount s m else 0) hP_pos hterm_per
  exact HasPeriodOn.congr (fun m hm ↦ (heval_repr m hm).symm) hsum_per

private theorem isSymmetryPurified_isBounded_max {p d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : LabeledHypergraph p V} {C : Finset V}
    (hG_sp : IsSymmetryPurified G C) (_hG_bd : G.IsBounded d) (hbig : Fintype.card V < 2 * C.card) :
    ∃ C' : Finset V,
      C ⊆ C' ∧
      G.IsFullySymmetric C' ∧
      (∀ D : Finset V, G.IsFullySymmetric D → C' ⊆ D → D = C') ∧
      IsSymmetryPurified G C' ∧
      Fintype.card V < 2 * C'.card ∧
      Fintype.card V - C'.card ≤ Fintype.card V - C.card := by
  classical
  let fsSets : Finset (Finset V) :=
    Finset.univ.filter fun D : Finset V ↦ C ⊆ D ∧ G.IsFullySymmetric D
  have hfs_ne : fsSets.Nonempty :=
    ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subset.rfl, hG_sp.1.1⟩⟩
  obtain ⟨C', hC'_mem, hC'_max⟩ := Finset.exists_max_image fsSets Finset.card hfs_ne
  obtain ⟨_, hCC', hC'_fs⟩ := Finset.mem_filter.1 hC'_mem
  have hmax : ∀ D : Finset V, G.IsFullySymmetric D → C' ⊆ D → D = C' := fun D hD hsub ↦ by
    have hDmem : D ∈ fsSets := Finset.mem_filter.2 ⟨Finset.mem_univ _, hCC'.trans hsub, hD⟩
    exact (Finset.eq_of_subset_of_card_le hsub (hC'_max D hDmem)).symm
  have hsp' : IsSymmetryPurified G C' := by
    refine ⟨⟨hC'_fs, fun e he ↦ ?_⟩, fun e he heCb' ↦ ?_⟩
    · rcases hG_sp.1.2 e he with heC | heCb
      · exact Or.inl (heC.trans hCC')
      · have hcard1 := hG_sp.2 e he heCb
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard1
        by_cases hvC' : v ∈ C'
        · exact Or.inl (Finset.singleton_subset_iff.2 hvC')
        · exact Or.inr fun w hw ↦ by simp only [Finset.mem_singleton] at hw; rwa [hw]
    · exact hG_sp.2 e he (fun v hv hvC ↦ heCb' v hv (hCC' hvC))
  have hle : C.card ≤ C'.card := Finset.card_le_card hCC'
  exact ⟨C', hCC', hC'_fs, hmax, hsp', by omega, by omega⟩

/-- Corollary of Theorem 16 without explicitly requiring maximality of `C`: passes to a maximal
fully symmetric superset `C' ⊇ C`, which preserves `IsSymmetryPurified` and can only decrease
`n - |C|`. -/
theorem theorem_16_of_isSymmetryPurified {p q d n k_p k_q : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (G : LabeledHypergraph p (Fin n)) {C : Finset (Fin n)}
    (hsp : IsSymmetryPurified G C) (hbig : n < 2 * C.card) (hG_bd : G.IsBounded d)
    (hkp : d < p ^ k_p) (hkq : n - C.card < q ^ k_q) (r : ZMod p) :
    HasPeriodOn n (fun m ↦
      (Expr.symClosure G r : Expr p q (Fin n)).eval (hammingInput n m)) (p ^ k_p * q ^ k_q) := by
  obtain ⟨C', _, _, hmax', hsp', hbig', hle'⟩ :=
    isSymmetryPurified_isBounded_max hsp hG_bd (by simpa using hbig)
  have hkq' : n - C'.card < q ^ k_q := lt_of_le_of_lt (by simpa using hle') hkq
  exact theorem_16 hpq G hsp' hmax' (by simpa using hbig') hG_bd hkp hkq' r

end Theorem16

section PseudoCliquePeriodicity

/-- Evaluation of a `D`-bounded pseudo-clique on `hammingInput n m` (`m ≤ n`) is an
`𝔽_p`-linear combination of binomial coefficients `(m choose j)` for `1 ≤ j ≤ D`, hence has
period `p ^ K` whenever `D < p ^ K`. -/
theorem pseudoClique_hasPeriodOn {p D n K : ℕ} [hp : Fact p.Prime]
    (H : LabeledHypergraph p (Fin n)) (hH_pc : H.IsPseudoClique) (hH_bd : H.IsBounded D)
    (hK : D < p ^ K) (c : ZMod p) :
    HasPeriodOn n (fun m ↦ H.eval (hammingInput n m) + c) (p ^ K) := by
  classical
  have hsp : IsSymmetryPurified H Finset.univ :=
    ⟨⟨(LabeledHypergraph.isPseudoClique_iff_isFullySymmetric_univ H).1 hH_pc,
      fun e _ ↦ Or.inl (Finset.subset_univ e)⟩, fun e he hnot ↦ by
        exfalso
        have hemp : e = ∅ :=
          Finset.eq_empty_of_forall_notMem fun v hv ↦ hnot v hv (Finset.mem_univ v)
        subst hemp; exact he H.lam_empty⟩
  have hrepr : ∀ m ≤ n, H.eval (hammingInput n m) + c =
      (∑ j ∈ Finset.Icc 1 D, spCliqueCoeff H Finset.univ j * ((Nat.choose m j : ℕ) : ZMod p)) +
        c := by
    intro m hm
    have hev := eval_perm_sp_eq (m := m) hsp hH_bd (1 : Equiv.Perm (Fin n))
    rw [one_smul] at hev; rw [hev]; congr 1
    have h1 : ((Finset.univ : Finset (Fin n)).map (1 : Equiv.Perm (Fin n)).toEmbedding ∩
        Finset.univ.filter fun v : Fin n ↦ v.1 < m).card = m := by
      have hm1 : (Finset.univ : Finset (Fin n)).map (1 : Equiv.Perm (Fin n)).toEmbedding =
          Finset.univ := by ext v; simp
      rw [hm1, Finset.univ_inter]; exact prefixSet_card hm
    have h2 : ∑ i : ZMod p,
        i * (((spPart H Finset.univ (some i)).map (1 : Equiv.Perm (Fin n)).toEmbedding ∩
          Finset.univ.filter (fun v : Fin n ↦ v.1 < m)).card : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hemp : spPart H Finset.univ (some i) = ∅ := by ext v; simp [spPart]
      simp [hemp]
    rw [h1, h2, add_zero]
  have hP_pos : 1 ≤ p ^ K := Nat.one_le_pow _ _ hp.out.pos
  have hsum_per : HasPeriodOn n (fun m ↦
      (∑ j ∈ Finset.Icc 1 D, spCliqueCoeff H Finset.univ j *
        ((Nat.choose m j : ℕ) : ZMod p)) + c) (p ^ K) := by
    refine HasPeriodOn.add ?_ (HasPeriodOn.const n c hP_pos)
    refine HasPeriodOn.finset_sum (Finset.Icc 1 D) _ hP_pos fun j hj ↦ ?_
    exact (HasPeriodOn.const n (spCliqueCoeff H Finset.univ j) hP_pos).mul
      (choose_zmod_hasPeriodOn (lt_of_le_of_lt (Finset.mem_Icc.1 hj).2 hK))
  exact HasPeriodOn.congr (fun m hm ↦ (hrepr m hm).symm) hsum_per

end PseudoCliquePeriodicity

end Papers.lipics_stacs_2025_58
