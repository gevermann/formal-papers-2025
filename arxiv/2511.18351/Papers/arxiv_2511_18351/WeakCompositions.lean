module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Voalaza Mahavily Romuald Aubert, Benjamin
   Randrianirina, "Explicit Formulas and Combinatorial Interpretation of Triangular Arrays",
   arXiv:2511.18351, https://arxiv.org/abs/2511.18351. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18351.Defs
public import Papers.arxiv_2511_18351.LatticePaths
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Weak Compositions, Weighted-Set Isomorphism, and General GKP Formulas

Formalization of Section 2 (`Lemma \ref{abc}` through `Theorem \ref{theocontr2}`, lines 511--617)
of Aubert and Randrianirina, *Explicit Formulas and Combinatorial Interpretation of Triangular
Arrays* (`arXiv:2511.18351`), using the canonical `Combinatorics.weakCompositions` carrier.
-/

public section

namespace Papers.arxiv_2511_18351

open Finset

/-! ### 1. Bijections with Canonical Weak Compositions (`Lemma \ref{abc}`) -/

section WeakCompositionBijections

private theorem sum_range_getD_eq_sum (l : List ℕ) :
    ∑ j ∈ Finset.range l.length, l.getD j 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm, ← ih]
    simp

private theorem increasingSeqComplement_range_aux {k n : ℕ} (hk : k ≤ n) (σ : IncreasingSeq k n) :
    Finset.image (increasingSeqComplement hk σ).1 Finset.univ =
      (Finset.image σ.1 Finset.univ)ᶜ := by
  have hmem : (Finset.image σ.1 Finset.univ)ᶜ ∈
      Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ σ.2.injective,
        Finset.card_fin]⟩
  have h : increasingSeqEquivPowersetCard (n - k) n (increasingSeqComplement hk σ) =
      ⟨(Finset.image σ.1 Finset.univ)ᶜ, hmem⟩ :=
    (increasingSeqEquivPowersetCard (n - k) n).apply_symm_apply ⟨_, hmem⟩
  exact (coe_increasingSeqEquivPowersetCard_apply (n - k) n _).symm.trans (congrArg Subtype.val h)

private theorem strictMono_fin_sub_le {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {a b : Fin m} (hab : a ≤ b) : (f a).1 + (b.1 - a.1) ≤ (f b).1 := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; change a ≤ b at hab
  have hd : ∀ d (had : a + d < m), (f ⟨a, ha⟩).1 + d ≤ (f ⟨a + d, had⟩).1 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro had
      have hlt : (f ⟨a + d, Nat.lt_of_succ_lt had⟩).1 < (f ⟨a + (d + 1), had⟩).1 :=
        Fin.lt_def.mp (hf (Fin.lt_def.mpr (Nat.lt_succ_self (a + d))))
      have hle := ih (Nat.lt_of_succ_lt had); omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa [Nat.add_sub_cancel_left] using hd d hb

private theorem strictMono_fin_le_val_aux {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (i : Fin m) : i.1 ≤ (f i).1 := by
  have h := strictMono_fin_sub_le hf (a := ⟨0, Nat.zero_lt_of_lt i.2⟩) (b := i) (Nat.zero_le _)
  dsimp only at h; omega

private theorem increasingSeq_compl_sub_le {k n : ℕ} (hk : k ≤ n)
    (p : IncreasingSeq (n - k) n) (l : Fin (n - k)) : (p.1 l).1 - l.1 ≤ k := by
  have hl : l.1 < n - k := l.2
  have hdiff := strictMono_fin_sub_le p.2 (a := l) (b := ⟨n - k - 1, by omega⟩)
    (Fin.le_def.mpr (by dsimp only; omega))
  dsimp only at hdiff
  have hbound : (p.1 ⟨n - k - 1, by omega⟩).1 ≤ n - 1 := Nat.le_sub_one_of_lt (p.1 _).2
  omega

private theorem card_filter_lt_val_fin_aux {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun r : Fin k ↦ r.1 < i.1).card = i.1 := by
  conv_rhs => rw [← Finset.card_range i.1]
  exact Finset.card_bij (fun (r : Fin k) _ ↦ r.1)
    (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_trans (Finset.mem_range.mp hr) i.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)

private theorem card_image_filter_val_lt {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (x : Fin n) :
    ((Finset.image f Finset.univ).filter fun y : Fin n ↦ y.1 < x.1).card =
      (Finset.univ.filter fun r : Fin m ↦ f r < x).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  rfl

private theorem card_image_lt_add_compl_lt {a b n : ℕ} (f : IncreasingSeq a n)
    (g : IncreasingSeq b n)
    (hcompl : Finset.image g.1 Finset.univ = (Finset.image f.1 Finset.univ)ᶜ) (x : Fin n) :
    (Finset.univ.filter fun r : Fin a ↦ f.1 r < x).card +
      (Finset.univ.filter fun l : Fin b ↦ g.1 l < x).card = x.1 := by
  let S := Finset.image f.1 Finset.univ
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun y : Fin n ↦ y.1 < x.1) (p := fun y : Fin n ↦ y ∈ S)
  have h1 :
      ((Finset.univ.filter fun y : Fin n ↦ y.1 < x.1).filter fun y ↦ y ∈ S).card =
        (Finset.univ.filter fun r : Fin a ↦ f.1 r < x).card := by
    have heq : ((Finset.univ.filter fun y : Fin n ↦ y.1 < x.1).filter fun y ↦ y ∈ S) =
        S.filter fun y : Fin n ↦ y.1 < x.1 := by ext y; simp [and_comm]
    rw [heq, card_image_filter_val_lt f.2 x]
  have h2 :
      ((Finset.univ.filter fun y : Fin n ↦ y.1 < x.1).filter fun y ↦ y ∉ S).card =
        (Finset.univ.filter fun l : Fin b ↦ g.1 l < x).card := by
    have heq : ((Finset.univ.filter fun y : Fin n ↦ y.1 < x.1).filter fun y ↦ y ∉ S) =
        Sᶜ.filter fun y : Fin n ↦ y.1 < x.1 := by ext y; simp [and_comm]
    rw [heq, ← hcompl, card_image_filter_val_lt g.2 x]
  rw [card_filter_lt_val_fin_aux, h1, h2] at hpart
  exact hpart

private theorem card_filter_strictMono_lt {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (i : Fin m) : (Finset.univ.filter fun r : Fin m ↦ f r < f i).card = i.1 := by
  have heq : (Finset.univ.filter fun r : Fin m ↦ f r < f i) =
      Finset.univ.filter fun r : Fin m ↦ r.1 < i.1 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf.lt_iff_lt
  rw [heq, card_filter_lt_val_fin_aux]

private theorem weakCompToSeq_injective {k n : ℕ} :
    Function.Injective fun c : ↥(Combinatorics.weakCompositions (k + 1) (n - k)) ↦
      fun i : Fin k ↦ i.1 + ∑ j ∈ Finset.range (i.1 + 1), c.1.getD j 0 := by
  intro c₁ c₂ h
  obtain ⟨hlen₁, hsum₁⟩ := Combinatorics.mem_weakCompositions_iff.mp c₁.2
  obtain ⟨hlen₂, hsum₂⟩ := Combinatorics.mem_weakCompositions_iff.mp c₂.2
  have hprefix : ∀ m (hm : m ≤ k),
      ∑ j ∈ Finset.range (m + 1), c₁.1.getD j 0 = ∑ j ∈ Finset.range (m + 1), c₂.1.getD j 0 := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hs1 := sum_range_getD_eq_sum c₁.1
      have hs2 := sum_range_getD_eq_sum c₂.1
      rw [hlen₁, hsum₁] at hs1
      rw [hlen₂, hsum₂] at hs2
      omega
    · have hi := congrFun h ⟨m, hlt⟩; dsimp only at hi; omega
  refine Subtype.ext (List.ext_getElem (by omega) fun i hi _ ↦ ?_)
  have hi' : i < k + 1 := by omega
  have hget : c₁.1.getD i 0 = c₂.1.getD i 0 := by
    cases i with
    | zero => simpa using hprefix 0 (Nat.zero_le k)
    | succ i =>
      have h1 := hprefix (i + 1) (Nat.lt_succ_iff.mp hi')
      have h0 := hprefix i (Nat.le_of_lt (Nat.lt_succ_iff.mp hi'))
      rw [Finset.sum_range_succ (fun j ↦ c₁.1.getD j 0),
        Finset.sum_range_succ (fun j ↦ c₂.1.getD j 0), h0] at h1
      omega
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega : i < c₂.1.length)] at hget

private theorem weakComp_compl_cancel {k n : ℕ} (hk : k ≤ n) (p : IncreasingSeq (n - k) n) :
    (fun i : Fin k ↦
        i.1 + ∑ j ∈ Finset.range (i.1 + 1),
          (List.ofFn fun r : Fin (k + 1) ↦
            (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = r.1).card).getD j 0) =
      fun i : Fin k ↦ (((increasingSeqComplement hk).symm p).1 i).1 := by
  set σ := (increasingSeqComplement hk).symm p
  have hp_compl : increasingSeqComplement hk σ = p :=
    (increasingSeqComplement hk).apply_symm_apply p
  have hT : Finset.image p.1 Finset.univ = (Finset.image σ.1 Finset.univ)ᶜ := by
    rw [← hp_compl, increasingSeqComplement_range_aux hk σ]
  funext i
  have hsum_getD :
      ∑ j ∈ Finset.range (i.1 + 1),
        (List.ofFn fun r : Fin (k + 1) ↦
          (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = r.1).card).getD j 0 =
        ∑ j ∈ Finset.range (i.1 + 1),
          (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = j).card := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < k + 1 := by have := Finset.mem_range.mp hj; omega
    rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_ofFn]
  have hsum_filter :
      (∑ j ∈ Finset.range (i.1 + 1),
        (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = j).card) =
        (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 ≤ i.1).card := by
    have hsplit :
        (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 ≤ i.1) =
          (Finset.range (i.1 + 1)).biUnion
            fun j ↦ Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = j := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      exact ⟨fun hle ↦ ⟨(p.1 l).1 - l.1, Nat.lt_succ_of_le hle, rfl⟩,
        fun ⟨j, hj, heq⟩ ↦ by rw [heq]; exact Nat.lt_succ_iff.mp hj⟩
    rw [hsplit, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne s h1 h2 l hl
    exact absurd ((Finset.mem_filter.mp (h1 hl)).2.symm.trans (Finset.mem_filter.mp (h2 hl)).2) hne
  have hiff : ∀ l : Fin (n - k), (p.1 l).1 - l.1 ≤ i.1 ↔ (p.1 l).1 < (σ.1 i).1 := by
    intro l
    have hsum := card_image_lt_add_compl_lt σ p hT (p.1 l)
    rw [card_filter_strictMono_lt p.2 l] at hsum
    have hne : p.1 l ≠ σ.1 i := by
      intro heq
      have h1 : p.1 l ∈ (Finset.image σ.1 Finset.univ)ᶜ := by
        rw [← hT]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
      have h2 : p.1 l ∈ Finset.image σ.1 Finset.univ := by
        rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (Finset.mem_compl.mp h1) h2
    constructor
    · intro hle; by_contra hnot
      have hgt : σ.1 i < p.1 l := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
      have hsub : (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ i.1) ⊆
          Finset.univ.filter fun r : Fin k ↦ σ.1 r < p.1 l := fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (σ.2.monotone (Finset.mem_filter.mp hr).2) hgt⟩
      have hcard_le := Finset.card_le_card hsub
      have hi_lt := i.2
      have hcard_i : (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ i.1).card = i.1 + 1 := by
        conv_rhs => rw [← Finset.card_range (i.1 + 1)]
        refine Finset.card_bij (fun (r : Fin k) _ ↦ r.1)
          (fun _ hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ by
            have hr' : r < i.1 + 1 := Finset.mem_range.mp hr
            exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              rfl⟩)
      omega
    · intro hlt
      have hsub : (Finset.univ.filter fun r : Fin k ↦ σ.1 r < p.1 l) ⊆
          Finset.univ.filter fun r : Fin k ↦ r.1 < i.1 := fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mp (σ.2.lt_iff_lt.mp (lt_trans (Finset.mem_filter.mp hr).2 hlt))⟩
      have hcard_le := Finset.card_le_card hsub
      rw [card_filter_lt_val_fin_aux] at hcard_le
      omega
  have hcount_lt :
      (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 < (σ.1 i).1).card = (σ.1 i).1 - i.1 := by
    have hsum := card_image_lt_add_compl_lt σ p hT (σ.1 i)
    rw [card_filter_strictMono_lt σ.2 i] at hsum
    have heq : (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 < (σ.1 i).1) =
        Finset.univ.filter fun l : Fin (n - k) ↦ p.1 l < σ.1 i := rfl
    rw [heq]; omega
  rw [hsum_getD, hsum_filter]
  have hfilter_eq :
      (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 ≤ i.1) =
        Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 < (σ.1 i).1 := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff l]
  rw [hfilter_eq, hcount_lt]
  have hle : i.1 ≤ (σ.1 i).1 := strictMono_fin_le_val_aux σ.2 i
  omega

private def weakCompToIncreasingSeq {k n : ℕ} (hk : k ≤ n)
    (c : ↥(Combinatorics.weakCompositions (k + 1) (n - k))) : IncreasingSeq k n :=
  ⟨fun i ↦ ⟨i.1 + ∑ j ∈ Finset.range (i.1 + 1), c.1.getD j 0, by
    obtain ⟨hlen, hsum⟩ := Combinatorics.mem_weakCompositions_iff.mp c.2
    have hle : ∑ j ∈ Finset.range (i.1 + 1), c.1.getD j 0 ≤
        ∑ j ∈ Finset.range c.1.length, c.1.getD j 0 :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [sum_range_getD_eq_sum, hsum] at hle; omega⟩,
    fun a b hab ↦ Fin.lt_def.mpr (by
      have hle : ∑ j ∈ Finset.range (a.1 + 1), c.1.getD j 0 ≤
          ∑ j ∈ Finset.range (b.1 + 1), c.1.getD j 0 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt hab)))
      have hab' : a.1 < b.1 := hab; dsimp only; omega)⟩

/-- Bijection between `Combinatorics.weakCompositions (k + 1) (n - k)` and `IncreasingSeq k n`
sending `c` to `i ↦ i + ∑_{j ≤ i} c_j` in 0-based coordinates (`Lemma \ref{abc}`(a)). -/
def weakCompEquivIncreasingSeq {k n : ℕ} (hk : k ≤ n) :
    ↥(Combinatorics.weakCompositions (k + 1) (n - k)) ≃ IncreasingSeq k n where
  toFun := weakCompToIncreasingSeq hk
  invFun σ :=
    let p := increasingSeqComplement hk σ
    ⟨List.ofFn fun i : Fin (k + 1) ↦
        (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = i.1).card, by
      rw [Combinatorics.mem_weakCompositions_iff]
      refine ⟨List.length_ofFn, ?_⟩
      rw [List.sum_ofFn]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin (n - k)))) (t := (Finset.univ : Finset (Fin (k + 1))))
        (f := fun l : Fin (n - k) ↦
          (⟨(p.1 l).1 - l.1, Nat.lt_succ_of_le (increasingSeq_compl_sub_le hk p l)⟩ : Fin (k + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hfib
      calc
        _ = ∑ b : Fin (k + 1), #{a : Fin (n - k) | (⟨(p.1 a).1 - a.1,
              Nat.lt_succ_of_le (increasingSeq_compl_sub_le hk p a)⟩ : Fin (k + 1)) = b} :=
            Finset.sum_congr rfl fun i _ ↦
              congrArg Finset.card (Finset.ext fun l ↦ by simp [Fin.ext_iff])
        _ = n - k := hfib.symm⟩
  left_inv c := by
    apply weakCompToSeq_injective
    have h := weakComp_compl_cancel hk (increasingSeqComplement hk (weakCompToIncreasingSeq hk c))
    rw [Equiv.symm_apply_apply] at h; exact h
  right_inv σ := by
    ext i
    have h := congrFun (weakComp_compl_cancel hk (increasingSeqComplement hk σ)) i
    rw [Equiv.symm_apply_apply] at h; exact h

@[simp]
theorem weakCompEquivIncreasingSeq_apply {k n : ℕ} (hk : k ≤ n)
    (c : ↥(Combinatorics.weakCompositions (k + 1) (n - k))) (i : Fin k) :
    ((weakCompEquivIncreasingSeq hk c).1 i).1 =
      i.1 + ∑ j ∈ Finset.range (i.1 + 1), c.1.getD j 0 := by
  rfl

/-- Bijection between `IncreasingSeq (n - k) n` and
`Combinatorics.weakCompositions (k + 1) (n - k)` (`Lemma \ref{abc}`(b)). -/
def increasingSeqEquivWeakComp {k n : ℕ} (hk : k ≤ n) :
    IncreasingSeq (n - k) n ≃ ↥(Combinatorics.weakCompositions (k + 1) (n - k)) where
  toFun p := (weakCompEquivIncreasingSeq hk).symm ((increasingSeqComplement hk).symm p)
  invFun c := increasingSeqComplement hk (weakCompEquivIncreasingSeq hk c)
  left_inv _ := by simp
  right_inv _ := by simp

theorem increasingSeqEquivWeakComp_apply {k n : ℕ} (hk : k ≤ n)
    (p : IncreasingSeq (n - k) n) (i : Fin (k + 1)) :
    (increasingSeqEquivWeakComp hk p).1.getD i.1 0 =
      (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = i.1).card := by
  change (List.ofFn fun r : Fin (k + 1) ↦
    (Finset.univ.filter fun l : Fin (n - k) ↦
      ((increasingSeqComplement hk ((increasingSeqComplement hk).symm p)).1 l).1 - l.1 =
        r.1).card).getD i.1 0 = _
  rw [Equiv.apply_symm_apply, List.getD_eq_getElem _ _ (by simpa using i.2), List.getElem_ofFn]

theorem weakCompEquivIncreasingSeq_increasingSeqEquivWeakComp {k n : ℕ} (hk : k ≤ n)
    (p : IncreasingSeq (n - k) n) :
    weakCompEquivIncreasingSeq hk (increasingSeqEquivWeakComp hk p) =
      (increasingSeqComplement hk).symm p := by
  simp [increasingSeqEquivWeakComp]

/-- Weighted-set isomorphism between `IncreasingSeq (n - k) n` and
`Combinatorics.weakCompositions (k + 1) (n - k)` (`Lemma \ref{abc}`). -/
theorem abc {R : Type*} [CommSemiring R] (a₀ a₁ : R) {k n : ℕ} (hk : k ≤ n)
    (p : IncreasingSeq (n - k) n) :
    ∏ l : Fin (n - k), (a₀ + (((p.1 l).1 - l.1 : ℕ) : R) * a₁) =
      ∏ i : Fin (k + 1),
        (a₀ + (i.1 : R) * a₁) ^ ((increasingSeqEquivWeakComp hk p).1.getD i.1 0) := by
  let g : Fin (n - k) → Fin (k + 1) :=
    fun l ↦ ⟨(p.1 l).1 - l.1, Nat.lt_succ_of_le (increasingSeq_compl_sub_le hk p l)⟩
  let f : Fin (k + 1) → R := fun i ↦ a₀ + (i.1 : R) * a₁
  have hfib := Finset.prod_fiberwise' (Finset.univ : Finset (Fin (n - k))) g f
  change (∏ l : Fin (n - k), f (g l)) = _
  rw [← hfib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcard : (Finset.univ.filter fun l : Fin (n - k) ↦ g l = i).card =
      (increasingSeqEquivWeakComp hk p).1.getD i.1 0 := by
    rw [increasingSeqEquivWeakComp_apply]
    exact congrArg Finset.card (Finset.ext fun l ↦ by simp [g, Fin.ext_iff])
  rw [Finset.prod_const, hcard]

end WeakCompositionBijections

/-! ### 2. Weak-Composition and GKP Formulas (`Theorem \ref{theocontr}`--`\ref{theocontr2}`) -/

section GeneralGKPFormulas

/-- Weak-composition formula when `a_{n,k} = a₁ k + a₀` and `b_{n,k} = b₂ n + b₁ k + b₀`
(`Theorem \ref{theocontr}`). -/
theorem theocontr {R : Type*} [CommSemiring R] {a₁ a₀ b₂ b₁ b₀ : R} {T : ℕ → ℕ → R}
    (hT : IsTriangularRec (gkpCoeff 0 a₁ a₀) (gkpCoeff b₂ b₁ b₀) T) {n k : ℕ} (hk : k ≤ n) :
    T n k =
      ∑ c ∈ Combinatorics.weakCompositions (k + 1) (n - k),
        (∏ i : Fin (k + 1), (a₀ + (i.1 : R) * a₁) ^ (c.getD i.1 0)) *
          (∏ i : Fin k,
            (b₀ + (b₁ + b₂) * (i.1 + 1 : R) +
              b₂ * ∑ j ∈ Finset.range (i.1 + 1), (c.getD j 0 : R))) := by
  rw [princitheo hT hk, ← Finset.sum_coe_sort (Combinatorics.weakCompositions (k + 1) (n - k))]
  refine Fintype.sum_equiv (weakCompEquivIncreasingSeq hk).symm _ _ fun σ ↦ ?_
  set c := (weakCompEquivIncreasingSeq hk).symm σ
  have hσ : σ = weakCompEquivIncreasingSeq hk c :=
    ((weakCompEquivIncreasingSeq hk).apply_symm_apply σ).symm
  have hp : increasingSeqEquivWeakComp hk (increasingSeqComplement hk σ) = c := by
    simp [c, increasingSeqEquivWeakComp]
  congr 1
  · rw [← hp, ← abc a₀ a₁ hk]
    exact Finset.prod_congr rfl fun l _ ↦ by simp [gkpCoeff_apply, add_comm, mul_comm]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hval : (σ.1 i).1 = i.1 + ∑ j ∈ Finset.range (i.1 + 1), c.1.getD j 0 := by
      rw [hσ]; exact weakCompEquivIncreasingSeq_apply hk c i
    simp only [gkpCoeff_apply, hval, Nat.cast_add, Nat.cast_sum, Nat.cast_one]; ring

/-- Unconditional form of `theocontr` for all `n, k : ℕ` (vanishing when `n < k`). -/
theorem theocontr_all {R : Type*} [CommSemiring R] {a₁ a₀ b₂ b₁ b₀ : R} {T : ℕ → ℕ → R}
    (hT : IsTriangularRec (gkpCoeff 0 a₁ a₀) (gkpCoeff b₂ b₁ b₀) T) (n k : ℕ) :
    T n k =
      ∑ c ∈ (Combinatorics.weakCompositions (k + 1) (n - k)).filter (fun c ↦ c.sum + k = n),
        (∏ i : Fin (k + 1), (a₀ + (i.1 : R) * a₁) ^ (c.getD i.1 0)) *
          (∏ i : Fin k,
            (b₀ + (b₁ + b₂) * (i.1 + 1 : R) +
              b₂ * ∑ j ∈ Finset.range (i.1 + 1), (c.getD j 0 : R))) := by
  rcases Nat.lt_or_ge n k with hlt | hk
  · rw [hT.1.2 n k hlt, Finset.filter_false_of_mem (fun c hc ↦ by
      have hsum := (Combinatorics.mem_weakCompositions_iff.mp hc).2; omega), Finset.sum_empty]
  · rw [Finset.filter_true_of_mem (fun c hc ↦ by
      have hsum := (Combinatorics.mem_weakCompositions_iff.mp hc).2; omega)]
    exact theocontr hT hk

/-- Recurrence `\eqref{2.4}` for the $r$-th order Eulerian numbers $T^{(r)}(n, k)$. -/
theorem eulerianOrder_succ_succ {R : Type*} [Ring R] (r : R) (n k : ℕ) :
    eulerianOrder r (n + 1) (k + 1) =
      (((k + 1 : ℕ) : R) + 1) * eulerianOrder r n (k + 1) +
        (r * ((n + 1 : ℕ) : R) - ((k + 1 : ℕ) : R) + (1 - r)) * eulerianOrder r n k := by
  simp [eulerianOrder_apply, gkpArray_apply, triangularArray_succ_succ, gkpCoeff_apply,
    sub_eq_add_neg, add_assoc]

/-- Explicit weak-composition formula for $r$-th order Eulerian numbers $T^{(r)}(n, k)$. -/
theorem eulerianOrder_eq_sum {R : Type*} [CommRing R] (r : R) {n k : ℕ} (hk : k ≤ n) :
    eulerianOrder r n k =
      ∑ c ∈ Combinatorics.weakCompositions (k + 1) (n - k),
        (∏ i : Fin k, (1 + ((i.1 + 1 : ℕ) : R)) ^ (c.getD (i.1 + 1) 0)) *
          (∏ i : Fin k,
            ((r - 1) * (i.1 : R) + r * ∑ j ∈ Finset.range (i.1 + 1), (c.getD j 0 : R))) := by
  rw [eulerianOrder_def, theocontr (gkpArray_isTriangularRec 0 1 1 r (-1) (1 - r)) hk]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  · rw [Fin.prod_univ_succ]; simp [add_comm]
  · exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Recurrence for the $r$-Whitney--Eulerian numbers $A_{m,r}(n, k)$. -/
theorem rWhitneyEulerian_succ_succ {R : Type*} [Ring R] (m r : R) (n k : ℕ) :
    rWhitneyEulerian m r (n + 1) (k + 1) =
      (m * ((k + 1 : ℕ) : R) + r) * rWhitneyEulerian m r n (k + 1) +
        (m * ((n + 1 : ℕ) : R) - m * ((k + 1 : ℕ) : R) + (m - r)) * rWhitneyEulerian m r n k := by
  simp [rWhitneyEulerian_apply, gkpArray_apply, triangularArray_succ_succ, gkpCoeff_apply,
    sub_eq_add_neg, neg_mul]

/-- Explicit weak-composition formula for $r$-Whitney--Eulerian numbers $A_{m,r}(n, k)$. -/
theorem rWhitneyEulerian_eq_sum {R : Type*} [CommRing R] (m r : R) {n k : ℕ} (hk : k ≤ n) :
    rWhitneyEulerian m r n k =
      ∑ c ∈ Combinatorics.weakCompositions (k + 1) (n - k),
        (r ^ (c.getD 0 0) * ∏ i : Fin k, (r + m * ((i.1 + 1 : ℕ) : R)) ^ (c.getD (i.1 + 1) 0)) *
          (∏ i : Fin k, (m - r + m * ∑ j ∈ Finset.range (i.1 + 1), (c.getD j 0 : R))) := by
  rw [rWhitneyEulerian_def, theocontr (gkpArray_isTriangularRec 0 m r m (-m) (m - r)) hk]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  · rw [Fin.prod_univ_succ]; simp [mul_comm _ m]
  · exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- General explicit formula for arbitrary six-parameter GKP triangular recurrences
(`Theorem \ref{theocontr2}`). -/
theorem theocontr2 {R : Type*} [CommRing R] {a₂ a₁ a₀ b₂ b₁ b₀ : R} {T : ℕ → ℕ → R}
    (hT : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff b₂ b₁ b₀) T) {n k : ℕ} (hk : k ≤ n) :
    T n k =
      ∑ p : IncreasingSeq (n - k) n,
        (∏ i : Fin (n - k), ((a₂ + a₁) * ((p.1 i).1 + 1 : R) - a₁ * (i.1 + 1 : R) + a₀)) *
          (∏ i : Fin k,
            (b₀ + (b₁ + b₂) * (i.1 + 1 : R) +
              b₂ * ∑ j ∈ Finset.range (i.1 + 1),
                ((Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = j).card : R))) := by
  rw [princitheo hT hk]
  refine Fintype.sum_equiv (increasingSeqComplement hk) _ _ fun σ ↦ ?_
  set p := increasingSeqComplement hk σ
  have hp : σ = (increasingSeqComplement hk).symm p :=
    ((increasingSeqComplement hk).symm_apply_apply σ).symm
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : i.1 ≤ (p.1 i).1 := strictMono_fin_le_val_aux p.2 i
    simp only [gkpCoeff_apply, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]; ring
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hσ : σ = weakCompEquivIncreasingSeq hk (increasingSeqEquivWeakComp hk p) := by
      rw [weakCompEquivIncreasingSeq_increasingSeqEquivWeakComp hk p, hp]
    have hval : (σ.1 i).1 = i.1 + ∑ j ∈ Finset.range (i.1 + 1),
        (Finset.univ.filter fun l : Fin (n - k) ↦ (p.1 l).1 - l.1 = j).card := by
      rw [hσ, weakCompEquivIncreasingSeq_apply hk]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < k + 1 := by have := Finset.mem_range.mp hj; omega
      exact increasingSeqEquivWeakComp_apply hk p ⟨j, hj'⟩
    simp only [gkpCoeff_apply, hval, Nat.cast_add, Nat.cast_sum, Nat.cast_one]; ring

end GeneralGKPFormulas

/-! ### 3. Non-Vacuity and Concrete Evaluation Checks -/

section ConcreteChecks

theorem gkpArray_prime_witness_eval : gkpArray (5 : ℤ) 3 2 13 11 7 3 2 = 91779 := by
  simp [gkpArray_apply, gkpCoeff_apply]

theorem eulerianOrder_two_three_one : eulerianOrder (2 : ℤ) 3 1 = 8 := by
  simp [eulerianOrder_apply, gkpArray_apply, gkpCoeff_apply]

theorem rWhitneyEulerian_three_two_eval : rWhitneyEulerian (3 : ℤ) 2 2 1 = 13 := by
  simp [rWhitneyEulerian_apply, gkpArray_apply, gkpCoeff_apply]

theorem exists_nondegenerate_gkp_witness : ∃ (T : ℕ → ℕ → ℤ),
    IsTriangularRec (gkpCoeff 5 3 2) (gkpCoeff 13 11 7) T ∧ T 3 2 = 91779 :=
  ⟨gkpArray 5 3 2 13 11 7, gkpArray_isTriangularRec 5 3 2 13 11 7, gkpArray_prime_witness_eval⟩

end ConcreteChecks

end Papers.arxiv_2511_18351
