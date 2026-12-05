module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07268.SignedPowTwoBlocks

/-!
# Exponential Block Lower Bounds for CNF and DNF Formulas

This module formalizes the exponential block-count bounds for DNF and CNF formulas and the
resulting logarithmic lower bounds on $\beta(k)$ and $\alpha(k)$ from Section 3 of Chandran,
Gajjala, and Meel (`arXiv:2506.07268`):

1. **DNF and CNF exponential block bounds**:
   - `Papers.arxiv_2506_07268.blockCount_add_one_le_two_pow_dnf`: Every DNF formula $D$ with
     $k = |Sol(D)| \ge 1$ satisfies $bl(k) + 1 \le 2^{|D|}$.
   - `Papers.arxiv_2506_07268.blockCount_add_one_le_two_pow_cnf`: Every non-empty CNF formula $C$
     ($|C| \ge 1$) with $k = |Sol(C)| \ge 1$ satisfies $bl(k) + 1 \le 2^{|C|}$.
2. **Lemma 3.5 (`logb_blockCount_add_one_le_beta`)**:
   `Papers.arxiv_2506_07268.logb_blockCount_add_one_le_beta`, proving
   $\log_2(bl(k) + 1) \le \beta(k)$ for every $k \in \mathbb{N}$.
3. **Corollary 3.6 (`logb_blockCount_add_one_le_alpha`)**:
   `Papers.arxiv_2506_07268.logb_blockCount_add_one_le_alpha`, combining Lemma 3.5 with
   $\beta(k) \le \alpha(k)$ to obtain $\log_2(bl(k) + 1) \le \alpha(k)$ for every $k \in
   \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2506_07268.blockCount_add_one_le_two_pow_dnf`: Exponential block bound for DNF
  formulas.
- `Papers.arxiv_2506_07268.blockCount_add_one_le_two_pow_cnf`: Exponential block bound for CNF
  formulas.
- `Papers.arxiv_2506_07268.exists_nonempty_cnf_and_dnf_satCount_pos`: Concrete non-vacuity
  witness showing joint satisfiability of the non-empty CNF and DNF block-bound hypotheses.
- `Papers.arxiv_2506_07268.logb_blockCount_add_one_le_beta`: Lemma 3.5.
- `Papers.arxiv_2506_07268.logb_blockCount_add_one_le_alpha`: Corollary 3.6.

## Source correspondence

- Section 3 (Lemma 3.5): `blockCount_add_one_le_two_pow_dnf`,
  `blockCount_add_one_le_two_pow_cnf`, `logb_blockCount_add_one_le_beta`.
- Section 3 (Corollary 3.6): `logb_blockCount_add_one_le_alpha`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

open BooleanFunction

/-- Every DNF formula $D$ with $k = |Sol(D)| \ge 1$ satisfies $bl(k) + 1 \le 2^{|D|}$. -/
theorem blockCount_add_one_le_two_pow_dnf {n : ℕ} (D : DNFFormula n) (hk : 1 ≤ satCountDNF D) :
    blockCount (satCountDNF D) + 1 ≤ 2 ^ D.size := by
  let ι := (Finset.univ : Finset (Fin D.size)).powerset.filter (·.Nonempty)
  let termOf : ι → Finset (Literal n) :=
    fun J ↦ J.1.biUnion fun j ↦ D.terms[j.1]'(DNFFormula.size_def D ▸ j.2)
  let raw : List ι := Finset.univ.toList
  let signedTerms : List (Bool × ℕ) :=
    raw.filterMap fun J ↦
      if satCountTerm (termOf J) = 0 then none
      else some (decide ((J.1.card + 1) % 2 = 0), Nat.log 2 (satCountTerm (termOf J)))
  have heval_term : ∀ J : ι,
      (match (if satCountTerm (termOf J) = 0 then none
        else some (decide ((J.1.card + 1) % 2 = 0), Nat.log 2 (satCountTerm (termOf J)))) with
      | none => (0 : ℤ)
      | some (true, r) => (2 : ℤ) ^ r
      | some (false, r) => -(2 : ℤ) ^ r) =
      (-1 : ℤ) ^ (J.1.card + 1) * (satCountTerm (termOf J) : ℤ) := by
    intro J
    rcases satCountTerm_eq_zero_or_two_pow (termOf J) with h0 | ⟨r, hr⟩
    · simp [h0]
    · have hne : satCountTerm (termOf J) ≠ 0 := by
        rw [hr]
        exact Nat.ne_of_gt (Nat.two_pow_pos r)
      have hlog : Nat.log 2 (satCountTerm (termOf J)) = r := by
        rw [hr, Nat.log_pow (by omega)]
      simp only [hne, ↓reduceIte, hlog]
      rcases Nat.even_or_odd (J.1.card + 1) with hev | hodd
      · obtain ⟨m, hm⟩ := hev
        have hmod : (J.1.card + 1) % 2 = 0 := by omega
        have hneg1 : (-1 : ℤ) ^ (J.1.card + 1) = 1 := Even.neg_one_pow ⟨m, hm⟩
        simp [hmod, hneg1, hr]
      · obtain ⟨m, hm⟩ := hodd
        have hmod : (J.1.card + 1) % 2 ≠ 0 := by omega
        have hneg1 : (-1 : ℤ) ^ (J.1.card + 1) = -1 := Odd.neg_one_pow ⟨m, hm⟩
        simp [hmod, hneg1, hr]
  have heval_list : ∀ l : List ι,
      evalSignedPow2 (l.filterMap fun J ↦
        if satCountTerm (termOf J) = 0 then none
        else some (decide ((J.1.card + 1) % 2 = 0), Nat.log 2 (satCountTerm (termOf J)))) =
      (l.map fun J ↦ (-1 : ℤ) ^ (J.1.card + 1) * (satCountTerm (termOf J) : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons J js ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      have hJ := heval_term J
      split at hJ
      · rename_i hnone
        rw [hnone]
        simp only [← hJ, zero_add, ih]
      · rename_i r hsome
        rw [hsome]
        simp only [evalSignedPow2_cons_true, ← hJ, ih]
      · rename_i r hsome
        rw [hsome]
        simp only [evalSignedPow2_cons_false, ← hJ, ih]
  have heval_eq : evalSignedPow2 signedTerms = (satCountDNF D : ℤ) := by
    rw [satCountDNF_eq_inclusion_exclusion]
    dsimp [signedTerms, raw, ι, termOf]
    rw [heval_list, Finset.sum_map_toList]
  have hlen_le : signedTerms.length ≤ 2 ^ D.size - 1 := by
    have h1 : signedTerms.length ≤ raw.length := List.length_filterMap_le _ _
    have h2 : raw.length = Fintype.card ι := by simp [raw, Finset.length_toList]
    have h3 : Fintype.card ι = 2 ^ D.size - 1 := by
      rw [Fintype.card_coe]
      dsimp [ι]
      have hne_filt : ((Finset.univ : Finset (Fin D.size)).powerset.filter (·.Nonempty)) =
          (Finset.univ : Finset (Fin D.size)).powerset.erase ∅ := by
        ext s
        simp [Finset.nonempty_iff_ne_empty]
      rw [hne_filt, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
        Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    omega
  have hpos : 1 ≤ evalSignedPow2 signedTerms := by omega
  have hbc := blockCount_le_of_signed_pow_two_sum signedTerms hpos
  have hnat : (evalSignedPow2 signedTerms).toNat = satCountDNF D := by omega
  rw [hnat] at hbc
  have h2pos : 1 ≤ 2 ^ D.size := Nat.one_le_two_pow
  omega

/-- Every non-empty CNF formula $C$ ($|C| \ge 1$) with $k = |Sol(C)| \ge 1$ satisfies
$bl(k) + 1 \le 2^{|C|}$. -/
theorem blockCount_add_one_le_two_pow_cnf {n : ℕ} (C : CNF n) (hC : 1 ≤ C.length)
    (hk : 1 ≤ satCountCNF C) :
    blockCount (satCountCNF C) + 1 ≤ 2 ^ C.length := by
  let Dneg : DNFFormula n :=
    { terms := C.map fun cl ↦ cl.image Literal.negate }
  have hDneg_size : Dneg.size = C.length := by
    simp [Dneg, DNFFormula.size_def]
  have hcompl : satCountCNF C + satCountDNF Dneg = 2 ^ n := by
    rw [satCountCNF_def, satCountDNF_def]
    have hDneg_eval : ∀ z : Fin n → Bool, Dneg.eval z = true ↔ evalCNF C z = false := by
      intro z
      simp only [Dneg, DNFFormula.eval_eq_true_iff, List.mem_map, exists_exists_and_eq_and,
        term_eval_image_negate, evalCNF_eq_false_iff, Bool.not_eq_true']
    have hdisj : Disjoint
        (Finset.univ.filter fun z : Fin n → Bool ↦ evalCNF C z = true)
        (Finset.univ.filter fun z : Fin n → Bool ↦ Dneg.eval z = true) := by
      rw [Finset.disjoint_filter]
      intro z _ hCz hDz
      rw [hDneg_eval, hCz] at hDz
      exact Bool.noConfusion hDz
    have hunion :
        (Finset.univ.filter fun z : Fin n → Bool ↦ evalCNF C z = true) ∪
          (Finset.univ.filter fun z : Fin n → Bool ↦ Dneg.eval z = true) = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        hDneg_eval]
      cases evalCNF C z <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  let ι := (Finset.univ : Finset (Fin Dneg.size)).powerset.filter (·.Nonempty)
  let termOfSet : Finset (Fin Dneg.size) → Finset (Literal n) :=
    fun s ↦ s.biUnion fun j ↦ Dneg.terms[j.1]'(DNFFormula.size_def Dneg ▸ j.2)
  let evenSub : Finset (Finset (Fin Dneg.size)) :=
    (Finset.univ : Finset (Fin Dneg.size)).powerset.filter (fun s ↦ s.Nonempty ∧ s.card % 2 = 0)
  let oddSub : Finset (Finset (Fin Dneg.size)) :=
    (Finset.univ : Finset (Fin Dneg.size)).powerset.filter (fun s ↦ s.card % 2 = 1)
  let posEven : List ℕ :=
    evenSub.toList.filterMap fun s ↦
      if satCountTerm (termOfSet s) = 0 then none
      else some (Nat.log 2 (satCountTerm (termOfSet s)))
  let negOdd : List ℕ :=
    oddSub.toList.filterMap fun s ↦
      if satCountTerm (termOfSet s) = 0 then none
      else some (Nat.log 2 (satCountTerm (termOfSet s)))
  let pos : List ℕ := n :: posEven
  have hsum_filterMap : ∀ l : List (Finset (Fin Dneg.size)),
      (sumPow2 (l.filterMap fun s ↦
        if satCountTerm (termOfSet s) = 0 then none
        else some (Nat.log 2 (satCountTerm (termOfSet s)))) : ℤ) =
      (l.map fun s ↦ (satCountTerm (termOfSet s) : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s ss ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      rcases satCountTerm_eq_zero_or_two_pow (termOfSet s) with h0 | ⟨r, hr⟩
      · simp [h0, ih]
      · have hne : satCountTerm (termOfSet s) ≠ 0 := by
          rw [hr]
          exact Nat.ne_of_gt (Nat.two_pow_pos r)
        have hlog : Nat.log 2 (satCountTerm (termOfSet s)) = r := by
          rw [hr, Nat.log_pow (by omega)]
        simp [hr, ih]
  have heven_sum : (sumPow2 posEven : ℤ) =
      ∑ s ∈ evenSub, (satCountTerm (termOfSet s) : ℤ) := by
    dsimp [posEven]
    rw [hsum_filterMap]
    simp
  have hodd_sum : (sumPow2 negOdd : ℤ) =
      ∑ s ∈ oddSub, (satCountTerm (termOfSet s) : ℤ) := by
    dsimp [negOdd]
    rw [hsum_filterMap]
    simp
  have hk_diff : (sumPow2 pos : ℤ) - (sumPow2 negOdd : ℤ) = (satCountCNF C : ℤ) := by
    have hDneg_ie := satCountDNF_eq_inclusion_exclusion Dneg
    have hsplit_ie :
        (∑ J : ι, (-1 : ℤ) ^ (J.1.card + 1) * (satCountTerm (termOfSet J.1) : ℤ)) =
        (∑ s ∈ oddSub, (satCountTerm (termOfSet s) : ℤ)) -
        (∑ s ∈ evenSub, (satCountTerm (termOfSet s) : ℤ)) := by
      have hι_even : (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card % 2 = 0),
          (-1 : ℤ) ^ (J.1.card + 1) * (satCountTerm (termOfSet J.1) : ℤ)) =
          - ∑ s ∈ evenSub, (satCountTerm (termOfSet s) : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun (J : ι) _ ↦ J.1) ?_ ?_ ?_ ?_
        · intro J hJ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          have hJ_mem := Finset.mem_filter.mp J.2
          exact Finset.mem_filter.mpr ⟨hJ_mem.1, hJ_mem.2, hJ⟩
        · intro J₁ _ J₂ _ h
          exact Subtype.ext h
        · intro s hs
          simp only [evenSub, Finset.mem_filter, Finset.mem_powerset] at hs
          refine ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, hs.2.1⟩⟩, ?_, rfl⟩
          simp [hs.2.2]
        · intro J hJ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          obtain ⟨m, hm⟩ := Nat.even_iff.mpr hJ
          have hneg1 : (-1 : ℤ) ^ (J.1.card + 1) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
          rw [hneg1]
          ring
      have hι_odd : (∑ J ∈ (Finset.univ : Finset ι).filter (fun J ↦ J.1.card % 2 = 1),
          (-1 : ℤ) ^ (J.1.card + 1) * (satCountTerm (termOfSet J.1) : ℤ)) =
          ∑ s ∈ oddSub, (satCountTerm (termOfSet s) : ℤ) := by
        refine Finset.sum_bij (fun (J : ι) _ ↦ J.1) ?_ ?_ ?_ ?_
        · intro J hJ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          have hJ_mem := Finset.mem_filter.mp J.2
          exact Finset.mem_filter.mpr ⟨hJ_mem.1, hJ⟩
        · intro J₁ _ J₂ _ h
          exact Subtype.ext h
        · intro s hs
          simp only [oddSub, Finset.mem_filter, Finset.mem_powerset] at hs
          have hne : s.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro rfl
            simp at hs
          refine ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, hne⟩⟩, ?_, rfl⟩
          simp [hs.2]
        · intro J hJ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          obtain ⟨m, hm⟩ := Nat.odd_iff.mpr hJ
          have hneg1 : (-1 : ℤ) ^ (J.1.card + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
          rw [hneg1, one_mul]
      have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
        (p := fun J : ι ↦ J.1.card % 2 = 0)
        (f := fun J : ι ↦ (-1 : ℤ) ^ (J.1.card + 1) * (satCountTerm (termOfSet J.1) : ℤ))
      have hnot_even : ((Finset.univ : Finset ι).filter fun J ↦ ¬J.1.card % 2 = 0) =
          (Finset.univ : Finset ι).filter fun J ↦ J.1.card % 2 = 1 := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← hpart, hnot_even, hι_even, hι_odd]
      ring
    have hDneg_eq : (satCountDNF Dneg : ℤ) =
        ∑ J : ι, (-1 : ℤ) ^ (J.1.card + 1) * (satCountTerm (termOfSet J.1) : ℤ) := hDneg_ie
    have hcompl_z : (satCountCNF C : ℤ) + (satCountDNF Dneg : ℤ) = (2 : ℤ) ^ n := by
      exact_mod_cast hcompl
    simp only [pos, sumPow2_cons, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    omega
  have hodd_eq_even_all :
      ((Finset.univ : Finset (Fin Dneg.size)).powerset.filter (fun s ↦ s.card % 2 = 0)).card =
      oddSub.card := by
    have hDneg_pos : 0 < Dneg.size := by omega
    let e0 : Fin Dneg.size := ⟨0, hDneg_pos⟩
    refine Finset.card_bij
      (fun (s : Finset (Fin Dneg.size)) _ ↦ if e0 ∈ s then s.erase e0 else insert e0 s) ?_ ?_ ?_
    · intro s hs
      simp only [oddSub, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
      split_ifs with he0
      · refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hs.1, ?_⟩
        have hcard := Finset.card_erase_of_mem he0
        have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨e0, he0⟩
        omega
      · refine ⟨Finset.insert_subset (Finset.mem_univ _) hs.1, ?_⟩
        rw [Finset.card_insert_of_notMem he0]
        omega
    · intro s₁ _ s₂ _ heq
      by_cases h1 : e0 ∈ s₁ <;> by_cases h2 : e0 ∈ s₂
      · simp only [h1, h2, ↓reduceIte] at heq
        ext x
        by_cases hx : x = e0
        · subst hx; simp [h1, h2]
        · have hx1 : x ∈ s₁.erase e0 ↔ x ∈ s₁ := Finset.mem_erase.trans (and_iff_right hx)
          have hx2 : x ∈ s₂.erase e0 ↔ x ∈ s₂ := Finset.mem_erase.trans (and_iff_right hx)
          rw [← hx1, heq, hx2]
      · simp only [h1, h2, ↓reduceIte] at heq
        have he0_mem : e0 ∈ insert e0 s₂ := Finset.mem_insert_self _ _
        rw [← heq] at he0_mem
        exact False.elim (Finset.notMem_erase e0 s₁ he0_mem)
      · simp only [h1, h2, ↓reduceIte] at heq
        have he0_mem : e0 ∈ insert e0 s₁ := Finset.mem_insert_self _ _
        rw [heq] at he0_mem
        exact False.elim (Finset.notMem_erase e0 s₂ he0_mem)
      · simp only [h1, h2, ↓reduceIte] at heq
        ext x
        by_cases hx : x = e0
        · subst hx; simp [h1, h2]
        · have hx1 : x ∈ insert e0 s₁ ↔ x ∈ s₁ := by simp [hx]
          have hx2 : x ∈ insert e0 s₂ ↔ x ∈ s₂ := by simp [hx]
          rw [← hx1, heq, hx2]
    · intro t ht
      simp only [oddSub, Finset.mem_filter, Finset.mem_powerset] at ht
      refine ⟨if e0 ∈ t then t.erase e0 else insert e0 t, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        split_ifs with he0
        · refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) ht.1, ?_⟩
          have hcard := Finset.card_erase_of_mem he0
          have hpos : 1 ≤ t.card := Finset.card_pos.mpr ⟨e0, he0⟩
          omega
        · refine ⟨Finset.insert_subset (Finset.mem_univ _) ht.1, ?_⟩
          rw [Finset.card_insert_of_notMem he0]
          omega
      · by_cases he0 : e0 ∈ t
        · simp only [he0, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase he0]
        · simp only [he0, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert he0]
  have heven_plus_odd_all :
      ((Finset.univ : Finset (Fin Dneg.size)).powerset.filter (fun s ↦ s.card % 2 = 0)).card +
      oddSub.card = 2 ^ Dneg.size := by
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin Dneg.size)).powerset.filter (fun s ↦ s.card % 2 = 0))
        oddSub := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h2
      omega
    have hunion :
        ((Finset.univ : Finset (Fin Dneg.size)).powerset.filter (fun s ↦ s.card % 2 = 0)) ∪
        oddSub = (Finset.univ : Finset (Fin Dneg.size)).powerset := by
      ext s
      simp only [oddSub, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro (⟨hsub, _⟩ | ⟨hsub, _⟩) <;> exact hsub
      · intro hsub
        have hmod : s.card % 2 = 0 ∨ s.card % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · exact Or.inl ⟨hsub, h0⟩
        · exact Or.inr ⟨hsub, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset,
      Finset.card_univ, Fintype.card_fin]
  have h2pow_split : 2 ^ C.length = 2 ^ (C.length - 1) + 2 ^ (C.length - 1) := by
    have hc : C.length = (C.length - 1) + 1 := by omega
    conv_lhs => rw [hc, pow_succ']
    omega
  have h2pow_dneg : 2 ^ Dneg.size = 2 ^ C.length := congrArg (2 ^ ·) hDneg_size
  have hodd_card : oddSub.card = 2 ^ (C.length - 1) := by
    omega
  have heven_sub_card : evenSub.card = 2 ^ (C.length - 1) - 1 := by
    have herase : evenSub =
        ((Finset.univ : Finset (Fin Dneg.size)).powerset.filter
          (fun s ↦ s.card % 2 = 0)).erase ∅ := by
      ext s
      simp only [evenSub, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
        Finset.nonempty_iff_ne_empty]
      tauto
    rw [herase, Finset.card_erase_of_mem (by simp), hodd_eq_even_all, hodd_card]
  have hpos_len : posEven.length ≤ 2 ^ (C.length - 1) - 1 := by
    have h1 : posEven.length ≤ evenSub.toList.length := List.length_filterMap_le _ _
    rw [Finset.length_toList, heven_sub_card] at h1
    exact h1
  have hneg_len : negOdd.length ≤ 2 ^ (C.length - 1) := by
    have h1 : negOdd.length ≤ oddSub.toList.length := List.length_filterMap_le _ _
    rw [Finset.length_toList, hodd_card] at h1
    exact h1
  have h2pow_half_pos : 1 ≤ 2 ^ (C.length - 1) := Nat.one_le_two_pow
  rcases hneg_cases : negOdd with _ | ⟨b, negTail⟩
  · have hsat_eq : satCountCNF C = sumPow2 pos := by
      rw [hneg_cases] at hk_diff
      simp only [sumPow2_nil, Nat.cast_zero, sub_zero] at hk_diff
      omega
    let posSigned := pos.map fun x ↦ (true, x)
    have heval_pos : evalSignedPow2 posSigned = (satCountCNF C : ℤ) := by
      rw [hsat_eq]
      dsimp [posSigned]
      induction pos with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, evalSignedPow2_cons_true, sumPow2_cons, Nat.cast_add,
          Nat.cast_pow, Nat.cast_ofNat] at ih ⊢
        omega
    have hbc := blockCount_le_of_signed_pow_two_sum posSigned (by omega)
    have hnat : (evalSignedPow2 posSigned).toNat = satCountCNF C := by omega
    rw [hnat] at hbc
    have hlen_pos : posSigned.length ≤ 2 ^ C.length - 1 := by
      simp only [posSigned, pos, List.length_map, List.length_cons]
      omega
    omega
  · let neg := b :: negTail
    have hk_diff' : (sumPow2 pos : ℤ) - (sumPow2 neg : ℤ) = (satCountCNF C : ℤ) := by
      simpa [neg, hneg_cases] using hk_diff
    have hbc := blockCount_le_sumPow2_sub pos neg (by simp [neg]) (by omega)
    have hsat_eq : satCountCNF C = sumPow2 pos - sumPow2 neg := by omega
    rw [hsat_eq]
    have hpos_len' : pos.length ≤ 2 ^ (C.length - 1) := by
      simp only [pos, List.length_cons]
      omega
    have hneg_len' : neg.length ≤ 2 ^ (C.length - 1) := by
      simpa [neg, hneg_cases] using hneg_len
    omega

/-- Concrete non-vacuity witness showing that the hypotheses of `blockCount_add_one_le_two_pow_cnf`
and `blockCount_add_one_le_two_pow_dnf` are jointly satisfiable on a non-empty `CNF 1` and
`DNFFormula 1`. -/
theorem exists_nonempty_cnf_and_dnf_satCount_pos :
    ∃ (C : CNF 1) (D : DNFFormula 1),
      1 ≤ C.length ∧ 1 ≤ satCountCNF C ∧ 1 ≤ satCountDNF D := by
  let C : CNF 1 := [{Literal.mk 0 true}]
  let D : DNFFormula 1 := ⟨[{Literal.mk 0 true}]⟩
  have hC_len : 1 ≤ C.length := by simp [C]
  have hz : (fun _ : Fin 1 ↦ true) ∈
      Finset.univ.filter (fun z : Fin 1 → Bool ↦ evalCNF C z = true) := by
    simp [C]
  have hC_sat : 1 ≤ satCountCNF C := by
    rw [satCountCNF_def]
    exact Finset.card_pos.mpr ⟨_, hz⟩
  have hzD : (fun _ : Fin 1 ↦ true) ∈
      Finset.univ.filter (fun z : Fin 1 → Bool ↦ D.eval z = true) := by
    simp [D]
  have hD_sat : 1 ≤ satCountDNF D := by
    rw [satCountDNF_def]
    exact Finset.card_pos.mpr ⟨_, hzD⟩
  exact ⟨C, D, hC_len, hC_sat, hD_sat⟩

/-- **Lemma 3.5**: For every $k \in \mathbb{N}$,
$\log_2(bl(k) + 1) \le \beta(k)$. -/
theorem logb_blockCount_add_one_le_beta (k : ℕ) :
    Real.logb 2 ((blockCount k : ℝ) + 1) ≤ (beta k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hnat : blockCount k + 1 ≤ 2 ^ beta k := by
      let S_DNF := {m : ℕ | ∃ (n : ℕ) (D : DNFFormula n), satCountDNF D = k ∧ D.size = m}
      let S_CNF := {m : ℕ | ∃ (n : ℕ) (C : CNF n),
        1 ≤ C.length ∧ satCountCNF C = k ∧ C.length = m}
      have hne : (S_DNF ∪ S_CNF).Nonempty := by
        obtain ⟨m, D, _, hsat, _⟩ := exists_monotoneDNF_of_idealGen_card k
        exact ⟨D.size, Or.inl ⟨m, D, hsat, rfl⟩⟩
      have hmem : beta k ∈ S_DNF ∪ S_CNF := Nat.sInf_mem hne
      rcases hmem with ⟨n, D, hsat, hsize⟩ | ⟨n, C, hC1, hsat, hsize⟩
      · rw [← hsize, ← hsat]
        exact blockCount_add_one_le_two_pow_dnf D (by omega)
      · rw [← hsize, ← hsat]
        exact blockCount_add_one_le_two_pow_cnf C hC1 (by omega)
    have hreal : (blockCount k : ℝ) + 1 ≤ (2 : ℝ) ^ (beta k : ℝ) := by
      have hcast : ((blockCount k + 1 : ℕ) : ℝ) ≤ ((2 ^ beta k : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa [Real.rpow_natCast] using hcast
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact hreal

/-- **Corollary 3.6**: For every $k \in \mathbb{N}$,
$\log_2(bl(k) + 1) \le \beta(k) \le \alpha(k)$. -/
theorem logb_blockCount_add_one_le_alpha (k : ℕ) :
    Real.logb 2 ((blockCount k : ℝ) + 1) ≤ (alpha k : ℝ) :=
  le_trans (logb_blockCount_add_one_le_beta k) (Nat.cast_le.mpr (beta_le_alpha k))

end Papers.arxiv_2506_07268
