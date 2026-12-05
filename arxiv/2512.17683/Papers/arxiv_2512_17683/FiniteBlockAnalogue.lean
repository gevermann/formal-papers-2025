module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17683.InfiniteSaturation

/-!
# Finite Block Analogue and Interior Saturation Preservation

Formalization of the finite interior-saturated block word $t[0] t[1] \dots t[N - 1]$ over
`Fin (r - 1) ⊕ Fin N` (Remark following `\label{thm: infinite sequences}`) in Shihan Kanungo,
*Upper Bounds for Sequence Saturation* (`arXiv:2512.17683`).

## Main declarations

* `Papers.arxiv_2512_17683.finiteInfSeqBlockWord`: finite concatenation of $N$ periodic blocks of
  length $r p$ over `Fin (r - 1) ⊕ Fin N`.
* `Papers.arxiv_2512_17683.finiteInfSeqBlock_interior_saturated`: interior insertion saturation
  property showing no single-letter insertion inside $t[\mathrm{margin}] \dots
  t[N - \mathrm{margin} - 1]$ preserves both $r$-sparsity and $u$-avoidance.

All declarations in this module compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-- Finite block concatenation $t[0] t[1] \dots t[N - 1]$ over `Fin (r - 1) ⊕ Fin N`, where each
block $t[k]$ consists of $p$ repetitions of $(a_1 \dots a_{r-1} k)$ (or $p$ copies of $k$ when
$r \le 1$). -/
def finiteInfSeqBlockWord (r p N : ℕ) : List (Fin (r - 1) ⊕ Fin N) :=
  List.ofFn fun idx : Fin (N * (r * p)) ↦
    if 2 ≤ r then
      let k : Fin N := ⟨idx.1 / (r * p), Nat.div_lt_of_lt_mul (Nat.mul_comm N (r * p) ▸ idx.isLt)⟩
      let rem := idx.1 % (r * p)
      if hlt : rem % r < r - 1 then
        Sum.inl ⟨rem % r, hlt⟩
      else Sum.inr k
    else
      Sum.inr ⟨idx.1 / (r * p), Nat.div_lt_of_lt_mul (Nat.mul_comm N (r * p) ▸ idx.isLt)⟩

@[simp, grind =]
theorem length_finiteInfSeqBlockWord (r p N : ℕ) :
    (finiteInfSeqBlockWord r p N).length = N * (r * p) := by
  simp [finiteInfSeqBlockWord]

theorem finiteInfSeqBlockWord_def (r p N : ℕ) :
    finiteInfSeqBlockWord r p N =
      List.ofFn fun idx : Fin (N * (r * p)) ↦
        if 2 ≤ r then
          let k : Fin N :=
            ⟨idx.1 / (r * p), Nat.div_lt_of_lt_mul (Nat.mul_comm N (r * p) ▸ idx.isLt)⟩
          let rem := idx.1 % (r * p)
          if hlt : rem % r < r - 1 then Sum.inl ⟨rem % r, hlt⟩ else Sum.inr k
        else
          Sum.inr ⟨idx.1 / (r * p),
            Nat.div_lt_of_lt_mul (Nat.mul_comm N (r * p) ▸ idx.isLt)⟩ := by
  unfold finiteInfSeqBlockWord; rfl

@[simp, grind =]
theorem getElem_finiteInfSeqBlockWord (r p N idx : ℕ)
    (hidx : idx < (finiteInfSeqBlockWord r p N).length) :
    (finiteInfSeqBlockWord r p N)[idx]'hidx =
      if 2 ≤ r then
        let k : Fin N :=
          ⟨idx / (r * p), Nat.div_lt_of_lt_mul
            (Nat.mul_comm N (r * p) ▸ (length_finiteInfSeqBlockWord r p N ▸ hidx))⟩
        let rem := idx % (r * p)
        if hlt : rem % r < r - 1 then Sum.inl ⟨rem % r, hlt⟩ else Sum.inr k
      else
        Sum.inr ⟨idx / (r * p), Nat.div_lt_of_lt_mul
          (Nat.mul_comm N (r * p) ▸ (length_finiteInfSeqBlockWord r p N ▸ hidx))⟩ := by
  simp [finiteInfSeqBlockWord]

private def liftFinToInt (r N : ℕ) (s : Fin (r - 1) ⊕ Fin N) : Fin (r - 1) ⊕ ℤ :=
  match s with
  | Sum.inl z => Sum.inl z
  | Sum.inr k => Sum.inr (k.1 : ℤ)

private lemma liftFinToInt_injective (r N : ℕ) : Function.Injective (liftFinToInt r N) := by
  intro a b hab
  cases a <;> cases b <;> simp only [liftFinToInt, reduceCtorEq] at hab
  · exact congrArg Sum.inl (Sum.inl.inj hab)
  · exact congrArg Sum.inr (Fin.ext (Nat.cast_injective (Sum.inr.inj hab)))

private lemma map_liftFinToInt_finiteInfSeqBlockWord (r p N : ℕ) :
    (finiteInfSeqBlockWord r p N).map (liftFinToInt r N) =
      InfiniteWord.biSlice (biInfiniteWord r p) 0 (N * (r * p)) := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  have hidx : idx < N * (r * p) := by simpa using h1
  rw [List.getElem_map, InfiniteWord.getElem_biSlice, zero_add]
  simp only [finiteInfSeqBlockWord, List.getElem_ofFn, biInfiniteWord_apply]
  have hB_eq : (r : ℤ) * (p : ℤ) = ((r * p : ℕ) : ℤ) := by push_cast; ring
  have hdiv_eq : (idx : ℤ) / ((r : ℤ) * (p : ℤ)) = ((idx / (r * p) : ℕ) : ℤ) := by
    rw [hB_eq, ← Int.natCast_ediv]
  have hrem_eq : (idx : ℤ) % ((r : ℤ) * (p : ℤ)) = ((idx % (r * p) : ℕ) : ℤ) := by
    rw [hB_eq, ← Int.natCast_emod]
  by_cases hr2 : 2 ≤ r
  · simp only [hr2, hdiv_eq, hrem_eq]
    have hmod_r : (((idx % (r * p) : ℕ) : ℤ) % (r : ℤ)).toNat = (idx % (r * p)) % r := by omega
    simp only [hmod_r]
    split_ifs <;> rfl
  · have hr_eq1 : r = 1 := by
      have : 0 < N * (r * p) := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx
      have : 0 < r := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left this)
      omega
    subst hr_eq1
    simp [liftFinToInt]

/-- **Interior saturation of the finite block sequence (Remark after `thm: infinite sequences`)**:
for any nonempty strongly irreducible sequence `u` in which every letter occurs at least twice,
there exists `p ≥ 1` such that for `margin = u.length + 2` and all `N ≥ 2 * margin + 1`, the
finite block sequence `finiteInfSeqBlockWord (distinctLetterCount u) p N` is `r`-sparse, avoids
`u`, and admits no valid insertion of `Sum.inl c` or an interior block letter `Sum.inr k`
($\mathrm{margin} \le k < N - \mathrm{margin}$) inside the interior block
$t[\mathrm{margin}] \dots t[N - \mathrm{margin} - 1]$. -/
theorem finiteInfSeqBlock_interior_saturated {β : Type*} {u : List β}
    (hu_ne : u ≠ []) (hstr : IsSeqStronglyIrreducible u)
    (hrep : ∀ x ∈ u, ∃ i j : Fin u.length, i < j ∧ u[i] = x ∧ u[j] = x) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ N : ℕ, 2 * (u.length + 2) + 1 ≤ N →
      let r := distinctLetterCount u
      let margin := u.length + 2
      let s := finiteInfSeqBlockWord r p N
      IsRSparse r s ∧ AvoidsSeq s u ∧
        ∀ (i : Fin (s.length + 1)) (a : Fin (r - 1) ⊕ Fin N),
          margin * (r * p) ≤ i.1 → i.1 ≤ (N - margin) * (r * p) →
          (∀ k : Fin N, a = Sum.inr k → margin ≤ k.1 ∧ k.1 < N - margin) →
            ¬ IsRSparse r (insertAt s i a) ∨ ContainsSeqCopy (insertAt s i a) u := by
  have hr_pos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu_ne
  rcases lt_or_ge (distinctLetterCount u) 2 with hr1 | hr2
  · have hr_eq1 : distinctLetterCount u = 1 := by omega
    have hu_all_eq := eq_of_distinctLetterCount_eq_one hr_eq1
    have hu_len2 : 2 ≤ u.length := by
      have h0 : 0 < u.length := List.length_pos_of_ne_nil hu_ne
      obtain ⟨i, j, hij, _, _⟩ := hrep u[0] (List.getElem_mem h0)
      have : i.1 < j.1 := hij; have : j.1 < u.length := j.isLt; omega
    have hsat_bi := isSeqSaturatedBi_of_r_eq_one hu_ne hr_eq1 hrep
    revert hr_eq1
    generalize distinctLetterCount u = r
    rintro rfl
    let p := u.length - 1
    refine ⟨p, by dsimp [p]; omega, fun N hN ↦ ?_⟩
    dsimp only
    let s := finiteInfSeqBlockWord 1 p N
    have hinj : Set.InjOn (liftFinToInt 1 N) {z | z ∈ s} :=
      fun _ _ _ _ h ↦ liftFinToInt_injective 1 N h
    have hav_s : AvoidsSeq s u := by
      change ¬ ContainsSeqCopy s u
      rw [← containsSeqCopy_map_of_injOn hinj, map_liftFinToInt_finiteInfSeqBlockWord]
      exact fun hc ↦ hsat_bi.2.2.1 (containsSeqCopyBi_of_biSlice hc)
    refine ⟨isRSparse_one s, hav_s, fun i a _ _ _ ↦ Or.inr ?_⟩
    rcases a with c | k
    · exact Fin.elim0 c
    · have hcnt_s : p ≤ s.count (Sum.inr k) := by
        have hsub_block : List.replicate p (Sum.inr k : Fin 0 ⊕ Fin N) <+ s := by
          refine List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr ?_
          let f : Fin (List.replicate p (Sum.inr k : Fin 0 ⊕ Fin N)).length → Fin s.length :=
            fun t ↦ ⟨k.1 * (1 * p) + t.1, by
              rw [length_finiteInfSeqBlockWord, one_mul]
              have hk : k.1 + 1 ≤ N := k.isLt
              have ht : t.1 < p := by simpa using t.isLt
              have h1 : k.1 * p + t.1 < (k.1 + 1) * p := by rw [Nat.add_one_mul]; omega
              have h2 : (k.1 + 1) * p ≤ N * p := Nat.mul_le_mul_right _ hk
              omega⟩
          refine ⟨OrderEmbedding.ofStrictMono f (fun t₁ t₂ ht ↦ by
              change k.1 * (1 * p) + t₁.1 < k.1 * (1 * p) + t₂.1; omega), fun t ↦ ?_⟩
          have ht_p : t.1 < p := by simpa using t.isLt
          have hp_pos_nat : 0 < p := by omega
          simp only [List.get_eq_getElem, List.getElem_replicate]
          change Sum.inr k = s[k.1 * (1 * p) + t.1]'_
          simp only [s, finiteInfSeqBlockWord, List.getElem_ofFn, show ¬ 2 ≤ 1 by omega, ↓reduceIte]
          rw [Sum.inr.injEq]; ext; dsimp only
          rw [one_mul, Nat.mul_comm k.1 p, Nat.mul_add_div hp_pos_nat, Nat.div_eq_of_lt ht_p,
            Nat.add_zero]
        simpa using List.Sublist.count_le (Sum.inr k) hsub_block
      have hcnt_ins : u.length ≤ (insertAt s i (Sum.inr k)).count (Sum.inr k) := by
        rw [insertAt_def, List.count_append, List.count_cons_self]
        have htot : s.count (Sum.inr k) =
            (s.take i.1).count (Sum.inr k) + (s.drop i.1).count (Sum.inr k) := by
          conv_lhs => rw [← List.take_append_drop i.1 s, List.count_append]
        have hp_eq : p = u.length - 1 := rfl
        omega
      refine ⟨List.replicate u.length (Sum.inr k),
        List.replicate_sublist_iff.mpr hcnt_ins, ⟨by simp, fun x y ↦ ?_⟩⟩
      simp [hu_all_eq x y]
  · obtain ⟨p, hp1, hp_av, hp1_cont⟩ := exists_max_periodic_avoiding hu_ne hr2 hrep
    have hsat_bi := isSeqSaturatedBi_biInfiniteWord_of_r_ge_two hr2 hp1
      (avoidsSeqBi_biInfiniteWord hstr hr2 hp1 hp_av) hp1_cont
    refine ⟨p, hp1, fun N hN ↦ ?_⟩
    set r := distinctLetterCount u
    dsimp only
    let margin := u.length + 2
    let s := finiteInfSeqBlockWord r p N
    have hr2' : 2 ≤ r := hr2
    have hmap := map_liftFinToInt_finiteInfSeqBlockWord r p N
    have hinj : Set.InjOn (liftFinToInt r N) {z | z ∈ s} :=
      fun _ _ _ _ h ↦ liftFinToInt_injective r N h
    have hsp_s : IsRSparse r s := by
      rw [isRSparse_iff_forall_lt]
      intro idx₁ idx₂ hlt hdiff heq
      have hbi := isRSparseBi_iff_forall_lt.mp hsat_bi.1 (idx₁.1 : ℤ) (idx₂.1 : ℤ)
        (by exact_mod_cast hlt) (by omega)
      have h1 : (s.map (liftFinToInt r N))[idx₁.1]'(by simp [idx₁.isLt]) =
          biInfiniteWord r p (idx₁.1 : ℤ) := by
        have hget : (s.map (liftFinToInt r N))[idx₁.1]'(by simp [idx₁.isLt]) =
            (InfiniteWord.biSlice (biInfiniteWord r p) 0 (N * (r * p)))[idx₁.1]'(by
              rw [InfiniteWord.length_biSlice, ← length_finiteInfSeqBlockWord]
              exact idx₁.isLt) := by
          congr 1
        rw [hget, InfiniteWord.getElem_biSlice, zero_add]
      have h2 : (s.map (liftFinToInt r N))[idx₂.1]'(by simp [idx₂.isLt]) =
          biInfiniteWord r p (idx₂.1 : ℤ) := by
        have hget : (s.map (liftFinToInt r N))[idx₂.1]'(by simp [idx₂.isLt]) =
            (InfiniteWord.biSlice (biInfiniteWord r p) 0 (N * (r * p)))[idx₂.1]'(by
              rw [InfiniteWord.length_biSlice, ← length_finiteInfSeqBlockWord]
              exact idx₂.isLt) := by
          congr 1
        rw [hget, InfiniteWord.getElem_biSlice, zero_add]
      rw [List.getElem_map] at h1 h2
      exact hbi (h1.symm.trans ((congrArg (liftFinToInt r N) heq).trans h2))
    have hav_s : AvoidsSeq s u := by
      change ¬ ContainsSeqCopy s u
      rw [← containsSeqCopy_map_of_injOn hinj, hmap]
      exact fun hc ↦ hsat_bi.2.2.1 (containsSeqCopyBi_of_biSlice hc)
    refine ⟨hsp_s, hav_s, fun i a hi_lb hi_ub hk_in ↦ ?_⟩
    have hu_len_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu_ne
    have hB_pos : 1 ≤ r * p := Nat.mul_pos (by omega) hp1
    have hs_len : s.length = N * (r * p) := length_finiteInfSeqBlockWord r p N
    have hi_lb' : margin * (r * p) ≤ i.1 := hi_lb
    have hi_ub' : i.1 ≤ (N - margin) * (r * p) := hi_ub
    have hi_pos : 1 ≤ i.1 := le_trans (Nat.mul_pos (by omega) hB_pos) hi_lb'
    have hi_le_len : i.1 ≤ s.length := Nat.lt_succ_iff.mp i.isLt
    let i_bi : ℤ := (i.1 : ℤ) - 1
    let a_bi : Fin (r - 1) ⊕ ℤ := liftFinToInt r N a
    have hmap_ins :
        (insertAt s i a).map (liftFinToInt r N) =
          InfiniteWord.biSlice (insertAtBi (biInfiniteWord r p) i_bi a_bi) 0 (N * (r * p) + 1) := by
      refine List.ext_getElem (by simp [hs_len]) fun idx h1 h2 ↦ ?_
      rw [List.getElem_map, InfiniteWord.getElem_biSlice, zero_add, insertAtBi_apply]
      by_cases hlt_i : idx < i.1
      · have hidx_s : idx < s.length := lt_of_lt_of_le hlt_i hi_le_len
        have hget_ins : (insertAt s i a)[idx]'(by rw [length_insertAt]; omega) = s[idx]'hidx_s := by
          simp only [insertAt_def]
          rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        rw [hget_ins, ite_eq_left_iff.mpr (fun h ↦ by omega)]
        have hget_bi : (s.map (liftFinToInt r N))[idx]'(by simp [hidx_s]) =
            (InfiniteWord.biSlice (biInfiniteWord r p) 0 (N * (r * p)))[idx]'(by
              rw [InfiniteWord.length_biSlice, ← hs_len]; exact hidx_s) := by congr 1
        rw [List.getElem_map, InfiniteWord.getElem_biSlice, zero_add] at hget_bi
        exact hget_bi
      · by_cases heq_i : idx = i.1
        · subst heq_i
          have hget_ins : (insertAt s i a)[i.1]'(by rw [length_insertAt]; exact i.isLt) = a := by
            simp only [insertAt_def]
            have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le_len
            rw [List.getElem_append_right (by omega)]; simp [htk]
          have h_eq_succ : (i.1 : ℤ) = i_bi + 1 := by dsimp [i_bi]; ring
          have h_not_le : ¬ (i_bi + 1 ≤ i_bi) := by omega
          simp only [hget_ins, h_eq_succ, h_not_le, ↓reduceIte]; rfl
        · have hidx_s : idx - 1 < s.length := by
            have := h1; simp only [List.length_map, length_insertAt] at this; omega
          have hget_ins : (insertAt s i a)[idx]'(by rw [length_insertAt]; omega) =
              s[idx - 1]'hidx_s := by
            simp only [insertAt_def]
            have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le_len
            have hlen_ge : (s.take i.1).length ≤ idx := by omega
            rw [List.getElem_append_right hlen_ge]
            have hsub : idx - (s.take i.1).length = (idx - 1 - i.1) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
          rw [hget_ins, ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
          have hget_bi : (s.map (liftFinToInt r N))[idx - 1]'(by simp [hidx_s]) =
              (InfiniteWord.biSlice (biInfiniteWord r p) 0 (N * (r * p)))[idx - 1]'(by
                rw [InfiniteWord.length_biSlice, ← hs_len]; exact hidx_s) := by congr 1
          rw [List.getElem_map, InfiniteWord.getElem_biSlice, zero_add] at hget_bi
          have hcast_sub : ((idx : ℤ) - 1) = ((idx - 1 : ℕ) : ℤ) := by omega
          rw [hcast_sub]; exact hget_bi
    rcases a with c | k
    · left
      intro hsp_ins
      rw [isRSparse_iff_forall_lt] at hsp_ins
      let m₁ := i.1 - 1 - (i.1 - 1 - c.1) % r
      let m₂ := m₁ + r
      have hc_lt : c.1 < r := by have := c.isLt; omega
      have hc_le_i1 : c.1 ≤ i.1 - 1 := by
        have h1 : r ≤ margin * (r * p) :=
          le_trans (Nat.le_mul_of_pos_right r hp1)
            (Nat.le_mul_of_pos_left _ (by dsimp [margin]; omega))
        omega
      have hmod_lt_r : (i.1 - 1 - c.1) % r < r := Nat.mod_lt _ (by omega)
      have hm₁_le : m₁ ≤ i.1 - 1 := by dsimp [m₁]; omega
      have hm₂_lt_len : m₂ + 1 < (insertAt s i (Sum.inl c)).length := by
        rw [length_insertAt, hs_len]
        have h2 : (N - margin) * (r * p) + r ≤ N * (r * p) := by
          have hN_sub : N - margin + 1 ≤ N := by dsimp [margin] at hN ⊢; omega
          calc (N - margin) * (r * p) + r
              ≤ (N - margin) * (r * p) + r * p :=
                Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp1) _
            _ = (N - margin + 1) * (r * p) := by rw [Nat.add_one_mul]
            _ ≤ N * (r * p) := Nat.mul_le_mul_right _ hN_sub
        dsimp [m₂, m₁]; omega
      have hm₁_mod : m₁ % r = c.1 := by
        have hdiv := Nat.div_add_mod (i.1 - 1 - c.1) r
        have : m₁ = c.1 + r * ((i.1 - 1 - c.1) / r) := by dsimp [m₁]; omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
      have hm₂_mod : m₂ % r = c.1 := by dsimp [m₂]; rw [Nat.add_mod_right, hm₁_mod]
      have h_at_m₁ : (insertAt s i (Sum.inl c))[m₁]'(by omega) = Sum.inl c := by
        have hm₁_s : m₁ < s.length := by
          rw [length_insertAt] at hm₂_lt_len; dsimp [m₂] at hm₂_lt_len; omega
        have hget : (insertAt s i (Sum.inl c))[m₁]'(by omega) = s[m₁]'hm₁_s := by
          simp only [insertAt_def]
          rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        rw [hget]
        have hrem_mod : (m₁ % (r * p)) % r = c.1 := by
          have h1 : m₁ % (r * p) + r * (p * (m₁ / (r * p))) = m₁ := by
            have := Nat.div_add_mod m₁ (r * p); linarith
          have h2 : m₁ % r = ((m₁ % (r * p)) + r * (p * (m₁ / (r * p)))) % r :=
            congrArg (· % r) h1.symm
          rw [Nat.add_mul_mod_self_left] at h2; omega
        have hlt_r1 : (m₁ % (r * p)) % r < r - 1 := by rw [hrem_mod]; exact c.isLt
        simp only [s, finiteInfSeqBlockWord, List.getElem_ofFn, hr2', ↓reduceIte, hlt_r1,
          ↓reduceDIte]
        congr 1; ext; exact hrem_mod
      have h_at_i : (insertAt s i (Sum.inl c))[i.1]'(by rw [length_insertAt]; exact i.isLt) =
          Sum.inl c := by
        simp only [insertAt_def]
        have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le_len
        rw [List.getElem_append_right (by omega)]; simp [htk]
      have h_at_m₂ : (insertAt s i (Sum.inl c))[m₂ + 1]'hm₂_lt_len = Sum.inl c := by
        have hm₂_s : m₂ < s.length := by rw [length_insertAt] at hm₂_lt_len; omega
        have hget : (insertAt s i (Sum.inl c))[m₂ + 1]'hm₂_lt_len = s[m₂]'hm₂_s := by
          simp only [insertAt_def]
          have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le_len
          have hlen_ge : (s.take i.1).length ≤ m₂ + 1 := by dsimp [m₂, m₁]; omega
          rw [List.getElem_append_right hlen_ge]
          have hsub : m₂ + 1 - (s.take i.1).length = (m₂ - i.1) + 1 := by dsimp [m₂, m₁]; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; dsimp [m₂, m₁]; omega
        rw [hget]
        have hrem_mod : (m₂ % (r * p)) % r = c.1 := by
          have h1 : m₂ % (r * p) + r * (p * (m₂ / (r * p))) = m₂ := by
            have := Nat.div_add_mod m₂ (r * p); linarith
          have h2 : m₂ % r = ((m₂ % (r * p)) + r * (p * (m₂ / (r * p)))) % r :=
            congrArg (· % r) h1.symm
          rw [Nat.add_mul_mod_self_left] at h2; omega
        have hlt_r1 : (m₂ % (r * p)) % r < r - 1 := by rw [hrem_mod]; exact c.isLt
        simp only [s, finiteInfSeqBlockWord, List.getElem_ofFn, hr2', ↓reduceIte, hlt_r1,
          ↓reduceDIte]
        congr 1; ext; exact hrem_mod
      have hm₁_lt_ins : m₁ < (insertAt s i (Sum.inl c)).length := by
        dsimp [m₂] at hm₂_lt_len; omega
      by_cases hd1 : i.1 - m₁ < r
      · exact hsp_ins ⟨m₁, hm₁_lt_ins⟩ ⟨i.1, by rw [length_insertAt]; exact i.isLt⟩
          (by change m₁ < i.1; omega) hd1 (h_at_m₁.trans h_at_i.symm)
      · exact hsp_ins ⟨i.1, by rw [length_insertAt]; exact i.isLt⟩ ⟨m₂ + 1, hm₂_lt_len⟩
          (by change i.1 < m₂ + 1; dsimp [m₂, m₁]; omega)
          (by dsimp [m₂, m₁] at hd1 ⊢; omega) (h_at_i.trans h_at_m₂.symm)
    · by_cases hsp_ins : IsRSparse r (insertAt s i (Sum.inr k))
      · right
        obtain ⟨hk_lo, hk_hi⟩ := hk_in k rfl
        have hsp_bi_slice : IsRSparse r
            (InfiniteWord.biSlice (insertAtBi (biInfiniteWord r p) i_bi a_bi) 0
              (N * (r * p) + 1)) := by
          rw [← hmap_ins]
          exact hsp_ins.map_of_injOn (fun _ _ _ _ h ↦ liftFinToInt_injective r N h)
        let B : ℤ := (r : ℤ) * (p : ℤ)
        have hB_zpos : 0 < B := by positivity
        have hk_lo_z : (margin : ℤ) * B ≤ (k.1 : ℤ) * B :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lo) (le_of_lt hB_zpos)
        have hk_hi_z : (k.1 : ℤ) * B + B ≤ ((N - margin : ℕ) : ℤ) * B := by
          have : ((k.1 + 1 : ℕ) : ℤ) * B ≤ ((N - margin : ℕ) : ℤ) * B :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_hi) (le_of_lt hB_zpos)
          push_cast at this; linarith only [this]
        have hi_lo_z : (margin : ℤ) * B ≤ i_bi + 1 := by
          dsimp [i_bi, B, margin]; rw [sub_add_cancel]; exact_mod_cast hi_lb'
        have hi_hi_z : i_bi + 1 ≤ ((N - margin : ℕ) : ℤ) * B := by
          dsimp [i_bi, B, margin]; rw [sub_add_cancel]; exact_mod_cast hi_ub'
        have hN_hi_z : ((N - margin : ℕ) : ℤ) * B + (margin : ℤ) * B ≤ (N : ℤ) * B := by
          have : (N - margin + margin : ℕ) ≤ N := by dsimp [margin] at hN ⊢; omega
          have hmul : ((N - margin + margin : ℕ) : ℤ) * B ≤ (N : ℤ) * B :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast this) (le_of_lt hB_zpos)
          push_cast at hmul; linarith only [hmul]
        have hmB_ge : (margin : ℤ) * (r : ℤ) ≤ (margin : ℤ) * B :=
          mul_le_mul_of_nonneg_left
            (by have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℤ).mpr hp1)
                  (by omega : (0 : ℤ) ≤ (r : ℤ))
                simpa [B] using this) (by positivity)
        have hm_pos : (0 : ℤ) < (margin : ℤ) * B := by positivity
        obtain ⟨g, hg_strict, hg_val, hg_bounds⟩ :=
          exists_strictMono_insertAtBi_inr hr2 hp1 i_bi (k.1 : ℤ) 0 ((N : ℤ) * B + 1)
            (by linarith only [hm_pos, hk_lo_z])
            (by linarith only [hm_pos, hi_lo_z])
            (by linarith only [hk_hi_z, hN_hi_z, hm_pos])
            (by linarith only [hi_hi_z, hN_hi_z, hm_pos])
            (fun p₁ q₁ hp0 hpq hqN hdiff ↦ by
              have hqN' : q₁ < ((N * (r * p) + 1 : ℕ) : ℤ) := by
                dsimp [B] at hqN; push_cast; linarith only [hqN]
              have hp_nat : p₁.toNat < N * (r * p) + 1 := by omega
              have hq_nat : q₁.toNat < N * (r * p) + 1 := by omega
              have hsp_pair := isRSparse_iff_forall_lt.mp hsp_bi_slice
                ⟨p₁.toNat, by rw [InfiniteWord.length_biSlice]; exact hp_nat⟩
                ⟨q₁.toNat, by rw [InfiniteWord.length_biSlice]; exact hq_nat⟩
                (by change p₁.toNat < q₁.toNat; omega) (by change q₁.toNat - p₁.toNat < r; omega)
              simp only [Fin.getElem_fin, InfiniteWord.getElem_biSlice, zero_add] at hsp_pair
              have hp_eq : ((p₁.toNat : ℕ) : ℤ) = p₁ := Int.toNat_of_nonneg hp0
              have hq_eq : ((q₁.toNat : ℕ) : ℤ) = q₁ := Int.toNat_of_nonneg (by omega)
              rwa [hp_eq, hq_eq] at hsp_pair)
        let W_left := u.length * (r - 1)
        let W_len := r * (p + 1) + 2 * W_left
        have hr1_pos : (0 : ℤ) < ((r - 1 : ℕ) : ℤ) := by omega
        let B1 : ℤ := (r : ℤ) * ((p + 1 : ℕ) : ℤ)
        obtain ⟨e, he⟩ := hp1_cont
        let f_idx : Fin u.length → ℤ := fun t ↦
          if e t < 0 then
            -((u.length - t.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) + (e t) % ((r - 1 : ℕ) : ℤ)
          else if e t < B1 then e t
          else B1 + (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) + (e t - B1) % ((r - 1 : ℕ) : ℤ)
        have hW_span : -(W_left : ℤ) + (W_len : ℤ) =
            B1 + (u.length : ℤ) * ((r - 1 : ℕ) : ℤ) := by
          dsimp [W_len, W_left, B1]; ring
        have hW_left_nonneg : (0 : ℤ) ≤ (W_left : ℤ) := Nat.cast_nonneg _
        have hB1_pos : (0 : ℤ) < B1 := by dsimp [B1]; positivity
        have hf_bounds : ∀ t : Fin u.length,
            -(W_left : ℤ) ≤ f_idx t ∧ f_idx t < -(W_left : ℤ) + (W_len : ℤ) := by
          intro t; dsimp only [f_idx]
          split_ifs with hneg hwin
          · have hm_nn := Int.emod_nonneg (e t) (ne_of_gt hr1_pos)
            have hm_lt := Int.emod_lt_of_pos (e t) hr1_pos
            have ht_le : (u.length - t.1 : ℕ) ≤ u.length := Nat.sub_le _ _
            have ht_pos : 1 ≤ u.length - t.1 := by have := t.isLt; omega
            have hmul1 : ((u.length - t.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) ≤ (W_left : ℤ) := by
              have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_le) (le_of_lt hr1_pos)
              dsimp only [W_left]; rw [Nat.cast_mul]; exact this
            have hmul2 : ((r - 1 : ℕ) : ℤ) ≤
                ((u.length - t.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) := by
              have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_pos) (le_of_lt hr1_pos)
              simpa using this
            have hu_nn : (0 : ℤ) ≤ (u.length : ℤ) * ((r - 1 : ℕ) : ℤ) := by positivity
            rw [hW_span]
            constructor <;> linarith only [hm_nn, hm_lt, hmul1, hmul2, hB1_pos, hu_nn]
          · have hu_nn : (0 : ℤ) ≤ (u.length : ℤ) * ((r - 1 : ℕ) : ℤ) := by positivity
            rw [hW_span]
            constructor <;> linarith only [hneg, hwin, hW_left_nonneg, hu_nn]
          · have hm_nn := Int.emod_nonneg (e t - B1) (ne_of_gt hr1_pos)
            have hm_lt := Int.emod_lt_of_pos (e t - B1) hr1_pos
            have ht1 : t.1 + 1 ≤ u.length := t.isLt
            have hmul : ((t.1 + 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) ≤
                (u.length : ℤ) * ((r - 1 : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht1) (le_of_lt hr1_pos)
            push_cast at hmul
            have ht_nn : (0 : ℤ) ≤ (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) := by positivity
            rw [hW_span]
            constructor <;> linarith only [hW_left_nonneg, hB1_pos, ht_nn, hm_nn, hm_lt, hmul]
        have hf_strict : StrictMono f_idx := by
          intro t₁ t₂ ht12
          have he12 : e t₁ < e t₂ := e.strictMono ht12
          have ht12_nat : t₁.1 < t₂.1 := ht12
          have hf_neg_lt0 : ∀ t : Fin u.length, e t < 0 → f_idx t < 0 := fun t ht_neg ↦ by
            dsimp only [f_idx]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_neg h)]
            have hm_lt := Int.emod_lt_of_pos (e t) hr1_pos
            have ht_pos : 1 ≤ u.length - t.1 := by have := t.isLt; omega
            have hmul : ((r - 1 : ℕ) : ℤ) ≤ ((u.length - t.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) := by
              have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_pos) (le_of_lt hr1_pos)
              simpa using this
            linarith only [hm_lt, hmul]
          have hf_pos_geB : ∀ t : Fin u.length, ¬ e t < 0 → ¬ e t < B1 → B1 ≤ f_idx t :=
            fun t ht0 htB ↦ by
              dsimp only [f_idx]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht0),
                ite_eq_right_iff.mpr (fun h ↦ absurd h htB)]
              have hm_nn := Int.emod_nonneg (e t - B1) (ne_of_gt hr1_pos)
              have ht_nn : (0 : ℤ) ≤ (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) := by positivity
              linarith only [hm_nn, ht_nn]
          by_cases h1n : e t₁ < 0
          · by_cases h2n : e t₂ < 0
            · dsimp only [f_idx]; simp only [h1n, h2n, ↓reduceIte]
              have hm1_lt := Int.emod_lt_of_pos (e t₁) hr1_pos
              have hm2_nn := Int.emod_nonneg (e t₂) (ne_of_gt hr1_pos)
              have hsub_lt : u.length - t₂.1 + 1 ≤ u.length - t₁.1 := by have := t₂.isLt; omega
              have hmul_le : ((u.length - t₂.1 + 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) ≤
                  ((u.length - t₁.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub_lt) (le_of_lt hr1_pos)
              push_cast at hmul_le; linarith only [hm1_lt, hm2_nn, hmul_le]
            · have hf1 := hf_neg_lt0 t₁ h1n
              by_cases h2w : e t₂ < B1
              · dsimp only [f_idx]; simp only [h2n, h2w, ↓reduceIte]; linarith only [hf1, h2n]
              · have hf2 := hf_pos_geB t₂ h2n h2w; linarith only [hf1, hf2, hB1_pos]
          · have h2n : ¬ e t₂ < 0 := by linarith only [h1n, he12]
            by_cases h1w : e t₁ < B1
            · have hf1 : f_idx t₁ = e t₁ := by dsimp [f_idx]; simp [h1n, h1w]
              by_cases h2w : e t₂ < B1
              · have hf2 : f_idx t₂ = e t₂ := by dsimp [f_idx]; simp [h2n, h2w]
                linarith only [hf1, hf2, he12]
              · have hf2 := hf_pos_geB t₂ h2n h2w; linarith only [hf1, h1w, hf2]
            · have h2w : ¬ e t₂ < B1 := by linarith only [h1w, he12]
              dsimp only [f_idx]; simp only [h1n, h1w, h2n, h2w, ↓reduceIte]
              have hm1_lt := Int.emod_lt_of_pos (e t₁ - B1) hr1_pos
              have hm2_nn := Int.emod_nonneg (e t₂ - B1) (ne_of_gt hr1_pos)
              have hmul_le : ((t₁.1 + 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) ≤
                  (t₂.1 : ℤ) * ((r - 1 : ℕ) : ℤ) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht12_nat) (le_of_lt hr1_pos)
              push_cast at hmul_le; linarith only [hm1_lt, hm2_nn, hmul_le]
        have hf_val : ∀ t : Fin u.length,
            periodicBlockWord r (p + 1) (f_idx t) = periodicBlockWord r (p + 1) (e t) := by
          intro t; dsimp only [f_idx]
          split_ifs with hneg hwin
          · have hm_nn := Int.emod_nonneg (e t) (ne_of_gt hr1_pos)
            have hm_lt := Int.emod_lt_of_pos (e t) hr1_pos
            have ht_pos : 1 ≤ u.length - t.1 := by have := t.isLt; omega
            have hmul : ((r - 1 : ℕ) : ℤ) ≤ ((u.length - t.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) := by
              have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_pos) (le_of_lt hr1_pos)
              simpa using this
            have hlt0 : -((u.length - t.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) +
                (e t) % ((r - 1 : ℕ) : ℤ) < 0 := by linarith only [hm_lt, hmul]
            have hmod : (-((u.length - t.1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) +
                (e t) % ((r - 1 : ℕ) : ℤ)) % ((r - 1 : ℕ) : ℤ) =
                (e t) % ((r - 1 : ℕ) : ℤ) := by
              rw [Int.add_comm, Int.mul_comm _ ((r - 1 : ℕ) : ℤ), Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt hm_nn hm_lt]
            simp only [periodicBlockWord_apply, hr2, ↓reduceDIte, ↓reduceIte, hlt0, hneg, hmod]
          · rfl
          · have hm_nn := Int.emod_nonneg (e t - B1) (ne_of_gt hr1_pos)
            have hm_lt := Int.emod_lt_of_pos (e t - B1) hr1_pos
            have ht_nn : (0 : ℤ) ≤ (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) := by positivity
            have hgeB : B1 ≤ B1 + (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) +
                (e t - B1) % ((r - 1 : ℕ) : ℤ) := by linarith only [ht_nn, hm_nn]
            have hnot_neg_f : ¬ B1 + (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) +
                (e t - B1) % ((r - 1 : ℕ) : ℤ) < 0 := by linarith only [hB1_pos, hgeB]
            have hnot_win_f : ¬ B1 + (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) +
                (e t - B1) % ((r - 1 : ℕ) : ℤ) < (r : ℤ) * ((p + 1 : ℕ) : ℤ) := by
              dsimp [B1] at hgeB ⊢; linarith only [hgeB]
            have hnot_win_e : ¬ e t < (r : ℤ) * ((p + 1 : ℕ) : ℤ) := hwin
            have hmod : (B1 + (t.1 : ℤ) * ((r - 1 : ℕ) : ℤ) +
                (e t - B1) % ((r - 1 : ℕ) : ℤ) - ((p + 1 : ℕ) : ℤ)) % ((r - 1 : ℕ) : ℤ) =
                (e t - ((p + 1 : ℕ) : ℤ)) % ((r - 1 : ℕ) : ℤ) := by
              have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
              rw [hcast]
              have h1 : B1 + (t.1 : ℤ) * ((r : ℤ) - 1) + (e t - B1) % ((r : ℤ) - 1) -
                  ((p + 1 : ℕ) : ℤ) =
                  (e t - B1) % ((r : ℤ) - 1) + ((r : ℤ) - 1) * (((p + 1 : ℕ) : ℤ) + (t.1 : ℤ)) := by
                dsimp [B1]; ring
              have h2 : e t - B1 =
                  (e t - ((p + 1 : ℕ) : ℤ)) + ((r : ℤ) - 1) * (-((p + 1 : ℕ) : ℤ)) := by
                dsimp [B1]; ring
              rw [hcast] at hm_nn hm_lt
              rw [h1, Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt hm_nn hm_lt,
                h2, Int.add_mul_emod_self_left]
            simp only [periodicBlockWord_apply, hr2, ↓reduceDIte, ↓reduceIte, hnot_neg_f,
              hnot_win_f, hneg, hnot_win_e, hmod]
        have hg_in_slice : ∀ t : Fin u.length,
            0 ≤ g (f_idx t) ∧ g (f_idx t) < ((N * (r * p) + 1 : ℕ) : ℤ) := by
          intro t
          have hb_f := hf_bounds t
          have hhi_eq : -(W_left : ℤ) + (W_len : ℤ) =
              ((r * (p + 1) + u.length * (r - 1) : ℕ) : ℤ) := by
            dsimp [W_len, W_left]; omega
          have hb_g := hg_bounds u.length (f_idx t) hb_f.1 (hhi_eq ▸ hb_f.2)
          have hmin_ge : (margin : ℤ) * B ≤ min ((k.1 : ℤ) * B) (i_bi + 1) :=
            le_min hk_lo_z hi_lo_z
          have hmax_le : max ((k.1 : ℤ) * B + B) (i_bi + 1) ≤ ((N - margin : ℕ) : ℤ) * B :=
            max_le hk_hi_z hi_hi_z
          have hmargin_eq : ((u.length + 2 : ℕ) : ℤ) = (margin : ℤ) := rfl
          rw [hmargin_eq] at hb_g
          have hNB_eq : (N : ℤ) * B = ((N * (r * p) : ℕ) : ℤ) := by
            simp only [B, Nat.cast_mul]
          rw [hNB_eq] at hN_hi_z
          dsimp [B] at hmin_ge hmax_le hN_hi_z hmB_ge
          push_cast
          exact ⟨by linarith only [hb_g.1, hmin_ge, hmB_ge],
            by linarith only [hb_g.2, hmax_le, hmB_ge, hN_hi_z]⟩
        have hg_toNat_lt : ∀ t : Fin u.length, (g (f_idx t)).toNat < N * (r * p) + 1 :=
          fun t ↦ Int.ofNat_lt.mp <| by
            have hb := hg_in_slice t
            rw [Int.toNat_of_nonneg hb.1]; exact hb.2
        let lift : Fin (r - 1) ⊕ Unit → Fin (r - 1) ⊕ ℤ := fun s ↦
          match s with | Sum.inl z => Sum.inl z | Sum.inr () => Sum.inr (k.1 : ℤ)
        have hlift_inj : Function.Injective lift := by
          intro a b hab
          rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
          · exact congrArg Sum.inl (Sum.inl.inj hab)
          · exact nomatch hab
          · exact nomatch hab
          · rfl
        let emb_idx : Fin u.length →
            Fin ((insertAt s i (Sum.inr k)).map (liftFinToInt r N)).length := fun t ↦
          ⟨(g (f_idx t)).toNat, by
            rw [List.length_map, length_insertAt, hs_len]; exact hg_toNat_lt t⟩
        have hemb_strict : StrictMono emb_idx := fun t₁ t₂ ht ↦ by
          change (g (f_idx t₁)).toNat < (g (f_idx t₂)).toNat
          have hb1 := hg_in_slice t₁; have hb2 := hg_in_slice t₂
          have hlt := hg_strict (hf_strict ht)
          omega
        have hcont_map : ContainsSeqCopy ((insertAt s i (Sum.inr k)).map (liftFinToInt r N)) u := by
          rw [containsSeqCopy_iff_exists_orderEmbedding]
          refine ⟨OrderEmbedding.ofStrictMono emb_idx hemb_strict, fun t₁ t₂ ↦ ?_⟩
          simp only [OrderEmbedding.coe_ofStrictMono, Fin.getElem_fin, emb_idx]
          have get_slice : ∀ t : Fin u.length,
              ((insertAt s i (Sum.inr k)).map (liftFinToInt r N))[(g (f_idx t)).toNat]'(by
                rw [List.length_map, length_insertAt, hs_len]; exact hg_toNat_lt t) =
                insertAtBi (biInfiniteWord r p) i_bi a_bi (g (f_idx t)) := by
            intro t
            have hb := hg_in_slice t
            have hget : ((insertAt s i (Sum.inr k)).map (liftFinToInt r N))[(g (f_idx t)).toNat]'(by
                rw [List.length_map, length_insertAt, hs_len]; exact hg_toNat_lt t) =
                (InfiniteWord.biSlice (insertAtBi (biInfiniteWord r p) i_bi a_bi) 0
                  (N * (r * p) + 1))[(g (f_idx t)).toNat]'(by
                    rw [InfiniteWord.length_biSlice]; exact hg_toNat_lt t) := by congr 1
            rw [InfiniteWord.getElem_biSlice, zero_add] at hget
            have hcast : (((g (f_idx t)).toNat : ℕ) : ℤ) = g (f_idx t) := Int.toNat_of_nonneg hb.1
            rwa [hcast] at hget
          rw [get_slice t₁, get_slice t₂]
          have hv1 : insertAtBi (biInfiniteWord r p) i_bi a_bi (g (f_idx t₁)) =
              lift (periodicBlockWord r (p + 1) (e t₁)) := by
            dsimp only [a_bi, liftFinToInt]
            rw [hg_val, hf_val t₁]
            cases periodicBlockWord r (p + 1) (e t₁) <;> rfl
          have hv2 : insertAtBi (biInfiniteWord r p) i_bi a_bi (g (f_idx t₂)) =
              lift (periodicBlockWord r (p + 1) (e t₂)) := by
            dsimp only [a_bi, liftFinToInt]
            rw [hg_val, hf_val t₂]
            cases periodicBlockWord r (p + 1) (e t₂) <;> rfl
          rw [hv1, hv2, hlift_inj.eq_iff]
          exact he t₁ t₂
        have hinj_ins : Set.InjOn (liftFinToInt r N) {z | z ∈ insertAt s i (Sum.inr k)} :=
          fun _ _ _ _ h ↦ liftFinToInt_injective r N h
        rwa [containsSeqCopy_map_of_injOn hinj_ins] at hcont_map
      · left; exact hsp_ins

end Papers.arxiv_2512_17683
