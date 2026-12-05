module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RestrictedGrowthSections
public import Papers.arxiv_2504_03013.WordAscGF
public import Papers.arxiv_2504_03013.WordDefs

/-!
# Section Decomposition for $a(a+s)$ on Set Partitions

This module defines the $a(a+s)$ adjacency statistic on restricted growth sequences and finite set
partitions, the distribution polynomial `partitionAscPoly`, the generating function
`partitionAscGenFun` ($P_k(x; q)$), and the section generating functions $E_j(x)$, $E'_j(x)$, and
$D_j(x; q)$ from Section 4 of `main.tex` (`arXiv:2504.03013`). It
proves the block-section factorization for both $s \ge 2$ and $s = 1$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped Polynomial PowerSeries

/-! ## Adjacency statistic on set partitions and restricted growth sequences -/

/-- Number of indices $i$ with $\pi(i+1) = \pi(i) + s$ in a restricted growth sequence $\pi$. -/
def rgfAscDiffCount (s : ℕ) {n : ℕ} (r : Combinatorics.RestrictedGrowthSeq n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - 1) ↦
    r ⟨i.1 + 1, by omega⟩ = r ⟨i.1, by omega⟩ + s)).card

theorem rgfAscDiffCount_def (s : ℕ) {n : ℕ} (r : Combinatorics.RestrictedGrowthSeq n) :
    rgfAscDiffCount s r =
      (Finset.univ.filter (fun i : Fin (n - 1) ↦
        r ⟨i.1 + 1, by omega⟩ = r ⟨i.1, by omega⟩ + s)).card :=
  (rfl)

@[simp]
theorem rgfAscDiffCount_zero (s : ℕ) (r : Combinatorics.RestrictedGrowthSeq 0) :
    rgfAscDiffCount s r = 0 := by
  simp [rgfAscDiffCount_def]

@[simp]
theorem rgfAscDiffCount_one (s : ℕ) (r : Combinatorics.RestrictedGrowthSeq 1) :
    rgfAscDiffCount s r = 0 := by
  simp [rgfAscDiffCount_def]

theorem rgfAscDiffCount_eq_zero_of_numBlocks_le {s n : ℕ}
    (r : Combinatorics.RestrictedGrowthSeq n) (hr : r.numBlocks ≤ s) :
    rgfAscDiffCount s r = 0 := by
  rw [rgfAscDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hlt := r.apply_lt_numBlocks ⟨i.1 + 1, by omega⟩
  omega

/-- Number of occurrences of $a(a+s)$ in the canonical sequential form of a set partition $P$. -/
noncomputable def partitionAscDiffCount (s : ℕ) {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  rgfAscDiffCount s (Finpartition.equivRestrictedGrowthSeq n P)

theorem partitionAscDiffCount_def (s : ℕ) {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionAscDiffCount s P = rgfAscDiffCount s (Finpartition.equivRestrictedGrowthSeq n P) :=
  (rfl)

/-- Distribution polynomial $\sum_{\pi \in \mathcal{P}_{n,k}} q^{\mathrm{occ}_{a(a+s)}(\pi)}$
on set partitions of `Fin n` with `k` blocks. -/
noncomputable def partitionAscPoly (R : Type*) [CommSemiring R] (n k s : ℕ) (q : R) : R :=
  ∑ P ∈ Finset.univ.filter
    (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k),
    q ^ partitionAscDiffCount s P

theorem partitionAscPoly_def (R : Type*) [CommSemiring R] (n k s : ℕ) (q : R) :
    partitionAscPoly R n k s q =
      ∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k),
        q ^ partitionAscDiffCount s P :=
  (rfl)

theorem partitionAscPoly_eq_sum_rgf (R : Type*) [CommSemiring R] (n k s : ℕ) (q : R) :
    partitionAscPoly R n k s q =
      ∑ r ∈ Finset.univ.filter (fun r : Combinatorics.RestrictedGrowthSeq n ↦ r.numBlocks = k),
        q ^ rgfAscDiffCount s r := by
  rw [partitionAscPoly_def]
  refine Finset.sum_bij (fun P _ ↦ Finpartition.equivRestrictedGrowthSeq n P)
    (fun P hP ↦ ?_)
    (fun _ _ _ _ h ↦ (Finpartition.equivRestrictedGrowthSeq n).injective h)
    (fun r hr ↦ ⟨(Finpartition.equivRestrictedGrowthSeq n).symm r, ?_,
      (Finpartition.equivRestrictedGrowthSeq n).apply_symm_apply r⟩)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finpartition.numBlocks_equivRestrictedGrowthSeq] at hP ⊢
    exact hP
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [← Finpartition.numBlocks_equivRestrictedGrowthSeq,
      (Finpartition.equivRestrictedGrowthSeq n).apply_symm_apply]
    exact hr

/-- For $k \le s$, no partition in $\mathcal{P}_{n,k}$ contains an occurrence of $a(a+s)$, so
the distribution polynomial reduces to the Stirling number $S(n, k)$. -/
theorem partitionAscPoly_eq_stirling_of_le (R : Type*) [CommSemiring R] {n k s : ℕ}
    (hk : k ≤ s) (q : R) :
    partitionAscPoly R n k s q = (n.stirlingSecond k : R) := by
  rw [partitionAscPoly_eq_sum_rgf]
  have hsum :
      (∑ r ∈ Finset.univ.filter (fun r : Combinatorics.RestrictedGrowthSeq n ↦ r.numBlocks = k),
        q ^ rgfAscDiffCount s r) =
      ∑ _r ∈ Finset.univ.filter (fun r : Combinatorics.RestrictedGrowthSeq n ↦ r.numBlocks = k),
        (1 : R) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hnb : r.numBlocks = k := (Finset.mem_filter.mp hr).2
    rw [rgfAscDiffCount_eq_zero_of_numBlocks_le r (hnb ▸ hk), pow_zero]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
    Combinatorics.RestrictedGrowthSeq.card_filter_numBlocks_eq_stirlingSecond]

@[simp]
theorem partitionAscPoly_one (R : Type*) [CommSemiring R] (n k s : ℕ) :
    partitionAscPoly R n k s 1 = (n.stirlingSecond k : R) := by
  rw [partitionAscPoly_eq_sum_rgf]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Combinatorics.RestrictedGrowthSeq.card_filter_numBlocks_eq_stirlingSecond]

/-- Ordinary generating function $P_k(x; q) = \sum_{n \ge 0} P_{n,k}(q) x^n$. -/
noncomputable def partitionAscGenFun (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) : R⟦X⟧ :=
  PowerSeries.mk (partitionAscPoly R · k s q)

theorem partitionAscGenFun_def (R : Type*) [CommSemiring R] (k s : ℕ) (q : R) :
    partitionAscGenFun R k s q = PowerSeries.mk (partitionAscPoly R · k s q) :=
  (rfl)

@[simp]
theorem coeff_partitionAscGenFun (R : Type*) [CommSemiring R] (n k s : ℕ) (q : R) :
    PowerSeries.coeff n (partitionAscGenFun R k s q) = partitionAscPoly R n k s q := by
  rw [partitionAscGenFun_def, PowerSeries.coeff_mk]

@[simp]
theorem partitionAscGenFun_one (R : Type*) [CommSemiring R] (k s : ℕ) :
    partitionAscGenFun R k s 1 = PowerSeries.stirlingSecondOrdSeries R k := by
  ext n
  rw [coeff_partitionAscGenFun, partitionAscPoly_one, PowerSeries.coeff_stirlingSecondOrdSeries]

theorem partitionAscGenFun_eq_stirling_of_le (R : Type*) [CommSemiring R] {k s : ℕ}
    (hk : k ≤ s) (q : R) :
    partitionAscGenFun R k s q = PowerSeries.stirlingSecondOrdSeries R k := by
  ext n
  rw [coeff_partitionAscGenFun, partitionAscPoly_eq_stirling_of_le R hk q,
    PowerSeries.coeff_stirlingSecondOrdSeries]

/-! ## Section decomposition of restricted growth sequences -/

/-- Boundary contribution of section `j` (with tail length `m` and tail word `w`) to
`rgfAscDiffCount s` for `1 ≤ s`. -/
private def sectionBoundaryAsc (s k : ℕ) (j : Fin k) (m : ℕ) (w : Word (j.1 + 1) m) : ℕ :=
  if j.1 + 1 < k then
    if h : 0 < m then
      if (w ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ : ℕ) + s = j.1 + 1 then 1 else 0
    else if s = 1 then 1 else 0
  else 0

private theorem rgfAscDiffCount_eq_sum_blockSections {s n k : ℕ} (hs : 1 ≤ s)
    (r : {r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k}) :
    rgfAscDiffCount s r.1 =
      ∑ j : Fin k,
        (ascDiffCount s ((Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv n k r).2 j) +
          sectionBoundaryAsc s k j
            ((Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv n k r).1.1 j)
            ((Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv n k r).2 j)) := by
  classical
  let bs := Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv n k r
  let e : (j : Fin r.1.numBlocks) × Fin (r.1.sectionLen j + 1) ≃ Fin n := r.1.sectionPosEquiv
  cases n with
  | zero =>
    have hk0 : k = 0 := by rw [← r.2, r.1.numBlocks_zero]
    subst hk0
    simp
  | succ m =>
    let P : (j : Fin r.1.numBlocks) × Fin (r.1.sectionLen j + 1) → Prop := fun p ↦
      ∃ hlt : (e p).1 + 1 < m + 1, r.1 ⟨(e p).1 + 1, hlt⟩ = r.1 (e p) + s
    have hcard_eq : rgfAscDiffCount s r.1 =
        ∑ p : (j : Fin r.1.numBlocks) × Fin (r.1.sectionLen j + 1), if P p then 1 else 0 := by
      rw [rgfAscDiffCount_def, Finset.card_filter]
      have h1 : (∑ i : Fin (m + 1 - 1),
          if r.1 ⟨i.1 + 1, by omega⟩ = r.1 ⟨i.1, by omega⟩ + s then 1 else 0) =
          ∑ x : Fin (m + 1),
            if hlt : x.1 + 1 < m + 1 then
              if r.1 ⟨x.1 + 1, hlt⟩ = r.1 x + s then 1 else 0
            else 0 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last m : Fin (m + 1)).1 + 1 < m + 1) := by simp
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlast), add_zero]
        refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ fun i ↦ ?_
        have hlt : i.1 + 1 < m + 1 := by omega
        have hcast : (⟨i.1, by omega⟩ : Fin (m + 1)) =
            (finCongr (Nat.add_sub_cancel m 1) i).castSucc :=
          Fin.ext rfl
        have hcast1 : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) =
            ⟨(finCongr (Nat.add_sub_cancel m 1) i).castSucc.1 + 1, by simp [hlt]⟩ :=
          Fin.ext rfl
        rw [dite_eq_left_of_eq_true (eq_true (by simp [hlt])), hcast, hcast1]
      rw [h1]
      refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
      by_cases hlt : (e p).1 + 1 < m + 1
      · simp only [P, hlt, exists_true_left, ↓reduceDIte]
      · have hnotP : ¬ P p := fun ⟨h, _⟩ ↦ hlt h
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotP),
          dite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    rw [hcard_eq, Fintype.sum_sigma]
    refine Fintype.sum_equiv (finCongr r.2) _ _ fun j ↦ ?_
    let j' : Fin k := finCongr r.2 j
    have hj_cast : Fin.cast r.2.symm j' = j := by ext; rfl
    have hlen_eq : bs.1.1 j' = r.1.sectionLen j := by
      dsimp only [bs]
      rw [Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv_apply_len, hj_cast]
    have htail_val : ∀ (t : Fin (bs.1.1 j')),
        (bs.2 j' t : ℕ) = r.1 (e ⟨j, (Fin.cast hlen_eq t).succ⟩) := fun t ↦ by
      dsimp only [bs]
      rw [Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv_apply_tail]
      refine congrArg (fun x ↦ r.1 (e x)) (Sigma.ext hj_cast ?_)
      refine (Fin.heq_ext_iff (congrArg (fun x ↦ r.1.sectionLen x + 1) hj_cast)).mpr ?_
      simp
    have hsec :
        (∑ t : Fin (r.1.sectionLen j + 1), if P ⟨j, t⟩ then 1 else 0) =
          (∑ t : Fin (r.1.sectionLen j), if P ⟨j, t.castSucc⟩ then 1 else 0) +
            if P ⟨j, Fin.last (r.1.sectionLen j)⟩ then 1 else 0 :=
      Fin.sum_univ_castSucc _
    rw [hsec]
    congr 1
    · -- Intra-section occurrences equal `ascDiffCount s (bs.2 j')`
      by_cases hL0 : r.1.sectionLen j = 0
      · have hL' : bs.1.1 j' = 0 := hlen_eq.trans hL0
        have h0 : ascDiffCount s (bs.2 j') = 0 := by
          rw [ascDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          exact absurd i.isLt (by omega)
        have hsum0 : (∑ t : Fin (r.1.sectionLen j), if P ⟨j, t.castSucc⟩ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          exact absurd t.isLt (by omega)
        rw [hsum0, h0]
      · obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero hL0
        have hsum_L : (∑ t : Fin (r.1.sectionLen j), if P ⟨j, t.castSucc⟩ then 1 else 0) =
            ∑ t : Fin (L + 1), if P ⟨j, (Fin.cast hL.symm t).castSucc⟩ then 1 else 0 :=
          Fintype.sum_equiv (finCongr hL) _ _ fun t ↦ by
            have hcast : Fin.cast hL.symm (finCongr hL t) = t := by ext; rfl
            rw [hcast]
        rw [hsum_L, Fin.sum_univ_succ]
        have hzero : ¬ P ⟨j, (Fin.cast hL.symm (0 : Fin (L + 1))).castSucc⟩ := by
          rintro ⟨hlt, heq⟩
          have h0eq : (Fin.cast hL.symm (0 : Fin (L + 1))).castSucc =
              (0 : Fin (r.1.sectionLen j + 1)) := Fin.ext rfl
          simp only [h0eq] at hlt heq
          have hnot : ¬ ∃ j₁ : Fin r.1.numBlocks,
              r.1.firstPos j₁ = ⟨(e ⟨j, 0⟩).1 + 1, hlt⟩ := by
            rw [r.1.isFirstPos_succ_iff hlt]
            change (e.symm (e ⟨j, 0⟩)).2.1 ≠ r.1.sectionLen (e.symm (e ⟨j, 0⟩)).1
            rw [Equiv.symm_apply_apply]
            simp [hL]
          have hle := (r.1.sectionPosEquiv_symm_succ_of_not_isFirstPos hlt hnot).2
          have hhead : r.1 (e ⟨j, 0⟩) = j.1 := r.1.apply_sectionPosEquiv_zero j
          have hp1 : (e.symm (e ⟨j, 0⟩)).1 = j := by rw [Equiv.symm_apply_apply]
          rw [hp1] at hle
          have heq' : r.1 ⟨(e ⟨j, 0⟩).1 + 1, hlt⟩ = r.1 (e ⟨j, 0⟩) + s := heq
          omega
        have hzero_ite :
            (if P ⟨j, (Fin.cast hL.symm (0 : Fin (L + 1))).castSucc⟩ then 1 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hzero
        rw [hzero_ite, zero_add]
        rw [ascDiffCount_def, Finset.card_filter]
        have hL' : bs.1.1 j' - 1 = L := by omega
        refine (Fintype.sum_equiv (finCongr hL') _ _ fun t ↦ ?_).symm
        let idx1 : Fin (r.1.sectionLen j + 1) := (Fin.cast hL.symm (finCongr hL' t).succ).castSucc
        let idx2 : Fin (r.1.sectionLen j + 1) := (Fin.cast hL.symm (finCongr hL' t).succ).succ
        have hidx1_val : idx1.1 = t.1 + 1 := by simp [idx1]
        have hidx2_val : idx2.1 = t.1 + 2 := by simp [idx2]
        have hnext_eq : (e ⟨j, idx1⟩).1 + 1 < m + 1 := by
          have hfp := r.1.firstPos_lt_sectionEnd j
          have hend := r.1.sectionEnd_le j
          have hlen1 := r.1.sectionLen_add_one j
          rw [r.1.sectionPosEquiv_apply_val]
          dsimp only
          omega
        have hstep_pos : (⟨(e ⟨j, idx1⟩).1 + 1, hnext_eq⟩ : Fin (m + 1)) = e ⟨j, idx2⟩ := by
          apply Fin.ext
          dsimp only
          rw [r.1.sectionPosEquiv_apply_val, r.1.sectionPosEquiv_apply_val]
          dsimp only
          omega
        have hL_val : (bs.2 j' ⟨t.1, by omega⟩ : ℕ) = r.1 (e ⟨j, idx1⟩) := by
          rw [htail_val]
          refine congrArg (fun x ↦ r.1 (e ⟨j, x⟩)) (Fin.ext ?_)
          simp [hidx1_val]
        have hR_val : (bs.2 j' ⟨t.1 + 1, by omega⟩ : ℕ) = r.1 (e ⟨j, idx2⟩) := by
          rw [htail_val]
          refine congrArg (fun x ↦ r.1 (e ⟨j, x⟩)) (Fin.ext ?_)
          simp [hidx2_val]
        have hiff : ((bs.2 j' ⟨t.1 + 1, by omega⟩ : ℕ) = (bs.2 j' ⟨t.1, by omega⟩ : ℕ) + s) ↔
            P ⟨j, idx1⟩ := by
          rw [hL_val, hR_val]
          constructor
          · intro h
            exact ⟨hnext_eq, by rw [hstep_pos]; exact h⟩
          · rintro ⟨hlt, h⟩
            have hpos' : (⟨(e ⟨j, idx1⟩).1 + 1, hlt⟩ : Fin (m + 1)) = e ⟨j, idx2⟩ :=
              Fin.ext (by simpa using congrArg Fin.val hstep_pos)
            rw [← hpos']
            exact h
        exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · -- Boundary occurrence at the last element of section `j`
      dsimp only [sectionBoundaryAsc]
      have hj_lt_iff : j'.1 + 1 < k ↔ j.1 + 1 < r.1.numBlocks := by
        have hnb : r.1.numBlocks = k := r.2
        simp only [j', finCongr_apply, Fin.val_cast]
        omega
      by_cases hjlt : j'.1 + 1 < k
      · have hjlt' : j.1 + 1 < r.1.numBlocks := hj_lt_iff.mp hjlt
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjlt h)]
        have hnext_lt : (e ⟨j, Fin.last (r.1.sectionLen j)⟩).1 + 1 < m + 1 := by
          have hend := r.1.sectionEnd_le j
          have hlen1 := r.1.sectionLen_add_one j
          have hfp := r.1.firstPos_lt_sectionEnd j
          have hne_end : r.1.sectionEnd j < m + 1 := by
            rw [r.1.sectionEnd_def, dite_eq_left_of_eq_true (eq_true hjlt')]
            exact (r.1.firstPos ⟨j.1 + 1, hjlt'⟩).2
          rw [r.1.sectionPosEquiv_apply_val]
          dsimp only
          simp only [Fin.val_last]
          omega
        have hfirst : ∃ j₁ : Fin r.1.numBlocks,
            r.1.firstPos j₁ = ⟨(e ⟨j, Fin.last (r.1.sectionLen j)⟩).1 + 1, hnext_lt⟩ := by
          rw [r.1.isFirstPos_succ_iff hnext_lt]
          change (e.symm (e ⟨j, Fin.last (r.1.sectionLen j)⟩)).2.1 =
            r.1.sectionLen (e.symm (e ⟨j, Fin.last (r.1.sectionLen j)⟩)).1
          rw [Equiv.symm_apply_apply]
          simp
        obtain ⟨_, _, _, hnext_seq⟩ := r.1.eq_firstPos_succ_of_isFirstPos hnext_lt hfirst
        have hp1 : (e.symm (e ⟨j, Fin.last (r.1.sectionLen j)⟩)).1 = j := by
          rw [Equiv.symm_apply_apply]
        rw [hp1] at hnext_seq
        have hP_iff : P ⟨j, Fin.last (r.1.sectionLen j)⟩ ↔
            j.1 + 1 = r.1 (e ⟨j, Fin.last (r.1.sectionLen j)⟩) + s := by
          constructor
          · rintro ⟨hlt, heq⟩
            have hseq' : r.1 ⟨(e ⟨j, Fin.last (r.1.sectionLen j)⟩).1 + 1, hlt⟩ = j.1 + 1 :=
              hnext_seq
            have heq' : r.1 ⟨(e ⟨j, Fin.last (r.1.sectionLen j)⟩).1 + 1, hlt⟩ =
                r.1 (e ⟨j, Fin.last (r.1.sectionLen j)⟩) + s := heq
            omega
          · intro h
            exact ⟨hnext_lt, by rw [hnext_seq]; exact h⟩
        by_cases hmpos : 0 < bs.1.1 j'
        · rw [dite_eq_left_of_eq_true (eq_true hmpos)]
          have hlast_val : (bs.2 j' ⟨bs.1.1 j' - 1, Nat.sub_lt hmpos Nat.one_pos⟩ : ℕ) =
              r.1 (e ⟨j, Fin.last (r.1.sectionLen j)⟩) := by
            rw [htail_val]
            refine congrArg (fun x ↦ r.1 (e ⟨j, x⟩)) (Fin.ext ?_)
            simp only [Fin.val_succ, Fin.val_cast, Fin.val_last]
            omega
          have hiff :
              ((bs.2 j' ⟨bs.1.1 j' - 1, Nat.sub_lt hmpos Nat.one_pos⟩ : ℕ) + s = j'.1 + 1) ↔
              P ⟨j, Fin.last (r.1.sectionLen j)⟩ := by
            rw [hP_iff, hlast_val]
            change _ + s = j.1 + 1 ↔ _
            exact eq_comm
          exact (ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
        · rw [dite_eq_right_of_eq_false (eq_false hmpos)]
          have hlen0 : r.1.sectionLen j = 0 := by omega
          have hlast0 : e ⟨j, Fin.last (r.1.sectionLen j)⟩ = e ⟨j, 0⟩ :=
            congrArg (fun x ↦ e ⟨j, x⟩) (Fin.ext (by simp [hlen0]))
          have hiff : s = 1 ↔ P ⟨j, Fin.last (r.1.sectionLen j)⟩ := by
            rw [hP_iff, hlast0, r.1.apply_sectionPosEquiv_zero j]
            omega
          exact (ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjlt)]
        have hnotlt : ¬ j.1 + 1 < r.1.numBlocks := fun h ↦ hjlt (hj_lt_iff.mpr h)
        have hnotP : ¬ P ⟨j, Fin.last (r.1.sectionLen j)⟩ := by
          rintro ⟨hlt, _⟩
          have hlen1 := r.1.sectionLen_add_one j
          have hfp := r.1.firstPos_lt_sectionEnd j
          have hend : r.1.sectionEnd j = m + 1 := by
            rw [r.1.sectionEnd_def, dite_eq_right_of_eq_false (eq_false hnotlt)]
          rw [r.1.sectionPosEquiv_apply_val] at hlt
          dsimp only at hlt
          simp only [Fin.val_last] at hlt
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnotP

/-! ## Master generating function factorization over sections -/

private abbrev BoundedLen (k n : ℕ) :=
  {f : Fin k → Fin (n + 1) // ∑ j : Fin k, ((f j).1 + 1) = n}

private def boundedLenEquiv (k n : ℕ) :
    {len : Fin k → ℕ // ∑ j : Fin k, (len j + 1) = n} ≃ BoundedLen k n where
  toFun len :=
    ⟨fun j ↦ ⟨len.1 j, by
      have hle := Finset.single_le_sum (f := fun i : Fin k ↦ len.1 i + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega⟩, len.2⟩
  invFun f := ⟨fun j ↦ (f.1 j).1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coeff_X_pow_mul_prod_fin {R : Type*} [CommSemiring R] :
    ∀ (k n : ℕ) (F : Fin k → R⟦X⟧),
      PowerSeries.coeff n (PowerSeries.X ^ k * ∏ j : Fin k, F j) =
        ∑ f : BoundedLen k n, ∏ j : Fin k, PowerSeries.coeff (f.1 j).1 (F j) := by
  intro k
  induction k with
  | zero =>
    intro n F
    simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have huniq : Unique (BoundedLen 0 0) :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
      have hemp : IsEmpty (BoundedLen 0 n) :=
        ⟨fun ⟨_, h⟩ ↦ by simp only [Finset.univ_eq_empty, Finset.sum_empty] at h; exact hn h.symm⟩
      simp
  | succ k ih =>
    intro n F
    have hsplit : PowerSeries.X ^ (k + 1) * ∏ j : Fin (k + 1), F j =
        (PowerSeries.X ^ k * ∏ j : Fin k, F j.castSucc) * (PowerSeries.X * F (Fin.last k)) := by
      rw [pow_succ, Fin.prod_univ_castSucc]
      ring
    rw [hsplit, PowerSeries.coeff_mul]
    have hanti :
        (∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (PowerSeries.X ^ k * ∏ j : Fin k, F j.castSucc) *
            PowerSeries.coeff p.2 (PowerSeries.X * F (Fin.last k))) =
        ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ 0 < p.2),
          ∑ f : BoundedLen k p.1,
            (∏ j : Fin k, PowerSeries.coeff (f.1 j).1 (F j.castSucc)) *
              PowerSeries.coeff (p.2 - 1) (F (Fin.last k)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases hp2 : p.2 with
      | zero => simp
      | succ m =>
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_pos m) h),
          PowerSeries.coeff_succ_X_mul, Nat.add_sub_cancel,
          ih p.1 (fun j ↦ F j.castSucc), Finset.sum_mul]
    rw [hanti, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun q hq ↦
        have hmem := Finset.mem_sigma.mp hq
        have hpf := Finset.mem_filter.mp hmem.1
        have hpadd : q.1.1 + q.1.2 = n := Finset.mem_antidiagonal.mp hpf.1
        have hp2 : 0 < q.1.2 := hpf.2
        ⟨Fin.snoc (fun j : Fin k ↦ ⟨(q.2.1 j).1, by omega⟩) ⟨q.1.2 - 1, by omega⟩, by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hq2 := q.2.2
          omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        have h1 := Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).1
        have h2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).1
        have ha1 : q₁.1.1 + q₁.1.2 = n := Finset.mem_antidiagonal.mp h1.1
        have ha2 : q₂.1.1 + q₂.1.2 = n := Finset.mem_antidiagonal.mp h2.1
        have hp1 : 0 < q₁.1.2 := h1.2
        have hp2 : 0 < q₂.1.2 := h2.2
        have hfn := congrArg Subtype.val heq
        have hlast := congrArg Fin.val (congrFun hfn (Fin.last k))
        simp only [Fin.snoc_last] at hlast
        have hq2eq : q₁.1.2 = q₂.1.2 := by omega
        have hq1eq : q₁.1.1 = q₂.1.1 := by omega
        have hfst : q₁.1 = q₂.1 := Prod.ext hq1eq hq2eq
        refine Sigma.ext hfst ?_
        have hcast : ∀ j : Fin k, (q₁.2.1 j).1 = (q₂.2.1 j).1 := fun j ↦ by
          have hj := congrArg Fin.val (congrFun hfn j.castSucc)
          simpa only [Fin.snoc_castSucc] using hj
        cases q₁ with
        | mk p₁ f₁ =>
          cases q₂ with
          | mk p₂ f₂ =>
            dsimp only at hfst hcast
            subst hfst
            exact heq_of_eq (Subtype.ext (funext fun j ↦ Fin.ext (hcast j))))
      (fun g _ ↦ by
        let p2 : ℕ := (g.1 (Fin.last k)).1 + 1
        let p1 : ℕ := ∑ j : Fin k, ((g.1 j.castSucc).1 + 1)
        have hsum : p1 + p2 = n := by
          have hg := g.2
          rw [Fin.sum_univ_castSucc] at hg
          exact hg
        have hp2 : 0 < p2 := Nat.succ_pos _
        let f : BoundedLen k p1 :=
          ⟨fun j ↦ ⟨(g.1 j.castSucc).1, by
            have hle := Finset.single_le_sum (f := fun i : Fin k ↦ (g.1 i.castSucc).1 + 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega⟩, rfl⟩
        refine ⟨⟨(p1, p2), f⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hsum, hp2⟩, Finset.mem_univ _⟩, ?_⟩
        apply Subtype.ext
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [p2]
        · simp [f])
      (fun q hq ↦ by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last])

private def sectionTailPoly (R : Type*) [CommSemiring R] (s k : ℕ) (j : Fin k) (q : R)
    (m : ℕ) : R :=
  ∑ w : Word (j.1 + 1) m, q ^ (ascDiffCount s w + sectionBoundaryAsc s k j m w)

private def sectionTailGenFun (R : Type*) [CommSemiring R] (s k : ℕ) (j : Fin k) (q : R) :
    R⟦X⟧ :=
  PowerSeries.mk (sectionTailPoly R s k j q)

private theorem partitionAscGenFun_eq_X_pow_mul_prod (R : Type*) [CommSemiring R] {s : ℕ}
    (hs : 1 ≤ s) (k : ℕ) (q : R) :
    partitionAscGenFun R k s q =
      PowerSeries.X ^ k * ∏ j : Fin k, sectionTailGenFun R s k j q := by
  ext n
  rw [coeff_partitionAscGenFun, partitionAscPoly_eq_sum_rgf, coeff_X_pow_mul_prod_fin]
  have hsub :
      (∑ r ∈ Finset.univ.filter (fun r : Combinatorics.RestrictedGrowthSeq n ↦ r.numBlocks = k),
        q ^ rgfAscDiffCount s r) =
      ∑ r : {r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k},
        q ^ rgfAscDiffCount s r.1 :=
    Finset.sum_subtype (Finset.univ.filter fun r : Combinatorics.RestrictedGrowthSeq n ↦
      r.numBlocks = k) (fun _ ↦ by simp) (fun r ↦ q ^ rgfAscDiffCount s r)
  let _ : Fintype {len : Fin k → ℕ // ∑ j : Fin k, (len j + 1) = n} :=
    Fintype.ofEquiv (BoundedLen k n) (boundedLenEquiv k n).symm
  rw [hsub]
  have hbs :
      (∑ r : {r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k},
        q ^ rgfAscDiffCount s r.1) =
      ∑ bs : Combinatorics.RestrictedGrowthSeq.BlockSections n k,
        ∏ j : Fin k,
          q ^ (ascDiffCount s (bs.2 j) + sectionBoundaryAsc s k j (bs.1.1 j) (bs.2 j)) := by
    let e := Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv n k
    have h1 :
        (∑ r : {r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k},
          q ^ rgfAscDiffCount s r.1) =
        ∑ r : {r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k},
          ∏ j : Fin k,
            q ^ (ascDiffCount s ((e r).2 j) +
              sectionBoundaryAsc s k j ((e r).1.1 j) ((e r).2 j)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [rgfAscDiffCount_eq_sum_blockSections hs r, Finset.prod_pow_eq_pow_sum]
    rw [h1]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hbs, Fintype.sum_sigma]
  refine Fintype.sum_equiv (boundedLenEquiv k n) _ _ fun len ↦ ?_
  have hprod_sum :
      (∑ tail : (∀ j : Fin k, Word (j.1 + 1) (len.1 j)),
        ∏ j : Fin k, q ^ (ascDiffCount s (tail j) + sectionBoundaryAsc s k j (len.1 j) (tail j))) =
      ∏ j : Fin k, sectionTailPoly R s k j q (len.1 j) := by
    simp only [sectionTailPoly]
    exact (Fintype.prod_sum (fun (j : Fin k) (w : Word (j.1 + 1) (len.1 j)) ↦
      q ^ (ascDiffCount s w + sectionBoundaryAsc s k j (len.1 j) w))).symm
  rw [hprod_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sectionTailGenFun, PowerSeries.coeff_mk]
  rfl

/-! ## Section generating functions $E_j(x)$, $E'_j(x)$, and $D_j(x; q)$ -/

/-- Section generating function $E_j(x) = A^{(j,s)}(x)$ from Section 4 (`main.tex` line 338). -/
def sectionE (R : Type*) [CommSemiring R] (j s : ℕ) (q : R) : R⟦X⟧ :=
  wordAscGenFun R j s q

theorem sectionE_def (R : Type*) [CommSemiring R] (j s : ℕ) (q : R) :
    sectionE R j s q = wordAscGenFun R j s q :=
  (rfl)

/-- Modified section generating function
$E'_j(x) = E_j(x)(1 + (q - 1) x \det(\mathbf{B}_{j-s+1; j-s+1}))$ (`main.tex` line 341). -/
noncomputable def sectionEPrime (R : Type*) [CommRing R] (j s : ℕ) (q : R) : R⟦X⟧ :=
  sectionE R j s q *
    (1 + PowerSeries.C (q - 1) * PowerSeries.X *
      (matB R⟦X⟧ (j - s + 1) s (Fin.last (j - s)) (PowerSeries.C (1 - q) * PowerSeries.X)).det)

theorem sectionEPrime_def (R : Type*) [CommRing R] (j s : ℕ) (q : R) :
    sectionEPrime R j s q =
      sectionE R j s q *
        (1 + PowerSeries.C (q - 1) * PowerSeries.X *
          (matB R⟦X⟧ (j - s + 1) s (Fin.last (j - s))
            (PowerSeries.C (1 - q) * PowerSeries.X)).det) :=
  (rfl)

/-- Denominator $1 / D_j(x; q)$ of $D_j(x; q)$ in Theorem 4.1 (`main.tex` line 333). -/
noncomputable def partDenomD (R : Type*) [CommRing R] (j s : ℕ) (q : R) : R⟦X⟧ :=
  wordAscDenom R j s q

theorem partDenomD_def (R : Type*) [CommRing R] (j s : ℕ) (q : R) :
    partDenomD R j s q = wordAscDenom R j s q :=
  (rfl)

@[simp]
theorem constantCoeff_partDenomD (R : Type*) [CommRing R] (j s : ℕ) (q : R) :
    PowerSeries.constantCoeff (partDenomD R j s q) = 1 :=
  constantCoeff_wordAscDenom R j s q

theorem partDenomD_eq_of_decomp {R : Type*} [CommRing R] {j s j' j'' : ℕ}
    (hs : 1 ≤ s) (hj'1 : 1 ≤ j') (hj's : j' ≤ s) (hj : j = j' + s * j'') (q : R) :
    partDenomD R j s q =
      1 - PowerSeries.C ((j : R) - 2 + 2 * q) * PowerSeries.X -
        PowerSeries.C (((j : R) + (s : R) - 1 + q) * (1 - q)) * PowerSeries.X ^ 2 +
        (PowerSeries.C (j' : R) * (1 + PowerSeries.C (1 - q) * PowerSeries.X) -
          PowerSeries.C (s : R)) * PowerSeries.X *
          (PowerSeries.C (q - 1) * PowerSeries.X) ^ (j'' + 1) :=
  wordAscDenom_eq_of_decomp hs hj'1 hj's hj q

/-- Rational factor $D_j(x; q) = (\mathrm{partDenomD}(K, j, s, q))^{-1}$ over a field $K$. -/
noncomputable def sectionD (K : Type*) [Field K] (j s : ℕ) (q : K) : K⟦X⟧ :=
  (partDenomD K j s q)⁻¹

theorem sectionD_def (K : Type*) [Field K] (j s : ℕ) (q : K) :
    sectionD K j s q = (partDenomD K j s q)⁻¹ :=
  (rfl)

theorem partDenomD_mul_sectionE {R : Type*} [CommRing R] {j s j' j'' : ℕ}
    (hs : 1 ≤ s) (hj'1 : 1 ≤ j') (hj's : j' ≤ s) (hj : j = j' + s * j'') (q : R) :
    partDenomD R j s q * sectionE R j s q = (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 :=
  wordAscDenom_mul_wordAscGenFun hs hj'1 hj's hj q

theorem sectionE_eq_mul_sectionD {K : Type*} [Field K] {j s j' j'' : ℕ}
    (hs : 1 ≤ s) (hj'1 : 1 ≤ j') (hj's : j' ≤ s) (hj : j = j' + s * j'') (q : K) :
    sectionE K j s q = (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 * sectionD K j s q :=
  wordAscGenFun_eq_mul_inv hs hj'1 hj's hj q

/-! ### Identification of individual section generating functions -/

private theorem smul_X_eq_C_mul_X {R : Type*} [CommSemiring R] (a : R) :
    a • (PowerSeries.X : R⟦X⟧) = PowerSeries.C a * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]

private theorem sectionTailGenFun_last (R : Type*) [CommSemiring R] (s : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (q : R) :
    sectionTailGenFun R s k ⟨k - 1, by omega⟩ q = sectionE R k s q := by
  ext m
  rw [sectionTailGenFun, PowerSeries.coeff_mk, sectionTailPoly, sectionE_def, coeff_wordAscGenFun,
    wordAscPoly_def]
  have hk1 : k - 1 + 1 = k := by omega
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (finCongr hk1)) _ _ fun w ↦ ?_
  have hbd : sectionBoundaryAsc s k ⟨k - 1, by omega⟩ m w = 0 := by
    simp only [sectionBoundaryAsc]
    rw [ite_eq_right_iff.mpr (by omega)]
  have hasc : ascDiffCount s (fun i ↦ finCongr hk1 (w i)) = ascDiffCount s w := by
    simp only [ascDiffCount_def, finCongr_apply, Fin.val_cast]
  rw [hbd, add_zero]
  exact congrArg (q ^ ·) hasc.symm

private theorem sectionTailGenFun_lt_s {R : Type*} [CommRing R] {s k : ℕ} (hs : 2 ≤ s)
    (j : Fin k) (hjlt : j.1 + 1 < s) (hjk : j.1 + 1 < k) (q : R) :
    (1 - ((j.1 + 1 : ℕ) : R) • PowerSeries.X) * sectionTailGenFun R s k j q = 1 := by
  have hgf : sectionTailGenFun R s k j q = PowerSeries.mk (fun m ↦ ((j.1 + 1 : ℕ) : R) ^ m) := by
    ext m
    rw [sectionTailGenFun, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sectionTailPoly]
    have hsum :
        (∑ w : Word (j.1 + 1) m,
          q ^ (ascDiffCount s w + sectionBoundaryAsc s k j m w)) =
        ∑ _w : Word (j.1 + 1) m, (1 : R) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have ha : ascDiffCount s w = 0 := ascDiffCount_eq_zero_of_le (by omega) w
      have hb : sectionBoundaryAsc s k j m w = 0 := by
        simp only [sectionBoundaryAsc, hjk, ↓reduceIte]
        by_cases hm : 0 < m
        · rw [dite_eq_left_of_eq_true (eq_true hm), ite_eq_right_iff.mpr (by omega)]
        · rw [dite_eq_right_of_eq_false (eq_false hm), ite_eq_right_iff.mpr (by omega)]
      rw [ha, hb, add_zero, pow_zero]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (Fintype.card (Fin m → Fin (j.1 + 1)) : R) = ((j.1 + 1 : ℕ) : R) ^ m
    simp
  rw [hgf, smul_X_eq_C_mul_X]
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), pow_succ']
    ring

private theorem sectionTailGenFun_eq_s {R : Type*} [CommRing R] {s k : ℕ} (hs : 2 ≤ s)
    (j : Fin k) (hjs : j.1 + 1 = s) (hjk : j.1 + 1 < k) (q : R) :
    (1 - (s : R) • PowerSeries.X) * sectionTailGenFun R s k j q =
      1 + PowerSeries.C (q - 1) * PowerSeries.X := by
  have hcoeff : ∀ m : ℕ, PowerSeries.coeff m (sectionTailGenFun R s k j q) =
      if m = 0 then 1 else (s : R) ^ m + (q - 1) * (s : R) ^ (m - 1) := by
    intro m
    rw [sectionTailGenFun, PowerSeries.coeff_mk, sectionTailPoly]
    cases m with
    | zero =>
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hb : sectionBoundaryAsc s k j 0 Fin.elim0 = 0 := by
        simp only [sectionBoundaryAsc, hjk, ↓reduceIte]
        rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl 0)), ite_eq_right_iff.mpr (by omega)]
      have huniq : ∀ w : Word (j.1 + 1) 0, w = Fin.elim0 := fun w ↦ funext fun i ↦ i.elim0
      rw [Finset.sum_eq_single Fin.elim0 (fun w _ hw ↦ absurd (huniq w) hw)
        (fun h ↦ absurd (Finset.mem_univ _) h), ascDiffCount_zero, hb, add_zero, pow_zero]
    | succ r =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), Nat.add_sub_cancel]
      have hsum :
          (∑ w : Word (j.1 + 1) (r + 1),
            q ^ (ascDiffCount s w + sectionBoundaryAsc s k j (r + 1) w)) =
          ∑ w : Word (j.1 + 1) (r + 1),
            ((1 : R) + if w (Fin.last r) = ⟨0, Nat.succ_pos j.1⟩ then q - 1 else 0) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have ha : ascDiffCount s w = 0 := ascDiffCount_eq_zero_of_le (by omega) w
        have hb : sectionBoundaryAsc s k j (r + 1) w =
            if w (Fin.last r) = ⟨0, Nat.succ_pos j.1⟩ then 1 else 0 := by
          simp only [sectionBoundaryAsc, hjk, ↓reduceIte]
          rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos r))]
          have hiff : ((w ⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : ℕ) + s =
              j.1 + 1) ↔ w (Fin.last r) = ⟨0, Nat.succ_pos j.1⟩ := by
            simp only [Fin.ext_iff]
            have hlast : (⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : Fin (r + 1)) =
                Fin.last r := Fin.ext (by simp)
            rw [hlast]
            omega
          exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [ha, zero_add, hb]
        split_ifs <;> ring
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard1 : (Fintype.card (Word (j.1 + 1) (r + 1)) : R) = (s : R) ^ (r + 1) := by
        change (Fintype.card (Fin (r + 1) → Fin (j.1 + 1)) : R) = (s : R) ^ (r + 1)
        simp [hjs]
      have hcard2 :
          ((Finset.univ.filter fun w : Word (j.1 + 1) (r + 1) ↦
              w (Fin.last r) = ⟨0, Nat.succ_pos j.1⟩).card : R) = (s : R) ^ r := by
        have hbij : (Finset.univ.filter fun w : Word (j.1 + 1) (r + 1) ↦
            w (Fin.last r) = ⟨0, Nat.succ_pos j.1⟩).card = Fintype.card (Word (j.1 + 1) r) := by
          symm
          refine Finset.card_bij (fun (u : Word (j.1 + 1) r) _ ↦
              Fin.snoc u ⟨0, Nat.succ_pos j.1⟩)
            (fun u _ ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last])
            (fun u₁ _ u₂ _ h ↦ funext fun i ↦ by simpa using congrFun h i.castSucc)
            (fun w hw ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              exact ⟨Fin.init w, Finset.mem_univ _, by rw [← hw, Fin.snoc_init_self]⟩)
        rw [hbij]
        change (Fintype.card (Fin r → Fin (j.1 + 1)) : R) = (s : R) ^ r
        simp [hjs]
      rw [hcard1, hcard2]
      ring
  rw [smul_X_eq_C_mul_X]
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hcoeff 0]
    simp
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, hcoeff (m + 1), hcoeff m, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp only [↓reduceIte, pow_zero, mul_one]
      ring
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show t + 1 + 1 ≠ 1 by omega, mul_zero]
      rw [pow_succ (s : R) (t + 1), pow_succ (s : R) t]
      ring

private theorem sectionTailGenFun_gt_s {R : Type*} [CommRing R] {s k : ℕ} (hs : 2 ≤ s)
    (j : Fin k) (hjs : s < j.1 + 1) (hjk : j.1 + 1 < k) (q : R) :
    sectionTailGenFun R s k j q = sectionEPrime R (j.1 + 1) s q := by
  let a : Fin (j.1 + 1) := ⟨j.1 + 1 - s, by omega⟩
  have hsplit : sectionTailGenFun R s k j q =
      wordAscGenFun R (j.1 + 1) s q +
        PowerSeries.C (q - 1) * wordAscEndGenFun R (j.1 + 1) s a q := by
    ext m
    rw [sectionTailGenFun, PowerSeries.coeff_mk, sectionTailPoly, map_add, coeff_wordAscGenFun,
      PowerSeries.coeff_C_mul, coeff_wordAscEndGenFun]
    cases m with
    | zero =>
      rw [wordAscPoly_zero, wordAscEndPoly_zero, mul_zero, add_zero]
      have hb : sectionBoundaryAsc s k j 0 Fin.elim0 = 0 := by
        simp only [sectionBoundaryAsc, hjk, ↓reduceIte]
        rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl 0)), ite_eq_right_iff.mpr (by omega)]
      have huniq : ∀ w : Word (j.1 + 1) 0, w = Fin.elim0 := fun w ↦ funext fun i ↦ i.elim0
      rw [Finset.sum_eq_single Fin.elim0 (fun w _ hw ↦ absurd (huniq w) hw)
        (fun h ↦ absurd (Finset.mem_univ _) h), ascDiffCount_zero, hb, add_zero, pow_zero]
    | succ r =>
      rw [wordAscPoly_def, wordAscEndPoly_succ, Finset.mul_sum]
      have hsum :
          (∑ w : Word (j.1 + 1) (r + 1),
            q ^ (ascDiffCount s w + sectionBoundaryAsc s k j (r + 1) w)) =
          ∑ w : Word (j.1 + 1) (r + 1),
            (q ^ ascDiffCount s w +
              if w (Fin.last r) = a then (q - 1) * q ^ ascDiffCount s w else 0) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hb : sectionBoundaryAsc s k j (r + 1) w = if w (Fin.last r) = a then 1 else 0 := by
          simp only [sectionBoundaryAsc, hjk, ↓reduceIte]
          rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos r))]
          have hlast : (⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : Fin (r + 1)) =
              Fin.last r := Fin.ext (by simp)
          have hiff : ((w ⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : ℕ) + s =
              j.1 + 1) ↔ w (Fin.last r) = a := by
            rw [hlast, Fin.ext_iff]
            simp only [a]
            omega
          exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hb]
        split_ifs
        · rw [pow_succ]; ring
        · simp
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hsplit, wordAscEndGenFun_eq_X_mul_det_matB (by omega : 1 ≤ s) a q, sectionEPrime_def,
    sectionE_def]
  have ha1 : a.1 = j.1 + 1 - s := rfl
  change wordAscGenFun R (j.1 + 1) s q +
      PowerSeries.C (q - 1) * (PowerSeries.X * wordAscGenFun R (j.1 + 1) s q *
        (matB R⟦X⟧ (j.1 + 1 - s + 1) s (Fin.last (j.1 + 1 - s))
          (PowerSeries.C (1 - q) * PowerSeries.X)).det) = _
  ring

/-! ## Product formula `\eqref{gfpartite2}` and Theorem 4.1 -/

/-- Intermediate product formula over `Finset.Icc (s + 1) (k - 1)` for $P_k(x; q)$
(`main.tex` line 344, before grouping by `k'`, `k''`). -/
theorem prod_one_sub_mul_partitionAscGenFun_eq_sectionE (R : Type*) [CommRing R] {k s : ℕ}
    (hs : 2 ≤ s) (hk : s + 1 ≤ k) (q : R) :
    (∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • PowerSeries.X)) * partitionAscGenFun R k s q =
      PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) * sectionE R k s q *
        ∏ j ∈ Finset.Icc (s + 1) (k - 1), sectionEPrime R j s q := by
  rw [partitionAscGenFun_eq_X_pow_mul_prod R (by omega : 1 ≤ s) k q]
  let F : Fin k → R⟦X⟧ := fun j ↦ sectionTailGenFun R s k j q
  have hprod_split :
      (∏ j : Fin k, F j) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 < s), F j) *
        (F ⟨s - 1, by omega⟩ *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ s < j.1 + 1 ∧ j.1 + 1 < k), F j) *
            F ⟨k - 1, by omega⟩)) := by
    let S1 : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.1 + 1 < s
    let S2 : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ s < j.1 + 1 ∧ j.1 + 1 < k
    let js : Fin k := ⟨s - 1, by omega⟩
    let jk : Fin k := ⟨k - 1, by omega⟩
    have huniv : (Finset.univ : Finset (Fin k)) = S1 ∪ insert js (insert jk S2) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Finset.mem_insert,
        Fin.ext_iff, S1, S2, js, jk, true_iff]
      have hj := j.isLt
      omega
    have hdisj1 : Disjoint S1 (insert js (insert jk S2)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [S1, S2, js, jk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff] at hj1 hj2
      omega
    have hjs_not : js ∉ insert jk S2 := by
      simp only [S2, js, jk, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff]
      omega
    have hjk_not : jk ∉ S2 := by
      simp only [S2, jk, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    conv_lhs => rw [huniv]
    rw [Finset.prod_union hdisj1, Finset.prod_insert hjs_not, Finset.prod_insert hjk_not]
    ring
  have hIcc_s : (∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • (PowerSeries.X : R⟦X⟧))) =
      (∏ j ∈ Finset.Icc 1 (s - 1), (1 - (j : R) • (PowerSeries.X : R⟦X⟧))) *
        (1 - (s : R) • (PowerSeries.X : R⟦X⟧)) := by
    have hsplit : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
  have hlt_prod :
      (∏ j ∈ Finset.Icc 1 (s - 1), (1 - (j : R) • (PowerSeries.X : R⟦X⟧))) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 < s), F j) = 1 := by
    have hreidx :
        (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 < s), F j) =
          ∏ j ∈ Finset.Icc 1 (s - 1),
            if h : j - 1 < k then F ⟨j - 1, h⟩ else 1 := by
      refine Finset.prod_bij (fun j _ ↦ j.1 + 1)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
          omega)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (by omega))
        (fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi
          exact ⟨⟨i - 1, by omega⟩, by simp; omega, by dsimp only; omega⟩)
        (fun j hj ↦ by
          have hlt : j.1 < k := j.isLt
          simp only [Nat.add_sub_cancel, hlt, ↓reduceDIte])
    rw [hreidx, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have hlt : i - 1 < k := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hi_eq : i - 1 + 1 = i := by omega
    simpa [F, hi_eq] using
      sectionTailGenFun_lt_s (R := R) hs ⟨i - 1, hlt⟩ (by dsimp only; omega)
        (by dsimp only; omega) q
  have hjs_prod : (1 - (s : R) • (PowerSeries.X : R⟦X⟧)) * F ⟨s - 1, by omega⟩ =
      1 + PowerSeries.C (q - 1) * PowerSeries.X :=
    sectionTailGenFun_eq_s hs ⟨s - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) q
  have hjk_eq : F ⟨k - 1, by omega⟩ = sectionE R k s q :=
    sectionTailGenFun_last R s (by omega) q
  have hmid_eq :
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ s < j.1 + 1 ∧ j.1 + 1 < k), F j) =
        ∏ j ∈ Finset.Icc (s + 1) (k - 1), sectionEPrime R j s q := by
    refine Finset.prod_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
        omega)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext (by omega))
      (fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        exact ⟨⟨i - 1, by omega⟩, by simp; omega, by dsimp only; omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact sectionTailGenFun_gt_s hs j hj.1 hj.2 q)
  rw [hprod_split, hIcc_s, hjk_eq, hmid_eq]
  calc
    (∏ j ∈ Finset.Icc 1 (s - 1), (1 - (j : R) • PowerSeries.X)) * (1 - (s : R) • PowerSeries.X) *
        (PowerSeries.X ^ k *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 < s), F j) *
            (F ⟨s - 1, by omega⟩ *
              ((∏ j ∈ Finset.Icc (s + 1) (k - 1), sectionEPrime R j s q) * sectionE R k s q))))
        = PowerSeries.X ^ k *
            ((∏ j ∈ Finset.Icc 1 (s - 1), (1 - (j : R) • PowerSeries.X)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 < s), F j)) *
            ((1 - (s : R) • PowerSeries.X) * F ⟨s - 1, by omega⟩) *
            sectionE R k s q *
            (∏ j ∈ Finset.Icc (s + 1) (k - 1), sectionEPrime R j s q) := by ring
    _ = PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) * sectionE R k s q *
          ∏ j ∈ Finset.Icc (s + 1) (k - 1), sectionEPrime R j s q := by
        rw [hlt_prod, mul_one, hjs_prod]

/-! ## Section factorization for $s = 1$ -/

private theorem sectionTailGenFun_s1_zero {R : Type*} [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) (q : R) :
    (1 - PowerSeries.X) * sectionTailGenFun R 1 k ⟨0, by omega⟩ q = PowerSeries.C q := by
  have hcoeff : ∀ m : ℕ, PowerSeries.coeff m (sectionTailGenFun R 1 k ⟨0, by omega⟩ q) = q := by
    intro m
    rw [sectionTailGenFun, PowerSeries.coeff_mk, sectionTailPoly]
    have huniq : ∀ w : Word 1 m, w = fun _ ↦ ⟨0, Nat.one_pos⟩ := fun w ↦
      funext fun i ↦ Fin.ext (Nat.lt_one_iff.mp (w i).isLt)
    rw [Finset.sum_eq_single (fun _ : Fin m ↦ (⟨0, Nat.one_pos⟩ : Fin 1))
      (fun w _ hw ↦ absurd (huniq w) hw) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have ha : ascDiffCount 1 (fun _ : Fin m ↦ (⟨0, Nat.one_pos⟩ : Fin 1)) = 0 :=
      ascDiffCount_eq_zero_of_le le_rfl _
    have hb : sectionBoundaryAsc 1 k ⟨0, by omega⟩ m (fun _ ↦ ⟨0, Nat.one_pos⟩) = 1 := by
      simp only [sectionBoundaryAsc]
      rw [ite_eq_left_iff.mpr (by omega)]
      by_cases hm : 0 < m
      · rw [dite_eq_left_of_eq_true (eq_true hm), ite_eq_left_iff.mpr (by simp)]
      · rw [dite_eq_right_of_eq_false (eq_false hm), ite_eq_left_iff.mpr (by simp)]
    rw [ha, hb, zero_add, pow_one]
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, hcoeff 0,
      PowerSeries.coeff_zero_C]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, hcoeff (m + 1), hcoeff m,
      sub_self, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]

private theorem sectionTailGenFun_s1_mid {R : Type*} [CommRing R] {k : ℕ}
    (j : Fin k) (_hj0 : 0 < j.1) (hjk : j.1 + 1 < k) (q : R) :
    sectionTailGenFun R 1 k j q = PowerSeries.C (q - 1) + sectionEPrime R (j.1 + 1) 1 q := by
  let a : Fin (j.1 + 1) := ⟨j.1, Nat.lt_succ_self j.1⟩
  have hsplit : sectionTailGenFun R 1 k j q =
      PowerSeries.C (q - 1) + wordAscGenFun R (j.1 + 1) 1 q +
        PowerSeries.C (q - 1) * wordAscEndGenFun R (j.1 + 1) 1 a q := by
    ext m
    rw [sectionTailGenFun, PowerSeries.coeff_mk, sectionTailPoly, map_add, map_add,
      PowerSeries.coeff_C, coeff_wordAscGenFun, PowerSeries.coeff_C_mul, coeff_wordAscEndGenFun]
    cases m with
    | zero =>
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), wordAscPoly_zero, wordAscEndPoly_zero,
        mul_zero, add_zero]
      have hb : sectionBoundaryAsc 1 k j 0 Fin.elim0 = 1 := by
        simp only [sectionBoundaryAsc, hjk, ↓reduceIte]
        rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))]
      have huniq : ∀ w : Word (j.1 + 1) 0, w = Fin.elim0 := fun w ↦ funext fun i ↦ i.elim0
      rw [Finset.sum_eq_single Fin.elim0 (fun w _ hw ↦ absurd (huniq w) hw)
        (fun h ↦ absurd (Finset.mem_univ _) h), ascDiffCount_zero, hb, zero_add, pow_one]
      ring
    | succ r =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), zero_add, wordAscPoly_def,
        wordAscEndPoly_succ, Finset.mul_sum]
      have hsum :
          (∑ w : Word (j.1 + 1) (r + 1),
            q ^ (ascDiffCount 1 w + sectionBoundaryAsc 1 k j (r + 1) w)) =
          ∑ w : Word (j.1 + 1) (r + 1),
            (q ^ ascDiffCount 1 w +
              if w (Fin.last r) = a then (q - 1) * q ^ ascDiffCount 1 w else 0) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hb : sectionBoundaryAsc 1 k j (r + 1) w = if w (Fin.last r) = a then 1 else 0 := by
          simp only [sectionBoundaryAsc, hjk, ↓reduceIte]
          rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos r))]
          have hlast : (⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : Fin (r + 1)) =
              Fin.last r := Fin.ext (by simp)
          have hiff : ((w ⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.one_pos⟩ : ℕ) + 1 =
              j.1 + 1) ↔ w (Fin.last r) = a := by
            rw [hlast, Fin.ext_iff]
            simp only [a]
            omega
          exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hb]
        split_ifs
        · rw [pow_succ]; ring
        · simp
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hsplit, wordAscEndGenFun_eq_X_mul_det_matB le_rfl a q,
    sectionEPrime_def, sectionE_def]
  have ha1 : j.1 + 1 - 1 = j.1 := Nat.add_sub_cancel j.1 1
  change PowerSeries.C (q - 1) + wordAscGenFun R (j.1 + 1) 1 q +
      PowerSeries.C (q - 1) * (PowerSeries.X * wordAscGenFun R (j.1 + 1) 1 q *
        (matB R⟦X⟧ (j.1 + 1) 1 (Fin.last j.1) (PowerSeries.C (1 - q) * PowerSeries.X)).det) = _
  rw [ha1]
  ring

/-- Section 4 Remark (`s = 1`, `main.tex` line 392), product form over any commutative ring $R$:
$(1 - x) P_k(x; q) = q x^k E_k(x) \prod_{j=2}^{k-1} (q - 1 + E'_j(x))$ for $k \ge 2$. -/
theorem one_sub_X_mul_partitionAscGenFun_s1 (R : Type*) [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) (q : R) :
    (1 - PowerSeries.X) * partitionAscGenFun R k 1 q =
      PowerSeries.C q * PowerSeries.X ^ k * sectionE R k 1 q *
        ∏ j ∈ Finset.Icc 2 (k - 1), (PowerSeries.C (q - 1) + sectionEPrime R j 1 q) := by
  rw [partitionAscGenFun_eq_X_pow_mul_prod R le_rfl k q]
  let F : Fin k → R⟦X⟧ := fun j ↦ sectionTailGenFun R 1 k j q
  let j0 : Fin k := ⟨0, by omega⟩
  let jk : Fin k := ⟨k - 1, by omega⟩
  let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ 0 < j.1 ∧ j.1 + 1 < k
  have huniv : (Finset.univ : Finset (Fin k)) = insert j0 (insert jk S) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      j0, jk, S, true_iff]
    have hj := j.isLt
    omega
  have hj0_not : j0 ∉ insert jk S := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      j0, jk, S]
    omega
  have hjk_not : jk ∉ S := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jk, S]
    omega
  have hprod : (∏ j : Fin k, F j) = F j0 * (F jk * ∏ j ∈ S, F j) := by
    conv_lhs => rw [huniv]
    rw [Finset.prod_insert hj0_not, Finset.prod_insert hjk_not]
  have hmid : (∏ j ∈ S, F j) =
      ∏ j ∈ Finset.Icc 2 (k - 1), (PowerSeries.C (q - 1) + sectionEPrime R j 1 q) := by
    refine Finset.prod_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
        omega)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext (by omega))
      (fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        exact ⟨⟨i - 1, by omega⟩, by simp [S]; omega, by dsimp only; omega⟩)
      (fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact sectionTailGenFun_s1_mid j hj.1 hj.2 q)
  have h0 : (1 - PowerSeries.X) * F j0 = PowerSeries.C q := sectionTailGenFun_s1_zero hk q
  have hk_eq : F jk = sectionE R k 1 q := sectionTailGenFun_last R 1 (by omega) q
  rw [hprod, hmid, hk_eq]
  calc
    (1 - PowerSeries.X) * (PowerSeries.X ^ k * (F j0 * (sectionE R k 1 q *
        ∏ j ∈ Finset.Icc 2 (k - 1), (PowerSeries.C (q - 1) + sectionEPrime R j 1 q))))
        = ((1 - PowerSeries.X) * F j0) * PowerSeries.X ^ k * sectionE R k 1 q *
            ∏ j ∈ Finset.Icc 2 (k - 1), (PowerSeries.C (q - 1) + sectionEPrime R j 1 q) := by
          ring
    _ = PowerSeries.C q * PowerSeries.X ^ k * sectionE R k 1 q *
          ∏ j ∈ Finset.Icc 2 (k - 1), (PowerSeries.C (q - 1) + sectionEPrime R j 1 q) := by
        rw [h0]

end Papers.arxiv_2504_03013
