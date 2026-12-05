module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.UniqueSwap

/-!
# Section 4: Mesh Patterns of Types `X^(3)` and `Y^(3)` (`arXiv:2506.23148`)

Formalizes Section 4 of Lv and Zhang (`arXiv:2506.23148`), establishing joint equidistributions
for all eighteen pairs of types `X^(3)` (`baseX3 = {(0,0), (0,1), (0,3), (2,0)}`) and `Y^(3)`
(`baseY3 = {(0,0), (1,0), (3,0), (0,2)}`):

- **Subsection 4.1 (`X^(3)_1..8` and `Y^(3)_1..8`, Table 6)**: constructs the involutive bijection
  on `Equiv.Perm (Fin n)` that fixes every left-to-right minimum and reverses each maximal open
  interval of non-left-to-right-minima (`C_j`), proving the general vertical-symmetry criterion
  `isJointlyEquidistributed_liftShading_baseX3_of_vertSymm2` and its horizontal-symmetry transpose
  dual `isJointlyEquidistributed_liftShading_baseY3_of_horizSymm2`.
- **Subsection 4.2 (`X^(3)_9` and `Y^(3)_9`, Theorem 4.1, Table 7)**: proves that every permutation
  contains at most one occurrence of `(123, shadingX3 9)` and at most one occurrence of
  `(132, shadingX3 9)`, deducing joint equidistribution via `UniqueSwap`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Subsection 4.1: Reversal of open intervals between consecutive left-to-right minima -/

private lemma isVertSymm2_iff_nat (S : Finset (ℕ × ℕ)) :
    IsVertSymm2 S ↔
      (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
        ∀ x y, x ≤ 2 → y ≤ 2 → ((x, y) ∈ S ↔ (2 - x, y) ∈ S) := by
  rw [isVertSymm2_iff_fin]
  exact and_congr_right' ⟨fun h x y hx hy ↦ h ⟨x, by omega⟩ ⟨y, by omega⟩,
    fun h x y ↦ h x.val y.val (by omega) (by omega)⟩

private lemma isHorizSymm2_iff_nat (S : Finset (ℕ × ℕ)) :
    IsHorizSymm2 S ↔
      (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
        ∀ x y, x ≤ 2 → y ≤ 2 → ((x, y) ∈ S ↔ (x, 2 - y) ∈ S) := by
  rw [isHorizSymm2_iff_fin]
  exact and_congr_right' ⟨fun h x y hx hy ↦ h ⟨x, by omega⟩ ⟨y, by omega⟩,
    fun h x y ↦ h x.val y.val (by omega) (by omega)⟩

private lemma exists_ltrMin_le {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (Finset.univ.filter (fun a : Fin n ↦ a ≤ j ∧ π.IsLeftToRightMinAt a)).Nonempty := by
  have hn : 0 < n := j.pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le j,
    fun s hs ↦ absurd hs (Fin.not_lt_zero s)⟩⟩

/-- Greatest left-to-right minimum index `≤ j` in `π`. -/
private def prevLtrMin {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Fin n :=
  (Finset.univ.filter (fun a : Fin n ↦ a ≤ j ∧ π.IsLeftToRightMinAt a)).max' (exists_ltrMin_le π j)

private lemma prevLtrMin_le {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    prevLtrMin π j ≤ j :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (exists_ltrMin_le π j))).2.1

private lemma isLtrMinAt_prevLtrMin {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    π.IsLeftToRightMinAt (prevLtrMin π j) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (exists_ltrMin_le π j))).2.2

private lemma le_prevLtrMin {n : ℕ} {π : Equiv.Perm (Fin n)} {a j : Fin n}
    (haj : a ≤ j) (ha : π.IsLeftToRightMinAt a) : a ≤ prevLtrMin π j :=
  Finset.le_max' _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, ha⟩)

private lemma prevLtrMin_lt_of_not {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n}
    (hj : ¬ π.IsLeftToRightMinAt j) : prevLtrMin π j < j :=
  lt_of_le_of_ne (prevLtrMin_le π j) fun h ↦ hj (h ▸ isLtrMinAt_prevLtrMin π j)

private lemma not_isLtrMinAt_between {n : ℕ} {π : Equiv.Perm (Fin n)} {j k : Fin n}
    (hak : prevLtrMin π j < k) (hkj : k ≤ j) : ¬ π.IsLeftToRightMinAt k :=
  fun hk ↦ not_le_of_gt hak (le_prevLtrMin hkj hk)

/-- Every non-LTR-minimum `j` has value strictly larger than its preceding LTR minimum. -/
private lemma apply_gt_prevLtrMin {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n}
    (hj : ¬ π.IsLeftToRightMinAt j) : π (prevLtrMin π j) < π j := by
  set a := prevLtrMin π j
  have haj : a < j := prevLtrMin_lt_of_not hj
  by_contra hnot
  have hle : π j ≤ π a := not_lt.mp hnot
  have hlt : π j < π a := lt_of_le_of_ne hle fun h ↦ ne_of_lt haj (π.injective h.symm)
  let T := Finset.univ.filter (fun k : Fin n ↦ a < k ∧ k ≤ j ∧ π k < π a)
  have hT : T.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, le_rfl, hlt⟩⟩
  let c := T.min' hT
  have hcT := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  have hc_ltr : π.IsLeftToRightMinAt c := by
    intro s hsc
    rcases lt_trichotomy s a with hsa | rfl | has
    · exact hcT.2.2.trans (isLtrMinAt_prevLtrMin π j s hsa)
    · exact hcT.2.2
    · have hsj : s ≤ j := hsc.le.trans hcT.2.1
      by_cases hπsa : π s < π a
      · exact absurd (Finset.min'_le T s
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, has, hsj, hπsa⟩)) (not_le_of_gt hsc)
      · exact hcT.2.2.trans_le (not_lt.mp hπsa)
  exact not_isLtrMinAt_between hcT.1 hcT.2.1 hc_ltr

/-- Next left-to-right minimum strictly after `a`, or `n` if `a` is the last LTR minimum. -/
private def nextLtrMinNat {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) : ℕ :=
  let S := Finset.univ.filter (fun c : Fin n ↦ a < c ∧ π.IsLeftToRightMinAt c)
  if h : S.Nonempty then (S.min' h).val else n

private lemma nextLtrMinNat_le {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) :
    nextLtrMinNat π a ≤ n := by
  dsimp only [nextLtrMinNat]
  split_ifs with h
  · exact (Finset.min'_mem _ h |> fun _ ↦ (_ : Fin n).isLt.le)
  · exact le_rfl

private lemma nextLtrMinNat_le_of_ltrMin {n : ℕ} {π : Equiv.Perm (Fin n)} {a c : Fin n}
    (hac : a < c) (hc : π.IsLeftToRightMinAt c) : nextLtrMinNat π a ≤ c.val := by
  dsimp only [nextLtrMinNat]
  split_ifs with hne
  · exact Fin.val_le_of_le
      (Finset.min'_le _ c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hc⟩))
  · exact absurd ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hc⟩⟩ hne

private lemma lt_nextLtrMinNat {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    j.val < nextLtrMinNat π (prevLtrMin π j) := by
  dsimp only [nextLtrMinNat]
  split_ifs with h
  · have hc := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    by_contra hge
    have hcj : _ ≤ j := Fin.le_def.mpr (not_lt.mp hge)
    exact not_isLtrMinAt_between hc.1 hcj hc.2
  · exact j.isLt

private lemma not_isLtrMinAt_of_mem_openSeg {n : ℕ} {π : Equiv.Perm (Fin n)} {a k : Fin n}
    (hak : a < k) (hkb : k.val < nextLtrMinNat π a) : ¬ π.IsLeftToRightMinAt k :=
  fun hk ↦ not_le_of_gt hkb (nextLtrMinNat_le_of_ltrMin hak hk)

private lemma prevLtrMin_eq_of_mem_openSeg {n : ℕ} {π : Equiv.Perm (Fin n)} {a k : Fin n}
    (ha : π.IsLeftToRightMinAt a) (hak : a < k) (hkb : k.val < nextLtrMinNat π a) :
    prevLtrMin π k = a := by
  apply le_antisymm
  · by_contra hlt
    have hak' : a < prevLtrMin π k := not_le.mp hlt
    have hle := nextLtrMinNat_le_of_ltrMin hak' (isLtrMinAt_prevLtrMin π k)
    have hpk : (prevLtrMin π k).val ≤ k.val := prevLtrMin_le π k
    omega
  · exact le_prevLtrMin hak.le ha

/-- Position map reversing each maximal open interval `(a, b)` of non-LTR-minima of `π`. -/
private def segRevFun {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Fin n :=
  if hj : π.IsLeftToRightMinAt j then j
  else
    let a := prevLtrMin π j
    let b := nextLtrMinNat π a
    ⟨a.val + b - j.val, by
      have h1 : a.val < j.val := prevLtrMin_lt_of_not hj
      have h2 : j.val < b := lt_nextLtrMinNat π j
      have h3 : b ≤ n := nextLtrMinNat_le π a
      omega⟩

private lemma segRevFun_of_isLtrMinAt {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n}
    (hj : π.IsLeftToRightMinAt j) : segRevFun π j = j := by
  simp only [segRevFun, hj, ↓reduceDIte]

private lemma segRevFun_val_of_not {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n}
    (hj : ¬ π.IsLeftToRightMinAt j) :
    (segRevFun π j).val =
      (prevLtrMin π j).val + nextLtrMinNat π (prevLtrMin π j) - j.val := by
  simp only [segRevFun, hj, ↓reduceDIte]

private lemma segRevFun_mem_openSeg {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n}
    (hj : ¬ π.IsLeftToRightMinAt j) :
    prevLtrMin π j < segRevFun π j ∧
      (segRevFun π j).val < nextLtrMinNat π (prevLtrMin π j) := by
  have h1 : (prevLtrMin π j).val < j.val := prevLtrMin_lt_of_not hj
  have h2 : j.val < nextLtrMinNat π (prevLtrMin π j) := lt_nextLtrMinNat π j
  rw [Fin.lt_def, segRevFun_val_of_not hj]
  omega

private lemma segRevFun_involutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Involutive (segRevFun π) := by
  intro j
  by_cases hj : π.IsLeftToRightMinAt j
  · simp [segRevFun_of_isLtrMinAt hj]
  · obtain ⟨haj', hj'b⟩ := segRevFun_mem_openSeg hj
    have hj'_not : ¬ π.IsLeftToRightMinAt (segRevFun π j) := not_isLtrMinAt_of_mem_openSeg haj' hj'b
    have hprev' : prevLtrMin π (segRevFun π j) = prevLtrMin π j :=
      prevLtrMin_eq_of_mem_openSeg (isLtrMinAt_prevLtrMin π j) haj' hj'b
    apply Fin.ext
    rw [segRevFun_val_of_not hj'_not, hprev', segRevFun_val_of_not hj]
    have h1 : (prevLtrMin π j).val < j.val := prevLtrMin_lt_of_not hj
    have h2 : j.val < nextLtrMinNat π (prevLtrMin π j) := lt_nextLtrMinNat π j
    omega

/-- Permutation of `Fin n` reversing every open interval between consecutive LTR minima of `π`. -/
private def segRevPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) where
  toFun := segRevFun π
  invFun := segRevFun π
  left_inv := segRevFun_involutive π
  right_inv := segRevFun_involutive π

@[simp] private lemma segRevPerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    segRevPerm π j = segRevFun π j := rfl

@[simp] private lemma segRevPerm_mul_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    segRevPerm π * segRevPerm π = 1 := by
  ext j
  simp [Equiv.Perm.mul_apply, segRevFun_involutive π j]

/-- Bijection `f` of Subsection 4.1 reversing every open interval `C_j` between LTR minima. -/
private def ltrSegInvol {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π * segRevPerm π

private lemma isLtrMinAt_ltrSegInvol_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n) :
    (ltrSegInvol π).IsLeftToRightMinAt m ↔ π.IsLeftToRightMinAt m := by
  constructor
  · intro hm
    by_contra hnot
    let a := prevLtrMin π m
    have ham : a < m := prevLtrMin_lt_of_not hnot
    have ha_ltr : π.IsLeftToRightMinAt a := isLtrMinAt_prevLtrMin π m
    obtain ⟨ham', hm'b⟩ := segRevFun_mem_openSeg hnot
    have hm'_not : ¬ π.IsLeftToRightMinAt (segRevFun π m) := not_isLtrMinAt_of_mem_openSeg ham' hm'b
    have hprev' : prevLtrMin π (segRevFun π m) = a :=
      prevLtrMin_eq_of_mem_openSeg ha_ltr ham' hm'b
    have hgt : π a < π (segRevFun π m) := hprev' ▸ apply_gt_prevLtrMin hm'_not
    have hlt := hm a ham
    simp only [ltrSegInvol, Equiv.Perm.mul_apply, segRevPerm_apply,
      segRevFun_of_isLtrMinAt ha_ltr] at hlt
    exact absurd hgt (not_lt_of_gt hlt)
  · intro hm t htm
    simp only [ltrSegInvol, Equiv.Perm.mul_apply, segRevPerm_apply, segRevFun_of_isLtrMinAt hm]
    by_cases ht : π.IsLeftToRightMinAt t
    · rw [segRevFun_of_isLtrMinAt ht]
      exact hm t htm
    · let a := prevLtrMin π t
      have hat : a < t := prevLtrMin_lt_of_not ht
      have ham : a < m := hat.trans htm
      have ha_ltr : π.IsLeftToRightMinAt a := isLtrMinAt_prevLtrMin π t
      obtain ⟨hat', ht'b⟩ := segRevFun_mem_openSeg ht
      have ht'_not : ¬ π.IsLeftToRightMinAt (segRevFun π t) :=
        not_isLtrMinAt_of_mem_openSeg hat' ht'b
      have hprev' : prevLtrMin π (segRevFun π t) = a :=
        prevLtrMin_eq_of_mem_openSeg ha_ltr hat' ht'b
      have hgt : π a < π (segRevFun π t) := hprev' ▸ apply_gt_prevLtrMin ht'_not
      exact (hm a ham).trans hgt

private lemma prevLtrMin_ltrSegInvol {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    prevLtrMin (ltrSegInvol π) j = prevLtrMin π j := by
  apply le_antisymm
  · exact le_prevLtrMin (prevLtrMin_le _ j)
      ((isLtrMinAt_ltrSegInvol_iff π _).mp (isLtrMinAt_prevLtrMin _ j))
  · exact le_prevLtrMin (prevLtrMin_le _ j)
      ((isLtrMinAt_ltrSegInvol_iff π _).mpr (isLtrMinAt_prevLtrMin _ j))

private lemma nextLtrMinNat_ltrSegInvol {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) :
    nextLtrMinNat (ltrSegInvol π) a = nextLtrMinNat π a := by
  have hset : Finset.univ.filter (fun c : Fin n ↦ a < c ∧ (ltrSegInvol π).IsLeftToRightMinAt c) =
      Finset.univ.filter (fun c : Fin n ↦ a < c ∧ π.IsLeftToRightMinAt c) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLtrMinAt_ltrSegInvol_iff]
  unfold nextLtrMinNat
  simp only [hset]

private lemma segRevPerm_ltrSegInvol {n : ℕ} (π : Equiv.Perm (Fin n)) :
    segRevPerm (ltrSegInvol π) = segRevPerm π := by
  ext j
  by_cases hj : π.IsLeftToRightMinAt j
  · have hj' : (ltrSegInvol π).IsLeftToRightMinAt j := (isLtrMinAt_ltrSegInvol_iff π j).mpr hj
    simp [segRevFun_of_isLtrMinAt hj, segRevFun_of_isLtrMinAt hj']
  · have hj' : ¬ (ltrSegInvol π).IsLeftToRightMinAt j :=
      fun h ↦ hj ((isLtrMinAt_ltrSegInvol_iff π j).mp h)
    simp [segRevFun_val_of_not hj, segRevFun_val_of_not hj',
      prevLtrMin_ltrSegInvol, nextLtrMinNat_ltrSegInvol]

private lemma ltrSegInvol_involutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ltrSegInvol (ltrSegInvol π) = π := by
  change ltrSegInvol π * segRevPerm (ltrSegInvol π) = π
  rw [segRevPerm_ltrSegInvol]
  change π * segRevPerm π * segRevPerm π = π
  rw [mul_assoc, segRevPerm_mul_self, mul_one]

private lemma ltrSegInvol_bijective (n : ℕ) :
    Function.Bijective (@ltrSegInvol n) :=
  Function.Involutive.bijective ltrSegInvol_involutive

private lemma segRevFun_lt_of_lt_ltrMin {n : ℕ} {π : Equiv.Perm (Fin n)} {t m : Fin n}
    (htm : t < m) (hm : π.IsLeftToRightMinAt m) : segRevFun π t < m := by
  by_cases ht : π.IsLeftToRightMinAt t
  · rwa [segRevFun_of_isLtrMinAt ht]
  · have hat : prevLtrMin π t < t := prevLtrMin_lt_of_not ht
    have hbm : nextLtrMinNat π (prevLtrMin π t) ≤ m.val :=
      nextLtrMinNat_le_of_ltrMin (hat.trans htm) hm
    have htb : (segRevFun π t).val < nextLtrMinNat π (prevLtrMin π t) :=
      (segRevFun_mem_openSeg ht).2
    exact Fin.lt_def.mpr (htb.trans_le hbm)

private lemma ltrMin_lt_segRevFun_of_lt {n : ℕ} {π : Equiv.Perm (Fin n)} {m t : Fin n}
    (hmt : m < t) (hm : π.IsLeftToRightMinAt m) : m < segRevFun π t := by
  by_cases ht : π.IsLeftToRightMinAt t
  · rwa [segRevFun_of_isLtrMinAt ht]
  · have hma : m ≤ prevLtrMin π t := le_prevLtrMin hmt.le hm
    exact hma.trans_lt (segRevFun_mem_openSeg ht).1

private lemma nextLtrMinNat_le_segRevFun_of_le {n : ℕ} {π : Equiv.Perm (Fin n)} {a t : Fin n}
    (hbt : nextLtrMinNat π a ≤ t.val) : nextLtrMinNat π a ≤ (segRevFun π t).val := by
  unfold nextLtrMinNat at hbt ⊢
  dsimp only at hbt ⊢
  split_ifs at hbt ⊢ with hne
  · let c := (Finset.univ.filter (fun x : Fin n ↦ a < x ∧ π.IsLeftToRightMinAt x)).min' hne
    have hc : π.IsLeftToRightMinAt c := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
    have hct : c ≤ t := Fin.le_def.mpr hbt
    rcases eq_or_lt_of_le hct with rfl | hlt
    · rw [segRevFun_of_isLtrMinAt hc]
    · exact Fin.le_def.mp (ltrMin_lt_segRevFun_of_lt hlt hc).le
  · exact absurd t.isLt (not_lt_of_ge hbt)

private lemma mem_liftShading_baseX3_flip {S : Finset (ℕ × ℕ)} (hS : IsVertSymm2 S)
    {x y : ℕ} (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hy : y ≤ 3) :
    (4 - x, y) ∈ liftShading baseX3 S ↔ (x, y) ∈ liftShading baseX3 S := by
  have hS' := (isVertSymm2_iff_nat S).mp hS
  have hx_cases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases Nat.eq_zero_or_pos y with rfl | hypos
  · rw [mem_liftShading, mem_liftShading]
    rcases hx_cases with rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, le_refl, nonpos_iff_eq_zero, one_ne_zero, tsub_self, zero_tsub,
        false_and, and_false, or_false, Nat.one_le_ofNat, Nat.add_one_sub_one] <;> decide
  · have hy_cases : y = 1 ∨ y = 2 ∨ y = 3 := by omega
    have h1 : (4 - x, y) ∉ baseX3 := by
      rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl | rfl <;> decide
    have h2 : (x, y) ∉ baseX3 := by
      rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl | rfl <;> decide
    rw [mem_liftShading, mem_liftShading]
    simp only [h1, h2, false_or]
    have hxy : 4 - x - 1 = 2 - (x - 1) := by omega
    refine ⟨fun ⟨_, _, hm⟩ ↦ ⟨hx1, by omega, ?_⟩, fun ⟨_, _, hm⟩ ↦ ⟨by omega, by omega, ?_⟩⟩
    · rw [hxy] at hm
      exact (hS'.2 (x - 1) (y - 1) (by omega) (by omega)).mpr hm
    · rw [hxy]
      exact (hS'.2 (x - 1) (y - 1) (by omega) (by omega)).mp hm

private lemma occ_baseX3_structure {n : ℕ} {S : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    {i u v : Fin n} (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ liftShading baseX3 S) :
    π.IsLeftToRightMinAt i ∧ ¬ π.IsLeftToRightMinAt u ∧ ¬ π.IsLeftToRightMinAt v ∧
      prevLtrMin π u = prevLtrMin π v := by
  have hi_ltr : π.IsLeftToRightMinAt i := by
    intro t hti
    by_contra hle
    have hlt : π t < π i := lt_of_le_of_ne (not_lt.mp hle) fun h ↦
      ne_of_lt hti (π.injective h)
    have hmem : boxCoord {i, u, v} π t = (0, 0) := by
      rw [boxCoord_triple π hiu huv hπ]
      simp [hti.le, hlt.le]
    apply hno t (ne_of_lt hti) (ne_of_lt (hti.trans hiu)) (ne_of_lt ((hti.trans hiu).trans huv))
    rw [hmem, mem_liftShading]
    exact Or.inl (by decide)
  have hu_not : ¬ π.IsLeftToRightMinAt u := fun hu ↦
    asymm (lt_of_lt_of_le hπ (min_le_left _ _)) (hu i hiu)
  have hv_not : ¬ π.IsLeftToRightMinAt v := fun hv ↦
    asymm (lt_of_lt_of_le hπ (min_le_right _ _)) (hv i (hiu.trans huv))
  refine ⟨hi_ltr, hu_not, hv_not, le_antisymm (le_prevLtrMin
    ((prevLtrMin_le π u).trans huv.le) (isLtrMinAt_prevLtrMin π u)) ?_⟩
  by_contra hlt
  let av := prevLtrMin π v
  have hauv : prevLtrMin π u < av := not_le.mp hlt
  have hav_ltr : π.IsLeftToRightMinAt av := isLtrMinAt_prevLtrMin π v
  have hu_lt_av : u < av := by
    by_contra hge
    exact not_le_of_gt hauv (le_prevLtrMin (not_lt.mp hge) hav_ltr)
  have hav_lt_v : av < v := prevLtrMin_lt_of_not hv_not
  have hi_lt_av : i < av := hiu.trans hu_lt_av
  have hπ_av : π av < π i := hav_ltr i hi_lt_av
  have hmem : boxCoord {i, u, v} π av = (2, 0) := by
    rw [boxCoord_triple π hiu huv hπ]
    simp [not_le_of_gt hi_lt_av, not_le_of_gt hu_lt_av, hav_lt_v.le, hπ_av.le]
  apply hno av (ne_of_gt hi_lt_av) (ne_of_gt hu_lt_av) (ne_of_lt hav_lt_v)
  rw [hmem, mem_liftShading]
  exact Or.inl (by decide)

private lemma boxCoord_ltrSegInvol_notMem {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsVertSymm2 S)
    {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ liftShading baseX3 S) :
    let u' := segRevPerm π v
    let v' := segRevPerm π u
    i < u' ∧ u' < v' ∧
      ltrSegInvol π i = π i ∧ ltrSegInvol π u' = π v ∧ ltrSegInvol π v' = π u ∧
      ∀ t' : Fin n, t' ≠ i → t' ≠ u' → t' ≠ v' →
        boxCoord {i, u', v'} (ltrSegInvol π) t' ∉ liftShading baseX3 S := by
  obtain ⟨hi_ltr, hu_not, hv_not, hprev_eq⟩ := occ_baseX3_structure hiu huv hπ hno
  let a := prevLtrMin π u
  let b := nextLtrMinNat π a
  let u' := segRevPerm π v
  let v' := segRevPerm π u
  have ha_ltr : π.IsLeftToRightMinAt a := isLtrMinAt_prevLtrMin π u
  have hia : i ≤ a := le_prevLtrMin hiu.le hi_ltr
  have hau : a < u := prevLtrMin_lt_of_not hu_not
  have hvb : v.val < b := by
    change v.val < nextLtrMinNat π (prevLtrMin π u)
    rw [hprev_eq]
    exact lt_nextLtrMinNat π v
  have hu'_val : u'.val = a.val + b - v.val := by
    change (segRevFun π v).val = a.val + b - v.val
    rw [segRevFun_val_of_not hv_not, ← hprev_eq]
  have hv'_val : v'.val = a.val + b - u.val := by
    change (segRevFun π u).val = a.val + b - u.val
    rw [segRevFun_val_of_not hu_not]
  have hau' : a < u' := by rw [Fin.lt_def, hu'_val]; omega
  have hu'v' : u' < v' := by
    have : u.val < v.val := huv
    rw [Fin.lt_def, hu'_val, hv'_val]; omega
  have hv'b : v'.val < b := by
    have : a.val < u.val := hau
    rw [hv'_val]; omega
  have hiu' : i < u' := hia.trans_lt hau'
  have hπi : ltrSegInvol π i = π i := by
    simp [ltrSegInvol, segRevFun_of_isLtrMinAt hi_ltr]
  have hπu' : ltrSegInvol π u' = π v := by
    simp [ltrSegInvol, u', segRevFun_involutive π v]
  have hπv' : ltrSegInvol π v' = π u := by
    simp [ltrSegInvol, v', segRevFun_involutive π u]
  refine ⟨hiu', hu'v', hπi, hπu', hπv', fun t' ht'i ht'u' ht'v' ↦ ?_⟩
  let t := segRevPerm π t'
  have hti : t ≠ i := fun h ↦ ht'i (by
    have := congrArg (segRevPerm π) h
    simpa [t, segRevFun_involutive π t', segRevFun_of_isLtrMinAt hi_ltr] using this)
  have htv : t ≠ v := fun h ↦ ht'u' (by
    have := congrArg (segRevPerm π) h
    simpa [t, u', segRevFun_involutive π t'] using this)
  have htu : t ≠ u := fun h ↦ ht'v' (by
    have := congrArg (segRevPerm π) h
    simpa [t, v', segRevFun_involutive π t'] using this)
  have hπt' : ltrSegInvol π t' = π t := by
    simp [ltrSegInvol, t]
  have hmin_eq : min (ltrSegInvol π u') (ltrSegInvol π v') = min (π u) (π v) := by
    rw [hπu', hπv', min_comm]
  have hmax_eq : max (ltrSegInvol π u') (ltrSegInvol π v') = max (π u) (π v) := by
    rw [hπu', hπv', max_comm]
  have hπ' : ltrSegInvol π i < min (ltrSegInvol π u') (ltrSegInvol π v') := by
    rwa [hπi, hmin_eq]
  have hbc' := boxCoord_triple (ltrSegInvol π) hiu' hu'v' hπ' (t := t')
  have hbc := boxCoord_triple π hiu huv hπ (t := t)
  rw [hπi, hπt', hmin_eq, hmax_eq] at hbc'
  set y := if π t ≤ π i then 0 else if π t ≤ min (π u) (π v) then 1
    else if π t ≤ max (π u) (π v) then 2 else 3
  have hy3 : y ≤ 3 := by dsimp only [y]; split_ifs <;> omega
  have hnot_orig : boxCoord {i, u, v} π t ∉ liftShading baseX3 S := hno t hti htu htv
  by_cases h1 : t' ≤ i
  · have ht'lt : t' < i := lt_of_le_of_ne h1 ht'i
    have htlt : t < i := segRevFun_lt_of_lt_ltrMin ht'lt hi_ltr
    have hx' : boxCoord {i, u', v'} (ltrSegInvol π) t' = (0, y) := by rw [hbc']; simp [h1, y]
    have hx : boxCoord {i, u, v} π t = (0, y) := by rw [hbc]; simp [htlt.le, y]
    rwa [hx', ← hx]
  · have hit' : i < t' := not_le.mp h1
    have hit : i < t := ltrMin_lt_segRevFun_of_lt hit' hi_ltr
    by_cases h2 : t' ≤ a
    · have hta : t ≤ a := by
        rcases eq_or_lt_of_le h2 with rfl | ht'a
        · simp [t, segRevFun_of_isLtrMinAt ha_ltr]
        · exact (segRevFun_lt_of_lt_ltrMin ht'a ha_ltr).le
      have hx' : boxCoord {i, u', v'} (ltrSegInvol π) t' = (1, y) := by
        rw [hbc']; simp [h1, (h2.trans hau'.le), y]
      have hx : boxCoord {i, u, v} π t = (1, y) := by
        rw [hbc]; simp [not_le_of_gt hit, (hta.trans hau.le), y]
      rwa [hx', ← hx]
    · have hat' : a < t' := not_le.mp h2
      by_cases h3 : b ≤ t'.val
      · have hbt : b ≤ t.val := nextLtrMinNat_le_segRevFun_of_le h3
        have hv't' : v' < t' := Fin.lt_def.mpr (hv'b.trans_le h3)
        have hvt : v < t := Fin.lt_def.mpr (hvb.trans_le hbt)
        have hx' : boxCoord {i, u', v'} (ltrSegInvol π) t' = (3, y) := by
          rw [hbc']
          simp [h1, not_le_of_gt (hu'v'.trans hv't'), not_le_of_gt hv't', y]
        have hx : boxCoord {i, u, v} π t = (3, y) := by
          rw [hbc]
          simp [not_le_of_gt hit, not_le_of_gt (huv.trans hvt), not_le_of_gt hvt, y]
        rwa [hx', ← hx]
      · have ht'b : t'.val < b := not_le.mp h3
        have ht'_not : ¬ π.IsLeftToRightMinAt t' := not_isLtrMinAt_of_mem_openSeg hat' ht'b
        have hprev_t' : prevLtrMin π t' = a :=
          prevLtrMin_eq_of_mem_openSeg ha_ltr hat' ht'b
        have ht_val : t.val = a.val + b - t'.val := by
          change (segRevFun π t').val = a.val + b - t'.val
          rw [segRevFun_val_of_not ht'_not, hprev_t']
        set x := if t ≤ i then 0 else if t ≤ u then 1 else if t ≤ v then 2 else 3
        have hx_bounds : 1 ≤ x ∧ x ≤ 3 := by
          dsimp only [x]; simp only [not_le_of_gt hit, ↓reduceIte]; split_ifs <;> omega
        have hx'_eq : (if t' ≤ i then 0 else if t' ≤ u' then 1 else if t' ≤ v' then 2 else 3) =
            4 - x := by
          dsimp only [x]
          simp only [h1, not_le_of_gt hit, ↓reduceIte]
          have hne_u' : t'.val ≠ u'.val := fun h ↦ ht'u' (Fin.ext h)
          have hne_v' : t'.val ≠ v'.val := fun h ↦ ht'v' (Fin.ext h)
          split_ifs with c1 c2 d1 d2 d3 d4 <;>
            simp only [Fin.le_def, hu'_val, hv'_val, ht_val] at * <;> omega
        have hbc'_eq : boxCoord {i, u', v'} (ltrSegInvol π) t' = (4 - x, y) := by
          rw [hbc', hx'_eq]
        have hbc_eq : boxCoord {i, u, v} π t = (x, y) := hbc
        rw [hbc'_eq, mem_liftShading_baseX3_flip hS hx_bounds.1 hx_bounds.2 hy3, ← hbc_eq]
        exact hnot_orig

private lemma isOcc132_ltrSegInvol_of_isOcc123 {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsVertSymm2 S)
    {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (h : IsOcc123 (liftShading baseX3 S) π i u v) :
    IsOcc132 (liftShading baseX3 S) (ltrSegInvol π) i (segRevPerm π v) (segRevPerm π u) := by
  rw [isOcc123_def] at h
  rcases h with ⟨hiu, huv, hπiu, hπuv, hno⟩
  have hπ : π i < min (π u) (π v) := by rw [min_eq_left hπuv.le]; exact hπiu
  obtain ⟨hiu', hu'v', hπi, hπu', hπv', hno'⟩ := boxCoord_ltrSegInvol_notMem hS hiu huv hπ hno
  rw [isOcc132_def]
  exact ⟨hiu', hu'v', by rw [hπi, hπv']; exact hπiu, by rw [hπv', hπu']; exact hπuv, hno'⟩

private lemma isOcc123_ltrSegInvol_of_isOcc132 {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsVertSymm2 S)
    {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (h : IsOcc132 (liftShading baseX3 S) π i u v) :
    IsOcc123 (liftShading baseX3 S) (ltrSegInvol π) i (segRevPerm π v) (segRevPerm π u) := by
  rw [isOcc132_def] at h
  rcases h with ⟨hiu, huv, hπiv, hπvu, hno⟩
  have hπ : π i < min (π u) (π v) := by rw [min_eq_right hπvu.le]; exact hπiv
  obtain ⟨hiu', hu'v', hπi, hπu', hπv', hno'⟩ := boxCoord_ltrSegInvol_notMem hS hiu huv hπ hno
  rw [isOcc123_def]
  exact ⟨hiu', hu'v', by rw [hπi, hπu']; exact hπiv, by rw [hπu', hπv']; exact hπvu, hno'⟩

private lemma meshOccCount_pat123_ltrSegInvol {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsVertSymm2 S)
    (π : Equiv.Perm (Fin n)) :
    (ltrSegInvol π).meshCount (pat123 (liftShading baseX3 S)) =
      π.meshCount (pat132 (liftShading baseX3 S)) := by
  rw [meshOccCount_pat123_eq_card, meshOccCount_pat132_eq_card]
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1, segRevPerm π p.2.2, segRevPerm π p.2.1))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_occ132Finset] at hp
    rw [mem_occ123Finset]
    exact isOcc123_ltrSegInvol_of_isOcc132 hS hp
  · rcases p₁ with ⟨i₁, u₁, v₁⟩
    rcases p₂ with ⟨i₂, u₂, v₂⟩
    have hi : i₁ = i₂ := (Prod.mk.inj h).1
    have hv : v₁ = v₂ := (segRevPerm π).injective (Prod.mk.inj (Prod.mk.inj h).2).1
    have hu : u₁ = u₂ := (segRevPerm π).injective (Prod.mk.inj (Prod.mk.inj h).2).2
    subst hi hu hv; rfl
  · rcases q with ⟨i, u', v'⟩
    rw [mem_occ123Finset] at hq
    refine ⟨(i, segRevPerm π v', segRevPerm π u'), ?_, ?_⟩
    · rw [mem_occ132Finset]
      have hback := isOcc132_ltrSegInvol_of_isOcc123 hS hq
      rwa [ltrSegInvol_involutive, segRevPerm_ltrSegInvol] at hback
    · exact Prod.ext rfl (Prod.ext (segRevFun_involutive π u') (segRevFun_involutive π v'))

/-- **Subsection 4.1 General Vertical-Symmetry Theorem**: for every vertically symmetric length-2
shading `S ⊆ [0, 2]²`, the mesh patterns `(123, liftShading baseX3 S)` and
`(132, liftShading baseX3 S)` are jointly equidistributed. -/
theorem isJointlyEquidistributed_liftShading_baseX3_of_vertSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsVertSymm2 S) :
    IsJointlyEquidistributed123And132 (liftShading baseX3 S) := by
  rw [← isJointlyEquidistributed_pat123_pat132_iff]
  refine isJointEquidistributed_of_involutive (fun _ ↦ ltrSegInvol)
    (fun _ ↦ ltrSegInvol_involutive) fun _ π ↦ ?_
  have h := meshOccCount_pat123_ltrSegInvol hS (ltrSegInvol π)
  rw [ltrSegInvol_involutive] at h
  exact h.symm

private lemma isVertSymm2_transposeShading_of_isHorizSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsHorizSymm2 S) : IsVertSymm2 (transposeShading S) := by
  have hS' := (isHorizSymm2_iff_nat S).mp hS
  rw [isVertSymm2_iff_nat]
  refine ⟨?_, fun x y hx hy ↦ ?_⟩
  · rintro ⟨x, y⟩ hxy
    rw [mem_transposeShading] at hxy
    exact ⟨(hS'.1 (y, x) hxy).2, (hS'.1 (y, x) hxy).1⟩
  · rw [mem_transposeShading, mem_transposeShading]
    exact hS'.2 y x hy hx

/-- **Subsection 4.1 General Horizontal-Symmetry Theorem (Transpose Dual)**: for every horizontally
symmetric length-2 shading `S ⊆ [0, 2]²`, `(123, liftShading baseY3 S)` and
`(132, liftShading baseY3 S)` are jointly equidistributed. -/
theorem isJointlyEquidistributed_liftShading_baseY3_of_horizSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsHorizSymm2 S) :
    IsJointlyEquidistributed123And132 (liftShading baseY3 S) := by
  have hvert := isVertSymm2_transposeShading_of_isHorizSymm2 hS
  have htr : liftShading baseY3 S =
      transposeShading (liftShading baseX3 (transposeShading S)) := by
    simp
  rw [htr, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_liftShading_baseX3_of_vertSymm2 hvert

/-- Joint equidistribution for pairs `X^(3)_1` through `X^(3)_8` (Table 6). -/
theorem isJointlyEquidistributed_shadingX3_one_to_eight {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsJointlyEquidistributed123And132 (shadingX3 j) := by
  have hsymm : IsVertSymm2 (innerX3 j) := by
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact isJointlyEquidistributed_liftShading_baseX3_of_vertSymm2 hsymm

/-- Joint equidistribution for pairs `Y^(3)_1` through `Y^(3)_8` (Table 6). -/
theorem isJointlyEquidistributed_shadingY3_one_to_eight {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsJointlyEquidistributed123And132 (shadingY3 j) := by
  rw [← transposeShading_shadingX3, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX3_one_to_eight hj1 hj8

/-! ### Subsection 4.2: Theorem 4.1 (`X^(3)_9` and `Y^(3)_9` via unique swap) -/

private lemma x3_nine_adj_and_max {n : ℕ} {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ shadingX3 9) :
    v.val = u.val + 1 ∧ ∀ t : Fin n, π t ≤ max (π u) (π v) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · have _hlt : u.val < v.val := huv
    by_contra hne
    have hgt : u.val + 1 < v.val := by omega
    let t : Fin n := ⟨u.val + 1, hgt.trans v.isLt⟩
    have htu : u < t := Fin.lt_def.mpr (by dsimp [t]; omega)
    have htv : t < v := Fin.lt_def.mpr hgt
    have hit : i < t := hiu.trans htu
    have hbc := boxCoord_triple π hiu huv hπ (t := t)
    have hx : (boxCoord {i, u, v} π t).1 = 2 := by
      rw [hbc]; simp [not_le_of_gt hit, not_le_of_gt htu, htv.le]
    have hy : (boxCoord {i, u, v} π t).2 ≤ 3 := by
      rw [hbc]; dsimp only; split_ifs <;> omega
    have hmem : boxCoord {i, u, v} π t ∈ shadingX3 9 := by
      rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
      rw [hpt] at hx hy
      dsimp only at hx hy
      subst hx
      have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    exact hno t (ne_of_gt hit) (ne_of_gt htu) (ne_of_lt htv) hmem
  · by_cases hti : t = i
    · subst hti; exact (hπ.trans_le (min_le_max)).le
    · by_cases htu : t = u
      · subst htu; exact le_max_left _ _
      · by_cases htv : t = v
        · subst htv; exact le_max_right _ _
        · by_contra hgt
          have hmax : max (π u) (π v) < π t := not_le.mp hgt
          have hbc := boxCoord_triple π hiu huv hπ (t := t)
          have hy : (boxCoord {i, u, v} π t).2 = 3 := by
            rw [hbc]
            simp [not_le_of_gt (hπ.trans (min_le_max.trans_lt hmax)),
              not_le_of_gt (min_le_max.trans_lt hmax), not_le_of_gt hmax]
          have hx : (boxCoord {i, u, v} π t).1 ≤ 3 := by
            rw [hbc]; dsimp only; split_ifs <;> omega
          have hmem : boxCoord {i, u, v} π t ∈ shadingX3 9 := by
            rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
            rw [hpt] at hx hy
            dsimp only at hx hy
            subst hy
            have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> decide
          exact hno t hti htu htv hmem

private lemma unique_first_of_col_zero_zero_one {n : ℕ} {R : Finset (ℕ × ℕ)}
    (h00 : (0, 0) ∈ R) (h01 : (0, 1) ∈ R) {π : Equiv.Perm (Fin n)} {i₁ i₂ u v : Fin n}
    (hi₁u : i₁ < u) (hi₂u : i₂ < u) (huv : u < v)
    (hπ₁ : π i₁ < min (π u) (π v)) (hπ₂ : π i₂ < min (π u) (π v))
    (hno₁ : ∀ t : Fin n, t ≠ i₁ → t ≠ u → t ≠ v → boxCoord {i₁, u, v} π t ∉ R)
    (hno₂ : ∀ t : Fin n, t ≠ i₂ → t ≠ u → t ≠ v → boxCoord {i₂, u, v} π t ∉ R) :
    i₁ = i₂ := by
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hi₂u hi₁u hπ₂ hπ₁ hno₂ hno₁ hgt).symm
  exfalso
  have hne_val : π i₁ ≠ π i₂ := fun h ↦ ne_of_lt hlt (π.injective h)
  rcases lt_or_gt_of_ne hne_val with h12 | h21
  · have hmem : boxCoord {i₂, u, v} π i₁ = (0, 0) := by
      rw [boxCoord_triple π hi₂u huv hπ₂]
      simp [hlt.le, h12.le]
    exact hno₂ i₁ (ne_of_lt hlt) (ne_of_lt hi₁u) (ne_of_lt (hi₁u.trans huv)) (hmem ▸ h00)
  · have hmem : boxCoord {i₂, u, v} π i₁ = (0, 1) := by
      rw [boxCoord_triple π hi₂u huv hπ₂]
      simp [hlt.le, not_le_of_gt h21, hπ₁.le]
    exact hno₂ i₁ (ne_of_lt hlt) (ne_of_lt hi₁u) (ne_of_lt (hi₁u.trans huv)) (hmem ▸ h01)

/-- At-most-one occurrence of `(123, shadingX3 9)` in any permutation (Theorem 4.1). -/
theorem meshOccCount_pat123_shadingX3_nine_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingX3 9)) ≤ 1 := by
  refine meshOccCount_pat123_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc123_def] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, hu₁v₁, hπi₁u₁, hπu₁v₁, hno₁⟩
  rcases h₂ with ⟨hi₂u₂, hu₂v₂, hπi₂u₂, hπu₂v₂, hno₂⟩
  have hπ₁ : π i₁ < min (π u₁) (π v₁) := by rw [min_eq_left hπu₁v₁.le]; exact hπi₁u₁
  have hπ₂ : π i₂ < min (π u₂) (π v₂) := by rw [min_eq_left hπu₂v₂.le]; exact hπi₂u₂
  obtain ⟨hv₁, hmax₁⟩ := x3_nine_adj_and_max hi₁u₁ hu₁v₁ hπ₁ hno₁
  obtain ⟨hv₂, hmax₂⟩ := x3_nine_adj_and_max hi₂u₂ hu₂v₂ hπ₂ hno₂
  rw [max_eq_right hπu₁v₁.le] at hmax₁
  rw [max_eq_right hπu₂v₂.le] at hmax₂
  have hv_eq : v₁ = v₂ := π.injective (le_antisymm (hmax₂ v₁) (hmax₁ v₂))
  subst hv_eq
  have hu_eq : u₁ = u₂ := Fin.ext (by omega)
  subst hu_eq
  exact ⟨unique_first_of_col_zero_zero_one (by decide) (by decide)
    hi₁u₁ hi₂u₂ hu₁v₁ hπ₁ hπ₂ hno₁ hno₂, rfl, rfl⟩

/-- At-most-one occurrence of `(132, shadingX3 9)` in any permutation (Theorem 4.1). -/
theorem meshOccCount_pat132_shadingX3_nine_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 (shadingX3 9)) ≤ 1 := by
  refine meshOccCount_pat132_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc132_def] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, hu₁v₁, hπi₁v₁, hπv₁u₁, hno₁⟩
  rcases h₂ with ⟨hi₂u₂, hu₂v₂, hπi₂v₂, hπv₂u₂, hno₂⟩
  have hπ₁ : π i₁ < min (π u₁) (π v₁) := by rw [min_eq_right hπv₁u₁.le]; exact hπi₁v₁
  have hπ₂ : π i₂ < min (π u₂) (π v₂) := by rw [min_eq_right hπv₂u₂.le]; exact hπi₂v₂
  obtain ⟨hv₁, hmax₁⟩ := x3_nine_adj_and_max hi₁u₁ hu₁v₁ hπ₁ hno₁
  obtain ⟨hv₂, hmax₂⟩ := x3_nine_adj_and_max hi₂u₂ hu₂v₂ hπ₂ hno₂
  rw [max_eq_left hπv₁u₁.le] at hmax₁
  rw [max_eq_left hπv₂u₂.le] at hmax₂
  have hu_eq : u₁ = u₂ := π.injective (le_antisymm (hmax₂ u₁) (hmax₁ u₂))
  subst hu_eq
  have hv_eq : v₁ = v₂ := Fin.ext (by omega)
  subst hv_eq
  exact ⟨unique_first_of_col_zero_zero_one (by decide) (by decide)
    hi₁u₁ hi₂u₂ hu₁v₁ hπ₁ hπ₂ hno₁ hno₂, rfl, rfl⟩

/-- **Theorem 4.1 (`X^(3)_9`)**: `(123, shadingX3 9)` and `(132, shadingX3 9)` are jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingX3_nine :
    IsJointlyEquidistributed123And132 (shadingX3 9) :=
  isJointlyEquidistributed123And132_of_occ_le_one
    meshOccCount_pat123_shadingX3_nine_le_one
    meshOccCount_pat132_shadingX3_nine_le_one

/-- **Theorem 4.1 (`Y^(3)_9`)**: `(123, shadingY3 9)` and `(132, shadingY3 9)` are jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingY3_nine :
    IsJointlyEquidistributed123And132 (shadingY3 9) := by
  rw [← transposeShading_shadingX3, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX3_nine

/-- **Section 4 Summary (`X^(3)_1..9`)**: joint equidistribution holds for all nine pairs of type
`X^(3)`. -/
theorem isJointlyEquidistributed_shadingX3 {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    IsJointlyEquidistributed123And132 (shadingX3 j) := by
  rcases eq_or_lt_of_le hj9 with rfl | hlt
  · exact isJointlyEquidistributed_shadingX3_nine
  · exact isJointlyEquidistributed_shadingX3_one_to_eight hj1 (by omega)

/-- **Section 4 Summary (`Y^(3)_1..9`)**: joint equidistribution holds for all nine pairs of type
`Y^(3)`. -/
theorem isJointlyEquidistributed_shadingY3 {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    IsJointlyEquidistributed123And132 (shadingY3 j) := by
  rw [← transposeShading_shadingX3, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX3 hj1 hj9

end Papers.arxiv_2506_23148
