module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.WreathPinnacles

/-!
# Norm Multiplicity and Maximum Pinnacle Cardinality

Distinctness of norm coordinates across any admissible pinnacle set, pairwise slice disjointness,
the tight upper bound `#Pin(w) ≤ ⌊(n - 1) / 2⌋`, and stabilization of the $\APS_d(m, n)$
filtration, proved under standard Lean axioms.

## Main declarations

- `EquivariantWreathPerm.injective_coordOf_apply_baseElem`, `injOn_coordOf_of_mem_apsAllFinset`,
  `card_wNormSet_of_mem_apsAllFinset`, `disjoint_wNormSet_piSlice_of_mem_apsAllFinset`.
- `EquivariantWreathPerm.two_mul_card_pin_add_one_le`, `EquivariantWreathPerm.card_pin_le`,
  `EquivariantWreathPerm.exists_card_pin_eq`, `apsFinset_sdiff_eq_empty_of_lt`,
  `apsFinset_floor_eq_apsAllFinset`, `apsFinset_ssubset_succ`.

## Source correspondence

Corresponds to Section 2 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 331–371; `\label{lem: multiplicity}`, `\label{lem:maxLength}`,
`\label{eq:APSfiltration2}`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section Multiplicity

/-- An equivariant wreath permutation acts injectively on base-element norm coordinates
`Fin n`. -/
theorem EquivariantWreathPerm.injective_coordOf_apply_baseElem {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) :
    Function.Injective fun i : Fin n ↦ (w.1 (WreathElem.baseElem hm i)).coordOf := by
  intro i j hcoord
  have hnz : NeZero m := ⟨hm.ne'⟩
  let z₁ := w.1 (WreathElem.baseElem hm i)
  let z₂ := w.1 (WreathElem.baseElem hm j)
  have hcoord' : z₁.coordOf = z₂.coordOf := hcoord
  let c : rootsOfUnity m ℂ := WreathElem.primRootOfUnity m ^ (z₂.expOf - z₁.expOf).val
  have hsmul : c • z₁ = z₂ := by
    have h₁ : c • z₁ = c • WreathElem.mk z₁.expOf z₁.coordOf := by
      rw [WreathElem.mk_expOf_coordOf hm]
    rw [h₁, WreathElem.smul_mk, WreathElem.rootExp_mk_pow, sub_add_cancel, hcoord']
    exact WreathElem.mk_expOf_coordOf hm z₂
  have hw : w.1 (c • WreathElem.baseElem hm i) = w.1 (WreathElem.baseElem hm j) := by
    rw [equivariant_smul_eq]; exact hsmul
  have hbase := congrArg WreathElem.coordOf (w.1.injective hw)
  simpa only [WreathElem.coordOf_smul, WreathElem.coordOf_baseElem] using hbase

/-- The norm coordinate map `WreathElem.coordOf` is injective on the pinnacle set of any
equivariant wreath permutation. -/
theorem EquivariantWreathPerm.injOn_coordOf_pin {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) :
    Set.InjOn WreathElem.coordOf (EquivariantWreathPerm.pin hm w : Set (WreathElem m n)) := by
  intro z₁ hz₁ z₂ hz₂ hcoord
  rcases (EquivariantWreathPerm.mem_pin_iff hm w z₁).mp hz₁ with ⟨i₁, _, rfl⟩
  rcases (EquivariantWreathPerm.mem_pin_iff hm w z₂).mp hz₂ with ⟨i₂, _, rfl⟩
  rw [EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w hcoord]

/-- Distinct elements of an admissible pinnacle set $P \in \APS(m, n)$ have distinct base
coordinates (`\label{lem: multiplicity}`). -/
theorem injOn_coordOf_of_mem_apsAllFinset {m n : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) :
    Set.InjOn WreathElem.coordOf (P : Set (WreathElem m n)) := by
  rcases mem_apsAllFinset_iff.mp hP with ⟨hm, w, rfl⟩
  exact EquivariantWreathPerm.injOn_coordOf_pin hm w

/-- Distinct elements of an admissible pinnacle set $P \in \APS_d(m, n)$ have distinct base
coordinates. -/
theorem injOn_coordOf_of_mem_apsFinset {m n d : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsFinset m n d) :
    Set.InjOn WreathElem.coordOf (P : Set (WreathElem m n)) :=
  injOn_coordOf_of_mem_apsAllFinset (apsFinset_subset_apsAllFinset m n d hP)

/-- Two distinct elements of an admissible pinnacle set $P \in \APS(m, n)$ have distinct norm
coordinates in `Fin n`. -/
theorem coordOf_ne_of_ne_of_mem_apsAllFinset {m n : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) {z₁ z₂ : WreathElem m n}
    (hz₁ : z₁ ∈ P) (hz₂ : z₂ ∈ P) (hne : z₁ ≠ z₂) : z₁.coordOf ≠ z₂.coordOf :=
  fun hcoord ↦ hne (injOn_coordOf_of_mem_apsAllFinset hP hz₁ hz₂ hcoord)

/-- The norm projection `wNormSet P` of any $P \in \APS(m, n)$ has the same cardinality as $P$. -/
theorem card_wNormSet_of_mem_apsAllFinset {m n : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) : (wNormSet P).card = P.card := by
  rw [wNormSet_def, Finset.card_image_of_injOn (injOn_coordOf_of_mem_apsAllFinset hP)]

/-- The norm projection `wNormSet P` of any $P \in \APS_d(m, n)$ has the same cardinality as $P$. -/
theorem card_wNormSet_of_mem_apsFinset {m n d : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsFinset m n d) : (wNormSet P).card = P.card :=
  card_wNormSet_of_mem_apsAllFinset (apsFinset_subset_apsAllFinset m n d hP)

/-- In the sorted enumeration `P.orderEmbOfFin rfl` of an admissible pinnacle set
$P \in \APS(m, n)$, distinct indices produce distinct norm coordinates. -/
theorem coordOf_orderEmbOfFin_injective_of_mem_apsAllFinset {m n : ℕ}
    {P : Finset (WreathElem m n)} (hP : P ∈ apsAllFinset m n) :
    Function.Injective fun i : Fin P.card ↦ (P.orderEmbOfFin rfl i).coordOf := fun i₁ i₂ h ↦
  (P.orderEmbOfFin rfl).injective (injOn_coordOf_of_mem_apsAllFinset hP
    (Finset.orderEmbOfFin_mem P rfl i₁) (Finset.orderEmbOfFin_mem P rfl i₂) h)

/-- Distinct root-exponent slices `piSlice i P` and `piSlice j P` of an admissible pinnacle set
$P \in \APS(m, n)$ have disjoint norm projections. -/
theorem disjoint_wNormSet_piSlice_of_mem_apsAllFinset {m n : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P)) := by
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
  rcases mem_wNormSet_iff.mp hxi with ⟨z₁, hz₁, rfl⟩
  rcases mem_wNormSet_iff.mp hxj with ⟨z₂, hz₂, hcoord⟩
  rcases mem_piSlice_iff.mp hz₁ with ⟨hz₁P, he₁⟩
  rcases mem_piSlice_iff.mp hz₂ with ⟨hz₂P, he₂⟩
  exact hij (he₁.symm.trans
    ((congrArg WreathElem.expOf (injOn_coordOf_of_mem_apsAllFinset hP hz₁P hz₂P hcoord.symm)).trans
      he₂))

end Multiplicity

section MaxLengthAndFiltration

/-- For any nonempty finset `T` of peak indices of `w`, the adjacent non-peak positions produce at
least `T.card + 1` distinct non-peak indices `s` whose images under `w` lie strictly below some
element of `w '' T`. -/
theorem peakNeighbors_nonpeak {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) {T : Finset (Fin n)}
    (hT_sub : ∀ k ∈ T, EquivariantWreathPerm.IsPeakAt hm w k) (hT_ne : T.Nonempty) :
    ∃ N : Finset (Fin n), N.card = T.card + 1 ∧
      (∀ s ∈ N, ¬ EquivariantWreathPerm.IsPeakAt hm w s) ∧
      (∀ s ∈ N, ∃ k ∈ T,
        w.1 (WreathElem.baseElem hm s) < w.1 (WreathElem.baseElem hm k)) := by
  let kMax : Fin n := T.max' hT_ne
  have hkMax_mem : kMax ∈ T := T.max'_mem hT_ne
  have hkMax_peak := (EquivariantWreathPerm.isPeakAt_iff hm w kMax).mp (hT_sub kMax hkMax_mem)
  let jMax : Fin n := ⟨kMax.val + 1, hkMax_peak.2.choose⟩
  let lefts : Finset (Fin n) :=
    T.image fun k : Fin n ↦ ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
  have hlefts_inj : Set.InjOn
      (fun k : Fin n ↦ (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n))
      (T : Set (Fin n)) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hp₁ := (EquivariantWreathPerm.isPeakAt_iff hm w k₁).mp (hT_sub k₁ hk₁)
    have hp₂ := (EquivariantWreathPerm.isPeakAt_iff hm w k₂).mp (hT_sub k₂ hk₂)
    exact Fin.ext (by have := congrArg Fin.val heq; simp only at this; omega)
  have hjMax_notMem : jMax ∉ lefts := by
    rw [Finset.mem_image]; rintro ⟨k, hk, heq⟩
    have hle : k.val ≤ kMax.val := T.le_max' k hk
    have hval := congrArg Fin.val heq; dsimp only [jMax] at hval; omega
  refine ⟨insert jMax lefts, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hjMax_notMem, Finset.card_image_of_injOn hlefts_inj]
  · intro s hs hspeak
    rcases Finset.mem_insert.mp hs with rfl | hs_left
    · have hspeak' := (EquivariantWreathPerm.isPeakAt_iff hm w jMax).mp hspeak
      have hleft_eq : (⟨jMax.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) jMax.isLt⟩ : Fin n) =
          kMax := Fin.ext (by change kMax.val + 1 - 1 = kMax.val; omega)
      exact lt_asymm (by simpa only [hleft_eq] using hspeak'.2.2.1) hkMax_peak.2.choose_spec.2
    · rcases Finset.mem_image.mp hs_left with ⟨k, hk, rfl⟩
      have hk_peak := (EquivariantWreathPerm.isPeakAt_iff hm w k).mp (hT_sub k hk)
      have hs_peak := (EquivariantWreathPerm.isPeakAt_iff hm w _).mp hspeak
      have hsucc_eq : (⟨(⟨k.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n).val + 1,
          hs_peak.2.choose⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
      exact lt_asymm (by simpa only [hsucc_eq] using hs_peak.2.choose_spec.2)
        hk_peak.2.choose_spec.1
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs_left
    · exact ⟨kMax, hkMax_mem, hkMax_peak.2.choose_spec.2⟩
    · rcases Finset.mem_image.mp hs_left with ⟨k, hk, rfl⟩
      exact ⟨k, hk, ((EquivariantWreathPerm.isPeakAt_iff hm w k).mp (hT_sub k hk)).2.choose_spec.1⟩

/-- For any `w : EquivariantWreathPerm m n` with `0 < n`, `2 * (pin hm w).card + 1 ≤ n`. -/
theorem EquivariantWreathPerm.two_mul_card_pin_add_one_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (w : EquivariantWreathPerm m n) :
    2 * (EquivariantWreathPerm.pin hm w).card + 1 ≤ n := by
  let S := Finset.univ.filter fun i : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w i
  have hcard_le : (EquivariantWreathPerm.pin hm w).card ≤ S.card := by
    rw [EquivariantWreathPerm.pin_def]; exact Finset.card_image_le
  suffices hS : 2 * S.card + 1 ≤ n by omega
  by_cases hne : S.Nonempty
  · rcases peakNeighbors_nonpeak hm w (fun k hk ↦ (Finset.mem_filter.mp hk).2) hne with
      ⟨N, hNcard, hNnp, -⟩
    have hle : N.card ≤ (Finset.univ \ S).card := Finset.card_le_card fun s hs ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, fun hsS ↦ hNnp s hs (Finset.mem_filter.mp hsS).2⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hNcard] at hle
    have hle' : S.card + 1 ≤ n - S.card := hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega

/-- For every `w : EquivariantWreathPerm m n`, the pinnacle set has cardinality at most
`(n - 1) / 2` (`\label{lem:maxLength}`). -/
theorem EquivariantWreathPerm.card_pin_le {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) :
    (EquivariantWreathPerm.pin hm w).card ≤ (n - 1) / 2 := by
  by_cases hn : 0 < n
  · have h := EquivariantWreathPerm.two_mul_card_pin_add_one_le hm hn w; omega
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0
    have hemp : EquivariantWreathPerm.pin hm w = ∅ := by
      ext z; simp only [EquivariantWreathPerm.mem_pin_iff, Finset.notMem_empty, iff_false,
        not_exists]; exact fun i ↦ Fin.elim0 i
    rw [hemp, Finset.card_empty]

/-- For any $P \in \APS(m, n)$, we have $2 \cdot \#P \le n$. -/
theorem two_mul_card_le_of_mem_apsAllFinset {m n : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) : 2 * P.card ≤ n := by
  rcases mem_apsAllFinset_iff.mp hP with ⟨hm, w, rfl⟩
  by_cases hn : 0 < n
  · have h := EquivariantWreathPerm.two_mul_card_pin_add_one_le hm hn w; omega
  · have h := EquivariantWreathPerm.card_pin_le hm w
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0; omega

/-- For any $P \in \APS(m, n)$, we have $\#P \le \lfloor (n - 1) / 2 \rfloor$. -/
theorem card_le_of_mem_apsAllFinset {m n : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) : P.card ≤ (n - 1) / 2 := by
  rcases mem_apsAllFinset_iff.mp hP with ⟨hm, w, rfl⟩
  exact EquivariantWreathPerm.card_pin_le hm w

/-- Tightness of `\label{lem:maxLength}` for `1 < m`, via alternating exponent `0` peaks and
exponent `m - 1` valleys. -/
theorem EquivariantWreathPerm.exists_card_pin_eq_of_one_lt {m n : ℕ} (hm : 1 < m) :
    ∃ w : EquivariantWreathPerm m n,
      (EquivariantWreathPerm.pin (Nat.zero_lt_of_lt hm) w).card = (n - 1) / 2 := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  let f : Fin n → WreathElem m n := fun k ↦ WreathElem.mk
    (if k.val % 2 = 1 ∧ k.val + 1 < n then ⟨0, hm0⟩ else ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩) k
  have hf : Function.Injective fun k ↦ (f k).coordOf := fun k₁ k₂ h ↦ by
    simpa only [f, WreathElem.coordOf_mk hm0] using h
  let w := EquivariantWreathPerm.ofBaseFn hm0 f hf
  have hpeak_iff : ∀ k : Fin n,
      EquivariantWreathPerm.IsPeakAt hm0 w k ↔ k.val % 2 = 1 ∧ k.val + 1 < n := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    constructor
    · rintro ⟨hk0, hk1, hlt1, -⟩
      by_contra hnot
      simp only [w, ofBaseFn_apply_baseElem, f, WreathElem.mk_lt_mk_iff hm0] at hlt1
      split_ifs at hlt1 <;> simp only [Fin.mk_lt_mk, Fin.ext_iff] at hlt1 <;> omega
    · rintro ⟨hodd, hk1⟩
      refine ⟨by omega, hk1, ?_, ?_⟩ <;>
        · simp only [w, ofBaseFn_apply_baseElem, f, WreathElem.mk_lt_mk_iff hm0]
          split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
  refine ⟨w, ?_⟩
  have hpin_card : (EquivariantWreathPerm.pin hm0 w).card =
      (Finset.univ.filter fun k : Fin n ↦ k.val % 2 = 1 ∧ k.val + 1 < n).card := by
    rw [EquivariantWreathPerm.pin_def, Finset.card_image_of_injective _ fun k₁ k₂ h ↦ hf (by
      have hc := congrArg WreathElem.coordOf h
      simpa only [w, ofBaseFn_apply_baseElem] using hc)]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpeak_iff k
  let g : Fin ((n - 1) / 2) → Fin n := fun j ↦ ⟨2 * j.val + 1, by omega⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)
  have himg : Finset.univ.image g =
      Finset.univ.filter fun k : Fin n ↦ k.val % 2 = 1 ∧ k.val + 1 < n := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩; dsimp only [g]; omega
    · rintro ⟨ho, hk1⟩; exact ⟨⟨k.val / 2, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩
  rw [hpin_card, ← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ,
    Fintype.card_fin]

/-- For every `0 < m` and every `r ≤ (n - 1) / 2`, there exists `w : EquivariantWreathPerm m n`
with exactly `r` pinnacles. -/
theorem EquivariantWreathPerm.exists_card_pin_eq_of_le {m n r : ℕ} (hm : 0 < m)
    (hr : r ≤ (n - 1) / 2) :
    ∃ w : EquivariantWreathPerm m n, (EquivariantWreathPerm.pin hm w).card = r := by
  have h2r_le : 2 * r ≤ n := by omega
  let coordFn : Fin n → Fin n := fun k ↦
    if ht : k.rev.val < 2 * r then
      if k.rev.val % 2 = 1 then ⟨k.rev.val / 2, by omega⟩ else ⟨n - 1 - k.rev.val / 2, by omega⟩
    else ⟨n - 1 - (k.rev.val - r), by omega⟩
  have hcoord_inj : Function.Injective coordFn := fun k₁ k₂ h ↦ Fin.rev_injective <| Fin.ext <| by
    have hv := congrArg Fin.val h; dsimp only [coordFn] at hv
    split_ifs at hv <;> simp only at hv <;> omega
  let f : Fin n → WreathElem m n := fun k ↦ WreathElem.mk ⟨0, hm⟩ (coordFn k)
  have hf : Function.Injective fun k ↦ (f k).coordOf := fun k₁ k₂ h ↦
    hcoord_inj (by simpa only [f, WreathElem.coordOf_mk hm] using h)
  let w := EquivariantWreathPerm.ofBaseFn hm f hf
  have hlt_coord : ∀ a b : Fin n,
      w.1 (WreathElem.baseElem hm a) < w.1 (WreathElem.baseElem hm b) ↔
        coordFn b < coordFn a := fun a b ↦ by
    simp only [w, ofBaseFn_apply_baseElem, f, WreathElem.mk_lt_mk_iff hm, lt_self_iff_false,
      true_and, false_or]
  have hpeak_iff : ∀ k : Fin n,
      EquivariantWreathPerm.IsPeakAt hm w k ↔ k.rev.val < 2 * r ∧ k.rev.val % 2 = 1 := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    constructor
    · rintro ⟨hk0, hk1, hlt1, hlt2⟩
      rw [hlt_coord] at hlt1 hlt2; by_contra hnot; dsimp only [coordFn] at hlt1 hlt2
      have hrev1 : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n).rev.val =
          k.rev.val + 1 := by simp only [Fin.val_rev]; omega
      have hrev2 : (⟨k.val + 1, hk1⟩ : Fin n).rev.val = k.rev.val - 1 := by
        simp only [Fin.val_rev]; omega
      split_ifs at hlt1 hlt2 <;> simp only [Fin.lt_def] at hlt1 hlt2 <;> omega
    · rintro ⟨h2r, hodd⟩
      have hk0 : 0 < k.val := by rw [← Fin.rev_rev k, Fin.val_rev]; omega
      have hk1 : k.val + 1 < n := by rw [← Fin.rev_rev k, Fin.val_rev]; omega
      refine ⟨hk0, hk1, ?_, ?_⟩ <;>
        · rw [hlt_coord]; dsimp only [coordFn]
          have hrev1 : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n).rev.val =
              k.rev.val + 1 := by simp only [Fin.val_rev]; omega
          have hrev2 : (⟨k.val + 1, hk1⟩ : Fin n).rev.val = k.rev.val - 1 := by
            simp only [Fin.val_rev]; omega
          split_ifs <;> simp only [Fin.lt_def] <;> omega
  refine ⟨w, ?_⟩
  have hpin_card : (EquivariantWreathPerm.pin hm w).card =
      (Finset.univ.filter fun k : Fin n ↦ k.rev.val < 2 * r ∧ k.rev.val % 2 = 1).card := by
    rw [EquivariantWreathPerm.pin_def, Finset.card_image_of_injective _ fun k₁ k₂ h ↦ hf (by
      have hc := congrArg WreathElem.coordOf h
      simpa only [w, ofBaseFn_apply_baseElem] using hc)]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpeak_iff k
  let g : Fin r → Fin n := fun j ↦ (⟨2 * j.val + 1, by omega⟩ : Fin n).rev
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val (Fin.rev_injective h); simp only at this; omega)
  have himg : Finset.univ.image g =
      Finset.univ.filter fun k : Fin n ↦ k.rev.val < 2 * r ∧ k.rev.val % 2 = 1 := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩; simp only [g, Fin.rev_rev]; omega
    · rintro ⟨h2r, hodd⟩
      exact ⟨⟨k.rev.val / 2, by omega⟩, Fin.rev_injective <| Fin.ext <| by
        simp only [g, Fin.rev_rev]; omega⟩
  rw [hpin_card, ← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ,
    Fintype.card_fin]

/-- Tightness of the upper bound `\label{lem:maxLength}` for every `0 < m`. -/
theorem EquivariantWreathPerm.exists_card_pin_eq {m n : ℕ} (hm : 0 < m) :
    ∃ w : EquivariantWreathPerm m n, (EquivariantWreathPerm.pin hm w).card = (n - 1) / 2 :=
  EquivariantWreathPerm.exists_card_pin_eq_of_le hm le_rfl

/-- For `(n - 1) / 2 ≤ d`, $\APS_d(m, n) = \APS(m, n)$. -/
theorem apsFinset_eq_apsAllFinset_of_le {m n d : ℕ} (hd : (n - 1) / 2 ≤ d) :
    apsFinset m n d = apsAllFinset m n := by
  apply Finset.Subset.antisymm (apsFinset_subset_apsAllFinset m n d)
  intro P hP; rcases mem_apsAllFinset_iff.mp hP with ⟨hm, w, rfl⟩
  exact mem_apsFinset_iff.mpr ⟨hm, (EquivariantWreathPerm.card_pin_le hm w).trans hd, w, rfl⟩

/-- Stabilization of the admissibility filtration: $\APS_{\lfloor (n - 1) / 2 \rfloor}(m, n) =
\APS(m, n)$ (`\label{eq:APSfiltration2}`). -/
theorem apsFinset_floor_eq_apsAllFinset (m n : ℕ) :
    apsFinset m n ((n - 1) / 2) = apsAllFinset m n :=
  apsFinset_eq_apsAllFinset_of_le le_rfl

/-- For `(n - 1) / 2 < d`, $\APS_d(m, n) \setminus \APS_{\lfloor (n - 1) / 2 \rfloor}(m, n) =
\emptyset$ (`\label{lem:maxLength}`). -/
theorem apsFinset_sdiff_eq_empty_of_lt {m n d : ℕ} (hd : (n - 1) / 2 < d) :
    apsFinset m n d \ apsFinset m n ((n - 1) / 2) = ∅ := by
  rw [apsFinset_eq_apsAllFinset_of_le hd.le, apsFinset_floor_eq_apsAllFinset, Finset.sdiff_self]

/-- Stepwise filtration inclusion $\APS_d(m, n) \subseteq \APS_{d + 1}(m, n)$
(`\label{eq:APSfiltration2}`). -/
theorem apsFinset_subset_succ (m n d : ℕ) : apsFinset m n d ⊆ apsFinset m n (d + 1) :=
  apsFinset_mono (Nat.le_succ d)

/-- Strict filtration inclusion $\APS_d(m, n) \subsetneq \APS_{d + 1}(m, n)$ whenever `0 < m` and
`d < (n - 1) / 2` (`\label{eq:APSfiltration2}`). -/
theorem apsFinset_ssubset_succ {m n d : ℕ} (hm : 0 < m) (hd : d < (n - 1) / 2) :
    apsFinset m n d ⊂ apsFinset m n (d + 1) := by
  rw [Finset.ssubset_iff_of_subset (apsFinset_subset_succ m n d)]
  rcases EquivariantWreathPerm.exists_card_pin_eq_of_le hm (Nat.succ_le_of_lt hd) with ⟨w, hw⟩
  refine ⟨EquivariantWreathPerm.pin hm w, mem_apsFinset_iff.mpr ⟨hm, hw.le, w, rfl⟩, fun hm' ↦ ?_⟩
  rcases mem_apsFinset_iff.mp hm' with ⟨_, hle, _⟩; omega

end MaxLengthAndFiltration

end Papers.arxiv_2510_03580
