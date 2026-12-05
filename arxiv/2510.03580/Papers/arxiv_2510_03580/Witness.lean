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

public import Papers.arxiv_2510_03580.MaxLength

/-!
# Canonical Witness Permutations and Root-Exponent Sums

Explicit construction of the canonical witness permutation $\omega_P$ (`canonicalWitness`) for any
admissible pinnacle set $P \in \APS(m, n)$, proof that $\Pin(\omega_P) = P$
(`pin_canonicalWitness`), evaluation of $\varepsilon_{\omega_P}$ (`epsilonSum_canonicalWitness`),
and non-peak neighbor counting (`peakNeighbors_nonpeak`), under standard Lean axioms.

## Main declarations

- `valleyCoord`, `lt_valleyCoord_of_card_above`, `interleaveBaseFn`, `interleavePerm`,
  `canonicalWitness`.
- `canonicalWitness_apply_baseElem_peak`, `canonicalWitness_apply_baseElem_nonpeak`,
  `canonicalWitness_nonpeak_expOf`, `isPeakAt_canonicalWitness_iff`, `pin_canonicalWitness`,
  `epsilonSum_canonicalWitness`, `peakNeighbors_nonpeak`.

## Source correspondence

Corresponds to Section 2.1 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 375–518; `\label{def:witness}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section CanonicalWitness

/-- Descending coordinate enumeration `Fin (n - P.card) → Fin n` of the complement
`Finset.univ \ wNormSet P`, placing non-pinnacle elements of the canonical witness in increasing
order $\xi^{m-1}(v_1) \prec \dots \prec \xi^{m-1}(v_{n-d})$. -/
noncomputable def valleyCoord {m n : ℕ} (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (j : Fin (n - P.card)) : Fin n :=
  have hV : (Finset.univ \ wNormSet P).card = n - P.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard]
  (Finset.univ \ wNormSet P).orderEmbOfFin hV j.rev

theorem valleyCoord_def {m n : ℕ} (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (j : Fin (n - P.card)) :
    valleyCoord P hcard j =
      (Finset.univ \ wNormSet P).orderEmbOfFin
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hcard]) j.rev := rfl

/-- Every `valleyCoord P hcard j` lies outside `wNormSet P`. -/
theorem valleyCoord_notMem_wNormSet {m n : ℕ} (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (j : Fin (n - P.card)) :
    valleyCoord P hcard j ∉ wNormSet P :=
  (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ wNormSet P) _ j.rev)).2

/-- `valleyCoord P hcard` is strictly antitone into `Fin n`. -/
theorem valleyCoord_strictAnti {m n : ℕ} (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) : StrictAnti (valleyCoord P hcard) := fun _ _ hj ↦
  ((Finset.univ \ wNormSet P).orderEmbOfFin _).strictMono (Fin.rev_lt_rev.mpr hj)

/-- `valleyCoord P hcard` is injective. -/
theorem valleyCoord_injective {m n : ℕ} (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) : Function.Injective (valleyCoord P hcard) :=
  (valleyCoord_strictAnti P hcard).injective

/-- Every coordinate `x ∉ wNormSet P` is realized as `valleyCoord P hcard j` for some `j`. -/
theorem exists_valleyCoord_eq_of_notMem {m n : ℕ} (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) {x : Fin n} (hx : x ∉ wNormSet P) :
    ∃ j : Fin (n - P.card), valleyCoord P hcard j = x := by
  have hmem : x ∈ ((Finset.univ \ wNormSet P : Finset (Fin n)) : Set (Fin n)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
  rw [← Finset.range_orderEmbOfFin (Finset.univ \ wNormSet P)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard])] at hmem
  rcases hmem with ⟨i, rfl⟩
  exact ⟨i.rev, by rw [valleyCoord_def, Fin.rev_rev]⟩

/-- Pigeonhole lower bound: if `j.val + 1` elements outside `wNormSet P` lie strictly above `q`,
then `q < valleyCoord P hcard j`. -/
theorem lt_valleyCoord_of_card_above {m n : ℕ} (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (j : Fin (n - P.card)) (q : Fin n)
    {X : Finset (Fin n)} (hX_card : j.val + 1 ≤ X.card)
    (hX_sub : X ⊆ (Finset.univ \ wNormSet P).filter (fun x ↦ q < x)) :
    q < valleyCoord P hcard j := by
  by_contra hnot
  have hle : valleyCoord P hcard j ≤ q := Nat.le_of_not_lt hnot
  let Y : Finset (Fin n) := Finset.univ.image fun r : Fin j.val ↦
    valleyCoord P hcard ⟨r.val, Nat.lt_trans r.isLt j.isLt⟩
  have hsub : X ⊆ Y := fun x hx ↦ by
    rcases Finset.mem_filter.mp (hX_sub hx) with ⟨hx_sdiff, hx_gt⟩
    rcases exists_valleyCoord_eq_of_notMem P hcard (Finset.mem_sdiff.mp hx_sdiff).2 with ⟨r, rfl⟩
    have hr_lt : r.val < j.val := by
      by_contra hr_ge
      have hv_le := (valleyCoord_strictAnti P hcard).antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ r)
      exact lt_irrefl _ (lt_of_le_of_lt hv_le (lt_of_le_of_lt hle hx_gt))
    exact Finset.mem_image.mpr ⟨⟨r.val, hr_lt⟩, Finset.mem_univ _, rfl⟩
  have hle_card := Finset.card_le_card hsub
  have hY_le : Y.card ≤ j.val :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  omega

/-- `valleyCoord` depends only on `wNormSet P`. -/
theorem valleyCoord_eq_of_wNormSet_eq {m₁ m₂ n : ℕ} {P : Finset (WreathElem m₁ n)}
    {Q : Finset (WreathElem m₂ n)} (hP : (wNormSet P).card = P.card)
    (hQ : (wNormSet Q).card = Q.card) (hnorm : wNormSet P = wNormSet Q)
    (j₁ : Fin (n - P.card)) (j₂ : Fin (n - Q.card)) (hj : j₁.val = j₂.val) :
    valleyCoord P hP j₁ = valleyCoord Q hQ j₂ := by
  have hcard_eq : P.card = Q.card := by rw [← hP, ← hQ, hnorm]
  rw [valleyCoord_def, valleyCoord_def]
  refine Fin.ext ?_
  have h : ∀ (d₁ d₂ : ℕ), d₁ = d₂ → ∀ (V₁ V₂ : Finset (Fin n)), V₁ = V₂ →
      ∀ (hV₁ : V₁.card = n - d₁) (hV₂ : V₂.card = n - d₂)
        (a₁ : Fin (n - d₁)) (a₂ : Fin (n - d₂)), a₁.val = a₂.val →
        (V₁.orderEmbOfFin hV₁ a₁.rev).val = (V₂.orderEmbOfFin hV₂ a₂.rev).val := by
    rintro d₁ _ rfl V₁ _ rfl hV₁ hV₂ a₁ a₂ ha
    obtain rfl : a₁ = a₂ := Fin.ext ha
    rfl
  exact h P.card Q.card hcard_eq _ _ (congrArg (Finset.univ \ ·) hnorm) _ _ j₁ j₂ hj

/-- Interleaved one-line base-element assignment mapping odd reversed positions
`2i + 1 < 2 * P.card` to `P.orderEmbOfFin rfl i` and even/tail positions to
`WreathElem.mk ⟨m - 1, _⟩ (valleyCoord P hcard _)`. -/
noncomputable def interleaveBaseFn {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n) (k : Fin n) :
    WreathElem m n :=
  if ht : k.rev.val < 2 * P.card then
    if k.rev.val % 2 = 1 then P.orderEmbOfFin rfl ⟨k.rev.val / 2, by omega⟩
    else WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      (valleyCoord P hcard ⟨k.rev.val / 2, by omega⟩)
  else
    WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      (valleyCoord P hcard ⟨k.rev.val - P.card, by omega⟩)

theorem interleaveBaseFn_def {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n) (k : Fin n) :
    interleaveBaseFn hm P hcard hlen k =
      if ht : k.rev.val < 2 * P.card then
        if k.rev.val % 2 = 1 then P.orderEmbOfFin rfl ⟨k.rev.val / 2, by omega⟩
        else WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (valleyCoord P hcard ⟨k.rev.val / 2, by omega⟩)
      else
        WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (valleyCoord P hcard ⟨k.rev.val - P.card, by omega⟩) := rfl

private lemma interleaveBaseFn_peak {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n) {k : Fin n}
    (ht : k.rev.val < 2 * P.card) (hodd : k.rev.val % 2 = 1) :
    interleaveBaseFn hm P hcard hlen k = P.orderEmbOfFin rfl ⟨k.rev.val / 2, by omega⟩ := by
  dsimp only [interleaveBaseFn]; split_ifs; rfl

private lemma interleaveBaseFn_nonpeak {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n) {k : Fin n}
    (hnp : ¬ (k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1)) :
    interleaveBaseFn hm P hcard hlen k =
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (valleyCoord P hcard
          ⟨if k.rev.val < 2 * P.card then k.rev.val / 2 else k.rev.val - P.card,
            by split_ifs <;> omega⟩) := by
  dsimp only [interleaveBaseFn]
  split_ifs with h1 h2
  · exact False.elim (hnp ⟨h1, h2⟩)
  · rfl
  · rfl

/-- `coordOf ∘ interleaveBaseFn` is injective whenever `(wNormSet P).card = P.card`. -/
theorem injective_coordOf_interleaveBaseFn {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hcard : (wNormSet P).card = P.card)
    (hlen : 2 * P.card ≤ n) :
    Function.Injective fun k : Fin n ↦ (interleaveBaseFn hm P hcard hlen k).coordOf := by
  have hinjOn : Set.InjOn WreathElem.coordOf (P : Set (WreathElem m n)) := by
    rw [wNormSet_def] at hcard; exact Finset.card_image_iff.mp hcard
  have hmem : ∀ {k : Fin n}, k.rev.val < 2 * P.card → k.rev.val % 2 = 1 →
      (interleaveBaseFn hm P hcard hlen k).coordOf ∈ wNormSet P := fun ht ho ↦ by
    rw [interleaveBaseFn_peak hm P hcard hlen ht ho]
    exact mem_wNormSet_iff.mpr ⟨_, Finset.orderEmbOfFin_mem P rfl _, rfl⟩
  have hnot : ∀ {k : Fin n}, ¬ (k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1) →
      (interleaveBaseFn hm P hcard hlen k).coordOf ∉ wNormSet P := fun hnp ↦ by
    rw [interleaveBaseFn_nonpeak hm P hcard hlen hnp, WreathElem.coordOf_mk hm]
    exact valleyCoord_notMem_wNormSet P hcard _
  intro k₁ k₂ heq; dsimp only at heq
  apply Fin.rev_injective; apply Fin.ext
  by_cases h1 : k₁.rev.val < 2 * P.card ∧ k₁.rev.val % 2 = 1
  · by_cases h2 : k₂.rev.val < 2 * P.card ∧ k₂.rev.val % 2 = 1
    · rw [interleaveBaseFn_peak hm P hcard hlen h1.1 h1.2,
        interleaveBaseFn_peak hm P hcard hlen h2.1 h2.2] at heq
      have hpeq := hinjOn (Finset.orderEmbOfFin_mem P rfl _) (Finset.orderEmbOfFin_mem P rfl _) heq
      have hval := congrArg Fin.val ((P.orderEmbOfFin rfl).injective hpeq)
      simp only at hval; omega
    · have hm1 := hmem h1.1 h1.2; rw [heq] at hm1; exact absurd hm1 (hnot h2)
  · by_cases h2 : k₂.rev.val < 2 * P.card ∧ k₂.rev.val % 2 = 1
    · have hm2 := hmem h2.1 h2.2; rw [← heq] at hm2; exact absurd hm2 (hnot h1)
    · rw [interleaveBaseFn_nonpeak hm P hcard hlen h1,
        interleaveBaseFn_nonpeak hm P hcard hlen h2,
        WreathElem.coordOf_mk hm, WreathElem.coordOf_mk hm] at heq
      have hval := congrArg Fin.val (valleyCoord_injective P hcard heq)
      simp only at hval; split_ifs at hval <;> omega

/-- The interleaved `EquivariantWreathPerm m n` constructed from `interleaveBaseFn`. -/
noncomputable def interleavePerm {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n) :
    EquivariantWreathPerm m n :=
  EquivariantWreathPerm.ofBaseFn hm (interleaveBaseFn hm P hcard hlen)
    (injective_coordOf_interleaveBaseFn hm P hcard hlen)

theorem interleavePerm_def {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n) :
    interleavePerm hm P hcard hlen =
      EquivariantWreathPerm.ofBaseFn hm (interleaveBaseFn hm P hcard hlen)
        (injective_coordOf_interleaveBaseFn hm P hcard hlen) := rfl

private lemma interleavePerm_apply_baseElem_peak {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n)
    {k : Fin n} (ht : k.rev.val < 2 * P.card) (hodd : k.rev.val % 2 = 1) :
    (interleavePerm hm P hcard hlen).1 (WreathElem.baseElem hm k) =
      P.orderEmbOfFin rfl ⟨k.rev.val / 2, by omega⟩ := by
  rw [interleavePerm_def, ofBaseFn_apply_baseElem, interleaveBaseFn_peak hm P hcard hlen ht hodd]

private lemma interleavePerm_apply_baseElem_nonpeak {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n)
    {k : Fin n} (hnp : ¬ (k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1)) :
    (interleavePerm hm P hcard hlen).1 (WreathElem.baseElem hm k) =
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (valleyCoord P hcard
          ⟨if k.rev.val < 2 * P.card then k.rev.val / 2 else k.rev.val - P.card,
            by split_ifs <;> omega⟩) := by
  rw [interleavePerm_def, ofBaseFn_apply_baseElem, interleaveBaseFn_nonpeak hm P hcard hlen hnp]

private def interleaveEquiv {n d : ℕ} (hd : 2 * d ≤ n) : Fin n ≃ Fin d ⊕ Fin (n - d) where
  toFun k :=
    if ht : k.rev.val < 2 * d then
      if k.rev.val % 2 = 1 then Sum.inl ⟨k.rev.val / 2, by omega⟩
      else Sum.inr ⟨k.rev.val / 2, by omega⟩
    else Sum.inr ⟨k.rev.val - d, by omega⟩
  invFun
    | Sum.inl i => (⟨2 * i.val + 1, by omega⟩ : Fin n).rev
    | Sum.inr j =>
        (if hj : j.val < d then (⟨2 * j.val, by omega⟩ : Fin n)
          else ⟨j.val + d, by omega⟩).rev
  left_inv k := Fin.rev_injective <| Fin.ext <| by
    dsimp only
    split_ifs with ht ho
    · rw [Fin.rev_rev]; dsimp only; omega
    · rw [Fin.rev_rev]; split_ifs with hj
      · have hj' : k.rev.val / 2 < d := hj; dsimp only; omega
      · have hj' : ¬ k.rev.val / 2 < d := hj; dsimp only; omega
    · rw [Fin.rev_rev]; split_ifs with hj
      · have hj' : k.rev.val - d < d := hj; dsimp only; omega
      · have hj' : ¬ k.rev.val - d < d := hj; dsimp only; omega
  right_inv s := by
    rcases s with i | j <;> dsimp only <;> simp only [Fin.rev_rev]
    · split_ifs with h1 h2
      · congr 1; apply Fin.ext; dsimp only; omega
      · exact False.elim (h2 (by omega))
      · exact False.elim (h1 (by omega))
    · by_cases hj : j.val < d
      · simp only [hj, ↓reduceDIte]
        split_ifs with h1 h2
        · exact False.elim (by have h' : (2 * j.val) % 2 = 1 := h2; omega)
        · congr 1; apply Fin.ext; dsimp only; omega
        · exact False.elim (by have h' : ¬ 2 * j.val < 2 * d := h1; omega)
      · simp only [hj, ↓reduceDIte]
        split_ifs with h1 h2
        · exact False.elim (by have h' : j.val + d < 2 * d := h1; omega)
        · exact False.elim (by have h' : j.val + d < 2 * d := h1; omega)
        · congr 1; apply Fin.ext; dsimp only; omega

private lemma interleaveEquiv_symm_inl_rev {n d : ℕ} (hd : 2 * d ≤ n) (i : Fin d) :
    ((interleaveEquiv hd).symm (Sum.inl i)).rev.val = 2 * i.val + 1 := by
  change ((⟨2 * i.val + 1, by omega⟩ : Fin n).rev).rev.val = _
  rw [Fin.rev_rev]

private lemma interleaveEquiv_symm_inr_rev {n d : ℕ} (hd : 2 * d ≤ n) (j : Fin (n - d)) :
    ((interleaveEquiv hd).symm (Sum.inr j)).rev.val =
      if j.val < d then 2 * j.val else j.val + d := by
  change ((if hj : j.val < d then (⟨2 * j.val, by omega⟩ : Fin n)
    else ⟨j.val + d, by omega⟩).rev).rev.val = _
  rw [Fin.rev_rev]; split_ifs <;> rfl

/-- The root-exponent sum of `interleavePerm hm P hcard hlen` is
`(∑ z ∈ P, z.expOf.val) + (n - P.card) * (m - 1)`. -/
theorem epsilonSum_interleavePerm {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hcard : (wNormSet P).card = P.card) (hlen : 2 * P.card ≤ n) :
    epsilonSum hm (interleavePerm hm P hcard hlen) =
      (∑ z ∈ P, z.expOf.val) + (n - P.card) * (m - 1) := by
  rw [interleavePerm_def, epsilonSum_ofBaseFn]
  let e := interleaveEquiv hlen
  rw [Fintype.sum_equiv e _ (fun s ↦ (interleaveBaseFn hm P hcard hlen (e.symm s)).expOf.val)
    fun k ↦ by rw [e.symm_apply_apply], Fintype.sum_sum_type]
  have hleft : ∑ i : Fin P.card,
      (interleaveBaseFn hm P hcard hlen (e.symm (Sum.inl i))).expOf.val =
      ∑ z ∈ P, z.expOf.val := by
    have h1 : ∀ i : Fin P.card,
        (interleaveBaseFn hm P hcard hlen (e.symm (Sum.inl i))).expOf.val =
          (P.orderEmbOfFin rfl i).expOf.val := fun i ↦ by
      have hk_rev : (e.symm (Sum.inl i)).rev.val = 2 * i.val + 1 :=
        interleaveEquiv_symm_inl_rev hlen i
      rw [interleaveBaseFn_peak hm P hcard hlen (by rw [hk_rev]; omega) (by rw [hk_rev]; omega)]
      exact congrArg (fun k ↦ (P.orderEmbOfFin rfl k).expOf.val)
        (Fin.ext (by dsimp only; rw [hk_rev]; omega))
    simp_rw [h1]
    have himg : Finset.univ.image (fun i : Fin P.card ↦ P.orderEmbOfFin rfl i) = P := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem P rfl i, fun hz ↦
        (Finset.range_orderEmbOfFin P rfl).symm.subset hz⟩
    conv_rhs => rw [← himg]
    rw [Finset.sum_image fun i₁ _ i₂ _ h ↦ (P.orderEmbOfFin rfl).injective h]
  have hright : ∑ j : Fin (n - P.card),
      (interleaveBaseFn hm P hcard hlen (e.symm (Sum.inr j))).expOf.val =
      (n - P.card) * (m - 1) := by
    have h2 : ∀ j : Fin (n - P.card),
        (interleaveBaseFn hm P hcard hlen (e.symm (Sum.inr j))).expOf.val = m - 1 := fun j ↦ by
      have hk_rev := interleaveEquiv_symm_inr_rev hlen j
      have hnp : ¬ ((e.symm (Sum.inr j)).rev.val < 2 * P.card ∧
          (e.symm (Sum.inr j)).rev.val % 2 = 1) := by
        rw [hk_rev]; split_ifs <;> omega
      rw [interleaveBaseFn_nonpeak hm P hcard hlen hnp, WreathElem.expOf_mk hm]
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hleft, hright]

/-- Peak characterization for `interleavePerm` whenever every peak `P.orderEmbOfFin rfl i`
exceeds its right valley neighbor `valleyCoord P hcard ⟨i + 1, _⟩`. -/
theorem isPeakAt_interleavePerm_iff {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hcard : (wNormSet P).card = P.card)
    (hlen : 2 * P.card + 1 ≤ n)
    (hbound : ∀ (i : Fin P.card) (hi1 : i.val + 1 < n - P.card),
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (valleyCoord P hcard ⟨i.val + 1, hi1⟩) <
        P.orderEmbOfFin rfl i)
    (k : Fin n) :
    EquivariantWreathPerm.IsPeakAt hm (interleavePerm hm P hcard (by omega)) k ↔
      k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1 := by
  let w := interleavePerm hm P hcard (by omega)
  rw [EquivariantWreathPerm.isPeakAt_iff]
  constructor
  · rintro ⟨hk0, hk1, hlt1, hlt2⟩
    by_contra hnot
    have hwk := interleavePerm_apply_baseElem_nonpeak hm P hcard (by omega) hnot
    have hrev_pos : 0 < k.rev.val := by rw [Fin.val_rev]; omega
    by_cases ht : k.rev.val < 2 * P.card
    · let succ : Fin n := ⟨k.val + 1, hk1⟩
      have hsucc_rev : succ.rev.val = k.rev.val - 1 := by simp only [succ, Fin.val_rev]; omega
      have hsucc_peak : succ.rev.val < 2 * P.card ∧ succ.rev.val % 2 = 1 := by omega
      have hwsucc := interleavePerm_apply_baseElem_peak hm P hcard (by omega)
        hsucc_peak.1 hsucc_peak.2
      have hwk' : w.1 (WreathElem.baseElem hm k) =
          WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
            (valleyCoord P hcard ⟨succ.rev.val / 2 + 1, by omega⟩) := by
        rw [hwk]; congr 2; exact Fin.ext (by simp only [hsucc_rev, ht, ↓reduceIte]; omega)
      rw [hwk', hwsucc] at hlt2
      exact lt_asymm hlt2 (hbound ⟨succ.rev.val / 2, by omega⟩ (by omega))
    · let pred : Fin n := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have hpred_rev : pred.rev.val = k.rev.val + 1 := by simp only [pred, Fin.val_rev]; omega
      have hpred_np : ¬ (pred.rev.val < 2 * P.card ∧ pred.rev.val % 2 = 1) := by omega
      have hwpred := interleavePerm_apply_baseElem_nonpeak hm P hcard (by omega) hpred_np
      rw [hwk, hwpred, WreathElem.mk_lt_mk_iff hm] at hlt1
      rcases hlt1 with hlt | ⟨_, hcoord⟩
      · exact lt_irrefl _ hlt
      · refine lt_asymm hcoord (valleyCoord_strictAnti P hcard (Fin.mk_lt_mk.mpr ?_))
        simp only [hpred_rev, ht, ↓reduceIte]; split_ifs <;> omega
  · rintro ⟨ht, hodd⟩
    have hk0 : 0 < k.val := by rw [← Fin.rev_rev k, Fin.val_rev]; omega
    have hk1 : k.val + 1 < n := by rw [← Fin.rev_rev k, Fin.val_rev]; omega
    let i : Fin P.card := ⟨k.rev.val / 2, by omega⟩
    have hi1 : i.val + 1 < n - P.card := by dsimp only [i]; omega
    have hwk : w.1 (WreathElem.baseElem hm k) = P.orderEmbOfFin rfl i :=
      interleavePerm_apply_baseElem_peak hm P hcard (by omega) ht hodd
    let pred : Fin n := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
    have hpred_rev : pred.rev.val = k.rev.val + 1 := by simp only [pred, Fin.val_rev]; omega
    have hpred_np : ¬ (pred.rev.val < 2 * P.card ∧ pred.rev.val % 2 = 1) := by omega
    have hwpred : w.1 (WreathElem.baseElem hm pred) =
        WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (valleyCoord P hcard ⟨i.val + 1, hi1⟩) := by
      rw [interleavePerm_apply_baseElem_nonpeak hm P hcard (by omega) hpred_np]
      congr 2; exact Fin.ext (by simp only [i, hpred_rev]; split_ifs <;> omega)
    let succ : Fin n := ⟨k.val + 1, hk1⟩
    have hsucc_rev : succ.rev.val = k.rev.val - 1 := by simp only [succ, Fin.val_rev]; omega
    have hsucc_np : ¬ (succ.rev.val < 2 * P.card ∧ succ.rev.val % 2 = 1) := by omega
    have hwsucc : w.1 (WreathElem.baseElem hm succ) =
        WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (valleyCoord P hcard ⟨i.val, by omega⟩) := by
      rw [interleavePerm_apply_baseElem_nonpeak hm P hcard (by omega) hsucc_np]
      congr 2; exact Fin.ext (by simp only [i, hsucc_rev]; split_ifs <;> omega)
    refine ⟨hk0, hk1, ?_, ?_⟩
    · rw [hwk, hwpred]; exact hbound i hi1
    · rw [hwk, hwsucc]
      have hval_lt : WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (valleyCoord P hcard ⟨i.val, by omega⟩) <
          WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
            (valleyCoord P hcard ⟨i.val + 1, hi1⟩) := by
        rw [WreathElem.mk_lt_mk_iff hm]
        exact Or.inr ⟨rfl, valleyCoord_strictAnti P hcard (Fin.mk_lt_mk.mpr (by omega))⟩
      exact hval_lt.trans (hbound i hi1)

/-- Under the hypotheses of `isPeakAt_interleavePerm_iff`, the pinnacle set of `interleavePerm`
equals `P`. -/
theorem pin_interleavePerm_eq {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hcard : (wNormSet P).card = P.card)
    (hlen : 2 * P.card + 1 ≤ n)
    (hbound : ∀ (i : Fin P.card) (hi1 : i.val + 1 < n - P.card),
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (valleyCoord P hcard ⟨i.val + 1, hi1⟩) <
        P.orderEmbOfFin rfl i) :
    EquivariantWreathPerm.pin hm (interleavePerm hm P hcard (by omega)) = P := by
  ext z; rw [EquivariantWreathPerm.mem_pin_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases (isPeakAt_interleavePerm_iff hm P hcard hlen hbound k).mp hk with ⟨ht, hodd⟩
    rw [interleavePerm_apply_baseElem_peak hm P hcard (by omega) ht hodd]
    exact Finset.orderEmbOfFin_mem P rfl _
  · intro hz
    rcases (Finset.range_orderEmbOfFin P rfl).symm.subset hz with ⟨i, rfl⟩
    let k : Fin n := (⟨2 * i.val + 1, by omega⟩ : Fin n).rev
    have hk_rev : k.rev.val = 2 * i.val + 1 := by simp only [k, Fin.rev_rev]
    refine ⟨k, (isPeakAt_interleavePerm_iff hm P hcard hlen hbound k).mpr
      ⟨by omega, by omega⟩, ?_⟩
    rw [interleavePerm_apply_baseElem_peak hm P hcard (by omega) (by omega) (by omega)]
    congr 1; exact Fin.ext (by simp only [hk_rev]; omega)

/-- The canonical witness permutation $\omega_P \in \Z_m \wr S_n$ of an admissible pinnacle set
$P \in \APS(m, n)$ (`\label{def:witness}`). -/
noncomputable def canonicalWitness {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hP : P ∈ apsAllFinset m n) : EquivariantWreathPerm m n :=
  interleavePerm hm P (card_wNormSet_of_mem_apsAllFinset hP)
    (two_mul_card_le_of_mem_apsAllFinset hP)

theorem canonicalWitness_def {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hP : P ∈ apsAllFinset m n) :
    canonicalWitness hm P hP =
      interleavePerm hm P (card_wNormSet_of_mem_apsAllFinset hP)
        (two_mul_card_le_of_mem_apsAllFinset hP) := rfl

/-- Evaluation of `canonicalWitness` at any peak position `k` (`k.rev.val < 2 * P.card` odd). -/
theorem canonicalWitness_apply_baseElem_peak {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) {k : Fin n}
    (ht : k.rev.val < 2 * P.card) (hodd : k.rev.val % 2 = 1) :
    (canonicalWitness hm P hP).1 (WreathElem.baseElem hm k) =
      P.orderEmbOfFin rfl ⟨k.rev.val / 2, by omega⟩ := by
  rw [canonicalWitness_def]; exact interleavePerm_apply_baseElem_peak hm P _ _ ht hodd

/-- Evaluation of `canonicalWitness` at the `i`-th peak index
`(⟨2 * i.val + 1, hi⟩ : Fin n).rev`. -/
theorem canonicalWitness_apply_baseElem_two_mul_add_one {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n)
    (i : Fin P.card) (hi : 2 * i.val + 1 < n) :
    (canonicalWitness hm P hP).1
      (WreathElem.baseElem hm (⟨2 * i.val + 1, hi⟩ : Fin n).rev) = P.orderEmbOfFin rfl i := by
  have hk_rev : ((⟨2 * i.val + 1, hi⟩ : Fin n).rev).rev.val = 2 * i.val + 1 := by
    simp only [Fin.rev_rev]
  rw [canonicalWitness_apply_baseElem_peak hm P hP (by rw [hk_rev]; omega)
    (by rw [hk_rev]; omega)]
  congr 1; exact Fin.ext (by simp only [hk_rev]; omega)

/-- Unified evaluation of `canonicalWitness` at any non-peak position `k`. -/
theorem canonicalWitness_apply_baseElem_nonpeak {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) {k : Fin n}
    (hnp : ¬ (k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1)) :
    (canonicalWitness hm P hP).1 (WreathElem.baseElem hm k) =
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (valleyCoord P (card_wNormSet_of_mem_apsAllFinset hP)
          ⟨if k.rev.val < 2 * P.card then k.rev.val / 2 else k.rev.val - P.card, by
            have hlen := two_mul_card_le_of_mem_apsAllFinset hP; split_ifs <;> omega⟩) := by
  rw [canonicalWitness_def]; exact interleavePerm_apply_baseElem_nonpeak hm P _ _ hnp

/-- Evaluation of `canonicalWitness` at an even non-peak position `k.rev.val < 2 * P.card`. -/
theorem canonicalWitness_apply_baseElem_nonpeak_even {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) {k : Fin n}
    (ht : k.rev.val < 2 * P.card) (heven : k.rev.val % 2 = 0) :
    (canonicalWitness hm P hP).1 (WreathElem.baseElem hm k) =
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (valleyCoord P (card_wNormSet_of_mem_apsAllFinset hP)
          ⟨k.rev.val / 2, by have hlen := two_mul_card_le_of_mem_apsAllFinset hP; omega⟩) := by
  rw [canonicalWitness_apply_baseElem_nonpeak hm P hP (by omega)]
  congr 2; exact Fin.ext (by simp only [ht, ↓reduceIte])

/-- Evaluation of `canonicalWitness` at a tail non-peak position `2 * P.card ≤ k.rev.val`. -/
theorem canonicalWitness_apply_baseElem_nonpeak_tail {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) {k : Fin n}
    (ht : 2 * P.card ≤ k.rev.val) :
    (canonicalWitness hm P hP).1 (WreathElem.baseElem hm k) =
      WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (valleyCoord P (card_wNormSet_of_mem_apsAllFinset hP)
          ⟨k.rev.val - P.card, by omega⟩) := by
  rw [canonicalWitness_apply_baseElem_nonpeak hm P hP (by omega)]
  congr 2; exact Fin.ext (by simp only [Nat.not_lt.mpr ht, ↓reduceIte])

/-- Non-peak values of `canonicalWitness` have root exponent `m - 1`. -/
theorem canonicalWitness_nonpeak_expOf {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) {k : Fin n}
    (hnp : ¬ (k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1)) :
    ((canonicalWitness hm P hP).1 (WreathElem.baseElem hm k)).expOf =
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  rw [canonicalWitness_apply_baseElem_nonpeak hm P hP hnp, WreathElem.expOf_mk hm]

/-- Non-peak values of `canonicalWitness` have norm coordinates outside `wNormSet P`. -/
theorem canonicalWitness_nonpeak_mem_compl {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) {k : Fin n}
    (hnp : ¬ (k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1)) :
    ((canonicalWitness hm P hP).1 (WreathElem.baseElem hm k)).coordOf ∉ wNormSet P := by
  rw [canonicalWitness_apply_baseElem_nonpeak hm P hP hnp, WreathElem.coordOf_mk hm]
  exact valleyCoord_notMem_wNormSet P _ _

/-- Valley bound for any admissible pinnacle set $P \in \APS(m, n)$: the `(i + 1)`-th valley
`mk (m - 1) (valleyCoord P _ (i + 1))` lies strictly below the `i`-th sorted pinnacle
`P.orderEmbOfFin rfl i`. -/
theorem canonicalWitness_valley_lt_peak {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n)
    (i : Fin P.card) (hi1 : i.val + 1 < n - P.card) :
    WreathElem.mk ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      (valleyCoord P (card_wNormSet_of_mem_apsAllFinset hP) ⟨i.val + 1, hi1⟩) <
      P.orderEmbOfFin rfl i := by
  let q := P.orderEmbOfFin rfl i
  change _ < q
  conv_rhs => rw [← WreathElem.mk_expOf_coordOf hm q]
  by_cases hq_exp : q.expOf = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  · rw [hq_exp, WreathElem.mk_lt_mk_iff hm]
    refine Or.inr ⟨rfl, ?_⟩
    rcases mem_apsAllFinset_iff.mp hP with ⟨hm₀, w₀, hw₀⟩
    let S₀ := Finset.univ.filter fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm₀ w₀ k
    let T := S₀.filter fun k : Fin n ↦ w₀.1 (WreathElem.baseElem hm₀ k) ≤ q
    have hT_card : T.card = i.val + 1 := by
      let f₀ : Fin n → WreathElem m n := fun k ↦ w₀.1 (WreathElem.baseElem hm₀ k)
      have hf₀_inj : Function.Injective f₀ := fun _ _ h ↦
        EquivariantWreathPerm.injective_coordOf_apply_baseElem hm₀ w₀
          (congrArg WreathElem.coordOf h)
      have himg_T : T.image f₀ = P.filter (· ≤ q) := by
        ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, S₀, f₀]
        constructor
        · rintro ⟨k, ⟨hkp, hle⟩, rfl⟩
          exact ⟨hw₀ ▸ (EquivariantWreathPerm.mem_pin_iff hm₀ w₀ _).mpr ⟨k, hkp, rfl⟩, hle⟩
        · rintro ⟨hzP, hle⟩; rw [← hw₀, EquivariantWreathPerm.mem_pin_iff] at hzP
          rcases hzP with ⟨k, hkp, rfl⟩; exact ⟨k, ⟨hkp, hle⟩, rfl⟩
      let g : Fin (i.val + 1) → WreathElem m n := fun j ↦ P.orderEmbOfFin rfl ⟨j.val, by omega⟩
      have hg_inj : Function.Injective g := fun _ _ h ↦ Fin.ext <| by
        simpa using congrArg Fin.val ((P.orderEmbOfFin rfl).injective h)
      have himg_g : Finset.univ.image g = P.filter (· ≤ q) := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨Finset.orderEmbOfFin_mem P rfl _,
            (P.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))⟩
        · rintro ⟨hzP, hle⟩
          rcases (Finset.range_orderEmbOfFin P rfl).symm.subset hzP with ⟨j, rfl⟩
          exact ⟨⟨j.val, Nat.lt_succ_of_le ((P.orderEmbOfFin rfl).le_iff_le.mp hle)⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ hf₀_inj, himg_T, ← himg_g,
        Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hT_card]; omega)
    rcases peakNeighbors_nonpeak hm₀ w₀ (fun k hk ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp
      hk).1).2) hT_ne with ⟨N, hNcard, hNnp, hNlt⟩
    let X : Finset (Fin n) := N.image fun s ↦ (w₀.1 (WreathElem.baseElem hm₀ s)).coordOf
    refine lt_valleyCoord_of_card_above P (card_wNormSet_of_mem_apsAllFinset hP)
      ⟨i.val + 1, hi1⟩ q.coordOf (X := X) ?_ ?_
    · rw [Finset.card_image_of_injective _
        (EquivariantWreathPerm.injective_coordOf_apply_baseElem hm₀ w₀), hNcard, hT_card]
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨s, hsN, rfl⟩
      have hs_notMem : (w₀.1 (WreathElem.baseElem hm₀ s)).coordOf ∉ wNormSet P := by
        intro hmem; rcases mem_wNormSet_iff.mp hmem with ⟨z, hzP, hzcoord⟩
        rw [← hw₀, EquivariantWreathPerm.mem_pin_iff] at hzP; rcases hzP with ⟨k, hkp, rfl⟩
        rw [EquivariantWreathPerm.injective_coordOf_apply_baseElem hm₀ w₀ hzcoord] at hkp
        exact hNnp s hsN hkp
      rcases hNlt s hsN with ⟨k, hkT, hlt_k⟩
      have hlt_q := lt_of_lt_of_le hlt_k (Finset.mem_filter.mp hkT).2
      rw [WreathElem.lt_iff, hq_exp] at hlt_q
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs_notMem⟩, ?_⟩
      rcases hlt_q with hexp_lt | ⟨_, hclt⟩
      · exact absurd hexp_lt (Fin.not_lt.mpr (Fin.mk_le_mk.mpr
          (Nat.le_sub_one_of_lt (w₀.1 (WreathElem.baseElem hm₀ s)).expOf.isLt)))
      · exact hclt
  · rw [WreathElem.mk_lt_mk_iff hm]
    have hle : q.expOf.val ≤ m - 1 := Nat.le_sub_one_of_lt q.expOf.isLt
    have hne : q.expOf.val ≠ m - 1 := fun heq ↦ hq_exp (Fin.ext heq)
    exact Or.inl (by simp only [Fin.lt_def]; omega)

/-- Peak positions of `canonicalWitness hm P hP` are precisely the odd reversed indices
`k.rev.val < 2 * P.card`. -/
theorem isPeakAt_canonicalWitness_iff {m n : ℕ} (hm : 0 < m)
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) (k : Fin n) :
    EquivariantWreathPerm.IsPeakAt hm (canonicalWitness hm P hP) k ↔
      k.rev.val < 2 * P.card ∧ k.rev.val % 2 = 1 := by
  by_cases hn : 0 < n
  · have hlen : 2 * P.card + 1 ≤ n := by have h := card_le_of_mem_apsAllFinset hP; omega
    rw [canonicalWitness_def]
    exact isPeakAt_interleavePerm_iff hm P (card_wNormSet_of_mem_apsAllFinset hP) hlen
      (canonicalWitness_valley_lt_peak hm P hP) k
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0; exact Fin.elim0 k

/-- The canonical witness $\omega_P$ has pinnacle set equal to $P$ (`Arxiv.tex` lines 509–518). -/
theorem pin_canonicalWitness {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hP : P ∈ apsAllFinset m n) :
    EquivariantWreathPerm.pin hm (canonicalWitness hm P hP) = P := by
  by_cases hn : 0 < n
  · have hlen : 2 * P.card + 1 ≤ n := by have h := card_le_of_mem_apsAllFinset hP; omega
    rw [canonicalWitness_def]
    exact pin_interleavePerm_eq hm P (card_wNormSet_of_mem_apsAllFinset hP) hlen
      (canonicalWitness_valley_lt_peak hm P hP)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0
    have hP0 : P = ∅ := by ext z; exact Fin.elim0 z.coordOf
    subst hP0; ext z; exact Fin.elim0 z.coordOf

/-- The root-exponent sum of `canonicalWitness hm P hP` equals
`∑ z ∈ P, z.expOf.val + (n - P.card) * (m - 1)`. -/
theorem epsilonSum_canonicalWitness {m n : ℕ} (hm : 0 < m) (P : Finset (WreathElem m n))
    (hP : P ∈ apsAllFinset m n) :
    epsilonSum hm (canonicalWitness hm P hP) =
      (∑ z ∈ P, z.expOf.val) + (n - P.card) * (m - 1) := by
  rw [canonicalWitness_def]
  exact epsilonSum_interleavePerm hm P (card_wNormSet_of_mem_apsAllFinset hP)
    (two_mul_card_le_of_mem_apsAllFinset hP)

end CanonicalWitness

end Papers.arxiv_2510_03580
