module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.InfiniteFamily

/-!
# Section 4.2 Infinite Family `Q(a, b, c)`: Lemma 19 (`lem:distinffam`)

This module formalizes Lemma 19 (`lem:distinffam`, lines 704–719) of Abiad, van de Berg, and
Simoens, *Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`), proving under
standard Lean axioms that whenever `2 ≤ a`, `2 ≤ b`, `c ∈ {-1, 1}`, and
`(a, b, c) ≠ (odd, odd, -1)`, every `(Q(a, b, c), Γ)`-switching is both distinguishing and
switching-distinguishing.

## Main declarations

- `Papers.«arxiv-2503.08627».isDistinguishing_qInfFam`
- `Papers.«arxiv-2503.08627».isSwitchingDistinguishing_qInfFam`
- `Papers.«arxiv-2503.08627».distinguishing_qInfFam`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`):
- Lemma 19 (`lem:distinffam`, lines 704–719): `isDistinguishing_qInfFam`,
  `isSwitchingDistinguishing_qInfFam`, and `distinguishing_qInfFam`.

## Formalization notes

None in Lemma 19.
-/

public section

namespace Papers.arxiv_2503_08627

open scoped Matrix

/-- Canonical length-`a` indicator vector for a subset of `Fin a`. -/
private def indVec (a : ℕ) (S : Finset (Fin a)) : Fin a → ℝ :=
  fun s ↦ if s ∈ S then 1 else 0

/-- Block-wise assembly of a vector on `Fin (a * b)` from `b` vectors of length `a`. -/
private def mkBlockVec {a b : ℕ} (w : Fin b → Fin a → ℝ) : Fin (a * b) → ℝ :=
  fun i ↦ let p := (blockEquiv a b).symm i; w p.1 p.2

@[simp]
private lemma mkBlockVec_blockEquiv {a b : ℕ} (w : Fin b → Fin a → ℝ) (r : Fin b) (s : Fin a) :
    mkBlockVec w (blockEquiv a b (r, s)) = w r s := by
  simp [mkBlockVec]

private lemma mkBlockVec_isBinaryVec {a b : ℕ} {w : Fin b → Fin a → ℝ}
    (hw : ∀ r s, w r s = 0 ∨ w r s = 1) : Matrix.IsBinaryVec (mkBlockVec w) := by
  intro i; obtain ⟨⟨r, s⟩, rfl⟩ := (blockEquiv a b).surjective i; simpa using hw r s

private lemma mkBlockVec_mem_respectingVecs {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) {w : Fin b → Fin a → ℝ}
    (hw : ∀ r s, w r s = 0 ∨ w r s = 1)
    (hmod : ∀ r : Fin b,
      (∑ s : Fin a, if w r s = 1 then (1 : ℤ) else 0) ≡
        c * (∑ s : Fin a, if w (cycNext r) s = 1 then (1 : ℤ) else 0) [ZMOD (a : ℤ)]) :
    mkBlockVec w ∈ (qInfFam a b c).respectingVecs := by
  rw [mem_respectingVecs_qInfFam_iff ha hb hc]
  refine ⟨mkBlockVec_isBinaryVec hw, fun r ↦ ?_⟩
  simpa [mkBlockVec] using hmod r

private lemma indVec_bin {a : ℕ} (S : Finset (Fin a)) (s : Fin a) :
    indVec a S s = 0 ∨ indVec a S s = 1 := by
  dsimp [indVec]; split_ifs <;> simp

private lemma indVec_sum {a : ℕ} (S : Finset (Fin a)) :
    (∑ s : Fin a, if indVec a S s = 1 then (1 : ℤ) else 0) = S.card := by
  have h : (∑ s : Fin a, if indVec a S s = 1 then (1 : ℤ) else 0) = ∑ _s ∈ S, (1 : ℤ) := by
    rw [← Finset.sum_filter]
    congr 1; ext s; simp [indVec]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma one_sub_indVec_sum {a : ℕ} (S : Finset (Fin a)) :
    (∑ s : Fin a, if 1 - indVec a S s = 1 then (1 : ℤ) else 0) = (a : ℤ) - S.card := by
  have h : (∑ s : Fin a, if 1 - indVec a S s = 1 then (1 : ℤ) else 0) =
      ∑ _s ∈ Finset.univ \ S, (1 : ℤ) := by
    rw [← Finset.sum_filter]
    congr 1; ext s
    simp only [Finset.mem_univ, true_and, Finset.mem_sdiff, indVec]
    by_cases hs : s ∈ S <;> simp [hs]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin,
    Int.ofNat_sub (Finset.card_le_univ S |>.trans_eq (Fintype.card_fin a))]

private lemma indVec_pair_eq {a : ℕ} {S T : Finset (Fin a)} {s₀ : Fin a}
    (hchar : ∀ s, (s ∈ S ∧ s ∉ T) ↔ s = s₀) (s : Fin a) :
    (indVec a S s = 1 ∧ indVec a T s = 0) ↔ s = s₀ := by
  dsimp [indVec]
  by_cases hS : s ∈ S <;> by_cases hT : s ∈ T <;> simp [hS, hT, ← hchar s]

private lemma exists_indVec_pair {a : ℕ} (ha : 2 ≤ a) (s₀ : Fin a) :
    ∃ S T : Finset (Fin a), S.card = a / 2 ∧ T.card = a / 2 ∧
      ∀ s : Fin a, (s ∈ S ∧ s ∉ T) ↔ s = s₀ := by
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  obtain ⟨s₁, hs₁⟩ := exists_ne s₀
  obtain ⟨Srest, hSrest_sub, hSrest_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ.erase s₀).erase s₁) (n := a / 2 - 1) (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs₁, Finset.mem_univ s₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_fin]
      omega)
  have hs₀_not : s₀ ∉ Srest := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hSrest_sub h)).2).1 rfl
  have hs₁_not : s₁ ∉ Srest := fun h ↦ (Finset.mem_erase.mp (hSrest_sub h)).1 rfl
  refine ⟨insert s₀ Srest, insert s₁ Srest, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hs₀_not, hSrest_card]; omega
  · rw [Finset.card_insert_of_notMem hs₁_not, hSrest_card]; omega
  · intro s
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hs, hnt⟩
      · rfl
      · exact absurd (Or.inr hs) hnt
    · rintro rfl
      exact ⟨Or.inl rfl, fun h ↦ h.elim (fun heq ↦ hs₁ heq.symm) hs₀_not⟩

private lemma exists_distinguishing_pair_vecs {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) (hnot : ¬ (Odd a ∧ Odd b ∧ c = -1))
    (r₀ : Fin b) (s₀ : Fin a) :
    ∃ y z : Fin (a * b) → ℝ,
      y ∈ (qInfFam a b c).respectingVecs ∧
      z ∈ (qInfFam a b c).respectingVecs ∧
      (∀ i : Fin (a * b), (y i = 1 ∧ z i = 0) ↔ i = blockEquiv a b (r₀, s₀)) ∧
      (∀ s' : Fin a,
        ((qInfFam a b c)ᵀ *ᵥ y) (blockEquiv a b (r₀, s')) =
          ((qInfFam a b c)ᵀ *ᵥ z) (blockEquiv a b (r₀, s'))) := by
  obtain ⟨S, T, hS_card, hT_card, hST⟩ := exists_indVec_pair ha s₀
  let uS : Fin a → ℝ := indVec a S
  let uT : Fin a → ℝ := indVec a T
  have huS_sum : (∑ s : Fin a, if uS s = 1 then (1 : ℤ) else 0) = ↑(a / 2) := by
    rw [indVec_sum, hS_card]
  have huT_sum : (∑ s : Fin a, if uT s = 1 then (1 : ℤ) else 0) = ↑(a / 2) := by
    rw [indVec_sum, hT_card]
  have huSc_sum : (∑ s : Fin a, if 1 - uS s = 1 then (1 : ℤ) else 0) = (a : ℤ) - ↑(a / 2) := by
    rw [one_sub_indVec_sum, hS_card]
  have hwy_exists : ∃ wy : Fin b → Fin a → ℝ,
      (∀ r s, wy r s = 0 ∨ wy r s = 1) ∧
      (∀ r : Fin b,
        (∑ s : Fin a, if wy r s = 1 then (1 : ℤ) else 0) ≡
          c * (∑ s : Fin a, if wy (cycNext r) s = 1 then (1 : ℤ) else 0) [ZMOD (a : ℤ)]) ∧
      (∀ s, wy r₀ s = uS s) := by
    rcases hc with rfl | rfl
    · refine ⟨fun _ s ↦ uS s, fun _ ↦ indVec_bin S, fun _ ↦ ?_, fun _ ↦ rfl⟩
      rw [one_mul]
    · by_cases hb_even : Even b
      · let par : Fin b → Bool := fun r ↦ decide (Even r.1 ↔ Even r₀.1)
        have hpar_r0 : par r₀ = true := by simp [par]
        have hpar_cyc : ∀ r : Fin b, par (cycNext r) = !(par r) := fun r ↦ by
          have hpar := cycNext_even_iff_not_even hb_even r
          simp only [par, hpar]
          by_cases h1 : Even r.1 <;> by_cases h2 : Even r₀.1 <;>
            simp only [h1, h2, not_true_eq_false, not_false_eq_true, iff_self,
              iff_true, iff_false, decide_true, decide_false, Bool.not_true, Bool.not_false]
        refine ⟨fun r s ↦ if par r then uS s else 1 - uS s, fun r s ↦ by
          dsimp; split_ifs
          · exact indVec_bin S s
          · exact (Matrix.IsBinaryVec.one_sub (indVec_bin S)) s,
          fun r ↦ ?_, fun s ↦ by simp [hpar_r0]⟩
        have hpc := hpar_cyc r
        cases hpr : par r <;>
          simp only [hpc, hpr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            huSc_sum, huS_sum, Int.modEq_iff_dvd, neg_one_mul] <;>
          exact ⟨-1, by omega⟩
      · have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb_even
        have ha_even : Even a := by
          by_contra hodd; exact hnot ⟨Nat.not_even_iff_odd.mp hodd, hb_odd, rfl⟩
        have ha_eq : (a : ℤ) = 2 * ↑(a / 2) := by obtain ⟨m, hm⟩ := ha_even; omega
        refine ⟨fun _ s ↦ uS s, fun _ ↦ indVec_bin S, fun _ ↦ ?_, fun _ ↦ rfl⟩
        simp only [huS_sum, neg_one_mul, Int.modEq_iff_dvd]; exact ⟨-1, by omega⟩
  obtain ⟨wy, hwy_bin, hwy_mod, hwy_r0⟩ := hwy_exists
  let wz : Fin b → Fin a → ℝ := fun r s ↦ if r = r₀ then uT s else wy r s
  let y : Fin (a * b) → ℝ := mkBlockVec wy
  let z : Fin (a * b) → ℝ := mkBlockVec wz
  have hwz_bin : ∀ r s, wz r s = 0 ∨ wz r s = 1 := fun r s ↦ by
    dsimp [wz]; split_ifs <;> [exact indVec_bin T s; exact hwy_bin r s]
  have hwz_sum : ∀ r : Fin b,
      (∑ s : Fin a, if wz r s = 1 then (1 : ℤ) else 0) =
        ∑ s : Fin a, if wy r s = 1 then (1 : ℤ) else 0 := fun r ↦ by
    by_cases hr : r = r₀
    · rw [hr]
      have h1 : (∑ s : Fin a, if wz r₀ s = 1 then (1 : ℤ) else 0) = ↑(a / 2) := by
        simpa [wz] using huT_sum
      have h2 : (∑ s : Fin a, if wy r₀ s = 1 then (1 : ℤ) else 0) = ↑(a / 2) := by
        simpa [hwy_r0] using huS_sum
      exact h1.trans h2.symm
    · simp [wz, hr]
  refine ⟨y, z, mkBlockVec_mem_respectingVecs (by omega) hb hc hwy_bin hwy_mod,
    mkBlockVec_mem_respectingVecs (by omega) hb hc hwz_bin (fun r ↦ ?_), ?_, ?_⟩
  · simpa [hwz_sum r, hwz_sum (cycNext r)] using hwy_mod r
  · intro i; obtain ⟨⟨r, s⟩, rfl⟩ := (blockEquiv a b).surjective i
    simp only [y, z, mkBlockVec_blockEquiv, (blockEquiv a b).injective.eq_iff, Prod.mk.injEq]
    by_cases hr : r = r₀
    · subst hr; simp only [wz, ↓reduceIte, hwy_r0, true_and]; exact indVec_pair_eq hST s
    · simp only [wz, hr, ↓reduceIte, false_and, iff_false, not_and]
      intro h1 h0; linarith
  · intro s'
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmy := a_mul_transpose_qInfFam_mulVec (by omega) hb c
      (mkBlockVec_isBinaryVec hwy_bin) r₀ s'
    have hmz := a_mul_transpose_qInfFam_mulVec (by omega) hb c
      (mkBlockVec_isBinaryVec hwz_bin) r₀ s'
    have hSy : ∀ r', blockIntSum y r' = ∑ s : Fin a, if wy r' s = 1 then (1 : ℤ) else 0 :=
      fun r' ↦ by simp [blockIntSum_def, y]
    have hSz : ∀ r', blockIntSum z r' = ∑ s : Fin a, if wz r' s = 1 then (1 : ℤ) else 0 :=
      fun r' ↦ by simp [blockIntSum_def, z]
    have hnx : cycNext r₀ ≠ r₀ := cycNext_ne_self hb r₀
    have hzy : mkBlockVec wz (blockEquiv a b (cycNext r₀, s')) =
        mkBlockVec wy (blockEquiv a b (cycNext r₀, s')) := by
      simp [wz, hnx]
    rw [hSy r₀, hSy (cycNext r₀)] at hmy
    rw [hSz r₀, hSz (cycNext r₀), hwz_sum r₀, hwz_sum (cycNext r₀), hzy] at hmz
    exact mul_left_cancel₀ ha0 (hmy.trans hmz.symm)

/-- **Lemma 19 (`lem:distinffam`, distinguishing part, lines 704–715)**: for `2 ≤ a`, `2 ≤ b`,
`c = ±1`, and `(a, b, c) ≠ (odd, odd, -1)`, `(qInfFam a b c, Γ)` is distinguishing for every
`Γ : SimpleGraph (Fin (a * b))`. -/
theorem isDistinguishing_qInfFam {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) (hnot : ¬ (Odd a ∧ Odd b ∧ c = -1))
    (Γ : SimpleGraph (Fin (a * b))) :
    SimpleGraph.IsDistinguishing (qInfFam a b c) Γ := by
  intro φ _ hfix
  ext i
  obtain ⟨⟨r₀, s₀⟩, rfl⟩ := (blockEquiv a b).surjective i
  obtain ⟨y, z, hy, hz, hchar, _⟩ := exists_distinguishing_pair_vecs ha hb hc hnot r₀ s₀
  have hy_fix := congrFun (hfix y hy) (blockEquiv a b (r₀, s₀))
  have hz_fix := congrFun (hfix z hz) (blockEquiv a b (r₀, s₀))
  simp only [SimpleGraph.permVecAct_apply] at hy_fix hz_fix
  have h10 : y (blockEquiv a b (r₀, s₀)) = 1 ∧ z (blockEquiv a b (r₀, s₀)) = 0 :=
    (hchar (blockEquiv a b (r₀, s₀))).mpr rfl
  have hinv : φ.toEquiv⁻¹ (blockEquiv a b (r₀, s₀)) = blockEquiv a b (r₀, s₀) :=
    (hchar _).mp ⟨hy_fix.trans h10.1, hz_fix.trans h10.2⟩
  have heq : φ (blockEquiv a b (r₀, s₀)) = blockEquiv a b (r₀, s₀) := by
    have h1 : φ.toEquiv (φ.toEquiv.symm (blockEquiv a b (r₀, s₀))) =
        φ.toEquiv (blockEquiv a b (r₀, s₀)) := congrArg φ.toEquiv hinv
    rw [φ.toEquiv.apply_symm_apply] at h1
    exact h1.symm
  exact congrArg Fin.val heq

/-- **Lemma 19 (`lem:distinffam`, switching-distinguishing part, lines 716–719)**: for `2 ≤ a`,
`2 ≤ b`, `c = ±1`, and `(a, b, c) ≠ (odd, odd, -1)`, `(qInfFam a b c, Γ)` is
switching-distinguishing for every `Γ : SimpleGraph (Fin (a * b))`. -/
theorem isSwitchingDistinguishing_qInfFam {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) (hnot : ¬ (Odd a ∧ Odd b ∧ c = -1))
    (Γ : SimpleGraph (Fin (a * b))) [DecidableRel Γ.Adj] :
    SimpleGraph.IsSwitchingDistinguishing (qInfFam a b c) Γ := by
  intro ⟨φ, _, hvec⟩
  let r0 : Fin b := ⟨0, by omega⟩
  let s0 : Fin a := ⟨0, by omega⟩
  let x : Fin (a * b) → ℝ := mkBlockVec fun r _ ↦ if r = r0 then 1 else 0
  have hx_bin : Matrix.IsBinaryVec x :=
    mkBlockVec_isBinaryVec fun r' _ ↦ by split_ifs <;> simp
  have hx_mem : x ∈ (qInfFam a b c).respectingVecs := by
    refine mkBlockVec_mem_respectingVecs (by omega) hb hc
      (fun r _ ↦ by split_ifs <;> simp) (fun r ↦ ?_)
    have hS : ∀ r' : Fin b,
        (∑ _s : Fin a, if (if r' = r0 then (1 : ℝ) else 0) = 1 then (1 : ℤ) else 0) =
          if r' = r0 then ↑a else 0 := fun r' ↦ by
      by_cases hr' : r' = r0 <;> simp [hr']
    rw [hS r, hS (cycNext r), Int.modEq_iff_dvd]
    by_cases h1 : r = r0 <;> by_cases h2 : cycNext r = r0
    · exact absurd (h1 ▸ h2) (cycNext_ne_self hb r0)
    · have hne : cycNext r ≠ r0 := h2
      rw [h1] at hne
      simp only [h1, hne, ↓reduceIte]; exact ⟨-1, by ring⟩
    · simp only [h1, ↓reduceIte, h2]; exact ⟨c, by ring⟩
    · simp [h1, h2]
  have hQtx : ∀ (r : Fin b) (s : Fin a),
      ((qInfFam a b c)ᵀ *ᵥ x) (blockEquiv a b (r, s)) = if r = r0 then 1 else 0 := by
    intro r s
    have hmul := a_mul_transpose_qInfFam_mulVec (by omega) hb c hx_bin r s
    have hS : ∀ r' : Fin b, blockIntSum x r' = if r' = r0 then ↑a else 0 := fun r' ↦ by
      simp only [blockIntSum_def, x, mkBlockVec_blockEquiv]
      by_cases hr' : r' = r0 <;> simp [hr']
    rw [hS r, hS (cycNext r)] at hmul
    simp only [x, mkBlockVec_blockEquiv] at hmul
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hr : r = r0
    · subst hr
      have hne : cycNext r0 ≠ r0 := cycNext_ne_self hb r0
      simp only [hne, ↓reduceIte, Int.cast_natCast, mul_zero, sub_zero, add_zero] at hmul
      exact mul_left_cancel₀ ha0 (by simpa using hmul)
    · simp only [hr, ↓reduceIte] at hmul ⊢
      by_cases hnx : cycNext r = r0
      · simp only [hnx, ↓reduceIte, zero_sub, mul_one] at hmul
        exact mul_eq_zero.mp (by push_cast at hmul; linarith :
          (a : ℝ) * ((qInfFam a b c)ᵀ *ᵥ x) (blockEquiv a b (r, s)) = 0) |>.resolve_left ha0
      · simp only [hnx, ↓reduceIte, Int.cast_zero, mul_zero, sub_self, add_zero] at hmul
        exact mul_eq_zero.mp hmul |>.resolve_left ha0
  obtain ⟨⟨r', s'⟩, hr's'⟩ := (blockEquiv a b).surjective (φ (blockEquiv a b (r0, s0)))
  have hφ_x : ((qInfFam a b c)ᵀ *ᵥ x) (blockEquiv a b (r', s')) = 1 := by
    have := hvec x hx_mem (blockEquiv a b (r0, s0))
    have hx_0 : x (blockEquiv a b (r0, s0)) = 1 := by simp [x]
    rw [hx_0, ← hr's'] at this; exact this.symm
  have hr' : r' = r0 := by
    rw [hQtx r' s'] at hφ_x; by_contra hne; simp [hne] at hφ_x
  subst hr'
  obtain ⟨y, z, hy_mem, hz_mem, hchar, hQt_eq⟩ :=
    exists_distinguishing_pair_vecs ha hb hc hnot r0 s0
  have hy_qt := hvec y hy_mem (blockEquiv a b (r0, s0))
  have hz_qt := hvec z hz_mem (blockEquiv a b (r0, s0))
  rw [← hr's'] at hy_qt hz_qt
  have h10 : y (blockEquiv a b (r0, s0)) = 1 ∧ z (blockEquiv a b (r0, s0)) = 0 :=
    (hchar (blockEquiv a b (r0, s0))).mpr rfl
  rw [h10.1, hQt_eq s'] at hy_qt
  rw [h10.2] at hz_qt
  linarith

/-- **Lemma 19 (`lem:distinffam`, combined statement, lines 704–719)**: for `2 ≤ a`, `2 ≤ b`,
`c = ±1`, and `(a, b, c) ≠ (odd, odd, -1)`, every `(qInfFam a b c, Γ)`-switching is both
distinguishing and switching-distinguishing. -/
theorem distinguishing_qInfFam {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) (hnot : ¬ (Odd a ∧ Odd b ∧ c = -1))
    (Γ : SimpleGraph (Fin (a * b))) [DecidableRel Γ.Adj] :
    SimpleGraph.IsDistinguishing (qInfFam a b c) Γ ∧
      SimpleGraph.IsSwitchingDistinguishing (qInfFam a b c) Γ :=
  ⟨isDistinguishing_qInfFam ha hb hc hnot Γ,
    isSwitchingDistinguishing_qInfFam ha hb hc hnot Γ⟩

end Papers.arxiv_2503_08627
