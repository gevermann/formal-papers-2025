module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11879.PipeDreamSwapTraj
public import Papers.arxiv_2508_11879.Sl2AndNabla

/-!
# $\pi$-Dominated Pipe Dream Positions and the Padded Schubert Formula

Formalizes Section 3 of Dennin (`arXiv:2508.11879`): the set $P(\pi)$ of $\pi$-dominated positions
in a pipe dream `D` (`def:dominant pos`), its four equivalent inversion/diagram characterizations,
row-count and crossing-inclusion properties (D.1)–(D.2) (`prop:dominant pos`), the $\pi$-padded
Schubert polynomial pipe dream expansion (`eq:padded schubert pipe dream formula`), the longest
permutation special case, and explicit formalizations of Figures `fig:dominant pos` and
`fig:padded schub`.

## Main declarations

- `IsDominatedPos`, `lt_lehmerCode_inv_tfae`, `isDominatedPos_tfae`, `isDominatedPos_lt_upper`.
- `dominatedPositions`, `crossCoords`, `card_dominatedPositions_row` (D.1),
  `crossCoords_subset_dominatedPositions` (D.2).
- `pipeDreamPaddedWeight`, `paddedSchubert_eq_sum_reducedPipeDreams` (eq. 1),
  `dominatedPositions_longestPerm`, `paddedSchubert_longestPerm_eq_sum_reducedPipeDreams`.
- `fig_dominantPos_witness` (`fig:dominant pos`) and `fig_paddedSchub_witness`
  (`fig:padded schub`).

## Source correspondence

Corresponds to `3_padded_schuberts.tex` (§3, `def:dominant pos`,
`prop:dominant pos`, eq. `eq:padded schubert pipe dream formula`, `fig:dominant pos`, and
`fig:padded schub`).

## Formalization Notes

None. (Note: the caption of `fig:dominant pos` at `3_padded_schuberts.tex:28` writes `645371`
with digit `2` omitted from `6453271`; `fig_dominantPos_witness` uses the full 7-permutation
`6453271` matching the conjugate partition `(6, 4, 3, 1, 1, 0, 0)` and west labels in the
figure.)
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_inv_apply_self₄ (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by simp

private lemma perm_apply_inv_self₄ (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by simp

section DominatedPositions

/-- A position `p = (r, c)` in `D` is `π`-dominated (`def:dominant pos`) if
`r < lehmerCode π⁻¹ (π (w⁻¹ (southPipe D r c)))` (0-indexed). -/
def IsDominatedPos {n : ℕ} (D : PipeDream n) (π : SymmInf) (p : ℕ × ℕ) : Prop :=
  p.1 < lehmerCode π⁻¹
    ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2)))

theorem isDominatedPos_def {n : ℕ} (D : PipeDream n) (π : SymmInf) (p : ℕ × ℕ) :
    IsDominatedPos D π p ↔
      p.1 < lehmerCode π⁻¹
        ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2))) :=
  Iff.rfl

/-- Remark (`3_padded_schuberts.tex:63-72`): for dominant `π`, the four characterizations of
`i < lehmerCode π⁻¹ (π (w⁻¹ k))` are equivalent. -/
theorem lt_lehmerCode_inv_tfae {π w : SymmInf} (hπ : IsDominant π) (i k : ℕ) :
    List.TFAE [
      i < lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k)),
      (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) < lehmerCode π i,
      (i, (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) ∈ codeDiagram π,
      (i, ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∈ inversionFinset π
    ] := by
  tfae_have 1 ↔ 2 := lt_lehmerCode_inv_iff_lt_lehmerCode hπ i _
  tfae_have 2 ↔ 3 := (mem_codeDiagram_iff (w := π) (p := (i, _))).symm
  tfae_have 3 ↔ 4 := by
    rw [mem_codeDiagram_iff_mem_inversionFinset hπ, perm_inv_apply_self₄]
  tfae_finish

/-- Four equivalent characterizations of `IsDominatedPos D π p` when `π` is dominant. -/
theorem isDominatedPos_tfae {n : ℕ} {D : PipeDream n} {π : SymmInf} (hπ : IsDominant π)
    (p : ℕ × ℕ) :
    List.TFAE [
      IsDominatedPos D π p,
      (π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2)) <
        lehmerCode π p.1,
      (p.1, (π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2))) ∈
        codeDiagram π,
      (p.1, ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2)) ∈ inversionFinset π
    ] :=
  lt_lehmerCode_inv_tfae hπ p.1 (southPipe D p.1 p.2)

/-- When `π ∈ symmSubgroup n`, every `π`-dominated position lies strictly inside the upper
triangle `p.1 + p.2 + 1 < n`. -/
theorem isDominatedPos_lt_upper {n : ℕ} {D : PipeDream n} {π : SymmInf}
    (hπn : π ∈ symmSubgroup n) {p : ℕ × ℕ} (hdom : IsDominatedPos D π p) :
    p.1 + p.2 + 1 < n := by
  by_contra! hge
  have hs := southPipe_of_ge D hge
  have hk : n ≤ southPipe D p.1 p.2 := by omega
  have hwk : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2) =
      southPipe D p.1 p.2 :=
    (inv_mem D.wirePerm_mem_symmSubgroup) _ hk
  have hpk : (π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ)
      (southPipe D p.1 p.2)) = southPipe D p.1 p.2 := by
    rw [hwk, hπn _ hk]
  have hc0 : lehmerCode π⁻¹ (southPipe D p.1 p.2) = 0 :=
    lehmerCode_eq_zero_of_mem_symmSubgroup (inv_mem hπn) hk
  rw [isDominatedPos_def, hpk, hc0] at hdom
  omega

/-- Finite set `P(π)` of `π`-dominated positions in `D` within `[0, n) × [0, n)`. -/
noncomputable def dominatedPositions {n : ℕ} (D : PipeDream n) (π : SymmInf) : Finset (ℕ × ℕ) :=
  @Finset.filter _ (fun p ↦ IsDominatedPos D π p) (fun _ ↦ Classical.propDecidable _)
    (Finset.range n ×ˢ Finset.range n)

theorem mem_dominatedPositions_iff {n : ℕ} {D : PipeDream n} {π : SymmInf} {p : ℕ × ℕ} :
    p ∈ dominatedPositions D π ↔ p.1 < n ∧ p.2 < n ∧ IsDominatedPos D π p := by
  classical
  simp only [dominatedPositions, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  tauto

/-- When `π ∈ symmSubgroup n`, membership in `dominatedPositions D π` is equivalent to
`IsDominatedPos D π p`. -/
theorem mem_dominatedPositions_iff_of_mem {n : ℕ} {D : PipeDream n} {π : SymmInf}
    (hπn : π ∈ symmSubgroup n) {p : ℕ × ℕ} :
    p ∈ dominatedPositions D π ↔ IsDominatedPos D π p := by
  rw [mem_dominatedPositions_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ by
    have hu := isDominatedPos_lt_upper hπn h
    exact ⟨by omega, by omega, h⟩⟩

/-- Crossing coordinates of `D` embedded into `ℕ × ℕ`. -/
def crossCoords {n : ℕ} (D : PipeDream n) : Finset (ℕ × ℕ) :=
  D.crossings.image fun q ↦ (q.1.val, q.2.val)

theorem mem_crossCoords_iff {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} :
    p ∈ crossCoords D ↔ isCross D p := by
  simp only [crossCoords, Finset.mem_image, isCross_iff, Prod.exists]
  constructor
  · rintro ⟨r, c, hm, heq⟩
    rcases p with ⟨r₀, c₀⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨r.isLt, c.isLt, hm⟩
  · rintro ⟨hr, hc, hm⟩
    exact ⟨⟨p.1, hr⟩, ⟨p.2, hc⟩, hm, rfl⟩

theorem card_crossCoords {n : ℕ} (D : PipeDream n) :
    (crossCoords D).card = D.crossings.card := by
  rw [crossCoords, Finset.card_image_of_injective]
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem card_crossCoords_row {n : ℕ} (D : PipeDream n) (i : ℕ) :
    ((crossCoords D).filter fun p ↦ p.1 = i).card = D.rowWeight i := by
  rw [D.rowWeight_apply, crossCoords, Finset.filter_image, Finset.card_image_of_injective]
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Proposition (`prop:dominant pos`, part (D.1)): for dominant `π ∈ symmSubgroup n`, each row `i`
of `dominatedPositions D π` contains exactly `lehmerCode π i` positions. -/
theorem card_dominatedPositions_row {n i : ℕ} {D : PipeDream n} {π : SymmInf}
    (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n) :
    ((dominatedPositions D π).filter fun p ↦ p.1 = i).card = lehmerCode π i := by
  rw [← Finset.card_range (lehmerCode π i)]
  refine Finset.card_bij
    (fun (p : ℕ × ℕ) _ ↦ (π : Equiv.Perm ℕ)
      (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2)))
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun j hj ↦ ?_)
  · obtain ⟨hmem, hr⟩ := Finset.mem_filter.mp hp
    have hdom := (mem_dominatedPositions_iff_of_mem hπn).mp hmem
    exact Finset.mem_range.mpr (hr ▸ ((isDominatedPos_tfae hπ p).out 1 2 |>.mp hdom))
  · obtain ⟨_, hr₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hr₂⟩ := Finset.mem_filter.mp hp₂
    have hs := (D.wirePerm⁻¹ : SymmInf).1.injective ((π : Equiv.Perm ℕ).injective heq)
    rw [hr₁, hr₂] at hs
    exact Prod.ext (hr₁.trans hr₂.symm) (southPipe_injective_in_row D i hs)
  · have hj_lt : j < lehmerCode π i := Finset.mem_range.mp hj
    set k := (D.wirePerm : Equiv.Perm ℕ) (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) j)
    have hinv_mem : (i, ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) j) ∈ inversionFinset π :=
      (mem_codeDiagram_iff_mem_inversionFinset hπ i j).mp (mem_codeDiagram_iff.mpr hj_lt)
    have hi_lt : i < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by
      simpa [k] using (mem_inversionFinset_iff.mp hinv_mem).1
    set c := exitCol D k i
    have hsouth : southPipe D i c = k := southPipe_exitCol hi_lt
    have hdom : IsDominatedPos D π (i, c) := by
      rw [isDominatedPos_def, hsouth]
      exact ((lt_lehmerCode_inv_tfae (w := D.wirePerm) hπ i k).out 4 1).mp
        (by simpa [k] using hinv_mem)
    refine ⟨(i, c), Finset.mem_filter.mpr ⟨(mem_dominatedPositions_iff_of_mem hπn).mpr hdom, rfl⟩,
      ?_⟩
    simp [hsouth, k]

/-- In a reduced pipe dream, the south-exiting pipe at any crossing is strictly smaller than the
west-exiting pipe. -/
theorem southPipe_lt_westPipe_of_isCross {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {p : ℕ × ℕ} (hp : isCross D p) :
    southPipe D p.1 p.2 < westPipe D p.1 p.2 := by
  set a := southPipe D p.1 p.2
  set b := westPipe D p.1 p.2
  have hne : b ≠ a := westPipe_ne_southPipe D p.1 p.2
  rcases (isCross_iff D p).mp hp with ⟨hp1, hp2, hpm⟩
  have hinv := (crossing_iff_mem_inversionFinset_inv hred hne).mp
    ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), hpm, rfl⟩
  rcases lt_or_gt_of_ne hne.symm with hab | hba
  · exact hab
  · exfalso
    have hinv_ba : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
      rw [min_eq_left hba.le, max_eq_right hba.le] at hinv
      exact hinv
    have hspec := crossingPos_spec_of_lt hred hba hinv_ba
    have hpos : (p.1, p.2) = crossingPos D b a :=
      eq_crossingPos_of_isReduced hred hp (by simp [a, b, Sym2.eq_swap])
    rw [← hpos] at hspec
    exact hne.symm hspec.2.2.2.2.2.1

/-- Every crossing of a reduced pipe dream `D` (`D.wirePerm ≤_L π`, `π` dominant) is
`π`-dominated. -/
theorem isDominatedPos_of_isCross {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {π : SymmInf} (hπ : IsDominant π) (hwπ : LeftWeakLE D.wirePerm π)
    {p : ℕ × ℕ} (hp : isCross D p) :
    IsDominatedPos D π p := by
  set k := southPipe D p.1 p.2
  set a := westPipe D p.1 p.2
  have hka : k < a := southPipe_lt_westPipe_of_isCross hred hp
  rcases (isCross_iff D p).mp hp with ⟨hp1, hp2, hpm⟩
  have hinv_k_a : (k, a) ∈ inversionFinset D.wirePerm⁻¹ := by
    have hmem := (crossing_iff_mem_inversionFinset_inv hred hka.ne.symm).mp
      ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), hpm, by simp [a, k, Sym2.eq_swap]⟩
    rwa [min_eq_right hka.le, max_eq_left hka.le] at hmem
  have hinv_inv : (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a) <
      (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :=
    (mem_inversionFinset_iff.mp hinv_k_a).2
  have hinv_w : (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a,
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∈ inversionFinset D.wirePerm := by
    rw [mem_inversionFinset_iff, perm_apply_inv_self₄, perm_apply_inv_self₄]
    exact ⟨hinv_inv, hka⟩
  have hinv_π : (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a,
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∈ inversionFinset π :=
    leftWeakLE_iff_inversionFinset_subset.mp hwπ hinv_w
  have hle_row : p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a := by
    obtain ⟨c', _, hc'⟩ := westPipe_eq_northPipe_right D p.1 p.2
    exact (exists_northPipe_iff D p.1 a).mp ⟨c', hc'⟩
  have hlt_code := ((lt_lehmerCode_inv_tfae (w := D.wirePerm) hπ
    (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a) k).out 4 1).mp hinv_π
  simpa [IsDominatedPos, k] using lt_of_le_of_lt hle_row hlt_code

/-- Proposition (`prop:dominant pos`, part (D.2)): for a reduced pipe dream `D` with
`D.wirePerm ≤_L π` (`π` dominant, `π ∈ symmSubgroup n`), `crossCoords D ⊆ dominatedPositions D π`.
-/
theorem crossCoords_subset_dominatedPositions {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {π : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE D.wirePerm π) :
    crossCoords D ⊆ dominatedPositions D π := fun _ hp ↦
  (mem_dominatedPositions_iff_of_mem hπn).mpr
    (isDominatedPos_of_isCross hred hπ hwπ (mem_crossCoords_iff.mp hp))

end DominatedPositions

section PipeDreamPaddedFormula

private abbrev inlEmb' : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
private abbrev inrEmb' : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inr, Sum.inr_injective⟩

/-- Monomial weight $x^{D(\times)} y^{D(\circ) \cap D(\pi)}$ associated to `D` and `π`. -/
noncomputable def pipeDreamPaddedWeight (R : Type*) [CommRing R] {n : ℕ}
    (π : SymmInf) (D : PipeDream n) : MvPolynomial (ℕ ⊕ ℕ) R :=
  (∏ p ∈ crossCoords D, MvPolynomial.X (Sum.inl p.1)) *
    (∏ p ∈ (dominatedPositions D π).filter fun p ↦ ¬ isCross D p, MvPolynomial.X (Sum.inr p.1))

theorem pipeDreamPaddedWeight_def (R : Type*) [CommRing R] {n : ℕ}
    (π : SymmInf) (D : PipeDream n) :
    pipeDreamPaddedWeight R π D =
      (∏ p ∈ crossCoords D, MvPolynomial.X (Sum.inl p.1)) *
        (∏ p ∈ (dominatedPositions D π).filter fun p ↦ ¬ isCross D p,
          MvPolynomial.X (Sum.inr p.1)) := by
  rw [pipeDreamPaddedWeight]

private lemma prod_X_sum_inl_eq_monomial (R : Type*) [CommRing R] (S : Finset (ℕ × ℕ)) :
    (∏ p ∈ S, (MvPolynomial.X (Sum.inl p.1) : MvPolynomial (ℕ ⊕ ℕ) R)) =
      MvPolynomial.monomial ((∑ p ∈ S, Finsupp.single p.1 1).embDomain inlEmb') 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finsupp.embDomain_add,
      ← one_mul (1 : R), ← MvPolynomial.monomial_mul_monomial, ← ih]
    congr 1
    simp [MvPolynomial.X, Finsupp.embDomain_single, inlEmb']

private lemma prod_X_sum_inr_eq_monomial (R : Type*) [CommRing R] (S : Finset (ℕ × ℕ)) :
    (∏ p ∈ S, (MvPolynomial.X (Sum.inr p.1) : MvPolynomial (ℕ ⊕ ℕ) R)) =
      MvPolynomial.monomial ((∑ p ∈ S, Finsupp.single p.1 1).embDomain inrEmb') 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finsupp.embDomain_add,
      ← one_mul (1 : R), ← MvPolynomial.monomial_mul_monomial, ← ih]
    congr 1
    simp [MvPolynomial.X, Finsupp.embDomain_single, inrEmb']

private lemma sum_single_fst_apply (S : Finset (ℕ × ℕ)) (i : ℕ) :
    (∑ p ∈ S, Finsupp.single p.1 1) i = (S.filter fun p ↦ p.1 = i).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.filter_insert]
    by_cases h : a.1 = i
    · rw [ite_eq_left h, Finset.card_insert_of_notMem fun hm ↦ ha (Finset.mem_filter.mp hm).1]
      simp [h, add_comm]
    · rw [ite_eq_right h]
      simp [h]

/-- Each reduced pipe dream's padded weight equals the homogenization `padPoly R π (D.weight R)`.
-/
theorem pipeDreamPaddedWeight_eq_padPoly (R : Type*) [CommRing R] {n : ℕ} {D : PipeDream n}
    (hred : D.IsReduced) {π : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n)
    (hwπ : LeftWeakLE D.wirePerm π) :
    pipeDreamPaddedWeight R π D = padPoly R π (D.weight R) := by
  classical
  rw [pipeDreamPaddedWeight_def, prod_X_sum_inl_eq_monomial, prod_X_sum_inr_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, D.weight_def, padPoly_monomial]
  congr 1
  have hsub : crossCoords D ⊆ dominatedPositions D π :=
    crossCoords_subset_dominatedPositions hred hπ hπn hwπ
  have hfilt : (dominatedPositions D π).filter (fun p ↦ ¬ isCross D p) =
      dominatedPositions D π \ crossCoords D := by
    ext p
    simp [mem_crossCoords_iff]
  have hx : (∑ p ∈ crossCoords D, Finsupp.single p.1 1) = D.rowWeight := by
    ext i
    rw [sum_single_fst_apply, card_crossCoords_row]
  have hy : (∑ p ∈ (dominatedPositions D π).filter (fun p ↦ ¬ isCross D p), Finsupp.single p.1 1) =
      lehmerCode π - D.rowWeight := by
    ext i
    have hcard : ((dominatedPositions D π \ crossCoords D).filter fun p ↦ p.1 = i).card +
        ((crossCoords D).filter fun p ↦ p.1 = i).card =
        ((dominatedPositions D π).filter fun p ↦ p.1 = i).card := by
      rw [← Finset.card_union_of_disjoint
        (disjoint_sdiff_self_left.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)),
        ← Finset.filter_union, Finset.sdiff_union_of_subset hsub]
    rw [sum_single_fst_apply, hfilt, Finsupp.tsub_apply, ← card_crossCoords_row D i,
      ← card_dominatedPositions_row hπ hπn (D := D)]
    omega
  rw [hx, hy]

/-- Equation (1) (`eq:padded schubert pipe dream formula`, `prop:dominant pos`): for dominant
`π ∈ symmSubgroup n` and `w ≤_L π`, `paddedSchubert R π w` equals the sum of
`pipeDreamPaddedWeight R π D` over `D ∈ reducedPipeDreams n w`. -/
theorem paddedSchubert_eq_sum_reducedPipeDreams (R : Type*) [CommRing R] {n : ℕ}
    {π w : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) :
    paddedSchubert R π w = ∑ D ∈ reducedPipeDreams n w, pipeDreamPaddedWeight R π D := by
  have hw : w ∈ symmSubgroup n := LeftWeakLE.mem_symmSubgroup hπn hwπ
  rw [paddedSchubert_def, schubertPoly_eq_sum_reducedPipeDreams hw, padPoly_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  rcases mem_reducedPipeDreams_iff.mp hD with ⟨hred, rfl⟩
  exact (pipeDreamPaddedWeight_eq_padPoly R hred hπ hπn hwπ).symm

/-- For the longest permutation `longestPerm (n - 1)` of `S_n` (`0 < n`), `dominatedPositions`
coincides with the staircase `δ_n = {(r, c) | r + c + 1 < n}` for every `D : PipeDream n`. -/
theorem dominatedPositions_longestPerm {n : ℕ} (hn : 0 < n) (D : PipeDream n) :
    dominatedPositions D (longestPerm (n - 1)) =
      (Finset.range n ×ˢ Finset.range n).filter fun p ↦ p.1 + p.2 + 1 < n := by
  ext p
  have hπn : longestPerm (n - 1) ∈ symmSubgroup n := by
    simpa [Nat.sub_add_cancel hn] using longestPerm_mem_symmSubgroup (n - 1)
  rw [mem_dominatedPositions_iff_of_mem hπn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_range]
  constructor
  · intro hdom
    have hu := isDominatedPos_lt_upper hπn hdom
    exact ⟨⟨by omega, by omega⟩, hu⟩
  · rintro ⟨_, hup⟩
    have hs_lt : southPipe D p.1 p.2 < n := (southPipe_lt_iff D p.1 p.2).mpr hup
    have hwinv_lt : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2) < n :=
      apply_lt_of_mem_symmSubgroup (inv_mem D.wirePerm_mem_symmSubgroup) hs_lt
    have hrow_lt : p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2) :=
      (exists_southPipe_iff D p.1 (southPipe D p.1 p.2)).mp ⟨p.2, rfl⟩
    rw [isDominatedPos_def, longestPerm_inv, longestPerm_apply_of_le (by omega),
      lehmerCode_longestPerm_of_le (by omega)]
    omega

/-- Staircase pipe dream formula for `paddedSchubert R (longestPerm (n - 1)) w`
(`3_padded_schuberts.tex:37-39`). -/
theorem paddedSchubert_longestPerm_eq_sum_reducedPipeDreams (R : Type*) [CommRing R] {n : ℕ}
    (hn : 0 < n) {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    paddedSchubert R (longestPerm (n - 1)) w =
      ∑ D ∈ reducedPipeDreams n w,
        (∏ p ∈ crossCoords D, MvPolynomial.X (Sum.inl p.1)) *
          (∏ p ∈ ((Finset.range n ×ˢ Finset.range n).filter
              fun p ↦ p.1 + p.2 + 1 < n ∧ ¬ isCross D p),
            MvPolynomial.X (Sum.inr p.1)) := by
  have hπ : IsDominant (longestPerm (n - 1)) := isDominant_longestPerm (n - 1)
  have hπn : longestPerm (n - 1) ∈ symmSubgroup n := by
    simpa [Nat.sub_add_cancel hn] using longestPerm_mem_symmSubgroup (n - 1)
  have hwπ : LeftWeakLE w (longestPerm (n - 1)) := by
    rw [leftWeakLE_iff_inversionFinset_subset, inversionFinset_eq_filter_range hw,
      inversionFinset_eq_filter_range hπn]
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
    refine ⟨hij.1, hij.2.1, ?_⟩
    rw [longestPerm_apply_of_le (by omega), longestPerm_apply_of_le (by omega)]
    omega
  rw [paddedSchubert_eq_sum_reducedPipeDreams R hπ hπn hwπ]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [pipeDreamPaddedWeight_def, dominatedPositions_longestPerm hn D, Finset.filter_filter]

end PipeDreamPaddedFormula

section PaperExamples

private lemma ofPermFin_apply {n : ℕ} (f : Fin n → Fin n) (hf : Function.Bijective f)
    (i : ℕ) (hi : i < n) :
    (ofPermFin n (Equiv.ofBijective f hf) : Equiv.Perm ℕ) i = (f ⟨i, hi⟩).val := by
  rw [coe_ofPermFin, dite_eq_left hi]; rfl

/-- Witness for Figure `fig:dominant pos` (`3_padded_schuberts.tex:5-31`): for `n = 7`,
`w = 2156473` (`[1, 0, 4, 5, 3, 6, 2]`), `π = 6453271` (`[5, 3, 4, 2, 1, 6, 0]`), and the figure's
reduced pipe dream `D`, `π` is dominant, `w ≤_L π`, `D ∈ reducedPipeDreams 7 w`, and
`dominatedPositions D π` satisfies (D.1)–(D.2) with row counts `[5, 3, 3, 2, 1, 1, 0]`. -/
theorem fig_dominantPos_witness :
    let wFn : Fin 7 → Fin 7 := ![1, 0, 4, 5, 3, 6, 2]
    let πFn : Fin 7 → Fin 7 := ![5, 3, 4, 2, 1, 6, 0]
    have hwBij : Function.Bijective wFn := by decide
    have hπBij : Function.Bijective πFn := by decide
    let w := ofPermFin 7 (Equiv.ofBijective wFn hwBij)
    let π := ofPermFin 7 (Equiv.ofBijective πFn hπBij)
    let D : PipeDream 7 := {
      crossings := {(0, 0), (0, 2), (0, 3), (2, 1), (3, 0), (3, 1), (4, 1)}
      mem_upper := by decide
    }
    IsDominant π ∧ LeftWeakLE w π ∧ D ∈ reducedPipeDreams 7 w ∧
      (∀ i : Fin 7, ((dominatedPositions D π).filter fun p ↦ p.1 = i.val).card =
        (![5, 3, 3, 2, 1, 1, 0] : Fin 7 → ℕ) i) ∧
      crossCoords D ⊆ dominatedPositions D π := by
  intro wFn πFn hwBij hπBij w π D
  have hπn : π ∈ symmSubgroup 7 := ofPermFin_mem_symmSubgroup 7 (Equiv.ofBijective πFn hπBij)
  have hwn : w ∈ symmSubgroup 7 := ofPermFin_mem_symmSubgroup 7 (Equiv.ofBijective wFn hwBij)
  have hπdom : IsDominant π := by
    rw [isDominant_iff_avoids132, avoids132_def]
    intro a b c hab hbc hpat
    by_cases hcn : c < 7
    · rw [ofPermFin_apply πFn hπBij a (by omega), ofPermFin_apply πFn hπBij b (by omega),
        ofPermFin_apply πFn hπBij c hcn] at hpat
      have h132 : ∀ a' b' c' : Fin 7, a' < b' → b' < c' →
          ¬ (πFn a' < πFn c' ∧ πFn c' < πFn b') := by
        dsimp only [πFn]; decide
      exact h132 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hcn⟩ hab hbc hpat
    · have hc_fix := hπn c (not_lt.mp hcn)
      rw [hc_fix] at hpat
      by_cases hbn : b < 7
      · have hb_lt := apply_lt_of_mem_symmSubgroup hπn hbn; omega
      · rw [hπn b (not_lt.mp hbn)] at hpat; omega
  have hwπ : LeftWeakLE w π := by
    rw [leftWeakLE_iff_inversionFinset_subset, inversionFinset_eq_filter_range hwn,
      inversionFinset_eq_filter_range hπn]
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    rcases hab with ⟨⟨ha, hb⟩, hlt, hgt⟩
    rw [ofPermFin_apply wFn hwBij a ha, ofPermFin_apply wFn hwBij b hb] at hgt
    refine ⟨⟨ha, hb⟩, hlt, ?_⟩
    rw [ofPermFin_apply πFn hπBij a ha, ofPermFin_apply πFn hπBij b hb]
    have hinv_cmp : ∀ a' b' : Fin 7, a' < b' → wFn b' < wFn a' → πFn b' < πFn a' := by
      dsimp only [wFn, πFn]; decide
    exact hinv_cmp ⟨a, ha⟩ ⟨b, hb⟩ hlt hgt
  have hD_w : D.wirePerm = w := by
    have hreading : D.readingWord = [3, 2, 0, 3, 4, 3, 5] := by decide
    have hprod : wordProd [3, 2, 0, 3, 4, 3, 5] = w := by
      ext i
      by_cases hi : i < 7
      · rw [ofPermFin_apply wFn hwBij i hi]
        have hstep : ∀ x : Fin 7,
            (wordProd [3, 2, 0, 3, 4, 3, 5] : Equiv.Perm ℕ) x.val = (wFn x).val := by
          simp only [wordProd_cons, wordProd_nil, Subgroup.coe_mul, Equiv.Perm.coe_mul,
            Function.comp_apply, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq,
            coe_simpleReflection]
          dsimp only [wFn]; decide
        exact hstep ⟨i, hi⟩
      · have hmem : wordProd [3, 2, 0, 3, 4, 3, 5] ∈ symmSubgroup 7 :=
          wordProd_mem_symmSubgroup fun r hr ↦ by simp only [List.mem_cons] at hr; rcases hr with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | cases h
        rw [hmem i (not_lt.mp hi), hwn i (not_lt.mp hi)]
    rw [D.wirePerm_eq_wordProd_readingWord, hreading, hprod]
  have hlen_w : coxeterLength w = 7 := by
    rw [coxeterLength_def, inversionFinset_eq_filter_range hwn]
    have heq : ((Finset.range 7 ×ˢ Finset.range 7).filter fun p ↦
        p.1 < p.2 ∧ (w : Equiv.Perm ℕ) p.2 < (w : Equiv.Perm ℕ) p.1).card =
        ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun p ↦
          p.1 < p.2 ∧ wFn p.2 < wFn p.1).card := by
      refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_range.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)⟩,
          ⟨p.2, (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)⟩))
        (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2))
        (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
          true_and] at hp ⊢
        rcases hp with ⟨⟨h1, h2⟩, hlt, hgt⟩
        rw [ofPermFin_apply wFn hwBij _ h1, ofPermFin_apply wFn hwBij _ h2] at hgt
        exact ⟨hlt, hgt⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.1.val, q.2.val), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        rw [ofPermFin_apply wFn hwBij q.1.val q.1.isLt,
          ofPermFin_apply wFn hwBij q.2.val q.2.isLt]
        exact ⟨⟨q.1.isLt, q.2.isLt⟩, hq⟩
    rw [heq]
    decide
  have hred : D.IsReduced := by
    rw [D.isReduced_iff_card_eq_coxeterLength, hD_w, hlen_w]
    decide
  have hcode : ∀ i : Fin 7, lehmerCode π i.val = (![5, 3, 3, 2, 1, 1, 0] : Fin 7 → ℕ) i := by
    intro i
    rw [lehmerCode_apply_eq_card_Ioo hπn i.val]
    have hcard : ((Finset.Ioo i.val 7).filter fun j ↦
        (π : Equiv.Perm ℕ) j < (π : Equiv.Perm ℕ) i.val).card =
        ((Finset.univ : Finset (Fin 7)).filter fun j ↦ i < j ∧ πFn j < πFn i).card := by
      refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1).2⟩)
        (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_univ, true_and] at hj ⊢
        have hj7 : j < 7 := hj.1.2
        have h1 := ofPermFin_apply πFn hπBij j hj7
        have h2 := ofPermFin_apply πFn hπBij i.val i.isLt
        refine ⟨hj.1.1, ?_⟩
        change (πFn ⟨j, hj7⟩).val < (πFn i).val
        rw [← h1, ← h2]
        exact hj.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj.1, j.isLt⟩, ?_⟩, rfl⟩
        rw [ofPermFin_apply πFn hπBij _ j.isLt, ofPermFin_apply πFn hπBij _ i.isLt]
        exact hj.2
    rw [hcard]
    revert i; decide
  refine ⟨hπdom, hwπ, mem_reducedPipeDreams_iff.mpr ⟨hred, hD_w⟩, fun i ↦ ?_, ?_⟩
  · rw [card_dominatedPositions_row hπdom hπn, hcode i]
  · exact crossCoords_subset_dominatedPositions hred hπdom hπn (hD_w ▸ hwπ)

/-- Witness for Figure `fig:padded schub` (`3_padded_schuberts.tex:96-153`): for `w = 1432`
(`[0, 3, 2, 1]`) and `π = 3421` (`[2, 3, 1, 0]`), `paddedSchubert ℤ π w` equals the five-term
polynomial `y₀² x₁² x₂ + x₀ y₀ x₁ y₁ x₂ + x₀ y₀ x₁² y₂ + x₀² y₁² x₂ + x₀² x₁ y₁ y₂`. -/
theorem fig_paddedSchub_witness :
    let w : SymmInf := simpleReflection 1 * simpleReflection 2 * simpleReflection 1
    let π : SymmInf := longestPerm 3 * simpleReflection 0
    let x (i : ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℤ := MvPolynomial.X (Sum.inl i)
    let y (i : ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℤ := MvPolynomial.X (Sum.inr i)
    IsDominant π ∧ LeftWeakLE w π ∧
      paddedSchubert ℤ π w =
        y 0 ^ 2 * x 1 ^ 2 * x 2 +
        x 0 * y 0 * x 1 * y 1 * x 2 +
        x 0 * y 0 * x 1 ^ 2 * y 2 +
        x 0 ^ 2 * y 1 ^ 2 * x 2 +
        x 0 ^ 2 * x 1 * y 1 * y 2 := by
  intro w π x y
  have hπ_val : ∀ k : ℕ, (π : Equiv.Perm ℕ) k =
      if k = 0 then 2 else if k = 1 then 3 else if k = 2 then 1 else if k = 3 then 0 else k := by
    intro k
    dsimp only [π]
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 3 < k by omega) with
      rfl | rfl | rfl | rfl | hk
    · rw [Equiv.swap_apply_left, longestPerm_apply_of_le (by decide)]; rfl
    · rw [Equiv.swap_apply_right, longestPerm_apply_of_le (by decide)]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        longestPerm_apply_of_le (by decide)]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        longestPerm_apply_of_le (by decide)]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), longestPerm_apply_of_gt hk]
      split_ifs <;> omega
  have hw_val : ∀ k : ℕ, (w : Equiv.Perm ℕ) k =
      if k = 0 then 0 else if k = 1 then 3 else if k = 2 then 2 else if k = 3 then 1 else k := by
    intro k
    dsimp only [w]
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 3 < k by omega) with
      rfl | rfl | rfl | rfl | hk <;>
    · simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
  have hπdom : IsDominant π := by
    rw [isDominant_iff_avoids132, avoids132_def]
    intro a b c hab hbc hpat
    rw [hπ_val a, hπ_val b, hπ_val c] at hpat
    split_ifs at hpat <;> omega
  have hw4 : w ∈ symmSubgroup 4 := fun i hi ↦ by rw [hw_val i]; split_ifs <;> omega
  have hπ4 : π ∈ symmSubgroup 4 := fun i hi ↦ by rw [hπ_val i]; split_ifs <;> omega
  have hwπ : LeftWeakLE w π := by
    rw [leftWeakLE_iff_inversionFinset_subset, inversionFinset_eq_filter_range hw4,
      inversionFinset_eq_filter_range hπ4]
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    rw [hw_val a, hw_val b] at hab
    rw [hπ_val a, hπ_val b]
    split_ifs at hab ⊢ <;> omega
  have hπ_code : lehmerCode π = Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 1 := by
    ext i
    have hi : lehmerCode π i = ((Finset.Ioo i 4).filter fun j ↦
        (π : Equiv.Perm ℕ) j < (π : Equiv.Perm ℕ) i).card :=
      lehmerCode_apply_eq_card_Ioo hπ4 i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 3 < i by omega) with
      rfl | rfl | rfl | rfl | hik
    · rw [hi]; simp_rw [hπ_val]
      simp only [↓reduceIte, Order.lt_two_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
        add_zero, OfNat.zero_ne_ofNat]
      decide
    · rw [hi]; simp_rw [hπ_val]
      simp only [one_ne_zero, ↓reduceIte, Finsupp.coe_add, Pi.add_apply, ne_eq, not_false_eq_true,
        Finsupp.single_eq_of_ne, Finsupp.single_eq_same, zero_add, OfNat.one_ne_ofNat, add_zero]
      decide
    · rw [hi]; simp_rw [hπ_val]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Order.lt_one_iff,
        Finsupp.coe_add, Pi.add_apply, ne_eq, not_false_eq_true, Finsupp.single_eq_of_ne,
        add_zero, Finsupp.single_eq_same, zero_add]
      decide
    · rw [hi]; simp_rw [hπ_val]; simp
    · rw [lehmerCode_eq_zero_of_mem_symmSubgroup hπ4 hik]
      simp [show 0 ≠ i by omega, show 1 ≠ i by omega, show 2 ≠ i by omega]
  have hchain :
      let u₁ := longestPerm 3 * simpleReflection 2
      let u₂ := u₁ * simpleReflection 1
      u₂ * simpleReflection 0 = w ∧
      coxeterLength u₁ < coxeterLength (longestPerm 3) ∧
      coxeterLength u₂ < coxeterLength u₁ ∧
      coxeterLength w < coxeterLength u₂ := by
    intro u₁ u₂
    have hw_eq : u₂ * simpleReflection 0 = w := by
      ext k
      simp only [u₂, u₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        coe_simpleReflection, hw_val k]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 3 < k by omega) with
        rfl | rfl | rfl | rfl | hk
      · have harg : (Equiv.swap 2 (2 + 1)) ((Equiv.swap 1 (1 + 1)) ((Equiv.swap 0 (0 + 1)) 0)) =
            3 := by decide
        rw [harg, longestPerm_apply_of_le (by decide)]; rfl
      · have harg : (Equiv.swap 2 (2 + 1)) ((Equiv.swap 1 (1 + 1)) ((Equiv.swap 0 (0 + 1)) 1)) =
            0 := by decide
        rw [harg, longestPerm_apply_of_le (by decide)]; rfl
      · have harg : (Equiv.swap 2 (2 + 1)) ((Equiv.swap 1 (1 + 1)) ((Equiv.swap 0 (0 + 1)) 2)) =
            1 := by decide
        rw [harg, longestPerm_apply_of_le (by decide)]; rfl
      · have harg : (Equiv.swap 2 (2 + 1)) ((Equiv.swap 1 (1 + 1)) ((Equiv.swap 0 (0 + 1)) 3)) =
            2 := by decide
        rw [harg, longestPerm_apply_of_le (by decide)]; rfl
      · have harg : (Equiv.swap 2 (2 + 1)) ((Equiv.swap 1 (1 + 1)) ((Equiv.swap 0 (0 + 1)) k)) =
            k := by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
        rw [harg, longestPerm_apply_of_gt hk]
        split_ifs <;> omega
    have h1 : coxeterLength u₁ < coxeterLength (longestPerm 3) := by
      rw [coxeterLength_mul_simpleReflection_lt_iff, longestPerm_apply_of_le (by decide),
        longestPerm_apply_of_le (by decide)]
      decide
    have h2 : coxeterLength u₂ < coxeterLength u₁ := by
      rw [coxeterLength_mul_simpleReflection_lt_iff]
      have ha1 : (u₁ : Equiv.Perm ℕ) 1 = 2 := by
        simp only [u₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          coe_simpleReflection]
        rw [show (Equiv.swap 2 (2 + 1)) 1 = 1 from by decide, longestPerm_apply_of_le (by decide)]
      have ha2 : (u₁ : Equiv.Perm ℕ) 2 = 0 := by
        simp only [u₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          coe_simpleReflection]
        rw [show (Equiv.swap 2 (2 + 1)) 2 = 3 from by decide, longestPerm_apply_of_le (by decide)]
      rw [ha1, ha2]
      decide
    have h3 : coxeterLength w < coxeterLength u₂ := by
      rw [← hw_eq, coxeterLength_mul_simpleReflection_lt_iff]
      have ha0 : (u₂ : Equiv.Perm ℕ) 0 = 3 := by
        simp only [u₂, u₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          coe_simpleReflection]
        rw [show (Equiv.swap 2 (2 + 1)) ((Equiv.swap 1 (1 + 1)) 0) = 0 from by decide,
          longestPerm_apply_of_le (by decide)]
      have ha1 : (u₂ : Equiv.Perm ℕ) 1 = 0 := by
        simp only [u₂, u₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          coe_simpleReflection]
        rw [show (Equiv.swap 2 (2 + 1)) ((Equiv.swap 1 (1 + 1)) 1) = 3 from by decide,
          longestPerm_apply_of_le (by decide)]
      rw [ha0, ha1]
      decide
    exact ⟨hw_eq, h1, h2, h3⟩
  have hsch_w : schubertPoly ℤ w =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
    have htop : schubertPoly ℤ (longestPerm 3) =
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
      rw [schubertPoly_longestPerm, MvPolynomial.monomial_eq, map_one, one_mul]
      have hcode3 : lehmerCode (longestPerm 3) =
          Finsupp.single 0 3 + Finsupp.single 1 2 + Finsupp.single 2 1 := by
        ext i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 3 < i by omega) with
          rfl | rfl | rfl | rfl | hik
        · rw [lehmerCode_longestPerm_of_le (by decide)]; simp
        · rw [lehmerCode_longestPerm_of_le (by decide)]; simp
        · rw [lehmerCode_longestPerm_of_le (by decide)]; simp
        · rw [lehmerCode_longestPerm_of_le (by decide)]; simp
        · rw [lehmerCode_longestPerm_of_gt hik]; simp [show 0 ≠ i by omega, show 1 ≠ i by omega,
            show 2 ≠ i by omega]
      rw [hcode3, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod_single_index]
    have hstep1 := adjNatDivDiff_schubertPoly (R := ℤ) (longestPerm 3) 2
    rw [ite_eq_left hchain.2.1] at hstep1
    have hstep2 := adjNatDivDiff_schubertPoly (R := ℤ) (longestPerm 3 * simpleReflection 2) 1
    rw [ite_eq_left hchain.2.2.1] at hstep2
    have hstep3 := adjNatDivDiff_schubertPoly (R := ℤ)
      (longestPerm 3 * simpleReflection 2 * simpleReflection 1) 0
    have hchain1 :
        longestPerm 3 * simpleReflection 2 * simpleReflection 1 * simpleReflection 0 = w :=
      hchain.1
    rw [ite_eq_left (hchain1.symm ▸ hchain.2.2.2), hchain1] at hstep3
    have hd1 : schubertPoly ℤ (longestPerm 3 * simpleReflection 2) =
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 := by
      rw [← hstep1, htop, mul_assoc]
      have hcomm : MvPolynomial.rename (Equiv.swap 2 3)
          ((MvPolynomial.X 0 ^ 3 * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) :
            MvPolynomial ℕ ℤ)) =
          MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 := by
        simp [map_mul, map_pow, Equiv.swap_apply_def]; ring
      rw [adjNatDivDiff_eq_iff, hcomm]
      ring
    have hd2 : schubertPoly ℤ (longestPerm 3 * simpleReflection 2 * simpleReflection 1) =
        MvPolynomial.X 0 ^ 3 * (MvPolynomial.X 1 + MvPolynomial.X 2) := by
      rw [← hstep2, hd1]
      have hcomm : MvPolynomial.rename (Equiv.swap 1 2)
          ((MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 : MvPolynomial ℕ ℤ)) =
          MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 ^ 2 := by
        simp [map_mul, map_pow, Equiv.swap_apply_def]
      rw [adjNatDivDiff_eq_iff, hcomm]
      ring
    rw [← hstep3, hd2]
    have hcomm : MvPolynomial.rename (Equiv.swap 0 1)
        ((MvPolynomial.X 0 ^ 3 * (MvPolynomial.X 1 + MvPolynomial.X 2) : MvPolynomial ℕ ℤ)) =
        MvPolynomial.X 1 ^ 3 * (MvPolynomial.X 0 + MvPolynomial.X 2) := by
      simp [map_mul, map_add, map_pow, Equiv.swap_apply_def]
    rw [adjNatDivDiff_eq_iff, hcomm]
    ring
  refine ⟨hπdom, hwπ, ?_⟩
  rw [paddedSchubert_def, hsch_w, padPoly_add, padPoly_add, padPoly_add, padPoly_add]
  have hpad : ∀ (a b c : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 1),
      padPoly ℤ π (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) =
        x 0 ^ a * y 0 ^ (2 - a) * (x 1 ^ b * y 1 ^ (2 - b)) * (x 2 ^ c * y 2 ^ (1 - c)) := by
    intro a b c ha hb hc
    have hm : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c :
        MvPolynomial ℕ ℤ) =
        MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := by
      simp [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial]
    rw [hm, padPoly_monomial, hπ_code]
    have hsub : Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 1 -
        (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) =
        Finsupp.single 0 (2 - a) + Finsupp.single 1 (2 - b) + Finsupp.single 2 (1 - c) := by
      ext i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega) with rfl | rfl | rfl | hi
      · simp
      · simp
      · simp
      · simp [show 0 ≠ i by omega, show 1 ≠ i by omega, show 2 ≠ i by omega]
    rw [hsub, MvPolynomial.monomial_eq, map_one, one_mul]
    simp only [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_embDomain, Function.Embedding.coeFn_mk, Finsupp.prod_single_index, pow_zero]
    dsimp only [x, y]
    ring
  have hp1 := hpad 2 1 0 (by decide) (by decide) (by decide)
  have hp2 := hpad 1 2 0 (by decide) (by decide) (by decide)
  have hp3 := hpad 2 0 1 (by decide) (by decide) (by decide)
  have hp4 := hpad 1 1 1 (by decide) (by decide) (by decide)
  have hp5 := hpad 0 2 1 (by decide) (by decide) (by decide)
  simp only [pow_zero, pow_one, mul_one, one_mul] at hp1 hp2 hp3 hp4 hp5
  rw [hp1, hp2, hp3, hp4, hp5]
  ring

end PaperExamples

end Papers.arxiv_2508_11879
