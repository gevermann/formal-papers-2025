module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Czégel, Boglárka G. -Tóth, "A
   Quantum Constraint Generation Framework for Binary Linear Programs", arXiv:2503.21222,
   https://arxiv.org/abs/2503.21222, DOI: https://doi.org/10.1140/epjqt/s40507-025-00364-z.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21222.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Many-Body Coupling Count Analysis (Appendix D, Proof of Statement 1)

This module formalizes the algebraic coupling-count analysis inside the proof of Appendix D,
Statement 1 (`main.tex:595-601`) of Czégel and G.-Tóth (`arXiv:2503.21222`):

* `aboveDiagNonzeroCount J` (`NZ(J)`): count of nonzero entries strictly above the main diagonal;
* `nz_rph_formula_counterexample`: counterexample showing `NZ(J) = k(k - 1)/2 - δ_k` fails for
  the `n × n` coupling matrix `J = -(1 / 4) M Âᵀ Â` (whose dimension is `n × n`, not `k × k`);
* `nz_rph_not_monotone_general`: counterexample showing `NZ(J^{(i)}) ≤ NZ(J^{(i+1)})` fails for
  general real matrices `A ∈ ℝ^{m × n}` due to off-diagonal cancellation;
* `BLP.aboveDiagNonzeroCount_constraintGram_eq` and
  `BLP.aboveDiagNonzeroCount_constraintGram_add`: exact proof of the paper's `k(k - 1)/2 - δ_k`
  and `k l + l(l - 1)/2 - δ_l - Δ_{kl} ≥ 0` identities for the `m × m` constraint Gram matrix
  `Â Âᵀ`;
* `BLP.aboveDiagNonzeroCount_rph_mono_of_nonneg`: sharp repair proving `NZ(J^{(i)}) ≤ NZ(J^{(i+1)})`
  for every entrywise nonnegative matrix `A ≥ 0` (covering all Weighted Exact Cover instances) and
  every `M ≠ 0`.
-/

public section

namespace Papers.arxiv_2503_21222

open Matrix Finset

/-- Number `NZ(J)` of nonzero entries strictly above the main diagonal of an `n × n` matrix
(`main.tex:595`). -/
noncomputable def aboveDiagNonzeroCount {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ J p.1 p.2 ≠ 0)).card

/-- The zero matrix has zero strictly above-diagonal nonzero entries. -/
@[simp] theorem aboveDiagNonzeroCount_zero (n : ℕ) :
    aboveDiagNonzeroCount (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  classical
  simp [aboveDiagNonzeroCount]

/-- Characterization of `aboveDiagNonzeroCount` for a `2 × 2` matrix. -/
theorem aboveDiagNonzeroCount_fin2 (J : Matrix (Fin 2) (Fin 2) ℝ) :
    aboveDiagNonzeroCount J = if J 0 1 ≠ 0 then 1 else 0 := by
  classical
  rw [aboveDiagNonzeroCount]
  by_cases h : J 0 1 ≠ 0
  · have hfilt :
        ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2 ∧ J p.1 p.2 ≠ 0)) =
          {(0, 1)} := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      fin_cases p <;> fin_cases q <;> simp [h]
    rw [hfilt, Finset.card_singleton]
    simp [h]
  · simp only [h, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨p, q⟩ _ ⟨hlt, hne⟩
    fin_cases p <;> fin_cases q
    · exact lt_irrefl _ hlt
    · exact h hne
    · exact absurd hlt (by decide)
    · exact lt_irrefl _ hlt

namespace BLP

variable {m n : ℕ}

/-- Constraint Gram matrix `Â Âᵀ ∈ ℝ^{m × m}` of row inner products among active constraints. -/
def constraintGram (P : BLP m n) (I : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  P.selectA I * (P.selectA I)ᵀ

/-- Number `δ_k` of orthogonal unordered pairs among active constraint rows in `I`
(`main.tex:595`). -/
noncomputable def orthogonalRowPairs (P : BLP m n) (I : Finset (Fin m)) : ℕ := by
  classical
  exact ((I ×ˢ I).filter (fun p ↦ p.1 < p.2 ∧ dotProduct (P.A p.1) (P.A p.2) = 0)).card

/-- Number `Δ_{kl}` of orthogonal row pairs with one row in `I` and one row in `L`
(`main.tex:595`). -/
noncomputable def crossOrthogonalRowPairs (P : BLP m n) (I L : Finset (Fin m)) : ℕ := by
  classical
  exact ((I ×ˢ L).filter (fun p ↦ dotProduct (P.A p.1) (P.A p.2) = 0)).card

/-- Entrywise formula for `constraintGram P I`. -/
theorem constraintGram_apply (P : BLP m n) (I : Finset (Fin m)) (r s : Fin m) :
    P.constraintGram I r s =
      if r ∈ I ∧ s ∈ I then dotProduct (P.A r) (P.A s) else 0 := by
  simp only [constraintGram, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  by_cases hr : r ∈ I <;> by_cases hs : s ∈ I <;> simp [hr, hs]

/-- Helper: number of strictly ordered pairs `(r, s) ∈ I × I` with `r < s` is `|I|(|I| - 1)/2`. -/
private theorem card_strictPairs (I : Finset (Fin m)) :
    ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.1 < p.2)).card =
      I.card * (I.card - 1) / 2 := by
  have h1 : 2 * ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.1 < p.2)).card =
      I.card * (I.card - 1) := by
    have hgt :
        ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.2 < p.1)).card =
          ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        ext <;> simp [Prod.ext_iff] at h <;> tauto
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
    have hunion :
        ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.1 < p.2)) ∪
            ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.2 < p.1)) =
          I.offDiag := by
      ext ⟨r, s⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨hr, hs⟩, hlt⟩ | ⟨⟨hr, hs⟩, hgt'⟩)
        · exact ⟨hr, hs, ne_of_lt hlt⟩
        · exact ⟨hr, hs, ne_of_gt hgt'⟩
      · rintro ⟨hr, hs, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · exact Or.inl ⟨⟨hr, hs⟩, hlt⟩
        · exact Or.inr ⟨⟨hr, hs⟩, hgt'⟩
    have hdisj :
        Disjoint ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.1 < p.2))
          ((I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2 hp2.2
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hgt, Finset.offDiag_card] at hcard
    have hmul : I.card * I.card - I.card = I.card * (I.card - 1) := by
      cases hc : I.card with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
    omega
  omega

/-- Exact count for the constraint Gram matrix `Â Âᵀ`: `NZ(Â Âᵀ) = k(k - 1)/2 - δ_k`
(the identity actually proved in `main.tex:595`). -/
theorem aboveDiagNonzeroCount_constraintGram_eq (P : BLP m n) (I : Finset (Fin m)) :
    aboveDiagNonzeroCount (P.constraintGram I) =
      I.card * (I.card - 1) / 2 - P.orthogonalRowPairs I := by
  classical
  have hpart :
      ((Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p ↦ p.1 < p.2 ∧ P.constraintGram I p.1 p.2 ≠ 0)) =
        ((I ×ˢ I).filter (fun p ↦ p.1 < p.2)).filter
          (fun p ↦ dotProduct (P.A p.1) (P.A p.2) ≠ 0) := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      P.constraintGram_apply]
    by_cases hr : r ∈ I <;> by_cases hs : s ∈ I <;> simp [hr, hs]
  have horth :
      ((I ×ˢ I).filter (fun p ↦ p.1 < p.2 ∧ dotProduct (P.A p.1) (P.A p.2) = 0)) =
        ((I ×ˢ I).filter (fun p ↦ p.1 < p.2)).filter
          (fun p ↦ dotProduct (P.A p.1) (P.A p.2) = 0) := by
    ext p
    simp [and_assoc]
  rw [aboveDiagNonzeroCount, orthogonalRowPairs, hpart, horth]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (I ×ˢ I).filter (fun p : Fin m × Fin m ↦ p.1 < p.2))
    (p := fun p ↦ dotProduct (P.A p.1) (P.A p.2) = 0)
  rw [card_strictPairs] at hsum
  change #((I ×ˢ I).filter (fun p ↦ p.1 < p.2) |>.filter
      (fun p ↦ dotProduct (P.A p.1) (P.A p.2) = 0)) +
    #((I ×ˢ I).filter (fun p ↦ p.1 < p.2) |>.filter
      (fun p ↦ dotProduct (P.A p.1) (P.A p.2) ≠ 0)) =
    I.card * (I.card - 1) / 2 at hsum
  omega

/-- Exact incremental formula for the constraint Gram matrix (`main.tex:596-599`): adding `l`
disjoint constraint rows decomposes `δ_{k+l} = δ_k + δ_l + Δ_{kl}` and yields
`NZ(Â^{(i)} (Â^{(i)})ᵀ) ≤ NZ(Â^{(i+1)} (Â^{(i+1)})ᵀ)`. -/
theorem aboveDiagNonzeroCount_constraintGram_add (P : BLP m n) {I L : Finset (Fin m)}
    (hdisj : Disjoint I L) :
    P.orthogonalRowPairs (I ∪ L) =
        P.orthogonalRowPairs I + P.orthogonalRowPairs L + P.crossOrthogonalRowPairs I L ∧
      aboveDiagNonzeroCount (P.constraintGram I) ≤
        aboveDiagNonzeroCount (P.constraintGram (I ∪ L)) := by
  classical
  have horth :
      P.orthogonalRowPairs (I ∪ L) =
        P.orthogonalRowPairs I + P.orthogonalRowPairs L + P.crossOrthogonalRowPairs I L := by
    set S_II := (I ×ˢ I).filter (fun p ↦ p.1 < p.2 ∧ dotProduct (P.A p.1) (P.A p.2) = 0)
    set S_LL := (L ×ˢ L).filter (fun p ↦ p.1 < p.2 ∧ dotProduct (P.A p.1) (P.A p.2) = 0)
    set S_IL := (I ×ˢ L).filter (fun p ↦ p.1 < p.2 ∧ dotProduct (P.A p.1) (P.A p.2) = 0)
    set S_LI := (L ×ˢ I).filter (fun p ↦ p.1 < p.2 ∧ dotProduct (P.A p.1) (P.A p.2) = 0)
    have hsplit :
        ((I ∪ L) ×ˢ (I ∪ L)).filter (fun p ↦ p.1 < p.2 ∧ dotProduct (P.A p.1) (P.A p.2) = 0) =
          (S_II ∪ S_LL) ∪ (S_IL ∪ S_LI) := by
      ext ⟨r, s⟩
      simp only [S_II, S_LL, S_IL, S_LI, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product]
      tauto
    have hnot_both : ∀ x, x ∈ I → x ∈ L → False := fun x hxI hxL ↦
      Finset.disjoint_left.mp hdisj hxI hxL
    have hd1 : Disjoint S_II S_LL := by
      rw [Finset.disjoint_left]
      rintro ⟨r, s⟩ h1 h2
      simp only [S_II, S_LL, Finset.mem_filter, Finset.mem_product] at h1 h2
      exact hnot_both r h1.1.1 h2.1.1
    have hd2 : Disjoint S_IL S_LI := by
      rw [Finset.disjoint_left]
      rintro ⟨r, s⟩ h1 h2
      simp only [S_IL, S_LI, Finset.mem_filter, Finset.mem_product] at h1 h2
      exact hnot_both r h1.1.1 h2.1.1
    have hd3 : Disjoint (S_II ∪ S_LL) (S_IL ∪ S_LI) := by
      rw [Finset.disjoint_left]
      rintro ⟨r, s⟩ h1 h2
      simp only [S_II, S_LL, S_IL, S_LI, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product] at h1 h2
      rcases h1 with (⟨⟨hr, hs⟩, _⟩ | ⟨⟨hr, hs⟩, _⟩) <;>
        rcases h2 with (⟨⟨hr', hs'⟩, _⟩ | ⟨⟨hr', hs'⟩, _⟩)
      · exact hnot_both s hs hs'
      · exact hnot_both r hr hr'
      · exact hnot_both r hr' hr
      · exact hnot_both s hs' hs
    have hcross : S_IL.card + S_LI.card = P.crossOrthogonalRowPairs I L := by
      have hLI_eq :
          S_LI.card =
            ((I ×ˢ L).filter (fun p ↦ p.2 < p.1 ∧ dotProduct (P.A p.1) (P.A p.2) = 0)).card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
        · rintro ⟨r, s⟩ hp
          simp only [S_LI, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [dotProduct_comm]; exact hp.2.2⟩
        · intro p₁ _ p₂ _ h
          ext <;> simp [Prod.ext_iff] at h <;> tauto
        · rintro ⟨r, s⟩ hq
          simp only [Finset.mem_filter, Finset.mem_product] at hq
          refine ⟨(s, r), ?_, rfl⟩
          simp only [S_LI, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, by rw [dotProduct_comm]; exact hq.2.2⟩
      rw [hLI_eq, ← Finset.card_union_of_disjoint]
      · congr 1
        ext ⟨r, s⟩
        simp only [S_IL, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨hmem, _, hdot⟩ | ⟨hmem, _, hdot⟩) <;> exact ⟨hmem, hdot⟩
        · rintro ⟨⟨hr, hs⟩, hdot⟩
          have hne : r ≠ s := fun heq ↦ hnot_both r hr (heq ▸ hs)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨hr, hs⟩, hlt, hdot⟩
          · exact Or.inr ⟨⟨hr, hs⟩, hgt, hdot⟩
      · rw [Finset.disjoint_left]
        rintro ⟨r, s⟩ h1 h2
        simp only [S_IL, Finset.mem_filter] at h1 h2
        exact lt_asymm h1.2.1 h2.2.1
    rw [orthogonalRowPairs, hsplit, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hcross]
    rfl
  refine ⟨horth, ?_⟩
  rw [aboveDiagNonzeroCount, aboveDiagNonzeroCount]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.constraintGram_apply] at hp ⊢
  rcases hp with ⟨hlt, hne⟩
  have hmem : p.1 ∈ I ∧ p.2 ∈ I := by
    by_contra h
    simp [h] at hne
  have hmem' : p.1 ∈ I ∪ L ∧ p.2 ∈ I ∪ L :=
    ⟨Finset.mem_union_left L hmem.1, Finset.mem_union_left L hmem.2⟩
  refine ⟨hlt, ?_⟩
  simp only [hmem, and_self, ite_true] at hne
  simp only [hmem', and_self, ite_true]
  exact hne

/-- Entrywise formula for the coupling matrix `J` of `(RPH)`. -/
theorem toRPH_J_apply (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) (p q : Fin n) :
    (P.toRPH M I).J p q = (-(1 / 4 : ℝ) * M) * ∑ r ∈ I, P.A r p * P.A r q := by
  rw [toRPH_J, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [Matrix.transpose_apply, hr]
  · intro r _ hr
    simp [Matrix.transpose_apply, hr]

/-- **Sharp repair of coupling monotonicity (`main.tex:595-601`)**: for any entrywise nonnegative
matrix `A` (including all Weighted Exact Cover instances `A ∈ {0, 1}^{m × n}`) and any `M ≠ 0`,
adding constraints monotonically increases `NZ(J^{(i)})`. -/
theorem aboveDiagNonzeroCount_rph_mono_of_nonneg (P : BLP m n)
    (hA : ∀ r i, 0 ≤ P.A r i) {M : ℝ} (hM : M ≠ 0) {I I' : Finset (Fin m)} (hI : I ⊆ I') :
    aboveDiagNonzeroCount (P.toRPH M I).J ≤ aboveDiagNonzeroCount (P.toRPH M I').J := by
  classical
  rw [aboveDiagNonzeroCount, aboveDiagNonzeroCount]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.toRPH_J_apply] at hp ⊢
  rcases hp with ⟨hlt, hne⟩
  refine ⟨hlt, ?_⟩
  have hcoeff : (-(1 / 4 : ℝ) * M) ≠ 0 := by
    intro h0
    apply hM
    linarith
  have hsum_ne : ∑ r ∈ I, P.A r p.1 * P.A r p.2 ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
  have hsum_nonneg : 0 ≤ ∑ r ∈ I, P.A r p.1 * P.A r p.2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA r p.1) (hA r p.2)
  have hsum_pos : 0 < ∑ r ∈ I, P.A r p.1 * P.A r p.2 :=
    lt_of_le_of_ne hsum_nonneg (Ne.symm hsum_ne)
  have hsum_le : ∑ r ∈ I, P.A r p.1 * P.A r p.2 ≤ ∑ r ∈ I', P.A r p.1 * P.A r p.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hI fun r _ _ ↦ mul_nonneg (hA r p.1) (hA r p.2)
  exact mul_ne_zero hcoeff (ne_of_gt (lt_of_lt_of_le hsum_pos hsum_le))

end BLP

/-- **Counterexample to the coupling-count formula `NZ(J) = k(k - 1)/2 - δ_k`** (`main.tex:595`):
for `m = 1, n = 3`, `A = [[1, 1, 1]]`, `I = {0}` (`k = 1` active row), `M = 1`, we have
`k(k - 1)/2 = 0` while `NZ(J) = 3 ≠ 0`. -/
theorem nz_rph_formula_counterexample :
    ∃ (P : BLP 1 3) (I : Finset (Fin 1)),
      I.card = 1 ∧
      I.card * (I.card - 1) / 2 - P.orthogonalRowPairs I = 0 ∧
      aboveDiagNonzeroCount (P.toRPH 1 I).J = 3 := by
  let P : BLP 1 3 := ⟨fun _ ↦ 0, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  refine ⟨P, Finset.univ, by simp, by simp, ?_⟩
  classical
  rw [aboveDiagNonzeroCount]
  have hfilt :
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
          (fun p ↦ p.1 < p.2 ∧ (P.toRPH 1 Finset.univ).J p.1 p.2 ≠ 0)) =
        {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, P.toRPH_J_apply]
    fin_cases p <;> fin_cases q <;> simp [P]
  rw [hfilt]
  decide

/-- **Counterexample to general coupling monotonicity `NZ(J^{(i)}) ≤ NZ(J^{(i+1)})`**
(`main.tex:595-601`): for `m = 2, n = 2`, `A = [[1, 1], [1, -1]]`, `M = 1`, `I₁ = {0} ⊂ I₂`,
adding the second row cancels the off-diagonal coupling so `NZ(J^{(1)}) = 1 > 0 = NZ(J^{(2)})`. -/
theorem nz_rph_not_monotone_general :
    ∃ (P : BLP 2 2) (I₁ I₂ : Finset (Fin 2)),
      I₁ ⊂ I₂ ∧
      aboveDiagNonzeroCount (P.toRPH 1 I₁).J = 1 ∧
      aboveDiagNonzeroCount (P.toRPH 1 I₂).J = 0 ∧
      aboveDiagNonzeroCount (P.toRPH 1 I₂).J < aboveDiagNonzeroCount (P.toRPH 1 I₁).J := by
  let P : BLP 2 2 :=
    ⟨fun _ ↦ 0, Matrix.of fun r c ↦ if r = 1 ∧ c = 1 then (-1 : ℝ) else 1, fun _ ↦ 0⟩
  let I₁ : Finset (Fin 2) := {0}
  let I₂ : Finset (Fin 2) := Finset.univ
  have hsub : I₁ ⊂ I₂ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ I₁, ?_⟩
    intro h
    have : (1 : Fin 2) ∈ I₁ := h ▸ Finset.mem_univ (1 : Fin 2)
    simp [I₁] at this
  have h1 : aboveDiagNonzeroCount (P.toRPH 1 I₁).J = 1 := by
    classical
    rw [aboveDiagNonzeroCount]
    have hfilt :
        ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
            (fun p ↦ p.1 < p.2 ∧ (P.toRPH 1 I₁).J p.1 p.2 ≠ 0)) = {(0, 1)} := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, P.toRPH_J_apply, I₁]
      fin_cases p <;> fin_cases q <;> simp [P]
    rw [hfilt, Finset.card_singleton]
  have h2 : aboveDiagNonzeroCount (P.toRPH 1 I₂).J = 0 := by
    classical
    rw [aboveDiagNonzeroCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨p, q⟩ _ ⟨hlt, hne⟩
    rw [P.toRPH_J_apply] at hne
    fin_cases p <;> fin_cases q
    · exact lt_irrefl _ hlt
    · simp [P, I₂, Fin.sum_univ_two] at hne
    · exact absurd hlt (by decide)
    · exact lt_irrefl _ hlt
  exact ⟨P, I₁, I₂, hsub, h1, h2, by omega⟩

end Papers.arxiv_2503_21222
