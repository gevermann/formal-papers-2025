module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.ColoredPerm

/-!
# Maximum-Value Deletion Decomposition, $q$-Generating Identities, and Extremal Elements

This module formalizes the remaining parts of Section 1 and the deletion decomposition of
Section 3.1 of Ahmia, Ramírez, and Villamizar (`arXiv:2505.01550`): deletion/insertion of the
largest value `Fin.last n` (`extractMaxEquiv`, `maxPosFiber`, `coloredInv_insertMax`), the
$q$-generating identity `sum_pow_coloredInv` (`\eqref{qidentity1}`), the colored Mahonian
generating functions (`sum_coloredMahonian_mul_pow`, `\eqref{gfcolr}`), maximum-inversion
elements (`stdMaxPerm` for $c \ge 2$ and `Fin.revPerm` for $c = 1$), and `\I_3(4, 2)`.

## Main declarations

* `Papers.arxiv_2505_01550.ColoredPerm.extractMaxEquiv`, `maxPosFiber`, `card_maxPosFiber`,
  `disjiUnion_maxPosFiber`, `coloredInv_insertMax`: maximum-value deletion decomposition.
* `Papers.arxiv_2505_01550.ColoredPerm.sum_pow_coloredInv`, `coloredInv_le`,
  `sum_coloredMahonian_mul_pow`, `one_sub_pow_mul_sum_coloredMahonian_mul_pow`,
  `sum_coloredMahonian_mul_pow_eq_prod_div`, `totalColoredInv_eq_sum_mul`: $q$-generating
  identities and sharp upper bound.
* `Papers.arxiv_2505_01550.ColoredPerm.stdMaxPerm`, `coloredInv_stdMaxPerm_of_two_le`,
  `eq_stdMaxPerm_of_coloredInv_eq`, `coloredInv_revPerm_one`, `eq_revPerm_of_coloredInv_eq_one`,
  `stdMaxPerm_one_coloredInv_lt`, `stdMaxPerm_one_two_counterexample`: extremal analysis.
* `Papers.arxiv_2505_01550.ColoredPerm.coloredMahonian_three_four_two`,
  `coloredInvFinset_three_four_two`: Section 1 example $\mathcal{I}_3(4, 2)$.

## Source correspondence

Sections 1 and 3.1 of `main.tex` (`arXiv:2505.01550`):
* Lines 174–200 (`\sigma_{\max}`, `\eqref{qidentity1}`, `\I_3(4,2)`, `\eqref{gfcolr}`, `I_{c,n}`):
  `stdMaxPerm`, `coloredInv_le`, `sum_pow_coloredInv`, `sum_coloredMahonian_mul_pow`,
  `one_sub_pow_mul_sum_coloredMahonian_mul_pow`, `sum_coloredMahonian_mul_pow_eq_prod_div`,
  `totalColoredInv_eq_sum_mul`, `coloredMahonian_three_four_two`, `coloredInvFinset_three_four_two`.
* Lines 396–425 (`C_{c,j}`, `\eqref{cje}`, `\eqref{rc}`): `maxPos`, `maxCol`, `extractMax`,
  `insertMax`, `extractMaxEquiv`, `maxPosFiber`, `card_maxPosFiber`, `disjiUnion_maxPosFiber`,
  `coloredInv_insertMax`.

## Formalization Notes

1. **Maximum colored-inversion element for `c = 1` (line 174):** $\sigma_{\max} =
   1^{[c-1]}\cdots n^{[c-1]}$ maximizes $\mathrm{inv}_c$ only for $2 \le c$
   (`coloredInv_stdMaxPerm_of_two_le`, `eq_stdMaxPerm_of_coloredInv_eq`). For $c = 1, n \ge 2$,
   $\sigma_{\max} = \mathrm{id}$ gives $0 < \binom{n}{2}$ (`stdMaxPerm_one_coloredInv_lt`,
   `stdMaxPerm_one_two_counterexample`), while `Fin.revPerm` is the unique maximizer
   (`coloredInv_revPerm_one`, `eq_revPerm_of_coloredInv_eq_one`).
2. **Fiber cardinality $|C_{c,j}|$ (line 396):** Line 396 prints $|C_{c,j}| = c^{n-1}(n-1)!$
   for $C_{c,j} = \{\sigma \in G_{c,n} : \sigma(j) = n^{[r]}\}$ (with $r$ unfixed), omitting a
   factor $c$; the true cardinality is $c^n (n-1)!$ (`card_maxPosFiber` gives $c^{n+1} n!$ on
   `Fin (n + 1)`), matching $\biguplus_j C_{c,j} = G_{c,n}$ (`disjiUnion_maxPosFiber`).
-/

public section

namespace Papers.arxiv_2505_01550

namespace ColoredPerm

section DeletionAndQIdentities

variable {c n : ℕ}

/-- Position of the maximum value `Fin.last n` in `σ : ColoredPerm c (n + 1)`. -/
def maxPos (σ : ColoredPerm c (n + 1)) : Fin (n + 1) := σ.perm.symm (Fin.last n)

/-- Color of the maximum value `Fin.last n` in `σ : ColoredPerm c (n + 1)`. -/
def maxCol (σ : ColoredPerm c (n + 1)) : Fin c := σ.col σ.maxPos

/-- Colored permutation of size `n` obtained by deleting `Fin.last n` from `σ`. -/
def extractMax (σ : ColoredPerm c (n + 1)) : ColoredPerm c n where
  perm := (permInsertMaxEquiv n σ.perm).2
  col j := σ.col (σ.maxPos.succAbove j)

/-- Colored permutation of size `n + 1` obtained by inserting `Fin.last n` with color `r` at
position `p` into `τ : ColoredPerm c n`. -/
def insertMax (p : Fin (n + 1)) (r : Fin c) (τ : ColoredPerm c n) : ColoredPerm c (n + 1) where
  perm := permInsertMax p τ.perm
  col := p.insertNth r τ.col

theorem maxPos_def (σ : ColoredPerm c (n + 1)) : σ.maxPos = σ.perm.symm (Fin.last n) := by rfl
theorem maxCol_def (σ : ColoredPerm c (n + 1)) : σ.maxCol = σ.col σ.maxPos := by rfl

theorem extractMax_perm (σ : ColoredPerm c (n + 1)) :
    σ.extractMax.perm = (permInsertMaxEquiv n σ.perm).2 := by rfl

theorem extractMax_col (σ : ColoredPerm c (n + 1)) (j : Fin n) :
    σ.extractMax.col j = σ.col (σ.maxPos.succAbove j) := by rfl

@[simp, grind =] theorem insertMax_perm (p : Fin (n + 1)) (r : Fin c) (τ : ColoredPerm c n) :
    (insertMax p r τ).perm = permInsertMax p τ.perm := by rfl

@[simp, grind =] theorem insertMax_col (p : Fin (n + 1)) (r : Fin c) (τ : ColoredPerm c n) :
    (insertMax p r τ).col = p.insertNth r τ.col := by rfl

@[simp, grind =] theorem maxPos_insertMax (p : Fin (n + 1)) (r : Fin c) (τ : ColoredPerm c n) :
    (insertMax p r τ).maxPos = p := permInsertMax_symm_last p τ.perm

@[simp, grind =] theorem maxCol_insertMax (p : Fin (n + 1)) (r : Fin c) (τ : ColoredPerm c n) :
    (insertMax p r τ).maxCol = r := by
  rw [maxCol, maxPos_insertMax]; exact Fin.insertNth_apply_same (α := fun _ ↦ Fin c) p r τ.col

@[simp, grind =] theorem extractMax_insertMax (p : Fin (n + 1)) (r : Fin c)
    (τ : ColoredPerm c n) : (insertMax p r τ).extractMax = τ := by
  refine ColoredPerm.ext ?_ (funext fun j ↦ ?_)
  · rw [extractMax_perm, insertMax_perm, ← permInsertMaxEquiv_symm_apply]
    exact congrArg Prod.snd ((permInsertMaxEquiv n).apply_symm_apply (p, τ.perm))
  · rw [extractMax, maxPos_insertMax]
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin c) p r τ.col j

/-- Deletion bijection `ColoredPerm c (n + 1) ≃ Fin (n + 1) × Fin c × ColoredPerm c n`. -/
def extractMaxEquiv (c n : ℕ) :
    ColoredPerm c (n + 1) ≃ Fin (n + 1) × Fin c × ColoredPerm c n where
  toFun σ := (σ.maxPos, σ.maxCol, σ.extractMax)
  invFun x := insertMax x.1 x.2.1 x.2.2
  left_inv σ := by
    have hp := (permInsertMaxEquiv n).symm_apply_apply σ.perm
    rw [permInsertMaxEquiv_symm_apply, permInsertMaxEquiv_apply_fst] at hp
    refine ColoredPerm.ext hp (funext fun i ↦ ?_)
    induction i using Fin.succAboveCases σ.maxPos with
    | x => simp [insertMax, maxCol]
    | p j => simp [insertMax, extractMax]
  right_inv x := by rcases x with ⟨p, r, τ⟩; simp

@[simp, grind =] theorem extractMaxEquiv_apply (σ : ColoredPerm c (n + 1)) :
    extractMaxEquiv c n σ = (σ.maxPos, σ.maxCol, σ.extractMax) := by rfl

@[simp, grind =] theorem extractMaxEquiv_symm_apply
    (x : Fin (n + 1) × Fin c × ColoredPerm c n) :
    (extractMaxEquiv c n).symm x = insertMax x.1 x.2.1 x.2.2 := by rfl

/-- The fiber $C_{c,p}$ of colored permutations in $G_{c,n+1}$ with `Fin.last n` at `p`. -/
def maxPosFiber (c n : ℕ) (p : Fin (n + 1)) : Finset (ColoredPerm c (n + 1)) :=
  Finset.univ.filter fun σ : ColoredPerm c (n + 1) ↦ σ.maxPos = p

theorem maxPosFiber_def (c n : ℕ) (p : Fin (n + 1)) :
    maxPosFiber c n p = Finset.univ.filter fun σ : ColoredPerm c (n + 1) ↦ σ.maxPos = p := by rfl

@[simp, grind =] theorem mem_maxPosFiber_iff (c n : ℕ) (p : Fin (n + 1))
    (σ : ColoredPerm c (n + 1)) : σ ∈ maxPosFiber c n p ↔ σ.maxPos = p := by
  simp [maxPosFiber_def]

lemma pairwiseDisjoint_maxPosFiber (c n : ℕ) :
    ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
      (maxPosFiber c n) := by
  intro p _ q _ hpq; rw [Function.onFun, Finset.disjoint_left]
  intro σ hp hq; rw [mem_maxPosFiber_iff] at hp hq; exact hpq (hp.symm.trans hq)

/-- Exact cardinality of the fiber $C_{c,p}$ on `Fin (n + 1)`: $|C_{c,p}| = c^{n+1} n!$. -/
theorem card_maxPosFiber (c n : ℕ) (p : Fin (n + 1)) :
    (maxPosFiber c n p).card = c ^ (n + 1) * n.factorial := by
  have hbij : (maxPosFiber c n p).card = Fintype.card (Fin c × ColoredPerm c n) := by
    refine Finset.card_bij (fun σ _ ↦ (σ.maxCol, σ.extractMax)) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_
    · intro σ₁ h₁ σ₂ h₂ heq
      have hp1 : σ₁.maxPos = p := (mem_maxPosFiber_iff c n p σ₁).mp h₁
      have hp2 : σ₂.maxPos = p := (mem_maxPosFiber_iff c n p σ₂).mp h₂
      exact (extractMaxEquiv c n).injective
        (by simp [hp1, hp2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2])
    · rintro ⟨r, τ⟩ _
      exact ⟨insertMax p r τ, (mem_maxPosFiber_iff c n p _).mpr (maxPos_insertMax p r τ), by simp⟩
  rw [hbij, Fintype.card_prod, Fintype.card_fin, card_eq, pow_succ', mul_assoc]

/-- Disjoint union decomposition $G_{c, n+1} = \biguplus_p C_{c,p}$. -/
theorem disjiUnion_maxPosFiber (c n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).disjiUnion (maxPosFiber c n)
      (pairwiseDisjoint_maxPosFiber c n) = Finset.univ := by ext σ; simp

/-- Deletion recurrence for `coloredInv` under inserting `Fin.last n` with color `r` at `p`. -/
theorem coloredInv_insertMax (p : Fin (n + 1)) (r : Fin c) (τ : ColoredPerm c n) :
    (insertMax p r τ).coloredInv =
      if r.val = 0 then τ.coloredInv + (n - p.val)
      else τ.coloredInv + (n - p.val) + c * p.val + r.val := by
  have hperm := invCount_permInsertMax p τ.perm
  have hcol : (insertMax p r τ).colorSum = r.val + τ.colorSum := by
    rw [colorSum_def, colorSum_def, Fin.sum_univ_succAbove _ p]; simp [insertMax]
  have hcard : ∀ {m : ℕ} (σ : ColoredPerm c m),
      (Finset.univ.filter fun q : Fin m × Fin m ↦
        q.1 < q.2 ∧ σ.perm q.1 < σ.perm q.2 ∧ (σ.col q.2).val ≠ 0).card =
      ∑ x : Fin m, ∑ y : Fin m,
        if x < y ∧ σ.perm x < σ.perm y ∧ (σ.col y).val ≠ 0 then 1 else 0 := fun σ ↦ by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hrest : (Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) ↦
      q.1 < q.2 ∧ (insertMax p r τ).perm q.1 < (insertMax p r τ).perm q.2 ∧
        ((insertMax p r τ).col q.2).val ≠ 0).card =
      (Finset.univ.filter fun q : Fin n × Fin n ↦
        q.1 < q.2 ∧ τ.perm q.1 < τ.perm q.2 ∧ (τ.col q.2).val ≠ 0).card +
        (if r.val = 0 then 0 else p.val) := by
    rw [hcard (insertMax p r τ), hcard τ, Fin.sum_univ_succAbove _ p]
    simp_rw [Fin.sum_univ_succAbove _ p]
    have hfirst : (if p < p ∧ (insertMax p r τ).perm p < (insertMax p r τ).perm p ∧
          ((insertMax p r τ).col p).val ≠ 0 then 1 else 0) + ∑ j : Fin n,
        (if p < p.succAbove j ∧ (insertMax p r τ).perm p < (insertMax p r τ).perm (p.succAbove j) ∧
          ((insertMax p r τ).col (p.succAbove j)).val ≠ 0 then 1 else 0) = 0 := by
      simp [insertMax, not_lt_of_ge (Fin.le_last _)]
    have hsplit : ∑ i : Fin n, ((if p.succAbove i < p ∧
          (insertMax p r τ).perm (p.succAbove i) < (insertMax p r τ).perm p ∧
          ((insertMax p r τ).col p).val ≠ 0 then 1 else 0) + ∑ j : Fin n,
          (if p.succAbove i < p.succAbove j ∧
            (insertMax p r τ).perm (p.succAbove i) < (insertMax p r τ).perm (p.succAbove j) ∧
            ((insertMax p r τ).col (p.succAbove j)).val ≠ 0 then 1 else 0)) =
        (∑ i : Fin n, if p.succAbove i < p ∧ r.val ≠ 0 then 1 else 0) +
          ∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ τ.perm i < τ.perm j ∧ (τ.col j).val ≠ 0 then 1 else 0 := by
      rw [Finset.sum_add_distrib]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [insertMax, Fin.castSucc_lt_last]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [insertMax, Fin.succAbove_lt_succAbove_iff]
    have hcount : (∑ i : Fin n, if p.succAbove i < p ∧ r.val ≠ 0 then 1 else 0) =
        if r.val = 0 then 0 else p.val := by
      by_cases hr : r.val = 0
      · simp [hr]
      · simp only [hr, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
        have hflt : (Finset.univ.filter fun i : Fin n ↦ p.succAbove i < p ∧ r.val ≠ 0) =
            Finset.univ.filter fun i : Fin n ↦ i.val < p.val := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAbove_lt_iff_castSucc_lt]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr⟩⟩
        rw [hflt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ p.isLt)]
    rw [hfirst, zero_add, hsplit, hcount, add_comm]
  rw [coloredInv_def, coloredInv_def, hrest, insertMax_perm, hperm, hcol]
  by_cases hr : r.val = 0 <;> simp [hr, mul_add] <;> omega

private def insertWeight (c n : ℕ) (p : Fin (n + 1)) (r : Fin c) : ℕ :=
  (n - p.val) + if r.val = 0 then 0 else c * p.val + r.val

private lemma insertWeight_lt (hc : 1 ≤ c) (p : Fin (n + 1)) (r : Fin c) :
    insertWeight c n p r < c * (n + 1) := by
  rw [insertWeight]; have hp : p.val ≤ n := Nat.le_of_lt_succ p.isLt
  split_ifs with hr
  · have : n + 1 ≤ c * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hc; omega
  · have hr' : r.val ≤ c - 1 := Nat.le_pred_of_lt r.isLt
    have hmul : (c - 1) * p.val ≤ (c - 1) * n := Nat.mul_le_mul_left (c - 1) hp
    have hce : c * p.val = (c - 1) * p.val + p.val := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left p.val hc)]
    have hcn : c * (n + 1) = (c - 1) * n + n + c := by
      rw [mul_add, mul_one, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hc)]
    omega

private lemma insertWeight_inj (hc : 1 ≤ c) :
    Function.Injective (fun x : Fin (n + 1) × Fin c ↦ insertWeight c n x.1 x.2) := by
  rintro ⟨p₁, r₁⟩ ⟨p₂, r₂⟩ h; dsimp only [insertWeight] at h
  have hp1 : p₁.val ≤ n := Nat.le_of_lt_succ p₁.isLt
  have hp2 : p₂.val ≤ n := Nat.le_of_lt_succ p₂.isLt
  by_cases hr1 : r₁.val = 0 <;> by_cases hr2 : r₂.val = 0
  · simp only [hr1, hr2, ↓reduceIte, add_zero] at h
    have hpe : p₁.val = p₂.val := by omega
    have hre : r₁.val = r₂.val := by omega
    exact Prod.ext (Fin.ext hpe) (Fin.ext hre)
  · simp only [hr1, hr2, ↓reduceIte, add_zero] at h
    have hmul : p₂.val ≤ c * p₂.val := Nat.le_mul_of_pos_left p₂.val hc; omega
  · simp only [hr1, hr2, ↓reduceIte, add_zero] at h
    have hmul : p₁.val ≤ c * p₁.val := Nat.le_mul_of_pos_left p₁.val hc; omega
  · simp only [hr1, hr2, ↓reduceIte] at h
    have hr1p : 1 ≤ r₁.val := Nat.pos_of_ne_zero hr1
    have hr2p : 1 ≤ r₂.val := Nat.pos_of_ne_zero hr2
    have hc2 : 2 ≤ c := Nat.succ_le_of_lt (lt_of_le_of_lt hr1p r₁.isLt)
    have hdiv : (c - 1) * p₁.val + (r₁.val - 1) = (c - 1) * p₂.val + (r₂.val - 1) := by
      have h1 : c * p₁.val = (c - 1) * p₁.val + p₁.val := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left p₁.val hc)]
      have h2 : c * p₂.val = (c - 1) * p₂.val + p₂.val := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left p₂.val hc)]
      omega
    have hrm1 : r₁.val - 1 < c - 1 := by have := r₁.isLt; omega
    have hrm2 : r₂.val - 1 < c - 1 := by have := r₂.isLt; omega
    have hq : p₁.val = p₂.val := by
      have h1 := congrArg (· / (c - 1)) hdiv
      rw [Nat.add_comm ((c - 1) * p₁.val), Nat.add_comm ((c - 1) * p₂.val),
        Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hrm1, Nat.div_eq_of_lt hrm2, zero_add, zero_add] at h1
      exact h1
    rw [hq] at hdiv
    have hre : r₁.val = r₂.val := by omega
    exact Prod.ext (Fin.ext hq) (Fin.ext hre)

/-- $q$-generating polynomial identity for `coloredInv` over any commutative semiring `R`. -/
theorem sum_pow_coloredInv {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) :
    (∑ σ : ColoredPerm c n, q ^ σ.coloredInv) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (i * c) := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (ColoredPerm c 0)) = {⟨1, finZeroElim⟩} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦
        ColoredPerm.ext (Subsingleton.elim _ _) (funext fun x ↦ x.elim0)⟩
    rw [huniv, Finset.sum_singleton]; simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have hu : (Finset.univ : Finset (ColoredPerm 0 (m + 1))) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun σ _ ↦ Fin.elim0 (σ.col 0)
      rw [hu, Finset.sum_empty, Finset.prod_Icc_succ_top (Nat.succ_pos m), mul_zero,
        QAnalogue.qInt_zero, mul_zero]
    · rw [← (extractMaxEquiv c m).symm.sum_comp (fun σ : ColoredPerm c (m + 1) ↦ q ^ σ.coloredInv),
        Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, extractMaxEquiv_symm_apply]
      have hfactor : ∀ (p : Fin (m + 1)) (r : Fin c) (τ : ColoredPerm c m),
          q ^ (insertMax p r τ).coloredInv = q ^ τ.coloredInv * q ^ insertWeight c m p r := by
        intro p r τ; rw [coloredInv_insertMax, insertWeight, ← pow_add]
        split_ifs
        · congr 1
        · congr 1; omega
      simp_rw [hfactor, ← Finset.sum_mul, ih, ← Finset.mul_sum]
      have hweight : (∑ p : Fin (m + 1), ∑ r : Fin c, q ^ insertWeight c m p r) =
          QAnalogue.qInt q ((m + 1) * c) := by
        rw [← Fintype.sum_prod_type']
        let f : Fin (m + 1) × Fin c → Fin (c * (m + 1)) :=
          fun x ↦ ⟨insertWeight c m x.1 x.2, insertWeight_lt hc x.1 x.2⟩
        have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨fun _ _ hab ↦ insertWeight_inj hc (congrArg Fin.val hab),
            by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
              mul_comm]⟩
        have hsum : (∑ x : Fin (m + 1) × Fin c, q ^ insertWeight c m x.1 x.2) =
            ∑ x : Fin (m + 1) × Fin c, q ^ (f x).val := rfl
        rw [hsum, hf_bij.sum_comp (fun k : Fin (c * (m + 1)) ↦ q ^ k.val),
          Fin.sum_univ_eq_sum_range, QAnalogue.qInt_def, mul_comm]
      rw [hweight, Finset.prod_Icc_succ_top (Nat.succ_pos m)]

private lemma coloredInv_pair_bounds (σ : ColoredPerm c n) :
    invCount σ.perm + (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card ≤ n.choose 2 := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let I : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ.perm p.2 < σ.perm p.1
  let J : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun p hI hJ ↦
    lt_asymm (Finset.mem_filter.mp hI).2.2 (Finset.mem_filter.mp hJ).2.2.1
  have hsub : I ∪ J ⊆ S := fun p hp ↦ (Finset.mem_union.mp hp).elim
    (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h).2.1⟩)
    (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp h).2.1⟩)
  rw [invCount_def, ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_card hsub).trans_eq
    (by rw [Fintype.card_product_filter_lt, Fintype.card_fin])

/-- Sharp upper bound on `coloredInv` for `1 ≤ c`: $\mathrm{inv}_c(\sigma) \le (c - 1)n +
c\binom{n}{2}$. -/
theorem coloredInv_le (hc : 1 ≤ c) (σ : ColoredPerm c n) :
    σ.coloredInv ≤ (c - 1) * n + c * n.choose 2 := by
  have h1 : invCount σ.perm ≤ c * invCount σ.perm := Nat.le_mul_of_pos_left _ hc
  have hmul := Nat.mul_le_mul_left c (coloredInv_pair_bounds σ); rw [mul_add] at hmul
  have hcol := σ.colorSum_le; rw [coloredInv_def]; omega

/-- Generating function for the colored Mahonian numbers over any commutative semiring `R`. -/
theorem sum_coloredMahonian_mul_pow {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) (hc : 1 ≤ c) :
    (∑ k ∈ Finset.range ((c - 1) * n + c * n.choose 2 + 1), (coloredMahonian c n k : R) * q ^ k) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (i * c) := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (ColoredPerm c n)),
      σ.coloredInv ∈ Finset.range ((c - 1) * n + c * n.choose 2 + 1) := fun σ _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (coloredInv_le hc σ))
  rw [← sum_pow_coloredInv q c n, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ q ^ k) (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, nsmul_eq_mul, coloredMahonian_def, coloredInvFinset_def]

/-- Denominator-cleared generating function for colored Mahonian numbers over any commutative
ring `R`. -/
theorem one_sub_pow_mul_sum_coloredMahonian_mul_pow {R : Type*} [CommRing R] (q : R) (c n : ℕ)
    (hc : 1 ≤ c) :
    (1 - q) ^ n * ∑ k ∈ Finset.range ((c - 1) * n + c * n.choose 2 + 1),
        (coloredMahonian c n k : R) * q ^ k = ∏ i ∈ Finset.Icc 1 n, (1 - q ^ (i * c)) := by
  rw [sum_coloredMahonian_mul_pow q c n hc]
  have hpow : (1 - q) ^ n = ∏ _i ∈ Finset.Icc 1 n, (1 - q) := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ QAnalogue.one_sub_mul_qInt q (i * c)

/-- Rational generating function for colored Mahonian numbers over any field `K` (`q ≠ 1`). -/
theorem sum_coloredMahonian_mul_pow_eq_prod_div {K : Type*} [Field K] {q : K} (hq : q ≠ 1)
    (c n : ℕ) (hc : 1 ≤ c) :
    (∑ k ∈ Finset.range ((c - 1) * n + c * n.choose 2 + 1), (coloredMahonian c n k : K) * q ^ k) =
      ∏ i ∈ Finset.Icc 1 n, (1 - q ^ (i * c)) / (1 - q) := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  exact eq_div_of_mul_eq (pow_ne_zero n hne)
    ((mul_comm _ _).trans (one_sub_pow_mul_sum_coloredMahonian_mul_pow q c n hc))

/-- Total colored inversion count expressed as $\sum_{k=0}^{(c-1)n + c\binom{n}{2}} k i_c(n, k)$.
-/
theorem totalColoredInv_eq_sum_mul (c n : ℕ) (hc : 1 ≤ c) :
    totalColoredInv c n =
      ∑ k ∈ Finset.range ((c - 1) * n + c * n.choose 2 + 1), k * coloredMahonian c n k := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (ColoredPerm c n)),
      σ.coloredInv ∈ Finset.range ((c - 1) * n + c * n.choose 2 + 1) := fun σ _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (coloredInv_le hc σ))
  rw [totalColoredInv_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ k) (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2),
    Finset.sum_const, smul_eq_mul, mul_comm, coloredMahonian_def, coloredInvFinset_def]

end DeletionAndQIdentities

section MaximumColoredInversions

/-- The canonical maximum-color identity element $\sigma_{\max} = 1^{[c-1]} 2^{[c-1]} \cdots
n^{[c-1]} \in G_{c,n}$. -/
def stdMaxPerm (c n : ℕ) [NeZero c] : ColoredPerm c n where
  perm := 1; col _ := ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩

theorem stdMaxPerm_perm (c n : ℕ) [NeZero c] : (stdMaxPerm c n).perm = 1 := by rfl

theorem stdMaxPerm_col (c n : ℕ) [NeZero c] (i : Fin n) :
    (stdMaxPerm c n).col i = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ := by rfl

/-- For $2 \le c$, `stdMaxPerm c n` achieves $(c - 1) n + c \binom{n}{2}$ colored inversions. -/
theorem coloredInv_stdMaxPerm_of_two_le {c n : ℕ} [NeZero c] (hc : 2 ≤ c) :
    (stdMaxPerm c n).coloredInv = (c - 1) * n + c * n.choose 2 := by
  have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (stdMaxPerm c n).perm p.1 < (stdMaxPerm c n).perm p.2 ∧
        ((stdMaxPerm c n).col p.2).val ≠ 0) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
    ext p; simp [stdMaxPerm_perm, stdMaxPerm_col, show c - 1 ≠ 0 by omega]
  rw [coloredInv_def, hfilt, Fintype.card_product_filter_lt, Fintype.card_fin]
  simp [stdMaxPerm_perm, stdMaxPerm_col, colorSum_def, mul_comm]

/-- For $2 \le c$, `stdMaxPerm c n` is the unique element of `ColoredPerm c n` achieving
$(c - 1) n + c \binom{n}{2}$ colored inversions. -/
theorem eq_stdMaxPerm_of_coloredInv_eq {c n : ℕ} [NeZero c] (hc : 2 ≤ c) {σ : ColoredPerm c n}
    (h : σ.coloredInv = (c - 1) * n + c * n.choose 2) : σ = stdMaxPerm c n := by
  let J := (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card
  have hmul : c * invCount σ.perm + c * J ≤ c * n.choose 2 := by
    rw [← mul_add]; exact Nat.mul_le_mul_left c (coloredInv_pair_bounds σ)
  have hcol_le := σ.colorSum_le
  have hinv_eq : invCount σ.perm + σ.colorSum + c * J = (c - 1) * n + c * n.choose 2 := by
    simpa only [coloredInv_def] using h
  have hce : c * invCount σ.perm = (c - 1) * invCount σ.perm + invCount σ.perm := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  have hI_zero : invCount σ.perm = 0 :=
    (Nat.mul_eq_zero.mp (by omega : (c - 1) * invCount σ.perm = 0)).resolve_left (by omega)
  have hcol_eq : σ.colorSum = (c - 1) * n := by
    rw [hI_zero, mul_zero, zero_add] at hmul; omega
  refine ColoredPerm.ext (eq_one_of_invCount_eq_zero hI_zero) (funext fun i ↦ ?_)
  by_contra hne
  have hlt : (σ.col i).val < c - 1 :=
    lt_of_le_of_ne (Nat.le_pred_of_lt (σ.col i).isLt) fun hv ↦
      hne (Fin.ext (by rw [stdMaxPerm_col]; exact hv))
  have hlt_sum : σ.colorSum < (c - 1) * n := by
    rw [colorSum_def, show (c - 1) * n = ∑ _j : Fin n, (c - 1) by simp [mul_comm]]
    exact Finset.sum_lt_sum (fun j _ ↦ Nat.le_pred_of_lt (σ.col j).isLt) ⟨i, Finset.mem_univ i, hlt⟩
  exact hlt_sum.ne hcol_eq

/-- For $c = 1$, the reversal permutation achieves $\binom{n}{2}$ colored inversions. -/
theorem coloredInv_revPerm_one (n : ℕ) :
    (⟨Fin.revPerm, fun _ ↦ 0⟩ : ColoredPerm 1 n).coloredInv = n.choose 2 := by
  rw [coloredInv_one_left, invCount_revPerm]

/-- For $c = 1$, `⟨Fin.revPerm, fun _ ↦ 0⟩` is the unique element achieving $\binom{n}{2}$
colored inversions. -/
theorem eq_revPerm_of_coloredInv_eq_one {n : ℕ} {σ : ColoredPerm 1 n}
    (h : σ.coloredInv = n.choose 2) : σ = ⟨Fin.revPerm, fun _ ↦ 0⟩ := by
  rw [coloredInv_one_left] at h
  exact ColoredPerm.ext (eq_revPerm_of_invCount_eq_choose_two h)
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- For $c = 1$ and $2 \le n$, `stdMaxPerm 1 n` has strictly fewer than $(1 - 1)n + 1 \cdot
\binom{n}{2}$ colored inversions. -/
theorem stdMaxPerm_one_coloredInv_lt {n : ℕ} (hn : 2 ≤ n) :
    (stdMaxPerm 1 n).coloredInv < (1 - 1) * n + 1 * n.choose 2 := by
  have hchoose : 1 ≤ n.choose 2 := (show 1 = Nat.choose 2 2 from rfl) ▸ Nat.choose_le_choose 2 hn
  simp [stdMaxPerm_perm, coloredInv_one_left]; omega

/-- Counterexample at $c = 1, n = 2$ showing `stdMaxPerm 1 2` is not the maximizer. -/
theorem stdMaxPerm_one_two_counterexample :
    (stdMaxPerm 1 2).coloredInv = 0 ∧
      (⟨Fin.revPerm, fun _ ↦ 0⟩ : ColoredPerm 1 2).coloredInv = 1 :=
  ⟨by simp [stdMaxPerm_perm], by rw [coloredInv_revPerm_one]; rfl⟩

end MaximumColoredInversions

section ColoredExamples

private lemma coeff_add_X_pow_mul {p q r : Polynomial ℕ} {d k : ℕ} (hk : k < d) :
    ((p + Polynomial.X ^ d * q) * r).coeff k = (p * r).coeff k := by
  rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_X_pow_mul']; simp [hk.not_ge]

private lemma coeff_two_mul_step {p q : Polynomial ℕ} (hp0 : p.coeff 0 = 1) (hq0 : q.coeff 0 = 1) :
    (p * q).coeff 0 = 1 ∧ (p * q).coeff 1 = p.coeff 1 + q.coeff 1 ∧
      (p * q).coeff 2 = p.coeff 2 + p.coeff 1 * q.coeff 1 + q.coeff 2 := by
  refine ⟨by simp [hp0, hq0], by rw [Polynomial.mul_coeff_one, hp0, hq0]; ring, ?_⟩
  have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [Polynomial.coeff_mul, ha, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hp0, hq0]
  ring

/-- Vanishing of $i_c(n, k)$ above $(c - 1)n + c\binom{n}{2}$ for $1 \le c$. -/
theorem coloredMahonian_eq_zero_of_lt {c n k : ℕ} (hc : 1 ≤ c)
    (hk : (c - 1) * n + c * n.choose 2 < k) : coloredMahonian c n k = 0 := by
  rw [coloredMahonian_def, coloredInvFinset_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ _ hinv; have := coloredInv_le hc σ; omega

/-- The colored Mahonian number $i_c(n, k)$ equals the $X^k$-coefficient of
$\prod_{i=1}^n [i \cdot c]_X$ for $1 \le c$. -/
theorem coloredMahonian_eq_coeff (c n k : ℕ) (hc : 1 ≤ c) :
    coloredMahonian c n k =
      (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (Polynomial.X : Polynomial ℕ) (i * c)).coeff k := by
  rw [← sum_coloredMahonian_mul_pow (Polynomial.X : Polynomial ℕ) c n hc,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < (c - 1) * n + c * n.choose 2 + 1
  · simp [hk]
  · rw [Finset.sum_eq_zero, coloredMahonian_eq_zero_of_lt hc (by omega)]
    intro j hj; have hj_lt := Finset.mem_range.mp hj
    rw [ite_eq_right (fun he ↦ by omega), mul_zero]

private lemma qInt_mul_three_coeff_step {m : ℕ} (hm : 1 ≤ m) {r : Polynomial ℕ}
    (hr0 : r.coeff 0 = 1) :
    (QAnalogue.qInt (Polynomial.X : Polynomial ℕ) (m * 3) * r).coeff 0 = 1 ∧
    (QAnalogue.qInt (Polynomial.X : Polynomial ℕ) (m * 3) * r).coeff 1 = 1 + r.coeff 1 ∧
    (QAnalogue.qInt (Polynomial.X : Polynomial ℕ) (m * 3) * r).coeff 2 =
      1 + r.coeff 1 + r.coeff 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsplit : (d + 1) * 3 = 3 + 3 * d := by ring
  let p : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  have hp : p.coeff 0 = 1 ∧ p.coeff 1 = 1 ∧ p.coeff 2 = 1 := by
    simp [p, Polynomial.coeff_one, Polynomial.coeff_X]
  have h3 : QAnalogue.qInt (Polynomial.X : Polynomial ℕ) 3 = p := by
    simp [p, QAnalogue.qInt_def, Finset.sum_range_succ, add_assoc]
  rw [hsplit, QAnalogue.qInt_add, h3]
  have hstep := coeff_two_mul_step hp.1 hr0
  rw [coeff_add_X_pow_mul (by omega), coeff_add_X_pow_mul (by omega),
    coeff_add_X_pow_mul (by omega), hstep.1, hstep.2.1, hstep.2.2, hp.2.1, hp.2.2, one_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- The colored Mahonian number $i_3(4, 2) = 10$. -/
theorem coloredMahonian_three_four_two : coloredMahonian 3 4 2 = 10 := by
  rw [coloredMahonian_eq_coeff 3 4 2 (by omega)]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := rfl
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have h4 := qInt_mul_three_coeff_step (m := 4) (by omega) (r := 1) (by simp); rw [mul_one] at h4
  have h3 := qInt_mul_three_coeff_step (m := 3) (by omega) h4.1
  have h2 := qInt_mul_three_coeff_step (m := 2) (by omega) h3.1
  have h1 := qInt_mul_three_coeff_step (m := 1) (by omega) h2.1
  rw [h1.2.2, h2.2.1, h2.2.2, h3.2.1, h3.2.2, h4.2.1, h4.2.2]; simp [Polynomial.coeff_one]

/-- Exact 10-element characterization of $\mathcal{I}_3(4, 2)$. -/
theorem coloredInvFinset_three_four_two :
    coloredInvFinset 3 4 2 =
      {⟨Equiv.swap 1 2 * Equiv.swap 2 3, fun _ ↦ 0⟩,
        ⟨Equiv.swap 1 3 * Equiv.swap 2 3, fun _ ↦ 0⟩,
        ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun _ ↦ 0⟩, ⟨perm2314, fun _ ↦ 0⟩,
        ⟨Equiv.swap 0 2 * Equiv.swap 1 2, fun _ ↦ 0⟩, ⟨Equiv.swap 0 1, ![1, 0, 0, 0]⟩,
        ⟨Equiv.swap 2 3, ![1, 0, 0, 0]⟩, ⟨Equiv.swap 1 2, ![1, 0, 0, 0]⟩,
        ⟨Equiv.swap 0 1, ![0, 1, 0, 0]⟩, ⟨1, ![2, 0, 0, 0]⟩} := by
  symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro σ hσ; rw [mem_coloredInvFinset_iff, coloredInv_def, invCount_def, colorSum_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [← coloredMahonian_def, coloredMahonian_three_four_two]; decide

end ColoredExamples

end ColoredPerm

end Papers.arxiv_2505_01550
