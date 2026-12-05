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

public import Papers.arxiv_2505_01550.DeletionAndQSeries

/-!
# Classical Value-Indexed Lehmer Codes and Colored Lehmer Code Types

This module formalizes the first half of Section 2 of Ahmia, Ramírez, and Villamizar
(`arXiv:2505.01550`): value-indexed classical Lehmer codes `LehmerCode n`, the canonical
weight-preserving bijection `permEquivLehmerCode`, the example `3214`, and the type and finset
API for colored Lehmer codes `ColoredLehmerCode c n`.

## Main declarations

* `Papers.arxiv_2505_01550.valueInv`, `LehmerCode`, `ofLehmerCode`, `permEquivLehmerCode`,
  `sum_permEquivLehmerCode_eq_invCount`, `lehmerCodeOfSum`, `card_lehmerCodeOfSum`: classical
  value-indexed Lehmer codes and $|\mathcal{L}_{n,k}| = i(n, k)$.
* `Papers.arxiv_2505_01550.perm3214`, `valueInv_perm3214`, `invCount_perm3214`: example `3214`.
* `Papers.arxiv_2505_01550.ColoredPerm.ColoredLehmerCode`, `card_coloredLehmerCode`,
  `coloredLehmerCodeSuccEquiv`, `coloredLehmerCodeOfSum`, `coloredLehmerCodeFinset`,
  `mem_coloredLehmerCode_two_iff`: colored Lehmer codes $\mathcal{L}_n^{(c)}$ and
  $\mathcal{L}_{n,k}^{(c)}$.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2505.01550`), lines 207–238:
* Lines 207–224 (`L(\sigma)`, `\mathcal{L}_n`, `\mathcal{L}_{n,k}`, `3214`): `valueInv`,
  `LehmerCode`, `ofLehmerCode`, `permEquivLehmerCode`, `sum_permEquivLehmerCode_eq_invCount`,
  `lehmerCodeOfSum`, `card_lehmerCodeOfSum`, `perm3214`, `valueInv_perm3214`.
* Lines 225–238 (`\mathcal{L}_n^{(c)}`, `\mathcal{L}_{n,k}^{(c)}`):
  `ColoredPerm.ColoredLehmerCode`, `ColoredPerm.card_coloredLehmerCode`,
  `ColoredPerm.coloredLehmerCodeSuccEquiv`, `ColoredPerm.coloredLehmerCodeOfSum`,
  `ColoredPerm.coloredLehmerCodeFinset`, `ColoredPerm.mem_coloredLehmerCode_two_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01550

open Equiv (Perm)

private lemma prod_range_add_one_eq_fact (n : ℕ) :
    (∏ i ∈ Finset.range n, (i + 1)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

section ClassicalLehmerCodes

variable {n : ℕ}

/-- The value-indexed Lehmer entry $\mathrm{inv}^{(i)}(\sigma) = |\{j < i : \sigma^{-1}(i) <
\sigma^{-1}(j)\}|$, counting smaller values appearing to the right of `i` in `σ`. -/
def valueInv (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).card

theorem valueInv_def (σ : Perm (Fin n)) (i : Fin n) :
    valueInv σ i = (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).card := by
  rfl

@[simp, grind =] theorem valueInv_one (i : Fin n) : valueInv (1 : Perm (Fin n)) i = 0 := by
  rw [valueInv_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j - ⟨h1, h2⟩; change i < j at h2; exact lt_asymm h1 h2

/-- Each value-indexed Lehmer entry satisfies `valueInv σ i < i.val + 1`. -/
theorem valueInv_lt (σ : Perm (Fin n)) (i : Fin n) : valueInv σ i < i.val + 1 := by
  have hsub : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j) ⊆
      Finset.univ.filter fun j : Fin n ↦ j.val < i.val := fun _ hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp (Finset.mem_filter.mp hj).2.1⟩
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val).card = i.val := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le]
  exact Nat.lt_succ_of_le ((Finset.card_le_card hsub).trans_eq hcard)

/-- The sum of the value-indexed Lehmer entries equals the classical inversion count. -/
theorem sum_valueInv_eq_invCount (σ : Perm (Fin n)) : ∑ i : Fin n, valueInv σ i = invCount σ := by
  rw [invCount_def]
  have hcard : ∑ i : Fin n, valueInv σ i =
      (Finset.univ.filter fun q : Fin n × Fin n ↦ q.2 < q.1 ∧ σ.symm q.1 < σ.symm q.2).card := by
    simp_rw [valueInv_def, Finset.card_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hcard]; refine Finset.card_bij (fun q _ ↦ (σ.symm q.1, σ.symm q.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hq; rcases (Finset.mem_filter.mp hq).2 with ⟨hji, hpos⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, by simpa using hji⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
    exact Prod.ext (σ.symm.injective (Prod.mk.inj heq).1)
      (σ.symm.injective (Prod.mk.inj heq).2)
  · rintro ⟨x, y⟩ hxy; rcases (Finset.mem_filter.mp hxy).2 with ⟨hxy', hyx⟩
    exact ⟨(σ x, σ y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, by simpa using hxy'⟩,
      by simp⟩

/-- Inserting `Fin.last n` at `p` gives value-inversion entry `n - p.val` at `Fin.last n`. -/
theorem valueInv_permInsertMax_last (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    valueInv (permInsertMax p σ) (Fin.last n) = n - p.val := by
  rw [valueInv_def, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [lt_self_iff_false, false_and, ↓reduceIte, add_zero, Fin.castSucc_lt_last, true_and,
    permInsertMax_symm_last, permInsertMax_symm_castSucc, Fin.lt_succAbove_iff_le_castSucc]
  rw [Equiv.sum_comp σ.symm (fun m : Fin n ↦ if p ≤ m.castSucc then 1 else 0),
    ← Finset.card_filter]
  have hcomp : (Finset.univ.filter fun m : Fin n ↦ p ≤ m.castSucc) =
      (Finset.univ.filter fun m : Fin n ↦ m.castSucc < p)ᶜ := by ext m; simp
  have hlt : (Finset.univ.filter fun m : Fin n ↦ m.castSucc < p).card = p.val := by
    simp only [Fin.lt_def, Fin.val_castSucc]
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ p.isLt)]
  rw [hcomp, Finset.card_compl, Fintype.card_fin, hlt]

/-- Inserting `Fin.last n` at position `p` preserves `valueInv` at `k.castSucc`. -/
theorem valueInv_permInsertMax_castSucc (p : Fin (n + 1)) (σ : Perm (Fin n)) (k : Fin n) :
    valueInv (permInsertMax p σ) k.castSucc = valueInv σ k := by
  rw [valueInv_def, valueInv_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [not_lt_of_ge (Fin.le_last k.castSucc), Fin.succAbove_lt_succAbove_iff]

/-- Full update formula for `valueInv` under `permInsertMax p σ`. -/
theorem valueInv_permInsertMax (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    valueInv (permInsertMax p σ) = Fin.snoc (valueInv σ) (n - p.val) := by
  ext i; cases i using Fin.lastCases with
  | last => simp [valueInv_permInsertMax_last]
  | cast k => simp [valueInv_permInsertMax_castSucc]

/-- Classical value-indexed Lehmer codes of length `n`: `ℓ : Fin n → ℕ` with `ℓ i < i + 1`. -/
abbrev LehmerCode (n : ℕ) : Type := {ℓ : Fin n → ℕ // ∀ i : Fin n, ℓ i < i.val + 1}

/-- Equivalence between `LehmerCode n` and `∀ i : Fin n, Fin (i.val + 1)`. -/
def lehmerCodeEquivPi (n : ℕ) : LehmerCode n ≃ ∀ i : Fin n, Fin (i.val + 1) where
  toFun ℓ i := ⟨ℓ.1 i, ℓ.2 i⟩; invFun f := ⟨fun i ↦ (f i).val, fun i ↦ (f i).isLt⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := funext fun _ ↦ Fin.ext rfl

@[simp, grind =] theorem lehmerCodeEquivPi_apply (n : ℕ) (ℓ : LehmerCode n) (i : Fin n) :
    lehmerCodeEquivPi n ℓ i = ⟨ℓ.1 i, ℓ.2 i⟩ := by rfl

@[simp, grind =] theorem lehmerCodeEquivPi_symm_apply (n : ℕ) (f : ∀ i : Fin n, Fin (i.val + 1))
    (i : Fin n) : ((lehmerCodeEquivPi n).symm f).1 i = (f i).val := by rfl

/-- Computable `Fintype` instance on `LehmerCode n`. -/
instance instFintypeLehmerCode (n : ℕ) : Fintype (LehmerCode n) :=
  Fintype.ofEquiv (∀ i : Fin n, Fin (i.val + 1)) (lehmerCodeEquivPi n).symm

/-- The cardinality of `LehmerCode n` is `n!`. -/
@[simp] theorem card_lehmerCode (n : ℕ) : Fintype.card (LehmerCode n) = n.factorial := by
  rw [Fintype.card_congr (lehmerCodeEquivPi n), Fintype.card_pi]; simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ i + 1) n, prod_range_add_one_eq_fact]

/-- Inductive decomposition `LehmerCode (n + 1) ≃ Fin (n + 1) × LehmerCode n`. -/
def lehmerCodeSuccEquiv (n : ℕ) : LehmerCode (n + 1) ≃ Fin (n + 1) × LehmerCode n where
  toFun ℓ := (⟨ℓ.1 (Fin.last n), by simpa using ℓ.2 (Fin.last n)⟩,
    ⟨Fin.init ℓ.1, fun k ↦ by simpa [Fin.init] using ℓ.2 k.castSucc⟩)
  invFun x := ⟨Fin.snoc x.2.1 x.1.val, fun i ↦ by
    cases i using Fin.lastCases with | last => simpa using x.1.isLt | cast k => simpa using x.2.2 k⟩
  left_inv _ := Subtype.ext (Fin.snoc_init_self _)
  right_inv _ := Prod.ext (Fin.ext (by simp)) (Subtype.ext (by simp))

@[simp, grind =] theorem lehmerCodeSuccEquiv_apply_fst (n : ℕ) (ℓ : LehmerCode (n + 1)) :
    (lehmerCodeSuccEquiv n ℓ).1.val = ℓ.1 (Fin.last n) := by rfl

@[simp, grind =] theorem lehmerCodeSuccEquiv_apply_snd_val (n : ℕ) (ℓ : LehmerCode (n + 1)) :
    (lehmerCodeSuccEquiv n ℓ).2.1 = Fin.init ℓ.1 := by rfl

@[simp, grind =] theorem lehmerCodeSuccEquiv_symm_apply_val (n : ℕ) (p : Fin (n + 1))
    (ℓ : LehmerCode n) : ((lehmerCodeSuccEquiv n).symm (p, ℓ)).1 = Fin.snoc ℓ.1 p.val := by rfl

/-- Recursive reconstruction of `Perm (Fin n)` from `ℓ : LehmerCode n` via right-insertion. -/
def ofLehmerCode : ∀ {n : ℕ}, LehmerCode n → Perm (Fin n)
  | 0, _ => 1
  | n + 1, ℓ => permInsertMax ⟨n - ℓ.1 (Fin.last n), by have := ℓ.2 (Fin.last n); omega⟩
      (ofLehmerCode ⟨Fin.init ℓ.1, fun k ↦ by simpa [Fin.init] using ℓ.2 k.castSucc⟩)

/-- Computing `valueInv` of `ofLehmerCode ℓ` recovers `ℓ.1`. -/
theorem valueInv_ofLehmerCode : ∀ {n : ℕ} (ℓ : LehmerCode n), valueInv (ofLehmerCode ℓ) = ℓ.1
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, ℓ => by
    let p : Fin (n + 1) := ⟨n - ℓ.1 (Fin.last n), by have := ℓ.2 (Fin.last n); omega⟩
    let ℓ' : LehmerCode n := ⟨Fin.init ℓ.1, fun k ↦ by simpa [Fin.init] using ℓ.2 k.castSucc⟩
    change valueInv (permInsertMax p (ofLehmerCode ℓ')) = ℓ.1
    rw [valueInv_permInsertMax, valueInv_ofLehmerCode ℓ']
    have hp : n - p.val = ℓ.1 (Fin.last n) := by have := ℓ.2 (Fin.last n); dsimp only [p]; omega
    rw [hp]; exact Fin.snoc_init_self _

/-- Reconstructing from `valueInv σ` via `ofLehmerCode` recovers `σ`. -/
theorem ofLehmerCode_valueInv :
    ∀ {n : ℕ} (σ : Perm (Fin n)), ofLehmerCode ⟨valueInv σ, valueInv_lt σ⟩ = σ
  | 0, _ => Subsingleton.elim _ _
  | n + 1, σ => by
    let p := (permInsertMaxEquiv n σ).1; let τ := (permInsertMaxEquiv n σ).2
    have hσ : permInsertMax p τ = σ := by
      have h := (permInsertMaxEquiv n).symm_apply_apply σ
      rwa [permInsertMaxEquiv_symm_apply] at h
    have hval : valueInv σ = Fin.snoc (valueInv τ) (n - p.val) := by
      rw [← hσ, valueInv_permInsertMax]
    have hlast : n - valueInv σ (Fin.last n) = p.val := by
      rw [hval, Fin.snoc_last]; have := p.isLt; omega
    have hinit : Fin.init (valueInv σ) = valueInv τ := by rw [hval, Fin.init_snoc]
    have hpos : (⟨n - valueInv σ (Fin.last n), by have := valueInv_lt σ (Fin.last n); omega⟩ :
        Fin (n + 1)) = p := Fin.ext hlast
    have hℓ' : (⟨Fin.init (valueInv σ), fun k ↦ by
        simpa [Fin.init] using valueInv_lt σ k.castSucc⟩ : LehmerCode n) =
        ⟨valueInv τ, valueInv_lt τ⟩ := Subtype.ext hinit
    change permInsertMax _ (ofLehmerCode _) = σ; rw [hpos, hℓ', ofLehmerCode_valueInv τ, hσ]

/-- Canonical bijection `Perm (Fin n) ≃ LehmerCode n` sending `σ` to `valueInv σ`. -/
def permEquivLehmerCode (n : ℕ) : Perm (Fin n) ≃ LehmerCode n where
  toFun σ := ⟨valueInv σ, valueInv_lt σ⟩; invFun := ofLehmerCode
  left_inv := ofLehmerCode_valueInv; right_inv ℓ := Subtype.ext (valueInv_ofLehmerCode ℓ)

@[simp, grind =] theorem permEquivLehmerCode_apply_val (n : ℕ) (σ : Perm (Fin n)) :
    (permEquivLehmerCode n σ).1 = valueInv σ := by rfl

@[simp, grind =] theorem permEquivLehmerCode_symm_apply (n : ℕ) (ℓ : LehmerCode n) :
    (permEquivLehmerCode n).symm ℓ = ofLehmerCode ℓ := by rfl

/-- Insertion step for `permEquivLehmerCode` under `permInsertMax p σ`. -/
theorem permEquivLehmerCode_permInsertMax (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    (permEquivLehmerCode (n + 1) (permInsertMax p σ)).1 =
      Fin.snoc (permEquivLehmerCode n σ).1 (n - p.val) := valueInv_permInsertMax p σ

/-- The sum of the Lehmer code entries of `permEquivLehmerCode n σ` equals `invCount σ`. -/
theorem sum_permEquivLehmerCode_eq_invCount (σ : Perm (Fin n)) :
    ∑ i : Fin n, (permEquivLehmerCode n σ).1 i = invCount σ := sum_valueInv_eq_invCount σ

/-- The inverse of `permEquivLehmerCode n` preserves weight as `invCount`. -/
theorem invCount_permEquivLehmerCode_symm (ℓ : LehmerCode n) :
    invCount ((permEquivLehmerCode n).symm ℓ) = ∑ i : Fin n, ℓ.1 i := by
  have h := sum_permEquivLehmerCode_eq_invCount ((permEquivLehmerCode n).symm ℓ)
  rw [(permEquivLehmerCode n).apply_symm_apply ℓ] at h; exact h.symm

/-- The finset $\mathcal{L}_{n,k}$ of Lehmer codes of length `n` with entry sum `k`. -/
def lehmerCodeOfSum (n k : ℕ) : Finset (LehmerCode n) :=
  Finset.univ.filter fun ℓ : LehmerCode n ↦ ∑ i : Fin n, ℓ.1 i = k

theorem lehmerCodeOfSum_def (n k : ℕ) :
    lehmerCodeOfSum n k = Finset.univ.filter fun ℓ : LehmerCode n ↦ ∑ i : Fin n, ℓ.1 i = k := by
  rfl

@[simp, grind =] theorem mem_lehmerCodeOfSum_iff (n k : ℕ) (ℓ : LehmerCode n) :
    ℓ ∈ lehmerCodeOfSum n k ↔ ∑ i : Fin n, ℓ.1 i = k := by simp [lehmerCodeOfSum_def]

/-- $|\mathcal{L}_{n,k}| = i(n, k)$. -/
theorem card_lehmerCodeOfSum (n k : ℕ) : (lehmerCodeOfSum n k).card = classicalMahonian n k := by
  rw [classicalMahonian_def, classicalMahonianFinset_def]
  refine Finset.card_bij (fun ℓ _ ↦ (permEquivLehmerCode n).symm ℓ) ?_ ?_ ?_
  · intro ℓ hℓ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [invCount_permEquivLehmerCode_symm, (mem_lehmerCodeOfSum_iff n k ℓ).mp hℓ]⟩
  · exact fun _ _ _ _ h ↦ (permEquivLehmerCode n).symm.injective h
  · intro σ hσ; exact ⟨permEquivLehmerCode n σ, (mem_lehmerCodeOfSum_iff n k _).mpr (by
      rw [sum_permEquivLehmerCode_eq_invCount]; exact (Finset.mem_filter.mp hσ).2),
      (permEquivLehmerCode n).symm_apply_apply σ⟩

/-- The permutation `3214` of `Fin 4` (`[2, 1, 0, 3]` in 0-indexed one-line notation). -/
@[expose] def perm3214 : Perm (Fin 4) := Equiv.swap 0 2

/-- Coordinate values of `perm3214` (`![2, 1, 0, 3]`). -/
theorem perm3214_apply_vec (i : Fin 4) : (perm3214 i).val = ![2, 1, 0, 3] i := by
  fin_cases i <;> rfl

/-- Verification that `perm3214` has value-indexed Lehmer code `![0, 1, 2, 0]`. -/
theorem valueInv_perm3214 : valueInv perm3214 = ![0, 1, 2, 0] := by
  ext i; rw [valueInv_def]; fin_cases i <;> decide

/-- Verification of `(permEquivLehmerCode 4 perm3214).1 = ![0, 1, 2, 0]`. -/
theorem permEquivLehmerCode_perm3214 : (permEquivLehmerCode 4 perm3214).1 = ![0, 1, 2, 0] :=
  valueInv_perm3214

/-- Verification of `invCount perm3214 = 3`. -/
theorem invCount_perm3214 : invCount perm3214 = 3 := by
  rw [← sum_valueInv_eq_invCount, valueInv_perm3214]; decide

end ClassicalLehmerCodes

namespace ColoredPerm

/-- Colored Lehmer codes $\mathcal{L}_n^{(c)}$: tuples `ℓ : Fin n → ℕ` with `ℓ i < c * (i.val + 1)`.
-/
abbrev ColoredLehmerCode (c n : ℕ) : Type :=
  {ℓ : Fin n → ℕ // ∀ i : Fin n, ℓ i < c * (i.val + 1)}

/-- Equivalence between `ColoredLehmerCode c n` and `∀ i : Fin n, Fin (c * (i.val + 1))`. -/
def coloredLehmerCodeEquivPi (c n : ℕ) :
    ColoredLehmerCode c n ≃ ∀ i : Fin n, Fin (c * (i.val + 1)) where
  toFun ℓ i := ⟨ℓ.1 i, ℓ.2 i⟩; invFun f := ⟨fun i ↦ (f i).val, fun i ↦ (f i).isLt⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := funext fun _ ↦ Fin.ext rfl

@[simp, grind =] theorem coloredLehmerCodeEquivPi_apply (c n : ℕ) (ℓ : ColoredLehmerCode c n)
    (i : Fin n) : coloredLehmerCodeEquivPi c n ℓ i = ⟨ℓ.1 i, ℓ.2 i⟩ := by rfl

@[simp, grind =] theorem coloredLehmerCodeEquivPi_symm_apply (c n : ℕ)
    (f : ∀ i : Fin n, Fin (c * (i.val + 1))) (i : Fin n) :
    ((coloredLehmerCodeEquivPi c n).symm f).1 i = (f i).val := by rfl

/-- Computable `Fintype` instance on `ColoredLehmerCode c n`. -/
instance instFintypeColoredLehmerCode (c n : ℕ) : Fintype (ColoredLehmerCode c n) :=
  Fintype.ofEquiv (∀ i : Fin n, Fin (c * (i.val + 1))) (coloredLehmerCodeEquivPi c n).symm

/-- The cardinality of $\mathcal{L}_n^{(c)}$ is $c^n n!$. -/
@[simp] theorem card_coloredLehmerCode (c n : ℕ) :
    Fintype.card (ColoredLehmerCode c n) = c ^ n * n.factorial := by
  rw [Fintype.card_congr (coloredLehmerCodeEquivPi c n), Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1; rw [Fin.prod_univ_eq_prod_range (fun i ↦ i + 1) n, prod_range_add_one_eq_fact]

/-- Inductive decomposition
`ColoredLehmerCode c (n + 1) ≃ Fin (c * (n + 1)) × ColoredLehmerCode c n`. -/
def coloredLehmerCodeSuccEquiv (c n : ℕ) :
    ColoredLehmerCode c (n + 1) ≃ Fin (c * (n + 1)) × ColoredLehmerCode c n where
  toFun ℓ := (⟨ℓ.1 (Fin.last n), by simpa using ℓ.2 (Fin.last n)⟩,
    ⟨Fin.init ℓ.1, fun k ↦ by simpa [Fin.init] using ℓ.2 k.castSucc⟩)
  invFun x := ⟨Fin.snoc x.2.1 x.1.val, fun i ↦ by
    cases i using Fin.lastCases with | last => simp [x.1.isLt] | cast k => simp [x.2.2 k]⟩
  left_inv _ := Subtype.ext (Fin.snoc_init_self _)
  right_inv _ := Prod.ext (Fin.ext (by simp)) (Subtype.ext (by simp))

@[simp, grind =] theorem coloredLehmerCodeSuccEquiv_apply_fst (c n : ℕ)
    (ℓ : ColoredLehmerCode c (n + 1)) :
    (coloredLehmerCodeSuccEquiv c n ℓ).1.val = ℓ.1 (Fin.last n) := by rfl

@[simp, grind =] theorem coloredLehmerCodeSuccEquiv_apply_snd_val (c n : ℕ)
    (ℓ : ColoredLehmerCode c (n + 1)) :
    (coloredLehmerCodeSuccEquiv c n ℓ).2.1 = Fin.init ℓ.1 := by rfl

@[simp, grind =] theorem coloredLehmerCodeSuccEquiv_symm_apply_val (c n : ℕ)
    (w : Fin (c * (n + 1))) (ℓ : ColoredLehmerCode c n) :
    ((coloredLehmerCodeSuccEquiv c n).symm (w, ℓ)).1 = Fin.snoc ℓ.1 w.val := by rfl

/-- The finset $\mathcal{L}_{n,k}^{(c)}$ of colored Lehmer codes of length `n` with sum `k`. -/
def coloredLehmerCodeOfSum (c n k : ℕ) : Finset (ColoredLehmerCode c n) :=
  Finset.univ.filter fun ℓ : ColoredLehmerCode c n ↦ ∑ i : Fin n, ℓ.1 i = k

theorem coloredLehmerCodeOfSum_def (c n k : ℕ) :
    coloredLehmerCodeOfSum c n k =
      Finset.univ.filter fun ℓ : ColoredLehmerCode c n ↦ ∑ i : Fin n, ℓ.1 i = k := by rfl

@[simp, grind =] theorem mem_coloredLehmerCodeOfSum_iff (c n k : ℕ) (ℓ : ColoredLehmerCode c n) :
    ℓ ∈ coloredLehmerCodeOfSum c n k ↔ ∑ i : Fin n, ℓ.1 i = k := by
  simp [coloredLehmerCodeOfSum_def]

/-- Ambient `Finset (Fin n → ℕ)` of all $c$-colored Lehmer codes of length `n`. -/
def coloredLehmerCodeFinset (c n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n ↦ Finset.range (c * (i.val + 1))

theorem coloredLehmerCodeFinset_def (c n : ℕ) :
    coloredLehmerCodeFinset c n =
      Fintype.piFinset fun i : Fin n ↦ Finset.range (c * (i.val + 1)) := by rfl

@[simp, grind =] theorem mem_coloredLehmerCodeFinset_iff (c n : ℕ) (ℓ : Fin n → ℕ) :
    ℓ ∈ coloredLehmerCodeFinset c n ↔ ∀ i : Fin n, ℓ i < c * (i.val + 1) := by
  simp [coloredLehmerCodeFinset_def]

/-- Remark on type-$B$ ($c = 2$) colored Lehmer codes: entry `i` is bounded by
`2 * (i.val + 1) - 1`, matching placing balls into boxes of capacity `2 * (i + 1) - 1`. -/
theorem mem_coloredLehmerCode_two_iff (n : ℕ) (ℓ : Fin n → ℕ) :
    ℓ ∈ coloredLehmerCodeFinset 2 n ↔ ∀ i : Fin n, ℓ i ≤ 2 * (i.val + 1) - 1 := by
  rw [mem_coloredLehmerCodeFinset_iff]; refine forall_congr' fun i ↦ ?_; omega

end ColoredPerm

end Papers.arxiv_2505_01550
