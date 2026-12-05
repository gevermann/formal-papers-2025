module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhigang Jia, Meiyue Shao, Yanjun Shao, "On
   Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
   Problem", arXiv:2511.02232, https://arxiv.org/abs/2511.02232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02232.EigenvalueSwap

/-!
# Constructive Quaternion Schur Reordering and Invariant Right $\mathbb{H}$-Submodules

This module formalizes the constructive Schur eigenvalue reordering and orthonormal invariant
right $\mathbb{H}$-submodule extraction of Section 4.1 of Jia, Shao, and Shao (`arXiv:2511.02232`)
under standard Lean axioms:

1. **Constructive permutation reordering by adjacent Givens swaps**: By induction on the inversion
   count of $\sigma \in S_n$, repeatedly applying the computational adjacent swap transformation
   `algSwapAdjacent` produces a finite product `Q` of embedded adjacent $2 \times 2$ unitary
   transformations such that $Q^{\mathsf{H}} T Q$ remains in quaternion Schur form with
   reordered diagonal $(Q^{\mathsf{H}} T Q)_{i,i} = T_{\sigma(i),\sigma(i)}$. In particular, any
   selected $m$-tuple of distinct diagonal indices can be moved to the leading $m$ positions
   $0, \dots, m - 1$.
2. **Orthonormal invariant right $\mathbb{H}$-submodules**: For a unitary quaternion Schur
   decomposition $A = Q T Q^{\mathsf{H}}$, the leading $n \times m$ column block $Q_{1:m}$ has
   orthonormal, right-$\mathbb{H}$-linearly-independent columns satisfying
   $A Q_{1:m} = Q_{1:m} T_{1:m, 1:m}$, so its column span forms an $A$-invariant right
   $\mathbb{H}$-submodule of $\mathbb{H}^n$ corresponding to the leading $m$ eigenvalues.
3. **Intended-domain non-vacuity benchmarks**: Concrete non-Hermitian $2 \times 2$ and $3 \times 3$
   quaternion Schur forms verify the exact off-diagonal-preserving swap, adjacent Givens swap,
   reordering, and invariant right $\mathbb{H}$-submodule extraction simultaneously.

## Main declarations

* `Papers.arxiv_2511_02232.IsAdjacentSwapProduct`,
  `Papers.arxiv_2511_02232.IsAdjacentSwapProduct.mem_unitary`,
  `Papers.arxiv_2511_02232.IsAdjacentSwapProduct.mul`,
  `Papers.arxiv_2511_02232.exists_adjacentSwapChain_perm_diag`,
  `Papers.arxiv_2511_02232.exists_adjacentSwapChain_selectedLeading`: constructive permutation
  and selected-eigenvalue reordering via finite chains of embedded adjacent unitary swaps.
* `Papers.arxiv_2511_02232.leadingCols`, `Papers.arxiv_2511_02232.schurLeadingRightSubmodule`,
  `Papers.arxiv_2511_02232.conjTranspose_leadingCols_mul_self`,
  `Papers.arxiv_2511_02232.linearIndependent_leadingCols`,
  `Papers.arxiv_2511_02232.mul_leadingCols_of_isUpperTriangular`,
  `Papers.arxiv_2511_02232.mul_leadingCols_of_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.mem_schurLeadingRightSubmodule_iff`,
  `Papers.arxiv_2511_02232.mulVec_mem_schurLeadingRightSubmodule`,
  `Papers.arxiv_2511_02232.exists_unitary_selected_invariantSubmodule`: orthonormal bases of
  $A$-invariant right $\mathbb{H}$-submodules associated with leading or selected Schur
  eigenvalues.
* `Papers.arxiv_2511_02232.exists_nonHermitian_fin_two_swapExactUnitary`,
  `Papers.arxiv_2511_02232.exists_nonHermitian_fin_three_algSwapAdjacent`: joint non-vacuity
  witnesses on concrete non-Hermitian quaternion matrices.

## Source correspondence

* `allinone.tex`, Section 4.1 (`\label{subsec:swap}`,
  lines 570–579, 650–653):
  - Arbitrary ordering of Schur diagonal entries by consecutive swaps (lines 570–579):
    `IsAdjacentSwapProduct`, `IsAdjacentSwapProduct.mem_unitary`, `IsAdjacentSwapProduct.mul`,
    `exists_adjacentSwapChain_perm_diag`, `exists_adjacentSwapChain_selectedLeading`.
  - Moving selected eigenvalues to the top-left corner and forming an orthonormal basis of the
    invariant right $\mathbb{H}$-submodule (lines 650–653):
    `leadingCols`, `schurLeadingRightSubmodule`, `conjTranspose_leadingCols_mul_self`,
    `linearIndependent_leadingCols`, `mul_leadingCols_of_isUpperTriangular`,
    `mul_leadingCols_of_isQuatSchurForm`, `mem_schurLeadingRightSubmodule_iff`,
    `mulVec_mem_schurLeadingRightSubmodule`, `exists_unitary_selected_invariantSubmodule`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2511_02232

/-! ### 1. Constructive Schur diagonal permutation reordering via adjacent swaps -/

/-- Inductive predicate characterizing $n \times n$ quaternion matrices expressible as finite
products of embedded adjacent $2 \times 2$ unitary transformations. -/
inductive IsAdjacentSwapProduct {n : ℕ} : Matrix (Fin n) (Fin n) ℍ[ℝ] → Prop
  | one : IsAdjacentSwapProduct 1
  | mul_adjacent {Q : Matrix (Fin n) (Fin n) ℍ[ℝ]} {k : Fin n} (hk : k.val + 1 < n)
      {G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hG : G ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
      (hQ : IsAdjacentSwapProduct Q) :
      IsAdjacentSwapProduct (Q * embedAdjacentTwoByTwo k hk G)

/-- Every finite product of embedded adjacent $2 \times 2$ unitary matrices is unitary. -/
theorem IsAdjacentSwapProduct.mem_unitary {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : IsAdjacentSwapProduct Q) :
    Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  induction hQ with
  | one => exact one_mem _
  | mul_adjacent hk hG _ ih => exact mul_mem ih (embedAdjacentTwoByTwo_mem_unitary _ hk hG)

/-- `IsAdjacentSwapProduct` is closed under matrix multiplication. -/
theorem IsAdjacentSwapProduct.mul {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (h₁ : IsAdjacentSwapProduct Q₁) (h₂ : IsAdjacentSwapProduct Q₂) :
    IsAdjacentSwapProduct (Q₁ * Q₂) := by
  induction h₂ with
  | one => simpa using h₁
  | mul_adjacent hk hG _ ih =>
    rw [← Matrix.mul_assoc]; exact IsAdjacentSwapProduct.mul_adjacent hk hG ih

private def permInversionSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

private theorem id_le_of_strictMono_fin {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ m : ℕ, (hm : m < n) → m ≤ (f ⟨m, hm⟩).val
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
    have hprev := id_le_of_strictMono_fin hf m (Nat.lt_of_succ_lt hm)
    have hlt : (f ⟨m, Nat.lt_of_succ_lt hm⟩).val < (f ⟨m + 1, hm⟩).val :=
      hf (Nat.lt_succ_self m)
    omega

private theorem perm_eq_refl_of_permInversionSet_empty {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h0 : (permInversionSet σ).card = 0) (i : Fin n) : σ i = i := by
  have hempty : permInversionSet σ = ∅ := Finset.card_eq_zero.mp h0
  have hmono : StrictMono σ := fun a b hab ↦ by
    by_contra hnot
    have hlt : σ b < σ a :=
      lt_of_le_of_ne (le_of_not_gt hnot) fun heq ↦ hab.ne (σ.injective heq.symm)
    have hmem : (a, b) ∈ permInversionSet σ := by simp [permInversionSet, hab, hlt]
    rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
  have hsymm_mono : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hnot
    exact not_lt_of_ge (by simpa using hmono.monotone (le_of_not_gt hnot)) hab
  have h1 : i.val ≤ (σ i).val := id_le_of_strictMono_fin hmono i.val i.isLt
  have h2 : (σ i).val ≤ i.val := by
    simpa using id_le_of_strictMono_fin hsymm_mono (σ i).val (σ i).isLt
  exact Fin.ext (le_antisymm h2 h1)

private theorem exists_adjacent_inversion_of_card_pos {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hpos : 0 < (permInversionSet σ).card) :
    ∃ (k : Fin n) (hk : k.val + 1 < n), σ ⟨k.val + 1, hk⟩ < σ k := by
  by_contra hall
  push Not at hall
  have hstep : ∀ (d : ℕ) (a : Fin n) (ha : a.val + d < n), σ a ≤ σ ⟨a.val + d, ha⟩ := by
    intro d; induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih =>
      intro a ha
      have ha1 : a.val + d < n := by omega
      exact le_trans (ih a ha1) (hall ⟨a.val + d, ha1⟩ (by dsimp; omega))
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
  simp only [permInversionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  have hlt : a.val < b.val := hab.1
  have hb : a.val + (b.val - a.val) < n := by omega
  have hle := hstep (b.val - a.val) a hb
  have hbeq : (⟨a.val + (b.val - a.val), hb⟩ : Fin n) = b := by ext; dsimp; omega
  rw [hbeq] at hle
  exact not_lt_of_ge hle hab.2

private theorem swap_adjacent_lt_of_ne {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    {a b : Fin n} (hab : a < b) (hne : (a, b) ≠ (k, ⟨k.val + 1, hk⟩)) :
    Equiv.swap k ⟨k.val + 1, hk⟩ a < Equiv.swap k ⟨k.val + 1, hk⟩ b := by
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hk_lt : k < k₁ := Nat.lt_succ_self k.val
  by_cases ha0 : a = k
  · subst ha0; rw [Equiv.swap_apply_left]
    have hbk1 : b ≠ k₁ := fun hb ↦ hne (Prod.ext rfl hb)
    rw [Equiv.swap_apply_of_ne_of_ne hab.ne' hbk1]
    have hbv : b.val ≠ a.val + 1 := fun hv ↦ hbk1 (Fin.ext hv)
    simp only [Fin.lt_def] at hab ⊢; omega
  · by_cases ha1 : a = k₁
    · subst ha1; rw [Equiv.swap_apply_right]
      have hbk0 : b ≠ k := fun hb ↦ by subst hb; exact not_lt_of_ge hab.le hk_lt
      rw [Equiv.swap_apply_of_ne_of_ne hbk0 hab.ne']
      exact lt_trans hk_lt hab
    · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
      by_cases hb0 : b = k
      · subst hb0; rw [Equiv.swap_apply_left]; exact lt_trans hab hk_lt
      · by_cases hb1 : b = k₁
        · subst hb1; rw [Equiv.swap_apply_right]
          have hav : a.val ≠ k.val := fun hv ↦ ha0 (Fin.ext hv)
          simp only [Fin.lt_def, k₁] at hab ⊢; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hab

private theorem card_permInversionSet_swap_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : Fin n) (hk : k.val + 1 < n) (hinv : σ ⟨k.val + 1, hk⟩ < σ k) :
    (permInversionSet ((Equiv.swap k ⟨k.val + 1, hk⟩).trans σ)).card <
      (permInversionSet σ).card := by
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap k k₁
  let f : Fin n × Fin n → Fin n × Fin n := fun p ↦ (τ p.1, τ p.2)
  have hpair_mem : (k, k₁) ∈ permInversionSet σ := by
    simp only [permInversionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.lt_succ_self k.val, hinv⟩
  have hmap_to : ∀ p ∈ permInversionSet (τ.trans σ), f p ∈ (permInversionSet σ).erase (k, k₁) := by
    intro p hp
    simp only [permInversionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hp_ne : p ≠ (k, k₁) := fun heq ↦ by
      rw [heq] at hp; dsimp [τ] at hp
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hp
      exact lt_asymm hinv hp.2
    refine Finset.mem_erase.mpr ⟨fun hf_eq ↦ ?_, ?_⟩
    · have hp1 : p.1 = k₁ := by simpa [f, τ] using congrArg τ (congrArg Prod.fst hf_eq)
      have hp2 : p.2 = k := by simpa [f, τ] using congrArg τ (congrArg Prod.snd hf_eq)
      have hab := hp.1; rw [hp1, hp2] at hab
      exact not_lt_of_ge hab.le (Nat.lt_succ_self k.val)
    · simp only [permInversionSet, Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact ⟨swap_adjacent_lt_of_ne k hk hp.1 hp_ne, hp.2⟩
  have hf_inj : Set.InjOn f (permInversionSet (τ.trans σ)) := fun _ _ _ _ heq ↦
    Prod.ext (τ.injective (congrArg Prod.fst heq)) (τ.injective (congrArg Prod.snd heq))
  have hle := Finset.card_le_card_of_injOn f hmap_to hf_inj
  have herase := Finset.card_erase_add_one hpair_mem
  exact Nat.lt_of_le_of_lt hle (by omega)

/-- **Constructive Schur diagonal permutation by adjacent swaps**: for every matrix
`T : Matrix (Fin n) (Fin n) ℍ[ℝ]` in quaternion Schur form and every permutation
`σ : Equiv.Perm (Fin n)`, there exists a finite product `Q` of embedded adjacent $2 \times 2$
unitary swaps (`IsAdjacentSwapProduct Q`) such that `Q` is unitary, `Qᴴ * T * Q` is in quaternion
Schur form, and `(Qᴴ * T * Q) i i = T (σ i) (σ i)` for all `i : Fin n`. -/
theorem exists_adjacentSwapChain_perm_diag {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) (σ : Equiv.Perm (Fin n)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
      IsAdjacentSwapProduct Q ∧
      Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      IsQuatSchurForm (Qᴴ * T * Q) ∧
      ∀ i : Fin n, (Qᴴ * T * Q) i i = T (σ i) (σ i) := by
  suffices h : ∀ (m : ℕ) (σ : Equiv.Perm (Fin n)), (permInversionSet σ).card = m →
      ∃ Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
        IsAdjacentSwapProduct Q ∧
        IsQuatSchurForm (Qᴴ * T * Q) ∧
        ∀ i : Fin n, (Qᴴ * T * Q) i i = T (σ i) (σ i) by
    obtain ⟨Q, hprod, hS, hdiag⟩ := h (permInversionSet σ).card σ rfl
    exact ⟨Q, hprod, hprod.mem_unitary, hS, hdiag⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro σ hm
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨1, IsAdjacentSwapProduct.one, by simpa using hT,
        fun i ↦ by simp [perm_eq_refl_of_permInversionSet_empty hm i]⟩
    · have hpos : 0 < (permInversionSet σ).card := by omega
      obtain ⟨k, hk, hinv⟩ := exists_adjacent_inversion_of_card_pos hpos
      let τ : Equiv.Perm (Fin n) := Equiv.swap k ⟨k.val + 1, hk⟩
      have hlt : (permInversionSet (τ.trans σ)).card < m := by
        rw [← hm]; exact card_permInversionSet_swap_lt σ k hk hinv
      obtain ⟨Q₁, hQ₁_prod, hT₁, hdiag₁⟩ := ih _ hlt (τ.trans σ) rfl
      let T₁ := Q₁ᴴ * T * Q₁
      let Q₂ := algSwapAdjacent T₁ k hk
      have hconj_assoc : (Q₁ * Q₂)ᴴ * T * (Q₁ * Q₂) = Q₂ᴴ * T₁ * Q₂ := by
        simp only [T₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      refine ⟨Q₁ * Q₂, ?_, ?_, fun i ↦ ?_⟩
      · rw [show Q₂ = _ from algSwapAdjacent_def T₁ k hk]
        exact IsAdjacentSwapProduct.mul_adjacent hk (algSwapGivens_mem_unitary _) hQ₁_prod
      · rw [hconj_assoc]; exact (conj_algSwapAdjacent_isQuatSchurForm hT₁ k hk).1
      · rw [hconj_assoc, conj_algSwapAdjacent_diag_eq_swap hT₁ k hk i, hdiag₁ (τ i)]
        simp [τ]

/-- **Moving selected Schur eigenvalues to the top-left corner**: given `IsQuatSchurForm T`,
`hm : m ≤ n`, and any injective selection `sel : Fin m → Fin n` of diagonal indices, there exists
a finite product `Q` of embedded adjacent unitary swaps such that `Qᴴ * T * Q` is in quaternion
Schur form and places `T (sel j) (sel j)` at `(j, j)` for every `j : Fin m`. -/
theorem exists_adjacentSwapChain_selectedLeading {n m : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    (hm : m ≤ n) {sel : Fin m → Fin n} (hsel : Function.Injective sel) :
    ∃ Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
      IsAdjacentSwapProduct Q ∧
      Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      IsQuatSchurForm (Qᴴ * T * Q) ∧
      ∀ j : Fin m, (Qᴴ * T * Q) (Fin.castLE hm j) (Fin.castLE hm j) = T (sel j) (sel j) := by
  classical
  let p : Fin n → Prop := fun x ↦ x ∈ Set.range sel
  let e := Equiv.ofInjective sel hsel
  have hcard : Fintype.card {x // ¬ p x} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective hsel,
      Fintype.card_fin]
  let eCompl : Fin (n - m) ≃ {x // ¬ p x} :=
    (Fintype.equivFinOfCardEq hcard).symm
  have hadd : m + (n - m) = n := Nat.add_sub_of_le hm
  let σ : Equiv.Perm (Fin n) :=
    (finCongr hadd).symm.trans
      (finSumFinEquiv.symm.trans ((e.sumCongr eCompl).trans (Equiv.sumCompl p)))
  obtain ⟨Q, hprod, hQ, hS, hdiag⟩ := exists_adjacentSwapChain_perm_diag hT σ
  refine ⟨Q, hprod, hQ, hS, fun j ↦ ?_⟩
  have hcast : (finCongr hadd).symm (Fin.castLE hm j) = finSumFinEquiv (Sum.inl j) := by
    ext; simp
  have hσj : σ (Fin.castLE hm j) = sel j := by
    dsimp only [σ]
    rw [Equiv.trans_apply, hcast, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl
  rw [hdiag, hσj]

/-! ### 2. Orthonormal invariant right $\mathbb{H}$-submodules from leading Schur vectors -/

/-- Leading `n × m` column block of `Q : Matrix (Fin n) (Fin n) ℍ[ℝ]` for `m ≤ n`. -/
def leadingCols {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hm : m ≤ n) :
    Matrix (Fin n) (Fin m) ℍ[ℝ] :=
  Q.submatrix id (Fin.castLE hm)

/-- Defining formula for `leadingCols`. -/
theorem leadingCols_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hm : m ≤ n) :
    leadingCols Q hm = Q.submatrix id (Fin.castLE hm) := by rfl

/-- Entry formula for `leadingCols`. -/
@[simp, grind =]
theorem leadingCols_apply {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hm : m ≤ n)
    (i : Fin n) (j : Fin m) :
    leadingCols Q hm i j = Q i (Fin.castLE hm j) := by rfl

/-- Right $\mathbb{H}$-submodule of `Fin n → ℍ[ℝ]` (`ℍ[ℝ]ᵐᵒᵖ`-submodule) spanned by the first `m`
columns of `Q`. -/
def schurLeadingRightSubmodule {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hm : m ≤ n) :
    Submodule ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) :=
  Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range fun j : Fin m ↦ fun i : Fin n ↦ Q i (Fin.castLE hm j))

/-- Defining formula for `schurLeadingRightSubmodule`. -/
theorem schurLeadingRightSubmodule_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hm : m ≤ n) :
    schurLeadingRightSubmodule Q hm =
      Submodule.span ℍ[ℝ]ᵐᵒᵖ
        (Set.range fun j : Fin m ↦ fun i : Fin n ↦ Q i (Fin.castLE hm j)) := by rfl

/-- If `Q` is unitary, the columns of `leadingCols Q hm` are orthonormal:
`(leadingCols Q hm)ᴴ * leadingCols Q hm = 1`. -/
theorem conjTranspose_leadingCols_mul_self {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (hm : m ≤ n) :
    (leadingCols Q hm)ᴴ * leadingCols Q hm = 1 := by
  obtain ⟨hQ_l, _⟩ := Unitary.mem_iff.mp hQ
  rw [Matrix.star_eq_conjTranspose] at hQ_l
  refine Matrix.ext fun r s ↦ ?_
  have hentry := congr_fun₂ hQ_l (Fin.castLE hm r) (Fin.castLE hm s)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leadingCols_apply] at hentry ⊢
  rw [hentry]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

/-- If `Q` is unitary, the first `m` columns of `Q` are linearly independent over `ℍ[ℝ]ᵐᵒᵖ`
(right $\mathbb{H}$-linearly independent). -/
theorem linearIndependent_leadingCols {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (hm : m ≤ n) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ (fun j : Fin m ↦ fun i : Fin n ↦ Q i (Fin.castLE hm j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : Fin m → ℍ[ℝ] := fun j ↦ MulOpposite.unop (g j)
  have hmul : leadingCols Q hm *ᵥ c = 0 :=
    funext fun i ↦ by simpa [Matrix.mulVec, dotProduct, c] using congr_fun hg i
  have hc0 : c = 0 := by
    calc
      c = (1 : Matrix (Fin m) (Fin m) ℍ[ℝ]) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((leadingCols Q hm)ᴴ * leadingCols Q hm) *ᵥ c := by
        rw [conjTranspose_leadingCols_mul_self hQ hm]
      _ = (leadingCols Q hm)ᴴ *ᵥ (leadingCols Q hm *ᵥ c) := (Matrix.mulVec_mulVec c _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact fun j ↦ MulOpposite.unop_injective (congr_fun hc0 j)

/-- Block-column intertwining identity: when `A = Q * T * Qᴴ` with `Q` unitary and `T` upper
triangular, `A * leadingCols Q hm = leadingCols Q hm * T.submatrix (Fin.castLE hm) (Fin.castLE hm)`.
-/
theorem mul_leadingCols_of_isUpperTriangular {n m : ℕ}
    {A Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : T.IsUpperTriangular)
    (hA : A = Q * T * Qᴴ) (hm : m ≤ n) :
    A * leadingCols Q hm =
      leadingCols Q hm * T.submatrix (Fin.castLE hm) (Fin.castLE hm) := by
  obtain ⟨hQ_l, _⟩ := Unitary.mem_iff.mp hQ
  rw [Matrix.star_eq_conjTranspose] at hQ_l
  have hAQ : A * Q = Q * T := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc Q T, hQ_l, Matrix.mul_one]
  refine Matrix.ext fun i j ↦ ?_
  have hAQ_ij : (A * leadingCols Q hm) i j = (Q * T) i (Fin.castLE hm j) := by
    rw [← hAQ]; simp [Matrix.mul_apply, leadingCols_apply]
  rw [hAQ_ij]
  change ∑ k : Fin n, Q i k * T k (Fin.castLE hm j) =
    ∑ r : Fin m, leadingCols Q hm i r * T (Fin.castLE hm r) (Fin.castLE hm j)
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hm)
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ s →
      Q i k * T k (Fin.castLE hm j) = 0 := by
    intro k _ hks
    have hge : m ≤ k.val := by
      by_contra hlt
      exact hks (Finset.mem_image.mpr ⟨⟨k.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
    have hlt : Fin.castLE hm j < k := by
      simp only [Fin.lt_def, Fin.val_castLE]; exact lt_of_lt_of_le j.isLt hge
    have hk0 : T k (Fin.castLE hm j) = 0 := hT hlt
    rw [hk0, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ s) hzero,
    Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hm hab)]
  rfl

/-- Specialization of `mul_leadingCols_of_isUpperTriangular` to `IsQuatSchurForm T`. -/
theorem mul_leadingCols_of_isQuatSchurForm {n m : ℕ}
    {A Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hA : A = Q * T * Qᴴ) (hm : m ≤ n) :
    A * leadingCols Q hm =
      leadingCols Q hm * T.submatrix (Fin.castLE hm) (Fin.castLE hm) :=
  mul_leadingCols_of_isUpperTriangular hQ hT.isUpperTriangular hA hm

/-- Vectors in `schurLeadingRightSubmodule Q hm` are precisely the right $\mathbb{H}$-linear
combinations `leadingCols Q hm *ᵥ c` (`c : Fin m → ℍ[ℝ]`). -/
theorem mem_schurLeadingRightSubmodule_iff {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hm : m ≤ n) (x : Fin n → ℍ[ℝ]) :
    x ∈ schurLeadingRightSubmodule Q hm ↔ ∃ c : Fin m → ℍ[ℝ], x = leadingCols Q hm *ᵥ c := by
  let col : Fin m → (Fin n → ℍ[ℝ]) := fun j i ↦ Q i (Fin.castLE hm j)
  have hmulVec_eq : ∀ c : Fin m → ℍ[ℝ],
      leadingCols Q hm *ᵥ c = ∑ j : Fin m, MulOpposite.op (c j) • col j := fun c ↦
    funext fun i ↦ by simp [Matrix.mulVec, dotProduct, col]
  rw [schurLeadingRightSubmodule_def]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine ⟨Pi.single j 1, funext fun i ↦ ?_⟩
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨cu, rfl⟩ := hu
      obtain ⟨cv, rfl⟩ := hv
      exact ⟨cu + cv, (Matrix.mulVec_add _ cu cv).symm⟩
    | smul a u _ hu =>
      obtain ⟨cu, rfl⟩ := hu
      refine ⟨fun j ↦ cu j * MulOpposite.unop a, funext fun i ↦ ?_⟩
      simp [Matrix.mulVec, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]
  · rw [hc, hmulVec_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Invariance of `schurLeadingRightSubmodule Q hm`**: if `A = Q * T * Qᴴ` with `Q` unitary and
`T` in quaternion Schur form, then `x ∈ schurLeadingRightSubmodule Q hm` implies
`A *ᵥ x ∈ schurLeadingRightSubmodule Q hm`. -/
theorem mulVec_mem_schurLeadingRightSubmodule {n m : ℕ}
    {A Q T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hA : A = Q * T * Qᴴ) (hm : m ≤ n)
    {x : Fin n → ℍ[ℝ]} (hx : x ∈ schurLeadingRightSubmodule Q hm) :
    A *ᵥ x ∈ schurLeadingRightSubmodule Q hm := by
  obtain ⟨c, rfl⟩ := (mem_schurLeadingRightSubmodule_iff Q hm x).mp hx
  rw [mem_schurLeadingRightSubmodule_iff]
  refine ⟨T.submatrix (Fin.castLE hm) (Fin.castLE hm) *ᵥ c, ?_⟩
  rw [Matrix.mulVec_mulVec, mul_leadingCols_of_isQuatSchurForm hQ hT hA hm,
    ← Matrix.mulVec_mulVec]

/-- **End-to-end invariant right $\mathbb{H}$-submodule extraction for selected eigenvalues**:
given any quaternion Schur decomposition `A = U * T * Uᴴ` (`IsQuatSchurForm T`) and an injective
selection `sel : Fin m → Fin n` (`hm : m ≤ n`), there exists a unitary matrix `Q₁` such that
`A = Q₁ * T₁ * Q₁ᴴ` with `IsQuatSchurForm T₁`, the leading `m` diagonal entries of `T₁` equal
`T (sel j) (sel j)`, and `leadingCols Q₁ hm` is an orthonormal basis of the $A$-invariant right
$\mathbb{H}$-submodule `schurLeadingRightSubmodule Q₁ hm`. -/
theorem exists_unitary_selected_invariantSubmodule {n m : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT : IsQuatSchurForm T)
    (hA : A = U * T * Uᴴ)
    (hm : m ≤ n) {sel : Fin m → Fin n} (hsel : Function.Injective sel) :
    ∃ (Q₁ T₁ : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      Q₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      IsQuatSchurForm T₁ ∧
      A = Q₁ * T₁ * Q₁ᴴ ∧
      (∀ j : Fin m, T₁ (Fin.castLE hm j) (Fin.castLE hm j) = T (sel j) (sel j)) ∧
      (leadingCols Q₁ hm)ᴴ * leadingCols Q₁ hm = 1 ∧
      LinearIndependent ℍ[ℝ]ᵐᵒᵖ
        (fun j : Fin m ↦ fun i : Fin n ↦ Q₁ i (Fin.castLE hm j)) ∧
      ∀ x ∈ schurLeadingRightSubmodule Q₁ hm, A *ᵥ x ∈ schurLeadingRightSubmodule Q₁ hm := by
  obtain ⟨Qswap, _, hQswap_u, hT₁, hdiag⟩ := exists_adjacentSwapChain_selectedLeading hT hm hsel
  obtain ⟨hQswap_l, hQswap_r⟩ := Unitary.mem_iff.mp hQswap_u
  rw [Matrix.star_eq_conjTranspose] at hQswap_l hQswap_r
  let Q₁ := U * Qswap
  let T₁ := Qswapᴴ * T * Qswap
  have hQ₁_u : Q₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := mul_mem hU hQswap_u
  have hA₁ : A = Q₁ * T₁ * Q₁ᴴ := by
    calc
      A = U * (1 * T * 1) * Uᴴ := by rw [Matrix.one_mul, Matrix.mul_one, hA]
      _ = U * ((Qswap * Qswapᴴ) * T * (Qswap * Qswapᴴ)) * Uᴴ := by rw [hQswap_r]
      _ = Q₁ * T₁ * Q₁ᴴ := by simp only [Q₁, T₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨Q₁, T₁, hQ₁_u, hT₁, hA₁, hdiag, conjTranspose_leadingCols_mul_self hQ₁_u hm,
    linearIndependent_leadingCols hQ₁_u hm,
    fun x hx ↦ mulVec_mem_schurLeadingRightSubmodule hQ₁_u hT₁ hA₁ hm hx⟩

/-! ### 3. Joint non-vacuity benchmarks on non-Hermitian quaternion Schur forms -/

/-- Non-vacuity witness for `swapExactUnitary_conj_of_isQuatSchurForm` on a concrete non-Hermitian
$2 \times 2$ quaternion Schur form with distinct eigenvalues `1` and `i` and nonzero
`j`-entry `(0, 1)`. -/
theorem exists_nonHermitian_fin_two_swapExactUnitary :
    ∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      ¬ T.IsHermitian ∧
      IsQuatSchurForm T ∧
      T 0 0 ≠ T 1 1 ∧
      swapExactUnitary T ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
      (swapExactUnitary T)ᴴ * T * swapExactUnitary T =
        twoByTwoUpper (T 1 1) (T 0 1) (T 0 0) := by
  let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    twoByTwoUpper 1 ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩
  have hT : IsQuatSchurForm T :=
    (isQuatSchurForm_twoByTwoUpper_iff _ _ _).mpr
      ⟨isStandardComplex_one, (isStandardComplex_iff_coords _).mpr (by simp)⟩
  have hne : T 0 0 ≠ T 1 1 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re h; simp [T] at hre
  have hnotHerm : ¬ T.IsHermitian := fun hH ↦ by
    have h01 := congr_fun₂ hH.eq 0 1
    have himJ := congrArg QuaternionAlgebra.imJ h01
    simp [T, Matrix.conjTranspose_apply] at himJ
  exact ⟨T, hnotHerm, hT, hne, swapExactUnitary_mem_unitary T,
    swapExactUnitary_conj_of_isQuatSchurForm hT⟩

/-- Non-vacuity witness for `conj_algSwapAdjacent_isQuatSchurForm` and
`mulVec_mem_schurLeadingRightSubmodule` on a concrete non-Hermitian $3 \times 3$ quaternion Schur
form with distinct standardized eigenvalues `1`, `i`, and `2 + i`. -/
theorem exists_nonHermitian_fin_three_algSwapAdjacent :
    ∃ (T : Matrix (Fin 3) (Fin 3) ℍ[ℝ]) (Q : Matrix (Fin 3) (Fin 3) ℍ[ℝ]),
      ¬ T.IsHermitian ∧
      IsQuatSchurForm T ∧
      Q ∈ unitary (Matrix (Fin 3) (Fin 3) ℍ[ℝ]) ∧
      IsQuatSchurForm (Qᴴ * T * Q) ∧
      (Qᴴ * T * Q) 0 0 = T 1 1 ∧
      (Qᴴ * T * Q) 1 1 = T 0 0 ∧
      (Qᴴ * T * Q) 2 2 = T 2 2 ∧
      ∀ x ∈ schurLeadingRightSubmodule Q (by decide : 2 ≤ 3),
        T *ᵥ x ∈ schurLeadingRightSubmodule Q (by decide : 2 ≤ 3) := by
  let T : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
    Matrix.of ![![1, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩],
                ![0, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩],
                ![0, 0, ⟨2, 1, 0, 0⟩]]
  have hT : IsQuatSchurForm T := by
    rw [isQuatSchurForm_iff]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hji <;> rfl
    · fin_cases i <;> rw [isStandardComplex_iff_coords] <;> simp [T]
  have hnotHerm : ¬ T.IsHermitian := fun hH ↦ by
    have h01 := congr_fun₂ hH.eq 0 1
    have himJ := congrArg QuaternionAlgebra.imJ h01
    simp [T, Matrix.conjTranspose_apply] at himJ
  let Q := algSwapAdjacent T 0 (by decide : 0 + 1 < 3)
  have hQ_u := algSwapAdjacent_mem_unitary T 0 (by decide : 0 + 1 < 3)
  obtain ⟨hS', h00, h11, hother⟩ :=
    conj_algSwapAdjacent_isQuatSchurForm hT 0 (by decide : 0 + 1 < 3)
  have hT_eq : T = Q * (Qᴴ * T * Q) * Qᴴ := by
    obtain ⟨hQl, hQr⟩ := Unitary.mem_iff.mp hQ_u
    rw [Matrix.star_eq_conjTranspose] at hQl hQr
    calc
      T = (1 * T) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((Q * Qᴴ) * T) * (Q * Qᴴ) := by rw [hQr]
      _ = Q * (Qᴴ * T * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
  exact ⟨T, Q, hnotHerm, hT, hQ_u, hS', h00, h11,
    hother 2 (by decide) (by decide),
    fun x hx ↦ mulVec_mem_schurLeadingRightSubmodule hQ_u hS' hT_eq (by decide : 2 ≤ 3) hx⟩

end Papers.arxiv_2511_02232
