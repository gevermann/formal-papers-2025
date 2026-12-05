module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.CliffordDecomp

/-!
# Projective Clifford Group Quotient `CliffordQuot n`

This module defines the projective `n`-qubit Clifford group `CliffordQuot n` (Clifford unitaries
modulo global phase) and establishes the explicit bijection
`cliffordQuotEquiv : CliffordQuot n ≃ Sp(2n, 𝔽₂) × (Fin n → Bool) × (Fin n → Bool)`, yielding
`Fintype (CliffordQuot n)` with cardinality `|Sp(2n, 𝔽₂)| * 4^n`.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Projective Clifford group `CliffordQuot n` and bijection with `Sp(2n, 𝔽₂) × 𝔽₂ⁿ × 𝔽₂ⁿ` -/

/-- Setoid of `n`-qubit Clifford unitaries modulo global phase. -/
def cliffordSetoid (n : ℕ) : Setoid {U : unitaryGroup (Fin n → Bool) ℂ // IsCliffordUnitary U} where
  r U V := UpToPhase U.1 V.1
  iseqv :=
    { refl := fun U => UpToPhase.refl U.1
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- The projective `n`-qubit Clifford group (Clifford unitaries modulo global phase). -/
abbrev CliffordQuot (n : ℕ) := Quotient (cliffordSetoid n)

/-- Canonical class in `CliffordQuot n` of a Clifford unitary. -/
def toCliffordQuot {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (hU : IsCliffordUnitary U) :
    CliffordQuot n :=
  Quotient.mk (cliffordSetoid n) ⟨U, hU⟩

theorem toCliffordQuot_eq_iff {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    toCliffordQuot U hU = toCliffordQuot V hV ↔ UpToPhase U V :=
  Quotient.eq (r := cliffordSetoid n)

theorem toCliffordQuot_out {n : ℕ} (q : CliffordQuot n) :
    toCliffordQuot (Quotient.out q).1 (Quotient.out q).2 = q :=
  Quotient.out_eq q

private theorem applyBinMat_zero' {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    applyBinMat M 0 = 0 := by
  funext i; apply boolToZMod2.injective
  rw [applyBinMat_apply]
  have hz : vecToZMod2 n (0 : Fin n → Bool) = 0 := by
    funext j; rw [vecToZMod2_apply, Pi.zero_apply, Pi.zero_apply]; exact boolToZMod2_zero
  rw [hz, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply]
  exact boolToZMod2_zero.symm

/-- Every Clifford unitary has a unique symplectic matrix and sign vectors `(M, r, s)`. -/
private theorem existsUnique_symplectic_signs {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) :
    ∃! t : {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) // IsSymplectic M} ×
        (Fin n → Bool) × (Fin n → Bool),
      (∀ j : Fin n,
        (U : Matrix _ _ ℂ) * pauliXBasis n j * (U : Matrix _ _ ℂ)ᴴ =
          (signVal (t.2.1 j) : ℂ) •
            hermPauli (leftVec (t.1.1 *ᵥ joinVec (Pi.single j true) 0))
              (rightVec (t.1.1 *ᵥ joinVec (Pi.single j true) 0))) ∧
      (∀ j : Fin n,
        (U : Matrix _ _ ℂ) * pauliZBasis n j * (U : Matrix _ _ ℂ)ᴴ =
          (signVal (t.2.2 j) : ℂ) •
            hermPauli (leftVec (t.1.1 *ᵥ joinVec 0 (Pi.single j true)))
              (rightVec (t.1.1 *ᵥ joinVec 0 (Pi.single j true)))) := by
  rcases hU.exists_symplectic with ⟨A, B, C, D, r, s, hsymp, hX, hZ⟩
  let M := fromBlocksFin A B C D
  have hcolA : ∀ j, leftVec (M *ᵥ joinVec (Pi.single j true) 0) =
      fun i => boolToZMod2.symm (A i j) := by
    intro j; rw [leftVec_fromBlocksFin_mulVec, applyBinMat_zero', add_zero]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcolC : ∀ j, rightVec (M *ᵥ joinVec (Pi.single j true) 0) =
      fun i => boolToZMod2.symm (C i j) := by
    intro j; rw [rightVec_fromBlocksFin_mulVec, applyBinMat_zero', add_zero]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcolB : ∀ j, leftVec (M *ᵥ joinVec 0 (Pi.single j true)) =
      fun i => boolToZMod2.symm (B i j) := by
    intro j; rw [leftVec_fromBlocksFin_mulVec, applyBinMat_zero', zero_add]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcolD : ∀ j, rightVec (M *ᵥ joinVec 0 (Pi.single j true)) =
      fun i => boolToZMod2.symm (D i j) := by
    intro j; rw [rightVec_fromBlocksFin_mulVec, applyBinMat_zero', zero_add]
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply, boolToZMod2.apply_symm_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [vecToZMod2_apply]
    · intro k _ hk; simp [vecToZMod2_apply, Pi.single_eq_of_ne hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨(⟨M, hsymp⟩, r, s), ⟨fun j => by rw [hcolA, hcolC]; exact hX j,
    fun j => by rw [hcolB, hcolD]; exact hZ j⟩, ?_⟩
  rintro ⟨⟨M', hM'⟩, r', s'⟩ ⟨hX', hZ'⟩
  have hsign_eq : ∀ {t₁ t₂ : Bool} {a₁ b₁ a₂ b₂ : Fin n → Bool},
      (signVal t₁ : ℂ) • hermPauli a₁ b₁ = (signVal t₂ : ℂ) • hermPauli a₂ b₂ →
      a₁ = a₂ ∧ b₁ = b₂ ∧ t₁ = t₂ := by
    intro t₁ t₂ a₁ b₁ a₂ b₂ h
    rw [hermPauli_eq_smul_pauliString, hermPauli_eq_smul_pauliString, smul_smul, smul_smul] at h
    have hne : (signVal t₁ : ℂ) * (if a₁ ⬝ᵥ b₁ then Complex.I else 1) ≠ 0 :=
      mul_ne_zero (by cases t₁ <;> simp) (by split_ifs <;> simp)
    rcases pauliString_smul_eq_iff hne h with ⟨ha, hb, hc⟩
    subst ha; subst hb
    have hβ : (if a₁ ⬝ᵥ b₁ then Complex.I else (1 : ℂ)) ≠ 0 := by split_ifs <;> simp
    have hs : (signVal t₁ : ℂ) = signVal t₂ := mul_right_cancel₀ hβ hc
    refine ⟨rfl, rfl, ?_⟩
    cases t₁ <;> cases t₂ <;> simp at hs ⊢ <;> norm_num at hs
  have hX_all : ∀ j,
      leftVec (M' *ᵥ joinVec (Pi.single j true) 0) = leftVec (M *ᵥ joinVec (Pi.single j true) 0) ∧
      rightVec (M' *ᵥ joinVec (Pi.single j true) 0) = rightVec (M *ᵥ joinVec (Pi.single j true) 0) ∧
      r' j = r j := fun j =>
    hsign_eq ((hX' j).symm.trans (by rw [hcolA, hcolC]; exact hX j))
  have hZ_all : ∀ j,
      leftVec (M' *ᵥ joinVec 0 (Pi.single j true)) = leftVec (M *ᵥ joinVec 0 (Pi.single j true)) ∧
      rightVec (M' *ᵥ joinVec 0 (Pi.single j true)) = rightVec (M *ᵥ joinVec 0 (Pi.single j true)) ∧
      s' j = s j := fun j =>
    hsign_eq ((hZ' j).symm.trans (by rw [hcolB, hcolD]; exact hZ j))
  have hMeq : M' = M := by
    have hmul_eq : ∀ v : Fin (n + n) → ZMod 2, M' *ᵥ v = M *ᵥ v := by
      have hcol : ∀ k : Fin (n + n), M' *ᵥ Pi.single k 1 = M *ᵥ Pi.single k 1 := by
        intro k
        cases hk : finSumFinEquiv.symm k with
        | inl j =>
          have hkj : k = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
          have hv : Pi.single k (1 : ZMod 2) = joinVec (Pi.single j true) 0 := by
            funext t; rw [joinVec_apply]
            cases ht : finSumFinEquiv.symm t with
            | inl i =>
              have hti : t = finSumFinEquiv (Sum.inl i) :=
                (Equiv.symm_apply_eq finSumFinEquiv).mp ht
              rw [hti, hkj]
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
            | inr i =>
              have hti : t = finSumFinEquiv (Sum.inr i) :=
                (Equiv.symm_apply_eq finSumFinEquiv).mp ht
              have hne : t ≠ k := by
                rw [hti, hkj]; intro h; exact Sum.inr_ne_inl (finSumFinEquiv.injective h)
              simp [Pi.single_eq_of_ne hne]
          rw [hv, ← joinVec_leftVec_rightVec (M' *ᵥ _), ← joinVec_leftVec_rightVec (M *ᵥ _),
            (hX_all j).1, (hX_all j).2.1]
        | inr j =>
          have hkj : k = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
          have hv : Pi.single k (1 : ZMod 2) = joinVec 0 (Pi.single j true) := by
            funext t; rw [joinVec_apply]
            cases ht : finSumFinEquiv.symm t with
            | inl i =>
              have hti : t = finSumFinEquiv (Sum.inl i) :=
                (Equiv.symm_apply_eq finSumFinEquiv).mp ht
              have hne : t ≠ k := by
                rw [hti, hkj]; intro h; exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
              simp [Pi.single_eq_of_ne hne]
            | inr i =>
              have hti : t = finSumFinEquiv (Sum.inr i) :=
                (Equiv.symm_apply_eq finSumFinEquiv).mp ht
              rw [hti, hkj]
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
          rw [hv, ← joinVec_leftVec_rightVec (M' *ᵥ _), ← joinVec_leftVec_rightVec (M *ᵥ _),
            (hZ_all j).1, (hZ_all j).2.1]
      intro v
      have hv : v = ∑ k : Fin (n + n), v k • Pi.single k (1 : ZMod 2) := by
        funext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hcol k]
    ext i j
    have := congrFun (hmul_eq (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  exact Prod.ext (Subtype.ext hMeq)
    (Prod.ext (funext fun j => (hX_all j).2.2) (funext fun j => (hZ_all j).2.2))

/-- Bijection between the projective `n`-qubit Clifford group `CliffordQuot n` and
`Sp(2n, 𝔽₂) × (Fin n → Bool) × (Fin n → Bool)`. -/
noncomputable def cliffordQuotEquiv (n : ℕ) :
    CliffordQuot n ≃
      {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) // IsSymplectic M} ×
        (Fin n → Bool) × (Fin n → Bool) := by
  let toFun : CliffordQuot n →
      {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) // IsSymplectic M} ×
        (Fin n → Bool) × (Fin n → Bool) :=
    Quotient.lift
      (fun U => Classical.choose (existsUnique_symplectic_signs U.2))
      (fun U V hUV => by
        have hU := Classical.choose_spec (existsUnique_symplectic_signs U.2)
        have hV := Classical.choose_spec (existsUnique_symplectic_signs V.2)
        refine hV.2 _ ⟨fun j => ?_, fun j => ?_⟩
        · rw [← hUV.conj_eq]; exact hU.1.1 j
        · rw [← hUV.conj_eq]; exact hU.1.2 j)
  have hbij : Function.Bijective toFun := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun U V hUV => ?_) hxy
      rw [Quotient.eq (r := cliffordSetoid n)]
      change UpToPhase U.1 V.1
      have hU := (Classical.choose_spec (existsUnique_symplectic_signs U.2)).1
      have hV := (Classical.choose_spec (existsUnique_symplectic_signs V.2)).1
      change Classical.choose (existsUnique_symplectic_signs U.2) =
        Classical.choose (existsUnique_symplectic_signs V.2) at hUV
      apply upToPhase_of_pauli_conj_eq
      · intro j; rw [hU.1 j, hUV, ← hV.1 j]
      · intro j; rw [hU.2 j, hUV, ← hV.2 j]
    · rintro ⟨⟨M, hM⟩, r, s⟩
      rcases exists_clifford_of_symplectic hM r s with
        ⟨L, G₁, G₂, Smid, Sright, _, _, _, _, _, _, hWcl, hWX, hWZ⟩
      let W : unitaryGroup (Fin n → Bool) ℂ :=
        linearPermUnitary L * (czGraphLayer G₁).matrix * (singleQubitLayer Smid).matrix *
          (czGraphLayer G₂).matrix * (singleQubitLayer Sright).matrix
      refine ⟨toCliffordQuot W hWcl, ?_⟩
      change Classical.choose (existsUnique_symplectic_signs hWcl) = (⟨M, hM⟩, r, s)
      exact ((Classical.choose_spec (existsUnique_symplectic_signs hWcl)).2
        (⟨M, hM⟩, r, s) ⟨hWX, hWZ⟩).symm
  exact Equiv.ofBijective toFun hbij

/-- `CliffordQuot n` is finite, with cardinality `|Sp(2n, 𝔽₂)| * 4^n`. -/
@[instance_reducible]
noncomputable def cliffordQuotFintype (n : ℕ) : Fintype (CliffordQuot n) :=
  let _ : DecidablePred (IsSymplectic (n := n)) := Classical.decPred _
  Fintype.ofEquiv _ (cliffordQuotEquiv n).symm

theorem card_cliffordQuot (n : ℕ) :
    @Fintype.card (CliffordQuot n) (cliffordQuotFintype n) =
      @Fintype.card {M : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2) // IsSymplectic M}
        (let _ : DecidablePred (IsSymplectic (n := n)) := Classical.decPred _; inferInstance) *
        4 ^ n := by
  let _ : DecidablePred (IsSymplectic (n := n)) := Classical.decPred _
  let _ : Fintype (CliffordQuot n) := cliffordQuotFintype n
  rw [Fintype.card_congr (cliffordQuotEquiv n), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
  norm_num

end Papers.arxiv_2510_04921
