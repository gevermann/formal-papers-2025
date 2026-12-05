module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.DecZX.Fourier

/-!
# Fourier Normal Form Discarding via Rule `L` (Section 5.2, Part 2)

This module completes Proposition 8 (`prop:lfnf`, `main.tex:396-398, 557-572`) by reducing a
discarded wire on a full-support Fourier normal form back into Fourier normal form via Rule `L`:
- `fnf_discard_last`: discarding the last wire of `fnf (n + 1) Λ lam` via `gSpider 1 0 1`.
- `fnf_discard_gDiscard`: discarding the last `m` wires of `fnf (n + m) Λ lam` via `gDiscard m`.
- `prop_lfnf`: bundled statement of all four reductions in Proposition 8 (`prop:lfnf`).
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

/-! ### Splitting nonzero `(n + 1)`-bit vectors for Rule `L` reduction -/

private theorem splitBasis_zero (n m : ℕ) : splitBasis n m 0 = (0, 0) :=
  Prod.ext (by funext i; simp [splitBasis_apply_fst]) (by funext j; simp [splitBasis_apply_snd])

private noncomputable def splitSubsetEquiv (n : ℕ) :
    Fin ((2 ^ n - 1) + (1 + (2 ^ n - 1))) ≃ Fin (2 ^ (n + 1) - 1) :=
  let m := 2 ^ n - 1
  have hm_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  let toSub : Fin (m + (1 + m)) → { y : QubitBasis (n + 1) // y ≠ 0 } := fun i ↦
    if h1 : i.val < m then
      ⟨(splitBasis n 1).symm ((nonzeroBasisEquiv n ⟨i.val, h1⟩).1, 0), fun h0 ↦
        (nonzeroBasisEquiv n ⟨i.val, h1⟩).2 (by
          have := congrArg (fun v ↦ (splitBasis n 1 v).1) h0
          rw [Equiv.apply_symm_apply, splitBasis_zero] at this
          exact this)⟩
    else if h2 : i.val = m then
      ⟨(splitBasis n 1).symm (0, fun _ ↦ 1), fun h0 ↦ by
        have := congrArg (fun v ↦ (splitBasis n 1 v).2 0) h0
        rw [Equiv.apply_symm_apply, splitBasis_zero] at this
        exact one_ne_zero this⟩
    else
      ⟨(splitBasis n 1).symm ((nonzeroBasisEquiv n ⟨i.val - (m + 1), by omega⟩).1, fun _ ↦ 1),
        fun h0 ↦ by
          have := congrArg (fun v ↦ (splitBasis n 1 v).2 0) h0
          rw [Equiv.apply_symm_apply, splitBasis_zero] at this
          exact one_ne_zero this⟩
  let ofSub : { y : QubitBasis (n + 1) // y ≠ 0 } → Fin (m + (1 + m)) := fun y ↦
    let x := (splitBasis n 1 y.1).1
    let b := (splitBasis n 1 y.1).2
    if hb : b 0 = 0 then
      have hx : x ≠ 0 := fun hx0 ↦ y.2 (by
        apply (splitBasis n 1).injective
        rw [splitBasis_zero]
        exact Prod.ext hx0 (by funext j; fin_cases j; exact hb))
      Fin.castAdd (1 + m) ((nonzeroBasisEquiv n).symm ⟨x, hx⟩)
    else if hx : x = 0 then
      Fin.natAdd m (Fin.castAdd m (0 : Fin 1))
    else
      Fin.natAdd m (Fin.natAdd 1 ((nonzeroBasisEquiv n).symm ⟨x, hx⟩))
  let e : Fin (m + (1 + m)) ≃ { y : QubitBasis (n + 1) // y ≠ 0 } :=
    { toFun := toSub
      invFun := ofSub
      left_inv := fun i ↦ by
        dsimp only [toSub, ofSub]
        by_cases h1 : i.val < m
        · simp only [h1, ↓reduceDIte, Equiv.apply_symm_apply, Pi.zero_apply, Subtype.coe_eta,
            Equiv.symm_apply_apply]
          exact Fin.ext rfl
        · by_cases h2 : i.val = m
          · simp only [h2, lt_self_iff_false, ↓reduceDIte, Equiv.apply_symm_apply, one_ne_zero]
            exact Fin.ext (by simp [h2])
          · simp only [h1, h2, ↓reduceDIte, Equiv.apply_symm_apply, one_ne_zero,
              (nonzeroBasisEquiv n ⟨i.val - (m + 1), by omega⟩).2, Subtype.coe_eta,
              Equiv.symm_apply_apply]
            exact Fin.ext (by simp; omega)
      right_inv := fun y ↦ by
        dsimp only [toSub, ofSub]
        by_cases hb : (splitBasis n 1 y.1).2 0 = 0
        · simp only [hb, ↓reduceDIte]
          have hx : (splitBasis n 1 y.1).1 ≠ 0 := fun hx0 ↦ y.2 (by
            apply (splitBasis n 1).injective
            rw [splitBasis_zero]
            exact Prod.ext hx0 (by funext j; fin_cases j; exact hb))
          have hk : (Fin.castAdd (1 + m) ((nonzeroBasisEquiv n).symm
              ⟨(splitBasis n 1 y.1).1, hx⟩)).val < m :=
            ((nonzeroBasisEquiv n).symm ⟨(splitBasis n 1 y.1).1, hx⟩).isLt
          rw [dite_eq_left hk]
          apply Subtype.ext
          apply (splitBasis n 1).injective
          rw [Equiv.apply_symm_apply]
          refine Prod.ext ?_ ?_
          · have hkeq : (⟨(Fin.castAdd (1 + m) ((nonzeroBasisEquiv n).symm
                ⟨(splitBasis n 1 y.1).1, hx⟩)).val, hk⟩ : Fin m) =
                (nonzeroBasisEquiv n).symm ⟨(splitBasis n 1 y.1).1, hx⟩ := Fin.ext rfl
            rw [hkeq]
            exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
          · funext j; fin_cases j; exact hb.symm
        · have hb1 : (splitBasis n 1 y.1).2 0 = 1 :=
            (zmod2_eq_zero_or_one ((splitBasis n 1 y.1).2 0)).resolve_left hb
          by_cases hx : (splitBasis n 1 y.1).1 = 0
          · simp only [hb, hx, ↓reduceDIte]
            have heq : (Fin.natAdd m (Fin.castAdd m (0 : Fin 1))).val = m := by simp
            simp only [heq, lt_self_iff_false, ↓reduceDIte]
            apply Subtype.ext
            apply (splitBasis n 1).injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext hx.symm (by funext j; fin_cases j; exact hb1.symm)
          · simp only [hb, hx, ↓reduceDIte]
            have hlt : ¬ (Fin.natAdd m (Fin.natAdd 1
                ((nonzeroBasisEquiv n).symm ⟨(splitBasis n 1 y.1).1, hx⟩))).val < m := by simp
            have hne : (Fin.natAdd m (Fin.natAdd 1
                ((nonzeroBasisEquiv n).symm ⟨(splitBasis n 1 y.1).1, hx⟩))).val ≠ m := by simp
            rw [dite_eq_right hlt, dite_eq_right hne]
            apply Subtype.ext
            apply (splitBasis n 1).injective
            rw [Equiv.apply_symm_apply]
            refine Prod.ext ?_ (by funext j; fin_cases j; exact hb1.symm)
            have hkeq : (⟨(Fin.natAdd m (Fin.natAdd 1 ((nonzeroBasisEquiv n).symm
                  ⟨(splitBasis n 1 y.1).1, hx⟩))).val - (m + 1), by
                have := ((nonzeroBasisEquiv n).symm ⟨(splitBasis n 1 y.1).1, hx⟩).isLt
                simp; omega⟩ : Fin m) =
                (nonzeroBasisEquiv n).symm ⟨(splitBasis n 1 y.1).1, hx⟩ :=
              Fin.ext (by simp; omega)
            rw [hkeq]
            exact congrArg Subtype.val (Equiv.apply_symm_apply _ _) }
  e.trans (nonzeroBasisEquiv (n + 1)).symm

private theorem splitSubsetEquiv_castAdd (n : ℕ) (i : Fin (2 ^ n - 1)) :
    (nonzeroBasisEquiv (n + 1) (splitSubsetEquiv n (Fin.castAdd (1 + (2 ^ n - 1)) i))).1 =
      (splitBasis n 1).symm ((nonzeroBasisEquiv n i).1, 0) := by
  have hi : (Fin.castAdd (1 + (2 ^ n - 1)) i).val < 2 ^ n - 1 := i.isLt
  simp only [splitSubsetEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk, hi,
    ↓reduceDIte]
  rfl

private theorem splitSubsetEquiv_mid (n : ℕ) :
    (nonzeroBasisEquiv (n + 1)
      (splitSubsetEquiv n (Fin.natAdd (2 ^ n - 1) (Fin.castAdd (2 ^ n - 1) 0)))).1 =
      (splitBasis n 1).symm (0, fun _ ↦ 1) := by
  have h2 : (Fin.natAdd (2 ^ n - 1) (Fin.castAdd (2 ^ n - 1) (0 : Fin 1))).val = 2 ^ n - 1 := by
    simp
  simp only [splitSubsetEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk, h2,
    lt_self_iff_false, ↓reduceDIte]

private theorem splitSubsetEquiv_last (n : ℕ) (i : Fin (2 ^ n - 1)) :
    (nonzeroBasisEquiv (n + 1)
      (splitSubsetEquiv n (Fin.natAdd (2 ^ n - 1) (Fin.natAdd 1 i)))).1 =
      (splitBasis n 1).symm ((nonzeroBasisEquiv n i).1, fun _ ↦ 1) := by
  have h1 : ¬ (Fin.natAdd (2 ^ n - 1) (Fin.natAdd 1 i)).val < 2 ^ n - 1 := by simp
  have h2 : (Fin.natAdd (2 ^ n - 1) (Fin.natAdd 1 i)).val ≠ 2 ^ n - 1 := by simp
  simp only [splitSubsetEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk, h1, h2,
    ↓reduceDIte]
  have hidx : (⟨(Fin.natAdd (2 ^ n - 1) (Fin.natAdd 1 i)).val - (2 ^ n - 1 + 1), by
      have := i.isLt; simp; omega⟩ : Fin (2 ^ n - 1)) = i := Fin.ext (by simp; omega)
  rw [hidx]

namespace DiagramEq

/-- Case 4 of Proposition 8 (`prop:lfnf`, `main.tex:396-398, 557-572`): discarding the last wire of
a full-support Fourier normal form by `gSpider 1 0 1` reduces via Rule `L` to a full-support
Fourier normal form on `n` wires. -/
theorem fnf_discard_last {n : ℕ} (Λ : ℝ≥0) (hΛ : 0 < Λ) (lam : Fin (2 ^ (n + 1) - 1) → ℝ≥0)
    (hlam : ∀ j, 0 < lam j) :
    ∃ (Λ' : ℝ≥0) (lam' : Fin (2 ^ n - 1) → ℝ≥0),
      0 < Λ' ∧ (∀ j, 0 < lam' j) ∧
      seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gSpider 1 0 1))) ≋
        fnf Λ' lam' := by
  set m : ℕ := 2 ^ n - 1
  have hm_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hm : m + (1 + m) = 2 ^ (n + 1) - 1 := by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega
  let e : Fin (m + (1 + m)) ≃ Fin (2 ^ (n + 1) - 1) := splitSubsetEquiv n
  let M_A : Matrix (Fin m) (Fin (n + 1)) (ZMod 2) := stackCols (subsetMat n)ᵀ 0
  let M_B : Matrix (Fin 1) (Fin (n + 1)) (ZMod 2) :=
    stackCols 0 (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
  let ones : Matrix (Fin m) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  let M_C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2) := stackCols (subsetMat n)ᵀ ones
  let M_BC : Matrix (Fin (1 + m)) (Fin (n + 1)) (ZMod 2) := stackRows M_B M_C
  let M_full : Matrix (Fin (m + (1 + m))) (Fin (n + 1)) (ZMod 2) := stackRows M_A M_BC
  let σ : Equiv.Perm (Fin (2 ^ (n + 1) - 1)) := (finCongr hm).symm.trans e
  have hM_eq : (subsetMat (n + 1))ᵀ =
      permMat σ * (M_full.reindex (finCongr hm) (Equiv.refl (Fin (n + 1)))) := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm r)]
    · simp only [permMat_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        Matrix.transpose_apply, subsetMat_apply]
      set i : Fin (m + (1 + m)) := (finCongr hm).symm (σ.symm r)
      have hr : r = e i := by dsimp only [i, σ]; simp
      rw [hr]
      by_cases h1 : i.val < m
      · have hi : i = Fin.castAdd (1 + m) ⟨i.val, h1⟩ := Fin.ext rfl
        rw [hi, splitSubsetEquiv_castAdd]
        dsimp only [M_full, M_A]
        rw [stackRows_castAdd]
        by_cases hc : c.val < n
        · have hc_eq : c = Fin.castAdd 1 ⟨c.val, hc⟩ := Fin.ext rfl
          rw [splitBasis_symm_apply_lt _ _ _ hc]
          conv_rhs => rw [hc_eq, stackCols_castAdd]
          simp [subsetMat_apply]
        · have hc_eq : c = Fin.natAdd n (0 : Fin 1) := Fin.ext (by have := c.isLt; simp; omega)
          rw [hc_eq, splitBasis_symm_apply_ge _ _ _ (by simp), stackCols_natAdd]
          simp
      · by_cases h2 : i.val = m
        · have hi : i = Fin.natAdd m (Fin.castAdd m (0 : Fin 1)) := Fin.ext (by simp [h2])
          rw [hi, splitSubsetEquiv_mid]
          dsimp only [M_full, M_BC, M_B]
          rw [stackRows_natAdd, stackRows_castAdd]
          by_cases hc : c.val < n
          · have hc_eq : c = Fin.castAdd 1 ⟨c.val, hc⟩ := Fin.ext rfl
            rw [splitBasis_symm_apply_lt _ _ _ hc]
            conv_rhs => rw [hc_eq, stackCols_castAdd]
            simp
          · have hc_eq : c = Fin.natAdd n (0 : Fin 1) := Fin.ext (by have := c.isLt; simp; omega)
            rw [hc_eq, splitBasis_symm_apply_ge _ _ _ (by simp), stackCols_natAdd]
            simp
        · have h3 : i.val - m - 1 < m := by have := i.isLt; omega
          have hi : i = Fin.natAdd m (Fin.natAdd 1 ⟨i.val - m - 1, h3⟩) :=
            Fin.ext (by simp; omega)
          rw [hi, splitSubsetEquiv_last]
          dsimp only [M_full, M_BC, M_C, ones]
          rw [stackRows_natAdd, stackRows_natAdd]
          by_cases hc : c.val < n
          · have hc_eq : c = Fin.castAdd 1 ⟨c.val, hc⟩ := Fin.ext rfl
            rw [splitBasis_symm_apply_lt _ _ _ hc]
            conv_rhs => rw [hc_eq, stackCols_castAdd]
            simp [subsetMat_apply]
          · have hc_eq : c = Fin.natAdd n (0 : Fin 1) := Fin.ext (by have := c.isLt; simp; omega)
            rw [hc_eq, splitBasis_symm_apply_ge _ _ _ (by simp), stackCols_natAdd]
            simp
    · intro k _ hk
      have hne : r ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [permMat_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let lamA : Fin m → ℝ≥0 := fun i ↦ lam (e (Fin.castAdd (1 + m) i))
  let lamBC : Fin (1 + m) → ℝ≥0 := fun i ↦ lam (e (Fin.natAdd m i))
  let lam0 : ℝ≥0 := lam (e (Fin.natAdd m (Fin.castAdd m 0)))
  let mu : Fin m → ℝ≥0 := fun i ↦ lam (e (Fin.natAdd m (Fin.natAdd 1 i)))
  have hlam0_pos : 0 < lam0 := hlam _
  have hmu_pos : ∀ i, 0 < mu i := fun i ↦ hlam _
  have hlamA_pos : ∀ i, 0 < lamA i := fun i ↦ hlam _
  have hS1_er : seq (gUniform 1)
        (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 1) wire))) ≋
      scaleDiag 2 (gSpider 0 1 1) := by
    have hgu1 : gUniform 1 ≋ scaleDiag 2 (gSpider 0 1 1) := gUniform_one_eq
    have hg1 : gCopy 1 ≋ gSpider 1 2 1 :=
      trans (gCopy_succ_eq 0) (trans (seq_cong (par_empty_left _) (midSwapBlock_zero_b 0 1 1))
        (seq_id_right _))
    calc seq (gUniform 1)
            (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 1) wire)))
        ≋ seq (scaleDiag 2 (gSpider 0 1 1)) wire :=
          seq_cong hgu1 (trans (seq_cong hg1 (refl _)) gSpider_copy_erase_left)
      _ ≋ scaleDiag 2 (gSpider 0 1 1) :=
          trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong 2 (seq_wire_right _))
  have hperm_E : seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam) ≋
      seq (matArrow M_full) (gEffects (lam ∘ e)) := by
    have h1 : seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam) ≋
        seq (matArrow (M_full.reindex (finCongr hm) (Equiv.refl (Fin (n + 1)))))
          (gEffects (lam ∘ σ)) := by
      rw [hM_eq]
      calc seq (matArrow (permMat σ * (M_full.reindex (finCongr hm) (Equiv.refl _)))) (gEffects lam)
          ≋ seq (matArrow (M_full.reindex (finCongr hm) (Equiv.refl _)))
              (seq (permDiag σ) (gEffects lam)) :=
            trans (seq_cong (trans (symm (matArrow_mul _ _))
              (seq_cong (refl _) (matArrow_perm σ))) (refl _)) (seq_assoc _ _ _)
        _ ≋ seq (matArrow (M_full.reindex (finCongr hm) (Equiv.refl _))) (gEffects (lam ∘ σ)) :=
            seq_cong (refl _) (gEffects_perm σ lam)
    have h2 : seq (matArrow (M_full.reindex (finCongr hm) (Equiv.refl (Fin (n + 1)))))
          (gEffects (lam ∘ σ)) ≋
        seq (matArrow M_full) (gEffects (lam ∘ e)) := by
      have hre := matArrow_reindex hm (rfl : n + 1 = n + 1) M_full
      have heq_f : (lam ∘ σ) ∘ finCongr hm = lam ∘ e := by funext i; simp [σ]
      have hg : castDiag hm.symm rfl (gEffects (lam ∘ σ)) = gEffects (lam ∘ e) := by
        have h := gEffects_cast hm (lam ∘ σ)
        rw [heq_f] at h
        rw [← h, castDiag_comp]
        rfl
      calc seq (matArrow (M_full.reindex (finCongr hm) (Equiv.refl (Fin (n + 1)))))
              (gEffects (lam ∘ σ))
          ≋ seq (castDiag rfl hm (matArrow M_full)) (gEffects (lam ∘ σ)) :=
            seq_cong hre (refl _)
        _ = seq (matArrow M_full) (castDiag hm.symm rfl (gEffects (lam ∘ σ))) :=
            seq_castDiag_mid hm (matArrow M_full) (gEffects (lam ∘ σ))
        _ = seq (matArrow M_full) (gEffects (lam ∘ e)) := by rw [hg]
    exact trans h1 h2
  have hE_A : seq (matArrow M_A) (gEffects lamA) ≋
      castDiag rfl (by omega : 0 + 0 = 0)
        (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA)) (gDiscard 1)) := by
    calc seq (matArrow M_A) (gEffects lamA)
        ≋ seq (castDiag rfl (Nat.add_zero m) (par (matArrow (subsetMat n)ᵀ) (gDiscard 1)))
            (castDiag (Nat.add_zero m) (by omega : 0 + 0 = 0) (par (gEffects lamA) empty)) :=
          seq_cong (matArrow_pad_right (subsetMat n)ᵀ 1) (symm (par_empty_right (gEffects lamA)))
      _ = castDiag rfl (by omega : 0 + 0 = 0)
            (seq (par (matArrow (subsetMat n)ᵀ) (gDiscard 1)) (par (gEffects lamA) empty)) :=
          (castDiag_seq rfl (Nat.add_zero m) (by omega : 0 + 0 = 0) _ _).symm
      _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
            (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA)) (gDiscard 1)) :=
          castDiag_cong rfl _ (trans (interchange _ _ _ _) (par_cong (refl _) (seq_id_right _)))
  have hE_B : seq (matArrow M_B) (gEffects (fun _ : Fin 1 ↦ lam0)) ≋
      castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 lam0)) := by
    have hg1 : gEffects (fun _ : Fin 1 ↦ lam0) ≋ gSpider 1 0 lam0 := par_empty_left _
    calc seq (matArrow M_B) (gEffects (fun _ : Fin 1 ↦ lam0))
        ≋ seq (castDiag rfl (Nat.zero_add 1) (par (gDiscard n) (idDiag 1)))
            (castDiag (Nat.zero_add 1) (by omega : 0 + 0 = 0) (par empty (gSpider 1 0 lam0))) :=
          seq_cong (trans (matArrow_pad_left n (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))
            (castDiag_cong rfl (Nat.zero_add 1) (par_cong (refl _) (matArrow_one 1))))
            (trans hg1 (symm (par_empty_left (gSpider 1 0 lam0))))
      _ = castDiag rfl (by omega : 0 + 0 = 0)
            (seq (par (gDiscard n) (idDiag 1)) (par empty (gSpider 1 0 lam0))) :=
          (castDiag_seq rfl (Nat.zero_add 1) (by omega : 0 + 0 = 0) _ _).symm
      _ ≋ castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 lam0)) :=
          castDiag_cong rfl _ (trans (interchange _ _ _ _)
            (par_cong (seq_id_right _) (seq_id_left _)))
  have hE_C : seq (matArrow M_C) (gEffects mu) ≋
      seq (par (matArrow (subsetMat n)ᵀ) (matArrow ones)) (seq (rXor m) (gEffects mu)) :=
    trans (seq_cong (matArrow_colStack (subsetMat n)ᵀ ones) (refl _)) (seq_assoc _ _ _)
  have hsplit_full : seq (matArrow M_full) (gEffects (lam ∘ e)) ≋
      seq (gCopy (n + 1))
        (castDiag rfl (by omega : 0 + 0 = 0)
          (par (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA)) (gDiscard 1)))
            (seq (matArrow M_BC) (gEffects lamBC)))) := by
    have hg := gEffects_add (a := m) (b := 1 + m) (lam ∘ e)
    calc seq (matArrow M_full) (gEffects (lam ∘ e))
        ≋ seq (gCopy (n + 1))
            (seq (par (matArrow M_A) (matArrow M_BC))
              (castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects lamA) (gEffects lamBC)))) :=
          trans (seq_cong (matArrow_fromRows M_A M_BC) hg) (seq_assoc _ _ _)
      _ = seq (gCopy (n + 1))
            (castDiag rfl (by omega : 0 + 0 = 0)
              (seq (par (matArrow M_A) (matArrow M_BC))
                (par (gEffects lamA) (gEffects lamBC)))) := by
          rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)]; rfl
      _ ≋ seq (gCopy (n + 1))
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (castDiag rfl (by omega : 0 + 0 = 0)
                  (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA)) (gDiscard 1)))
                (seq (matArrow M_BC) (gEffects lamBC)))) :=
          seq_cong (refl _) (castDiag_cong rfl _
            (trans (interchange _ _ _ _) (par_cong hE_A (refl _))))
  have hsplit_BC : seq (matArrow M_BC) (gEffects lamBC) ≋
      seq (gCopy (n + 1))
        (castDiag rfl (by omega : 0 + 0 = 0)
          (par (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 lam0)))
            (seq (matArrow M_C) (gEffects mu)))) := by
    have hg := gEffects_add (a := 1) (b := m) lamBC
    have hf1 : (fun i : Fin 1 ↦ lamBC (Fin.castAdd m i)) = fun _ ↦ lam0 := by
      funext i; fin_cases i; rfl
    rw [hf1] at hg
    calc seq (matArrow M_BC) (gEffects lamBC)
        ≋ seq (gCopy (n + 1))
            (seq (par (matArrow M_B) (matArrow M_C))
              (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gEffects (fun _ : Fin 1 ↦ lam0)) (gEffects mu)))) :=
          trans (seq_cong (matArrow_fromRows M_B M_C) hg) (seq_assoc _ _ _)
      _ = seq (gCopy (n + 1))
            (castDiag rfl (by omega : 0 + 0 = 0)
              (seq (par (matArrow M_B) (matArrow M_C))
                (par (gEffects (fun _ : Fin 1 ↦ lam0)) (gEffects mu)))) := by
          rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)]; rfl
      _ ≋ seq (gCopy (n + 1))
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 lam0)))
                (seq (matArrow M_C) (gEffects mu)))) :=
          seq_cong (refl _) (castDiag_cong rfl _
            (trans (interchange _ _ _ _) (par_cong hE_B (refl _))))
  have hwire_er : seq (scaleDiag 2 (gSpider 0 1 1))
        (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gDiscard 1) wire))) ≋
      scaleDiag 2 (gSpider 0 1 1) := by
    have hg1 : gCopy 1 ≋ gSpider 1 2 1 :=
      trans (gCopy_succ_eq 0) (trans (seq_cong (par_empty_left _) (midSwapBlock_zero_b 0 1 1))
        (seq_id_right _))
    have hd1 : gDiscard 1 ≋ gSpider 1 0 1 := par_empty_left _
    calc seq (scaleDiag 2 (gSpider 0 1 1))
            (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gDiscard 1) wire)))
        ≋ scaleDiag 2 (seq (gSpider 0 1 1) wire) :=
          trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong 2 (seq_cong (refl _)
            (trans (seq_cong hg1 (castDiag_cong rfl (Nat.zero_add 1) (par_cong hd1 (refl _))))
              gSpider_copy_erase_left)))
      _ ≋ scaleDiag 2 (gSpider 0 1 1) := scaleDiag_cong 2 (seq_wire_right _)
  have hwire_lam0 : seq (scaleDiag 2 (gSpider 0 1 1))
        (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 lam0) wire))) ≋
      scaleDiag 2 (gSpider 0 1 lam0) := by
    have hg1 : gCopy 1 ≋ gSpider 1 2 1 :=
      trans (gCopy_succ_eq 0) (trans (seq_cong (par_empty_left _) (midSwapBlock_zero_b 0 1 1))
        (seq_id_right _))
    have hcopy : seq (gSpider 0 1 1) (gSpider 1 2 1) ≋ gSpider 0 2 1 := by
      have h := f1 0 0 0 2 1 1; rw [one_mul] at h
      exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) h
    have hfuse_l : seq (gSpider 0 2 1)
          (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 lam0) wire)) ≋
        gSpider 0 1 lam0 := by
      have hsw : seq (gSpider 0 2 1) swap ≋ gSpider 0 2 1 :=
        trans (seq_cong (refl _) (symm perm_swap)) (gSpider_perm_out 1 _)
      have hnat : seq swap (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 lam0) wire)) ≋
          castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 lam0)) := by
        have h1 := symm (perm_nat_par wire (gSpider 1 0 lam0))
        have hsw1 : swap ≋ swapBlock 1 1 := symm swapBlock_one_one
        have hsw0 : swapBlock 1 0 ≋ idDiag 1 := swapBlock_zero_right 1
        have hc := castDiag_cong (rfl : 2 = 2) (Nat.zero_add 1) h1
        have hL : castDiag (rfl : 2 = 2) (Nat.zero_add 1)
            (seq (swapBlock 1 1) (par (gSpider 1 0 lam0) wire)) =
            seq (swapBlock 1 1) (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 lam0) wire)) :=
          rfl
        have hR : castDiag (rfl : 2 = 2) (Nat.zero_add 1)
            (seq (par wire (gSpider 1 0 lam0)) (swapBlock 1 0)) =
            seq (castDiag rfl (Nat.add_zero 1) (par wire (gSpider 1 0 lam0)))
              (castDiag (Nat.add_zero 1) (Nat.zero_add 1) (swapBlock 1 0)) :=
          castDiag_seq (rfl : 2 = 2) (Nat.add_zero 1) (Nat.zero_add 1) _ _
        rw [hL, hR] at hc
        exact trans (seq_cong hsw1 (refl _)) (trans hc (trans (seq_cong (refl _) hsw0)
          (seq_id_right _)))
      have hf := f1 0 1 0 0 1 lam0
      rw [one_mul] at hf
      have hL : par (gSpider 0 2 1) (idDiag 0) ≋ gSpider 0 2 1 := par_empty_right _
      have hR : par (idDiag 1) (gSpider 1 0 lam0) ≋ par wire (gSpider 1 0 lam0) :=
        par_cong idDiag_one (refl _)
      have hfc := castDiag_cong (Nat.add_zero 0) (Nat.add_zero 1)
        (trans (seq_cong (symm hL) (castDiag_cong _ _ (symm hR))) hf)
      rw [castDiag_seq (Nat.add_zero 0) rfl (Nat.add_zero 1)] at hfc
      exact trans (seq_cong (symm hsw) (refl _))
        (trans (seq_assoc _ _ _) (trans (seq_cong (refl _) hnat) hfc))
    calc seq (scaleDiag 2 (gSpider 0 1 1))
            (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 lam0) wire)))
        ≋ scaleDiag 2
            (seq (seq (gSpider 0 1 1) (gSpider 1 2 1))
              (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 lam0) wire))) :=
          trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong 2
            (trans (seq_cong (refl _) (seq_cong hg1 (refl _))) (symm (seq_assoc _ _ _))))
      _ ≋ scaleDiag 2 (gSpider 0 1 lam0) :=
          scaleDiag_cong 2 (trans (seq_cong hcopy (refl _)) hfuse_l)
  set s : ℝ≥0 := 1 + lam0 * ∏ i : Fin m, mu i
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one le_self_add
  set ν : Fin (2 ^ m - 1) → ℝ≥0 := fourierParamNNReal (ruleLVec lam0 mu)
  have hν_pos : ∀ k, 0 < ν k := fun k ↦ fourierParam_pos (ruleLVec_pos hmu_pos) _
  set ν' : Fin m → ℝ≥0 := fun k ↦
    ∏ i : Fin (2 ^ m - 1),
      if (fun j ↦ ((subsetMat m)ᵀ * (subsetMat n)ᵀ) i j) = (nonzeroBasisEquiv n k).1
      then ν i else 1
  have hν'_pos : ∀ k, 0 < ν' k := fun k ↦ Finset.prod_pos fun i _ ↦ by
    split_ifs; exacts [hν_pos i, zero_lt_one]
  have hBC_ruleL : seq (castDiag (Nat.add_zero n) rfl
        (par (idDiag n) (scaleDiag 2 (gSpider 0 1 1))))
        (seq (matArrow M_BC) (gEffects lamBC)) ≋
      scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects ν')) := by
    have hstep1 : seq (castDiag (Nat.add_zero n) rfl
          (par (idDiag n) (scaleDiag 2 (gSpider 0 1 1))))
          (seq (matArrow M_BC) (gEffects lamBC)) ≋
        seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
          (seq (matArrow M_C) (gEffects mu)) := by
      have h1 := trans (seq_cong (refl _) hsplit_BC)
        (gCopy_add_par_effects (scaleDiag 2 (gSpider 0 1 1)) (gDiscard n) (gSpider 1 0 lam0)
          (seq (matArrow M_C) (gEffects mu)))
      have h2 : seq (gCopy n)
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (gDiscard n)
                (seq (castDiag (Nat.add_zero n) rfl
                    (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
                  (seq (matArrow M_C) (gEffects mu))))) ≋
          seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
            (seq (matArrow M_C) (gEffects mu)) := by
        set F : DecZX n 0 :=
          seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
            (seq (matArrow M_C) (gEffects mu))
        have hfac : castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) F) ≋
            seq (castDiag rfl (Nat.zero_add n) (par (gDiscard n) (idDiag n))) F := by
          have hp : par (gDiscard n) F ≋ seq (par (gDiscard n) (idDiag n)) (par empty F) :=
            trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
              (symm (interchange _ _ _ _))
          have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) hp
          rw [castDiag_seq rfl (Nat.zero_add n) (by omega : 0 + 0 = 0)] at hc
          exact trans hc (seq_cong (refl _) (par_empty_left F))
        exact trans (seq_cong (refl _) hfac)
          (trans (symm (seq_assoc _ _ _))
            (trans (seq_cong (gCopy_gDiscard_left n) (refl _)) (seq_id_left _)))
      exact trans h1 (trans (seq_cong (refl _) (castDiag_cong rfl _
        (par_cong (refl _) (seq_cong (castDiag_cong (Nat.add_zero n) rfl
          (par_cong (refl _) hwire_lam0)) (refl _))))) h2)
    have htoL : seq (castDiag (Nat.add_zero n) rfl
          (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
          (seq (matArrow M_C) (gEffects mu)) ≋
        seq (matArrow (subsetMat n)ᵀ) (ruleLLHS m lam0 mu) := by
      have hprep : seq (castDiag (Nat.add_zero n) rfl
            (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
            (par (matArrow (subsetMat n)ᵀ) (matArrow ones)) ≋
          seq (matArrow (subsetMat n)ᵀ)
            (castDiag (by omega : m + 0 = m) rfl
              (par (idDiag m) (seq (scaleDiag 2 (gSpider 0 1 lam0)) (matArrow ones)))) := by
        have hc : seq (castDiag (Nat.add_zero n) rfl
              (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
              (par (matArrow (subsetMat n)ᵀ) (matArrow ones)) =
            castDiag (Nat.add_zero n) rfl
              (seq (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0)))
                (par (matArrow (subsetMat n)ᵀ) (matArrow ones))) :=
          (castDiag_seq (Nat.add_zero n) rfl rfl _ _).symm
        have hfac : castDiag (Nat.add_zero n) rfl
              (par (matArrow (subsetMat n)ᵀ)
                (seq (scaleDiag 2 (gSpider 0 1 lam0)) (matArrow ones))) ≋
            seq (matArrow (subsetMat n)ᵀ)
              (castDiag (by omega : m + 0 = m) rfl
                (par (idDiag m) (seq (scaleDiag 2 (gSpider 0 1 lam0)) (matArrow ones)))) := by
          have hp : par (matArrow (subsetMat n)ᵀ)
                (seq (scaleDiag 2 (gSpider 0 1 lam0)) (matArrow ones)) ≋
              seq (par (matArrow (subsetMat n)ᵀ) empty)
                (par (idDiag m) (seq (scaleDiag 2 (gSpider 0 1 lam0)) (matArrow ones))) :=
            trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
              (symm (interchange _ _ _ _))
          have h1 := castDiag_cong (Nat.add_zero n) rfl hp
          rw [castDiag_seq (Nat.add_zero n) (by omega : m + 0 = m) rfl] at h1
          exact trans h1 (seq_cong (par_empty_right _) (refl _))
        rw [hc]
        exact trans (castDiag_cong (Nat.add_zero n) rfl
          (trans (interchange _ _ _ _) (par_cong (seq_id_left _) (refl _)))) hfac
      calc seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
              (seq (matArrow M_C) (gEffects mu))
          ≋ seq (seq (castDiag (Nat.add_zero n) rfl
                (par (idDiag n) (scaleDiag 2 (gSpider 0 1 lam0))))
                (par (matArrow (subsetMat n)ᵀ) (matArrow ones)))
              (seq (rXor m) (gEffects mu)) :=
            trans (seq_cong (refl _) hE_C) (symm (seq_assoc _ _ _))
        _ ≋ seq (matArrow (subsetMat n)ᵀ) (ruleLLHS m lam0 mu) :=
            trans (seq_cong hprep (refl _)) (seq_assoc _ _ _)
    calc seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (gSpider 0 1 1))))
            (seq (matArrow M_BC) (gEffects lamBC))
        ≋ seq (matArrow (subsetMat n)ᵀ) (ruleLLHS m lam0 mu) := trans hstep1 htoL
      _ ≋ seq (matArrow (subsetMat n)ᵀ) (ruleLRHS m lam0 mu) :=
          seq_cong (refl _) (rule_l hlam0_pos hmu_pos)
      _ ≋ scaleDiag s
            (seq (matArrow (subsetMat n)ᵀ) (seq (matArrow (subsetMat m)ᵀ) (gEffects ν))) :=
          scaleDiag_seq_right _ _ _
      _ ≋ scaleDiag s (seq (matArrow ((subsetMat m)ᵀ * (subsetMat n)ᵀ)) (gEffects ν)) :=
          scaleDiag_cong s (trans (symm (seq_assoc _ _ _)) (seq_cong (matArrow_mul _ _) (refl _)))
      _ ≋ scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects ν')) :=
          scaleDiag_cong s (matArrow_gEffects_to_subsetMat _ ν)
  have hE_tot : seq (castDiag (Nat.add_zero n) rfl
        (par (idDiag n) (seq (gUniform 1)
          (seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gSpider 1 0 1) wire))))))
        (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam)) ≋
      scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k))) := by
    have hfuse : seq (gCopy n)
          (castDiag rfl (by omega : 0 + 0 = 0)
            (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA))
              (seq (matArrow (subsetMat n)ᵀ) (gEffects ν')))) ≋
        seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k)) := by
      have hi := symm (interchange (matArrow (subsetMat n)ᵀ) (matArrow (subsetMat n)ᵀ)
        (gEffects lamA) (gEffects ν'))
      have hic := castDiag_cong rfl (by omega : 0 + 0 = 0) hi
      rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hic
      calc seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA))
                (seq (matArrow (subsetMat n)ᵀ) (gEffects ν'))))
          ≋ seq (seq (gCopy n) (par (matArrow (subsetMat n)ᵀ) (matArrow (subsetMat n)ᵀ)))
              (castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects lamA) (gEffects ν'))) :=
            trans (seq_cong (refl _) hic) (symm (seq_assoc _ _ _))
        _ ≋ seq (matArrow (subsetMat n)ᵀ)
              (seq (gCopy m) (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gEffects lamA) (gEffects ν')))) :=
            trans (seq_cong (symm (matArrow_gCopy (subsetMat n)ᵀ)) (refl _)) (seq_assoc _ _ _)
        _ ≋ seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k)) :=
            seq_cong (refl _) (gEffects_mul lamA ν')
    calc seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) _))
            (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam))
        ≋ seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (gSpider 0 1 1))))
            (seq (matArrow M_full) (gEffects (lam ∘ e))) :=
          seq_cong (castDiag_cong (Nat.add_zero n) rfl (par_cong (refl _) hS1_er)) hperm_E
      _ ≋ seq (gCopy n)
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA))
                (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (scaleDiag 2 (gSpider 0 1 1))))
                  (seq (matArrow M_BC) (gEffects lamBC))))) :=
          trans (trans (seq_cong (refl _) hsplit_full) (gCopy_add_par_effects _ _ _ _))
            (seq_cong (refl _) (castDiag_cong rfl _ (par_cong (refl _)
              (seq_cong (castDiag_cong (Nat.add_zero n) rfl (par_cong (refl _) hwire_er))
                (refl _)))))
      _ ≋ seq (gCopy n)
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA))
                (scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects ν'))))) :=
          seq_cong (refl _) (castDiag_cong rfl _ (par_cong (refl _) hBC_ruleL))
      _ ≋ scaleDiag s
            (seq (gCopy n)
              (castDiag rfl (by omega : 0 + 0 = 0)
                (par (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA))
                  (seq (matArrow (subsetMat n)ᵀ) (gEffects ν'))))) := by
          have hs := trans (castDiag_cong rfl (by omega : 0 + 0 = 0)
            (scaleDiag_par_right s (seq (matArrow (subsetMat n)ᵀ) (gEffects lamA))
              (seq (matArrow (subsetMat n)ᵀ) (gEffects ν'))))
            (by rw [scaleDiag_cast]; exact refl _)
          exact trans (seq_cong (refl _) hs) (scaleDiag_seq_right _ _ _)
      _ ≋ scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k))) :=
          scaleDiag_cong s hfuse
  refine ⟨Λ * s, fun k ↦ lamA k * ν' k, mul_pos hΛ hs_pos,
    fun k ↦ mul_pos (hlamA_pos k) (hν'_pos k), ?_⟩
  rw [fnf_eq_scaleDiag, fnf_eq_scaleDiag]
  calc seq (scaleDiag Λ (seq (gUniform (n + 1)) (seq (gCopy (n + 1))
            (castDiag rfl (Nat.add_zero (n + 1))
              (par (idDiag (n + 1)) (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam)))))))
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gSpider 1 0 1)))
      ≋ scaleDiag Λ
          (seq (gUniform (n + 1))
            (seq (gCopy (n + 1))
              (seq (castDiag rfl (Nat.add_zero (n + 1))
                  (par (idDiag (n + 1)) (seq (matArrow (subsetMat (n + 1))ᵀ) (gEffects lam))))
                (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gSpider 1 0 1)))))) :=
        trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong Λ
          (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _))))
    _ ≋ scaleDiag Λ
          (seq (gUniform n)
            (seq (gCopy n)
              (castDiag rfl (Nat.add_zero n)
                (par (idDiag n)
                  (scaleDiag s
                    (seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k)))))))) :=
        scaleDiag_cong Λ (trans (gUniform_gCopy_apply_last_effect _ _)
          (seq_cong (refl _) (seq_cong (refl _)
            (castDiag_cong rfl (Nat.add_zero n) (par_cong (refl _) hE_tot)))))
    _ ≋ scaleDiag (Λ * s)
          (seq (gUniform n)
            (seq (gCopy n)
              (castDiag rfl (Nat.add_zero n)
                (par (idDiag n)
                  (seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k))))))) := by
        have hs1 : castDiag rfl (Nat.add_zero n)
              (par (idDiag n) (scaleDiag s
                (seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k))))) ≋
            scaleDiag s (castDiag rfl (Nat.add_zero n)
              (par (idDiag n)
                (seq (matArrow (subsetMat n)ᵀ) (gEffects (fun k ↦ lamA k * ν' k))))) :=
          trans (castDiag_cong rfl (Nat.add_zero n) (scaleDiag_par_right s _ _))
            (by rw [scaleDiag_cast]; exact refl _)
        have hs2 := trans (seq_cong (refl (gCopy n)) hs1) (scaleDiag_seq_right _ _ _)
        have hs3 := trans (seq_cong (refl (gUniform n)) hs2) (scaleDiag_seq_right _ _ _)
        exact trans (scaleDiag_cong Λ hs3) (scaleDiag_mul Λ s _)

/-- Generalized Case 4 of Proposition 8: discarding the last `m` wires of a full-support Fourier
normal form by `gDiscard m` reduces to a full-support Fourier normal form on `n` wires. -/
theorem fnf_discard_gDiscard {n m : ℕ} (Λ : ℝ≥0) (hΛ : 0 < Λ)
    (lam : Fin (2 ^ (n + m) - 1) → ℝ≥0) (hlam : ∀ j, 0 < lam j) :
    ∃ (Λ' : ℝ≥0) (lam' : Fin (2 ^ n - 1) → ℝ≥0),
      0 < Λ' ∧ (∀ j, 0 < lam' j) ∧
      seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gDiscard m))) ≋
        fnf Λ' lam' := by
  induction m generalizing Λ with
  | zero =>
    refine ⟨Λ, lam, hΛ, hlam, ?_⟩
    exact trans (seq_cong (refl _) (par_empty_right (idDiag n))) (seq_id_right _)
  | succ m ih =>
    have hsplit := par_idDiag_effect_succ (n := n) (m := m) (gDiscard m) (gSpider 1 0 1)
    have hfnf_cast : castDiag rfl (Nat.add_assoc n m 1).symm (fnf Λ lam) =
        fnf Λ (lam ∘ finCongr (by rw [Nat.add_assoc])) := by
      have hc : ∀ {a b : ℕ} (h : a = b) (μ : Fin (2 ^ b - 1) → ℝ≥0),
          castDiag rfl h.symm (fnf Λ μ) = fnf Λ (μ ∘ finCongr (by rw [h])) := by
        intro a b h μ; subst h; rfl
      exact hc (Nat.add_assoc n m 1) lam
    obtain ⟨Λ₁, lam₁, hΛ₁, hlam₁, hstep1⟩ := fnf_discard_last Λ hΛ
      (lam ∘ finCongr (by rw [Nat.add_assoc n m 1])) (fun j ↦ hlam _)
    obtain ⟨Λ', lam', hΛ', hlam', hstep2⟩ := ih Λ₁ hΛ₁ lam₁ hlam₁
    refine ⟨Λ', lam', hΛ', hlam', ?_⟩
    calc seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gDiscard (m + 1))))
        ≋ seq (seq (fnf Λ lam)
              (castDiag (Nat.add_assoc n m 1) (Nat.add_zero (n + m))
                (par (idDiag (n + m)) (gSpider 1 0 1))))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gDiscard m))) :=
          trans (seq_cong (refl _) hsplit) (symm (seq_assoc _ _ _))
      _ = seq (seq (castDiag rfl (Nat.add_assoc n m 1).symm (fnf Λ lam))
              (castDiag rfl (Nat.add_zero (n + m))
                (par (idDiag (n + m)) (gSpider 1 0 1))))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gDiscard m))) := by
          rw [seq_castDiag_mid (Nat.add_assoc n m 1).symm (fnf Λ lam)
            (castDiag rfl (Nat.add_zero (n + m)) (par (idDiag (n + m)) (gSpider 1 0 1)))]
          rfl
      _ ≋ seq (fnf Λ₁ lam₁) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gDiscard m))) := by
          rw [hfnf_cast]
          exact seq_cong hstep1 (refl _)
      _ ≋ fnf Λ' lam' := hstep2

/-- Proposition 8 (`prop:lfnf`, `main.tex:396-398`) bundled: all four diagram families (green/red
states, computational-zero post-selection, bit-flip shift, and discarding) reduce to full-support
Fourier normal forms. -/
theorem prop_lfnf {n : ℕ} (Λ : ℝ≥0) (hΛ : 0 < Λ) (lam : Fin (2 ^ (n + 1) - 1) → ℝ≥0)
    (hlam : ∀ j, 0 < lam j) (μ : ℝ≥0) (hμ : 0 < μ) (p : Prob) (x : QubitBasis (n + 1)) :
    (∃ (Λ₁ : ℝ≥0) (lam₁ : Fin (2 ^ 1 - 1) → ℝ≥0),
      0 < Λ₁ ∧ (∀ j, 0 < lam₁ j) ∧ seq (gSpider 0 1 μ) (rSpider 1 1 p) ≋ fnf Λ₁ lam₁) ∧
    (∃ (Λ₂ : ℝ≥0) (lam₂ : Fin (2 ^ n - 1) → ℝ≥0),
      0 < Λ₂ ∧ (∀ j, 0 < lam₂ j) ∧
      seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero))) ≋
        fnf Λ₂ lam₂) ∧
    (∃ (Λ₃ : ℝ≥0) (lam₃ : Fin (2 ^ (n + 1) - 1) → ℝ≥0),
      0 < Λ₃ ∧ (∀ j, 0 < lam₃ j) ∧ seq (fnf Λ lam) (rShift x) ≋ fnf Λ₃ lam₃) ∧
    (∃ (Λ₄ : ℝ≥0) (lam₄ : Fin (2 ^ n - 1) → ℝ≥0),
      0 < Λ₄ ∧ (∀ j, 0 < lam₄ j) ∧
      seq (fnf Λ lam) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gSpider 1 0 1))) ≋
        fnf Λ₄ lam₄) := by
  refine ⟨gSpider_rSpider_eq_fnf hμ p, ?_, ?_, fnf_discard_last Λ hΛ lam hlam⟩
  · obtain ⟨lam₂, hpos, heq⟩ := fnf_postselect_last Λ lam
    exact ⟨Λ * 2, lam₂, mul_pos hΛ two_pos, hpos hlam, heq⟩
  · refine ⟨_, _, mul_pos hΛ (Finset.prod_pos fun j _ ↦ by split_ifs; exacts [zero_lt_one, hlam j]),
      fun j ↦ by split_ifs; exacts [hlam j, inv_pos.mpr (hlam j)],
      fnf_rShift Λ lam (fun j ↦ ne_of_gt (hlam j)) x⟩

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
