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

public import Papers.arxiv_2508_04296.DecZX.GLRules

/-!
# Green-Effect Calculus and Canonical Subset-Matrix Compression

This module proves the algebraic rewrite rules for `gEffects μ` and the canonical reduction of any
matrix-arrow + green-effect layer `matArrow A ; gEffects μ` into `matArrow (subsetMat n)ᵀ ;
gEffects ν`:
- `gEffects_one`, `gEffects_cast`, `gEffects_add`, `gEffects_mul`, `gEffects_rShift`,
  `gEffects_perm`.
- `subsetMat_apply`, `matArrowRow_single_gSpider`, `matArrow_gEffects_to_subsetMat`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

theorem subsetMat_apply (n : ℕ) (i : Fin n) (j : Fin (2 ^ n - 1)) :
    subsetMat n i j = (nonzeroBasisEquiv n j).1 i := by
  have h := subsetMat_transpose_mulVec n (Pi.single i (1 : ZMod 2)) j
  rw [bitDot_eq_sum] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

namespace DiagramEq

/-! ### Green-effect block, multiplication, shift, and permutation rules -/

theorem gEffects_one (m : ℕ) :
    gEffects (fun _ : Fin m ↦ (1 : ℝ≥0)) ≋ gDiscard m := by
  induction m with
  | zero => exact refl empty
  | succ m ih => exact castDiag_cong rfl (by omega : 0 + 0 = 0) (par_cong ih (refl _))

theorem gEffects_cast {a b : ℕ} (h : a = b) (μ : Fin b → ℝ≥0) :
    castDiag h rfl (gEffects (μ ∘ finCongr h)) = gEffects μ := by
  subst h; rfl

theorem gEffects_add {a b : ℕ} (μ : Fin (a + b) → ℝ≥0) :
    gEffects μ ≋
      castDiag rfl (by omega : 0 + 0 = 0)
        (par (gEffects fun i : Fin a ↦ μ (Fin.castAdd b i))
          (gEffects fun j : Fin b ↦ μ (Fin.natAdd a j))) := by
  induction b with
  | zero =>
    have hfun : (fun i : Fin a ↦ μ (Fin.castAdd 0 i)) = μ := by funext i; rfl
    rw [hfun]
    exact symm (par_empty_right (gEffects μ))
  | succ b ih =>
    set μ₁ : Fin (a + b) → ℝ≥0 := fun i ↦ μ (Fin.castAdd 1 i)
    have hL1 : (fun i : Fin a ↦ μ₁ (Fin.castAdd b i)) = fun i ↦ μ (Fin.castAdd (b + 1) i) := by
      funext i; rfl
    have hR1 : (fun j : Fin b ↦ μ₁ (Fin.natAdd a j)) =
        fun j ↦ μ (Fin.natAdd a (Fin.castAdd 1 j)) := by
      funext j; congr 1
    have hlast : μ (Fin.natAdd (a + b) (0 : Fin 1)) =
        μ (Fin.natAdd a (Fin.natAdd b (0 : Fin 1))) := by
      congr 1
    have h1 := castDiag_cong (rfl : (a + b) + 1 = a + (b + 1)) (by omega : 0 + 0 = 0)
      (par_cong (ih μ₁) (refl (gSpider 1 0 (μ (Fin.natAdd (a + b) (0 : Fin 1))))))
    rw [hL1, hR1, hlast] at h1
    have hL : castDiag (rfl : (a + b) + 1 = a + (b + 1)) (by omega : 0 + 0 = 0)
          (par (castDiag rfl (by omega : 0 + 0 = 0)
              (par (gEffects fun i : Fin a ↦ μ (Fin.castAdd (b + 1) i))
                (gEffects fun j : Fin b ↦ μ (Fin.natAdd a (Fin.castAdd 1 j)))))
            (gSpider 1 0 (μ (Fin.natAdd a (Fin.natAdd b (0 : Fin 1)))))) =
        castDiag (rfl : (a + b) + 1 = a + (b + 1)) (by omega : (0 + 0) + 0 = 0)
          (par (par (gEffects fun i : Fin a ↦ μ (Fin.castAdd (b + 1) i))
              (gEffects fun j : Fin b ↦ μ (Fin.natAdd a (Fin.castAdd 1 j))))
            (gSpider 1 0 (μ (Fin.natAdd a (Fin.natAdd b (0 : Fin 1)))))) := rfl
    have hR : castDiag rfl (by omega : 0 + 0 = 0)
          (par (gEffects fun i : Fin a ↦ μ (Fin.castAdd (b + 1) i))
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (gEffects fun j : Fin b ↦ μ (Fin.natAdd a (Fin.castAdd 1 j)))
                (gSpider 1 0 (μ (Fin.natAdd a (Fin.natAdd b (0 : Fin 1)))))))) =
        castDiag rfl (by omega : 0 + (0 + 0) = 0)
          (par (gEffects fun i : Fin a ↦ μ (Fin.castAdd (b + 1) i))
            (par (gEffects fun j : Fin b ↦ μ (Fin.natAdd a (Fin.castAdd 1 j)))
              (gSpider 1 0 (μ (Fin.natAdd a (Fin.natAdd b (0 : Fin 1))))))) := rfl
    rw [hL] at h1
    have hass := castDiag_cong (rfl : (a + b) + 1 = a + (b + 1)) (by omega : (0 + 0) + 0 = 0)
      (par_assoc (gEffects fun i : Fin a ↦ μ (Fin.castAdd (b + 1) i))
        (gEffects fun j : Fin b ↦ μ (Fin.natAdd a (Fin.castAdd 1 j)))
        (gSpider 1 0 (μ (Fin.natAdd a (Fin.natAdd b (0 : Fin 1))))))
    rw [castDiag_comp, ← hR] at hass
    exact trans h1 hass

/-- Multiplying two green effect vectors via `gCopy m`. -/
theorem gEffects_mul {m : ℕ} (μ ν : Fin m → ℝ≥0) :
    seq (gCopy m) (castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects μ) (gEffects ν))) ≋
      gEffects (fun i ↦ μ i * ν i) := by
  induction m with
  | zero =>
    exact trans (seq_cong (refl empty) (par_empty_right empty)) (seq_id_left empty)
  | succ m ih =>
    set μ' : Fin m → ℝ≥0 := fun i ↦ μ (Fin.castAdd 1 i)
    set ν' : Fin m → ℝ≥0 := fun i ↦ ν (Fin.castAdd 1 i)
    set a := μ (Fin.natAdd m 0)
    set b := ν (Fin.natAdd m 0)
    have hpar : castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects μ) (gEffects ν)) =
        castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
          (par (par (gEffects μ') (gSpider 1 0 a)) (par (gEffects ν') (gSpider 1 0 b))) := rfl
    have hmid : seq (midSwapBlock m m 1 1)
          (par (par (gEffects μ') (gSpider 1 0 a)) (par (gEffects ν') (gSpider 1 0 b))) ≋
        par (par (gEffects μ') (gEffects ν')) (par (gSpider 1 0 a) (gSpider 1 0 b)) := by
      have hnat := symm (midSwapBlock_nat (gEffects μ') (gEffects ν')
        (gSpider 1 0 a) (gSpider 1 0 b))
      have hms := seq_cong (refl (par (par (gEffects μ') (gEffects ν'))
        (par (gSpider 1 0 a) (gSpider 1 0 b)))) (midSwapBlock_zero_c 0 0 0)
      rw [seq_castDiag_id_right] at hms
      exact trans hnat (trans hms (castDiag_cong rfl _ (seq_id_right _)))
    calc seq (gCopy (m + 1)) (castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects μ) (gEffects ν)))
        ≋ seq (par (gCopy m) (gSpider 1 2 1))
            (seq (midSwapBlock m m 1 1)
              (castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
                (par (par (gEffects μ') (gSpider 1 0 a))
                  (par (gEffects ν') (gSpider 1 0 b))))) := by
          rw [hpar]
          exact trans (seq_cong (gCopy_succ_eq m) (refl _)) (seq_assoc _ _ _)
      _ ≋ castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
            (seq (par (gCopy m) (gSpider 1 2 1))
              (par (par (gEffects μ') (gEffects ν')) (par (gSpider 1 0 a) (gSpider 1 0 b)))) := by
          have h1 : seq (midSwapBlock m m 1 1)
                (castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
                  (par (par (gEffects μ') (gSpider 1 0 a)) (par (gEffects ν') (gSpider 1 0 b)))) =
              castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
                (seq (midSwapBlock m m 1 1)
                  (par (par (gEffects μ') (gSpider 1 0 a)) (par (gEffects ν') (gSpider 1 0 b)))) :=
            (castDiag_seq rfl rfl (by omega : (0 + 0) + (0 + 0) = 0) _ _).symm
          rw [h1]
          have h2 : seq (par (gCopy m) (gSpider 1 2 1))
                (castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
                  (seq (midSwapBlock m m 1 1)
                    (par (par (gEffects μ') (gSpider 1 0 a))
                      (par (gEffects ν') (gSpider 1 0 b))))) =
              castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
                (seq (par (gCopy m) (gSpider 1 2 1))
                  (seq (midSwapBlock m m 1 1)
                    (par (par (gEffects μ') (gSpider 1 0 a))
                      (par (gEffects ν') (gSpider 1 0 b))))) :=
            (castDiag_seq rfl rfl (by omega : (0 + 0) + (0 + 0) = 0) _ _).symm
          rw [h2]
          exact castDiag_cong rfl _ (seq_cong (refl _) hmid)
      _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
            (par (seq (gCopy m) (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gEffects μ') (gEffects ν'))))
              (seq (gSpider 1 2 1) (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gSpider 1 0 a) (gSpider 1 0 b))))) :=
          castDiag_cong rfl _ (interchange _ _ _ _)
      _ ≋ gEffects (fun i ↦ μ i * ν i) :=
          castDiag_cong rfl _ (par_cong (ih μ' ν') (gSpider_copy_fuse_effects a b))

/-- Pushing a bit-flip shift `rShift x` into `gEffects μ` when every `μ i ≠ 0`. -/
theorem gEffects_rShift {m : ℕ} (x : QubitBasis m) (μ : Fin m → ℝ≥0) (hμ : ∀ i, μ i ≠ 0) :
    seq (rShift x) (gEffects μ) ≋
      scaleDiag (∏ i : Fin m, if x i = 0 then 1 else μ i)
        (gEffects fun i ↦ if x i = 0 then μ i else (μ i)⁻¹) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact trans (seq_id_left empty) (symm (scaleDiag_one empty))
  | succ m ih =>
    set x' : QubitBasis m := (splitBasis m 1 x).1
    set b : ZMod 2 := (splitBasis m 1 x).2 0
    set μ' : Fin m → ℝ≥0 := fun i ↦ μ (Fin.castAdd 1 i)
    set c : ℝ≥0 := μ (Fin.natAdd m 0)
    have hμ' : ∀ i, μ' i ≠ 0 := fun i ↦ hμ _
    have hc : c ≠ 0 := hμ _
    have hb1 : seq (rSpider 1 1 (Prob.ofBit b)) (gSpider 1 0 c) ≋
        scaleDiag (if b = 0 then 1 else c) (gSpider 1 0 (if b = 0 then c else c⁻¹)) := by
      rcases zmod2_eq_zero_or_one b with hb0 | hb1
      · simp only [hb0, ↓reduceIte, Prob.ofBit_zero]
        exact trans (seq_cong v2 (refl _)) (trans (seq_wire_left _) (symm (scaleDiag_one _)))
      · simp only [hb1, one_ne_zero, ↓reduceIte, Prob.ofBit_one]
        exact pi_gSpider_effect hc
    have hprod : (∏ i : Fin (m + 1), if x i = 0 then 1 else μ i) =
        (∏ i : Fin m, if x' i = 0 then 1 else μ' i) * (if b = 0 then 1 else c) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl; intro i _
        have hi : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
        simp only [x', μ', splitBasis_apply_fst, hi]
      · have hl : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
        simp only [b, c, splitBasis_apply_snd, hl]
    have hfun : (fun i : Fin m ↦ if x' i = 0 then μ' i else (μ' i)⁻¹) =
        fun i : Fin m ↦ if x (Fin.castAdd 1 i) = 0 then μ (Fin.castAdd 1 i)
          else (μ (Fin.castAdd 1 i))⁻¹ := by
      funext i; simp only [x', μ', splitBasis_apply_fst]
    have hb_eq : b = x (Fin.natAdd m 0) := splitBasis_apply_snd m 1 x 0
    have hcast : seq (rShift x) (gEffects μ) =
        castDiag rfl (by omega : 0 + 0 = 0)
          (seq (par (rShift x') (rSpider 1 1 (Prob.ofBit b)))
            (par (gEffects μ') (gSpider 1 0 c))) :=
      (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
    rw [hcast]
    calc castDiag rfl (by omega : 0 + 0 = 0)
            (seq (par (rShift x') (rSpider 1 1 (Prob.ofBit b)))
              (par (gEffects μ') (gSpider 1 0 c)))
        ≋ castDiag rfl (by omega : 0 + 0 = 0)
            (par (seq (rShift x') (gEffects μ'))
              (seq (rSpider 1 1 (Prob.ofBit b)) (gSpider 1 0 c))) :=
          castDiag_cong rfl _ (interchange _ _ _ _)
      _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
            (par (scaleDiag (∏ i : Fin m, if x' i = 0 then 1 else μ' i)
                (gEffects fun i ↦ if x' i = 0 then μ' i else (μ' i)⁻¹))
              (scaleDiag (if b = 0 then 1 else c) (gSpider 1 0 (if b = 0 then c else c⁻¹)))) :=
          castDiag_cong rfl _ (par_cong (ih x' μ' hμ') hb1)
      _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
            (scaleDiag ((∏ i : Fin m, if x' i = 0 then 1 else μ' i) * (if b = 0 then 1 else c))
              (par (gEffects fun i ↦ if x' i = 0 then μ' i else (μ' i)⁻¹)
                (gSpider 1 0 (if b = 0 then c else c⁻¹)))) :=
          castDiag_cong rfl _ (trans (scaleDiag_par_left _ _ _)
            (trans (scaleDiag_cong _ (scaleDiag_par_right _ _ _)) (scaleDiag_mul _ _ _)))
      _ = scaleDiag (∏ i : Fin (m + 1), if x i = 0 then 1 else μ i)
            (gEffects fun i ↦ if x i = 0 then μ i else (μ i)⁻¹) := by
          rw [scaleDiag_cast, hprod, hfun, hb_eq]; rfl

/-- Permuting the wires of `gEffects μ` composes `μ` with the permutation. -/
theorem gEffects_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (μ : Fin m → ℝ≥0) :
    seq (permDiag σ) (gEffects μ) ≋ gEffects (μ ∘ σ) := by
  revert μ
  refine perm_induction_adjSwap (fun σ ↦ ∀ μ : Fin m → ℝ≥0,
    seq (permDiag σ) (gEffects μ) ≋ gEffects (μ ∘ σ)) ?_ ?_ ?_ σ
  · intro μ
    exact trans (seq_cong (perm_id m) (refl _)) (seq_id_left _)
  · intro k hk μ
    let r : ℕ := m - (k + 2)
    have hm : k + (2 + r) = m := by omega
    set τ := Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩
    set ν : Fin (k + (2 + r)) → ℝ≥0 := μ ∘ finCongr hm
    set ν' : Fin (k + (2 + r)) → ℝ≥0 := (μ ∘ τ) ∘ finCongr hm
    have hg_split : ∀ (ρ : Fin (k + (2 + r)) → ℝ≥0),
        gEffects ρ ≋ castDiag rfl (by omega : 0 + (0 + 0) = 0)
          (par (gEffects fun i : Fin k ↦ ρ (Fin.castAdd (2 + r) i))
            (par (gEffects fun j : Fin 2 ↦ ρ (Fin.natAdd k (Fin.castAdd r j)))
              (gEffects fun l : Fin r ↦ ρ (Fin.natAdd k (Fin.natAdd 2 l))))) := by
      intro ρ
      exact trans (gEffects_add (a := k) (b := 2 + r) ρ)
        (castDiag_cong rfl (by omega : 0 + 0 = 0)
          (par_cong (refl _) (gEffects_add (a := 2) (b := r) (fun j ↦ ρ (Fin.natAdd k j)))))
    have hL_eq : (fun i : Fin k ↦ ν (Fin.castAdd (2 + r) i)) =
        fun i : Fin k ↦ ν' (Fin.castAdd (2 + r) i) := by
      funext i
      simp only [ν, ν', Function.comp_apply, τ]
      congr 1
      have hne1 : finCongr hm (Fin.castAdd (2 + r) i) ≠ ⟨k, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : finCongr hm (Fin.castAdd (2 + r) i) ≠ ⟨k + 1, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
    have hR_eq : (fun l : Fin r ↦ ν (Fin.natAdd k (Fin.natAdd 2 l))) =
        fun l : Fin r ↦ ν' (Fin.natAdd k (Fin.natAdd 2 l)) := by
      funext l
      simp only [ν, ν', Function.comp_apply, τ]
      congr 1
      have hne1 : finCongr hm (Fin.natAdd k (Fin.natAdd 2 l)) ≠ ⟨k, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hne2 : finCongr hm (Fin.natAdd k (Fin.natAdd 2 l)) ≠ ⟨k + 1, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
    have hmid_swap : seq swap (gEffects fun j : Fin 2 ↦ ν (Fin.natAdd k (Fin.castAdd r j))) ≋
        gEffects fun j : Fin 2 ↦ ν' (Fin.natAdd k (Fin.castAdd r j)) := by
      have hg2 : ∀ (f : Fin 2 → ℝ≥0),
          gEffects f ≋ castDiag rfl (by omega : 0 + 0 = 0)
            (par (gSpider 1 0 (f 0)) (gSpider 1 0 (f 1))) := by
        intro f
        change castDiag rfl (by omega : 0 + 0 = 0)
          (par (castDiag rfl (by omega : 0 + 0 = 0) (par empty (gSpider 1 0 (f 0))))
            (gSpider 1 0 (f 1))) ≋ _
        exact castDiag_cong rfl _ (par_cong (par_empty_left _) (refl _))
      have h0 : ν (Fin.natAdd k (Fin.castAdd r 0)) = ν' (Fin.natAdd k (Fin.castAdd r 1)) := by
        simp only [ν, ν', Function.comp_apply, τ]
        congr 1
        have h1 : finCongr hm (Fin.natAdd k (Fin.castAdd r 1)) = ⟨k + 1, hk⟩ :=
          Fin.ext (by simp)
        have h0' : finCongr hm (Fin.natAdd k (Fin.castAdd r 0)) = ⟨k, by omega⟩ :=
          Fin.ext (by simp)
        rw [h1, h0', Equiv.swap_apply_right]
      have h1 : ν (Fin.natAdd k (Fin.castAdd r 1)) = ν' (Fin.natAdd k (Fin.castAdd r 0)) := by
        simp only [ν, ν', Function.comp_apply, τ]
        congr 1
        have h0' : finCongr hm (Fin.natAdd k (Fin.castAdd r 0)) = ⟨k, by omega⟩ :=
          Fin.ext (by simp)
        have h1' : finCongr hm (Fin.natAdd k (Fin.castAdd r 1)) = ⟨k + 1, hk⟩ :=
          Fin.ext (by simp)
        rw [h0', h1', Equiv.swap_apply_left]
      calc seq swap (gEffects fun j : Fin 2 ↦ ν (Fin.natAdd k (Fin.castAdd r j)))
          ≋ seq swap (castDiag rfl (by omega : 0 + 0 = 0)
              (par (gSpider 1 0 (ν (Fin.natAdd k (Fin.castAdd r 0))))
                (gSpider 1 0 (ν (Fin.natAdd k (Fin.castAdd r 1)))))) :=
            seq_cong (refl swap) (hg2 _)
        _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
              (par (gSpider 1 0 (ν (Fin.natAdd k (Fin.castAdd r 1))))
                (gSpider 1 0 (ν (Fin.natAdd k (Fin.castAdd r 0))))) := swap_par_effects _ _
        _ = castDiag rfl (by omega : 0 + 0 = 0)
              (par (gSpider 1 0 (ν' (Fin.natAdd k (Fin.castAdd r 0))))
                (gSpider 1 0 (ν' (Fin.natAdd k (Fin.castAdd r 1))))) := by rw [h0, h1]
        _ ≋ gEffects fun j : Fin 2 ↦ ν' (Fin.natAdd k (Fin.castAdd r j)) := symm (hg2 _)
    have hcore : seq (par (idDiag k) (par swap (idDiag r))) (gEffects ν) ≋ gEffects ν' := by
      calc seq (par (idDiag k) (par swap (idDiag r))) (gEffects ν)
          ≋ seq (par (idDiag k) (par swap (idDiag r)))
              (castDiag rfl (by omega : 0 + (0 + 0) = 0)
                (par (gEffects fun i : Fin k ↦ ν (Fin.castAdd (2 + r) i))
                  (par (gEffects fun j : Fin 2 ↦ ν (Fin.natAdd k (Fin.castAdd r j)))
                    (gEffects fun l : Fin r ↦ ν (Fin.natAdd k (Fin.natAdd 2 l)))))) :=
            seq_cong (refl _) (hg_split ν)
        _ = castDiag rfl (by omega : 0 + (0 + 0) = 0)
              (seq (par (idDiag k) (par swap (idDiag r)))
                (par (gEffects fun i : Fin k ↦ ν (Fin.castAdd (2 + r) i))
                  (par (gEffects fun j : Fin 2 ↦ ν (Fin.natAdd k (Fin.castAdd r j)))
                    (gEffects fun l : Fin r ↦ ν (Fin.natAdd k (Fin.natAdd 2 l)))))) :=
            (castDiag_seq rfl rfl (by omega : 0 + (0 + 0) = 0) _ _).symm
        _ ≋ castDiag rfl (by omega : 0 + (0 + 0) = 0)
              (par (seq (idDiag k) (gEffects fun i : Fin k ↦ ν (Fin.castAdd (2 + r) i)))
                (par (seq swap (gEffects fun j : Fin 2 ↦ ν (Fin.natAdd k (Fin.castAdd r j))))
                  (seq (idDiag r)
                    (gEffects fun l : Fin r ↦ ν (Fin.natAdd k (Fin.natAdd 2 l)))))) :=
            castDiag_cong rfl _ (trans (interchange _ _ _ _)
              (par_cong (refl _) (interchange _ _ _ _)))
        _ ≋ castDiag rfl (by omega : 0 + (0 + 0) = 0)
              (par (gEffects fun i : Fin k ↦ ν' (Fin.castAdd (2 + r) i))
                (par (gEffects fun j : Fin 2 ↦ ν' (Fin.natAdd k (Fin.castAdd r j)))
                  (gEffects fun l : Fin r ↦ ν' (Fin.natAdd k (Fin.natAdd 2 l))))) :=
            castDiag_cong rfl _ (par_cong (by rw [← hL_eq]; exact seq_id_left _)
              (par_cong hmid_swap (by rw [← hR_eq]; exact seq_id_left _)))
        _ ≋ gEffects ν' := symm (hg_split ν')
    have hcast := castDiag_cong hm rfl hcore
    rw [castDiag_seq hm hm rfl, gEffects_cast hm μ, gEffects_cast hm (μ ∘ τ)] at hcast
    exact trans (seq_cong (permDiag_adjSwap_eq hk) (refl _)) hcast
  · intro σ₁ σ₂ ih₁ ih₂ μ
    calc seq (permDiag (σ₁ * σ₂)) (gEffects μ)
        ≋ seq (seq (permDiag σ₂) (permDiag σ₁)) (gEffects μ) :=
          seq_cong (symm (perm_comp σ₂ σ₁)) (refl _)
      _ ≋ seq (permDiag σ₂) (seq (permDiag σ₁) (gEffects μ)) := seq_assoc _ _ _
      _ ≋ seq (permDiag σ₂) (gEffects (μ ∘ σ₁)) := seq_cong (refl _) (ih₁ μ)
      _ ≋ gEffects ((μ ∘ σ₁) ∘ σ₂) := ih₂ (μ ∘ σ₁)
      _ = gEffects (μ ∘ ⇑(σ₁ * σ₂)) := by congr 1

/-! ### Canonical compression of `matArrow A ; gEffects μ` into `matArrow (subsetMat n)ᵀ` -/

/-- A single-coordinate row arrow composed with a green effect `gSpider 1 0 c` yields the
corresponding one-hot green effect vector `gEffects (Function.update 1 j c)`. -/
theorem matArrowRow_single_gSpider {m : ℕ} (j : Fin m) (c : ℝ≥0) :
    seq (matArrowRow (Pi.single j (1 : ZMod 2))) (gSpider 1 0 c) ≋
      gEffects (Function.update (fun _ : Fin m ↦ (1 : ℝ≥0)) j c) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    by_cases hj : j.val < m
    · let j' : Fin m := ⟨j.val, hj⟩
      have hjeq : j = Fin.castAdd 1 j' := Fin.ext rfl
      have hsp1 : (splitBasis m 1 (Pi.single j (1 : ZMod 2))).1 = Pi.single j' (1 : ZMod 2) := by
        funext i
        rw [splitBasis_apply_fst]
        by_cases hij : i = j'
        · subst hij; rw [hjeq]; simp
        · have hne : Fin.castAdd 1 i ≠ j := by
            rw [hjeq]; intro h; exact hij (Fin.castAdd_injective _ _ h)
          simp [hij, hne]
      have hsp2 : (splitBasis m 1 (Pi.single j (1 : ZMod 2))).2 0 = 0 := by
        rw [splitBasis_apply_snd]
        have hne : Fin.natAdd m (0 : Fin 1) ≠ j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      have hupd1 : (fun i : Fin m ↦
            Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.castAdd 1 i)) =
          Function.update (fun _ : Fin m ↦ (1 : ℝ≥0)) j' c := by
        funext i
        by_cases hij : i = j'
        · subst hij; rw [hjeq]; simp
        · have hne : Fin.castAdd 1 i ≠ j := by
            rw [hjeq]; intro h; exact hij (Fin.castAdd_injective _ _ h)
          simp [Function.update, hij, hne]
      have hupd2 : Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.natAdd m 0) = 1 := by
        have hne : Fin.natAdd m (0 : Fin 1) ≠ j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [Function.update, hne]
      rw [matArrowRow_succ_zero _ hsp2, hsp1]
      change seq (castDiag rfl (by omega : 1 + 0 = 1)
          (par (matArrowRow (Pi.single j' (1 : ZMod 2))) (gSpider 1 0 1))) (gSpider 1 0 c) ≋
        castDiag rfl (by omega : 0 + 0 = 0)
          (par (gEffects fun i : Fin m ↦
              Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.castAdd 1 i))
            (gSpider 1 0 (Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.natAdd m 0))))
      rw [hupd1, hupd2]
      calc seq (castDiag rfl (by omega : 1 + 0 = 1)
              (par (matArrowRow (Pi.single j' (1 : ZMod 2))) (gSpider 1 0 1))) (gSpider 1 0 c)
          ≋ seq (castDiag rfl (by omega : 1 + 0 = 1)
                (par (matArrowRow (Pi.single j' (1 : ZMod 2))) (gSpider 1 0 1)))
              (castDiag (by omega : 1 + 0 = 1) (by omega : 0 + 0 = 0)
                (par (gSpider 1 0 c) empty)) :=
            seq_cong (refl _) (symm (par_empty_right (gSpider 1 0 c)))
        _ = castDiag rfl (by omega : 0 + 0 = 0)
              (seq (par (matArrowRow (Pi.single j' (1 : ZMod 2))) (gSpider 1 0 1))
                (par (gSpider 1 0 c) empty)) :=
            (castDiag_seq rfl (by omega : 1 + 0 = 1) (by omega : 0 + 0 = 0) _ _).symm
        _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrowRow (Pi.single j' (1 : ZMod 2))) (gSpider 1 0 c))
                (seq (gSpider 1 0 1) empty)) :=
            castDiag_cong rfl _ (interchange _ _ _ _)
        _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
              (par (gEffects (Function.update (fun _ : Fin m ↦ (1 : ℝ≥0)) j' c))
                (gSpider 1 0 1)) :=
            castDiag_cong rfl _ (par_cong (ih j') (seq_id_right _))
    · have hjeq : j = Fin.natAdd m (0 : Fin 1) := Fin.ext (by have := j.isLt; simp; omega)
      have hsp1 : (splitBasis m 1 (Pi.single j (1 : ZMod 2))).1 = 0 := by
        funext i
        rw [splitBasis_apply_fst]
        have hne : Fin.castAdd 1 i ≠ j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      have hsp2 : (splitBasis m 1 (Pi.single j (1 : ZMod 2))).2 0 ≠ 0 := by
        rw [splitBasis_apply_snd, hjeq]; simp
      have hupd1 : (fun i : Fin m ↦
            Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.castAdd 1 i)) =
          fun _ ↦ 1 := by
        funext i
        have hne : Fin.castAdd 1 i ≠ j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [Function.update, hne]
      have hupd2 : Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.natAdd m 0) = c := by
        rw [hjeq]; simp
      rw [matArrowRow_succ_one _ hsp2, hsp1]
      change seq (seq (par (matArrowRow (0 : QubitBasis m)) wire) (rSpider 2 1 Prob.zero))
          (gSpider 1 0 c) ≋
        castDiag rfl (by omega : 0 + 0 = 0)
          (par (gEffects fun i : Fin m ↦
              Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.castAdd 1 i))
            (gSpider 1 0 (Function.update (fun _ : Fin (m + 1) ↦ (1 : ℝ≥0)) j c (Fin.natAdd m 0))))
      rw [hupd1, hupd2]
      calc seq (seq (par (matArrowRow (0 : QubitBasis m)) wire) (rSpider 2 1 Prob.zero))
              (gSpider 1 0 c)
          ≋ seq (seq (par (seq (gDiscard m) (rSpider 0 1 Prob.zero)) (seq wire wire))
                (rSpider 2 1 Prob.zero)) (gSpider 1 0 c) :=
            seq_cong (seq_cong (par_cong (matArrowRow_zero_vec m) (symm (seq_wire_right wire)))
              (refl _)) (refl _)
        _ ≋ seq (par (gDiscard m) wire)
              (seq (seq (par (rSpider 0 1 Prob.zero) wire) (rSpider 2 1 Prob.zero))
                (gSpider 1 0 c)) :=
            trans (seq_cong (trans (seq_cong (symm (interchange _ _ _ _)) (refl _))
              (seq_assoc _ _ _)) (refl _)) (seq_assoc _ _ _)
        _ ≋ seq (par (gDiscard m) wire) (seq wire (gSpider 1 0 c)) :=
            seq_cong (refl _) (seq_cong rSpider_xor_zero_left (refl _))
        _ ≋ seq (par (gDiscard m) wire)
              (castDiag (Nat.zero_add 1).symm (by omega : 0 + 0 = 0) (par empty (gSpider 1 0 c))) :=
            seq_cong (refl _) (trans (seq_wire_left _) (symm (par_empty_left (gSpider 1 0 c))))
        _ ≋ castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard m) (gSpider 1 0 c)) := by
            calc seq (par (gDiscard m) wire)
                    (castDiag (Nat.zero_add 1).symm (by omega : 0 + 0 = 0)
                      (par empty (gSpider 1 0 c)))
                = castDiag rfl (by omega : 0 + 0 = 0)
                    (seq (par (gDiscard m) wire) (par empty (gSpider 1 0 c))) :=
                  (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
              _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
                    (par (seq (gDiscard m) empty) (seq wire (gSpider 1 0 c))) :=
                  castDiag_cong rfl _ (interchange _ _ _ _)
              _ ≋ castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard m) (gSpider 1 0 c)) :=
                  castDiag_cong rfl _ (par_cong (seq_id_right _) (seq_wire_left _))
        _ ≋ castDiag rfl (by omega : 0 + 0 = 0)
              (par (gEffects fun _ : Fin m ↦ (1 : ℝ≥0)) (gSpider 1 0 c)) :=
            castDiag_cong rfl _ (par_cong (symm (gEffects_one m)) (refl _))

/-- Compressing an arbitrary matrix arrow followed by green effects `matArrow A ; gEffects μ`
into the canonical subset-matrix form `matArrow (subsetMat n)ᵀ ; gEffects ν`. -/
theorem matArrow_gEffects_to_subsetMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (μ : Fin m → ℝ≥0) :
    seq (matArrow A) (gEffects μ) ≋
      seq (matArrow (subsetMat n)ᵀ)
        (gEffects fun k ↦ ∏ i : Fin m,
          if (fun j ↦ A i j) = (nonzeroBasisEquiv n k).1 then μ i else 1) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    calc seq (gDiscard n) empty
        ≋ gDiscard n := seq_id_right _
      _ ≋ seq (matArrow (subsetMat n)ᵀ) (gDiscard (2 ^ n - 1)) := symm (matArrow_gDiscard _)
      _ ≋ seq (matArrow (subsetMat n)ᵀ) (gEffects fun _ ↦ 1) :=
          seq_cong (refl _) (symm (gEffects_one _))
  | succ m ih =>
    set A' : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ A (Fin.castAdd 1 i) j
    set r : QubitBasis n := fun j ↦ A (Fin.natAdd m 0) j
    set μ' : Fin m → ℝ≥0 := fun i ↦ μ (Fin.castAdd 1 i)
    set c : ℝ≥0 := μ (Fin.natAdd m 0)
    set ν' : Fin (2 ^ n - 1) → ℝ≥0 := fun k ↦
      ∏ i : Fin m, if (fun j ↦ A' i j) = (nonzeroBasisEquiv n k).1 then μ' i else 1
    have hsplit : seq (matArrow A) (gEffects μ) ≋
        seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0)
          (par (seq (matArrow A') (gEffects μ')) (seq (matArrowRow r) (gSpider 1 0 c)))) := by
      have hcast : seq (par (matArrow A') (matArrowRow r))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects μ') (gSpider 1 0 c))) =
          castDiag rfl (by omega : 0 + 0 = 0)
            (seq (par (matArrow A') (matArrowRow r)) (par (gEffects μ') (gSpider 1 0 c))) :=
        (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
      calc seq (matArrow A) (gEffects μ)
          ≋ seq (gCopy n) (seq (par (matArrow A') (matArrowRow r))
              (castDiag rfl (by omega : 0 + 0 = 0) (par (gEffects μ') (gSpider 1 0 c)))) :=
            seq_assoc _ _ _
        _ = seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0)
              (seq (par (matArrow A') (matArrowRow r)) (par (gEffects μ') (gSpider 1 0 c)))) := by
            rw [hcast]
        _ ≋ seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrow A') (gEffects μ')) (seq (matArrowRow r) (gSpider 1 0 c)))) :=
            seq_cong (refl _) (castDiag_cong rfl _ (interchange _ _ _ _))
    have hprod_eq : ∀ k : Fin (2 ^ n - 1),
        (∏ i : Fin (m + 1), if (fun j ↦ A i j) = (nonzeroBasisEquiv n k).1 then μ i else 1) =
          ν' k * (if r = (nonzeroBasisEquiv n k).1 then c else 1) := by
      intro k
      rw [Fin.prod_univ_castSucc]
      rfl
    by_cases hr0 : r = 0
    · have hrow0 : seq (matArrowRow r) (gSpider 1 0 c) ≋ gDiscard n := by
        rw [hr0]
        calc seq (matArrowRow (0 : QubitBasis n)) (gSpider 1 0 c)
            ≋ seq (seq (gDiscard n) (rSpider 0 1 Prob.zero)) (gSpider 1 0 c) :=
              seq_cong (matArrowRow_zero_vec n) (refl _)
          _ ≋ seq (gDiscard n) (seq (rSpider 0 1 Prob.zero) (gSpider 1 0 c)) := seq_assoc _ _ _
          _ ≋ seq (gDiscard n) empty := seq_cong (refl _) (rSpider_zero_gSpider_effect c)
          _ ≋ gDiscard n := seq_id_right _
      have hfun : (fun k ↦ ∏ i : Fin (m + 1),
            if (fun j ↦ A i j) = (nonzeroBasisEquiv n k).1 then μ i else 1) = ν' := by
        funext k
        rw [hprod_eq k, hr0]
        have hne : (0 : QubitBasis n) ≠ (nonzeroBasisEquiv n k).1 := (nonzeroBasisEquiv n k).2.symm
        simp [hne]
      rw [hfun]
      calc seq (matArrow A) (gEffects μ)
          ≋ seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrow (subsetMat n)ᵀ) (gEffects ν')) (gDiscard n))) :=
            trans hsplit (seq_cong (refl _) (castDiag_cong rfl _ (par_cong (ih A' μ') hrow0)))
        _ ≋ seq (seq (gCopy n) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (gDiscard n))))
              (seq (matArrow (subsetMat n)ᵀ) (gEffects ν')) := by
            have h1 : par (seq (matArrow (subsetMat n)ᵀ) (gEffects ν')) (gDiscard n) ≋
                seq (par (idDiag n) (gDiscard n))
                  (par (seq (matArrow (subsetMat n)ᵀ) (gEffects ν')) empty) :=
              trans (par_cong (symm (seq_id_left _)) (symm (seq_id_right _)))
                (symm (interchange _ _ _ _))
            have h1c := castDiag_cong rfl (by omega : 0 + 0 = 0) h1
            rw [castDiag_seq rfl (Nat.add_zero n) (by omega : 0 + 0 = 0)] at h1c
            exact trans (seq_cong (refl _) (trans h1c (seq_cong (refl _) (par_empty_right _))))
              (symm (seq_assoc _ _ _))
        _ ≋ seq (matArrow (subsetMat n)ᵀ) (gEffects ν') :=
            trans (seq_cong (gCopy_gDiscard_right n) (refl _)) (seq_id_left _)
    · let j₀ : Fin (2 ^ n - 1) := (nonzeroBasisEquiv n).symm ⟨r, hr0⟩
      have hj₀ : (nonzeroBasisEquiv n j₀).1 = r :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hrow_fac : matArrowRow r ≋
          seq (matArrow (subsetMat n)ᵀ) (matArrowRow (Pi.single j₀ (1 : ZMod 2))) := by
        have hmv : ((subsetMat n)ᵀ)ᵀ.mulVec (Pi.single j₀ (1 : ZMod 2)) = r := by
          funext i
          simp only [Matrix.transpose_transpose, Matrix.mulVec, dotProduct, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            subsetMat_apply, hj₀]
        have h := matArrowRow_mul (subsetMat n)ᵀ (Pi.single j₀ (1 : ZMod 2))
        rw [hmv] at h
        exact symm h
      have hrow_eff : seq (matArrowRow r) (gSpider 1 0 c) ≋
          seq (matArrow (subsetMat n)ᵀ)
            (gEffects (Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c)) :=
        calc seq (matArrowRow r) (gSpider 1 0 c)
            ≋ seq (seq (matArrow (subsetMat n)ᵀ) (matArrowRow (Pi.single j₀ (1 : ZMod 2))))
                (gSpider 1 0 c) := seq_cong hrow_fac (refl _)
          _ ≋ seq (matArrow (subsetMat n)ᵀ)
                (seq (matArrowRow (Pi.single j₀ (1 : ZMod 2))) (gSpider 1 0 c)) := seq_assoc _ _ _
          _ ≋ seq (matArrow (subsetMat n)ᵀ)
                (gEffects (Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c)) :=
              seq_cong (refl _) (matArrowRow_single_gSpider j₀ c)
      have hfun : (fun k ↦ ∏ i : Fin (m + 1),
            if (fun j ↦ A i j) = (nonzeroBasisEquiv n k).1 then μ i else 1) =
          fun k ↦ ν' k * Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c k := by
        funext k
        rw [hprod_eq k]
        by_cases hk : k = j₀
        · subst hk; simp [hj₀]
        · have hne : r ≠ (nonzeroBasisEquiv n k).1 := by
            intro h
            apply hk
            have heq : (⟨r, hr0⟩ : { x : QubitBasis n // x ≠ 0 }) = nonzeroBasisEquiv n k :=
              Subtype.ext h
            exact ((Equiv.symm_apply_eq _).mpr heq).symm
          simp [hk, hne]
      rw [hfun]
      calc seq (matArrow A) (gEffects μ)
          ≋ seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (matArrow (subsetMat n)ᵀ) (gEffects ν'))
                (seq (matArrow (subsetMat n)ᵀ)
                  (gEffects (Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c))))) :=
            trans hsplit (seq_cong (refl _) (castDiag_cong rfl _ (par_cong (ih A' μ') hrow_eff)))
        _ ≋ seq (seq (gCopy n) (par (matArrow (subsetMat n)ᵀ) (matArrow (subsetMat n)ᵀ)))
              (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gEffects ν')
                  (gEffects (Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c)))) := by
            have h1 := castDiag_cong rfl (by omega : 0 + 0 = 0)
              (symm (interchange (matArrow (subsetMat n)ᵀ) (matArrow (subsetMat n)ᵀ)
                (gEffects ν')
                (gEffects (Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c))))
            rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at h1
            exact trans (seq_cong (refl _) h1) (symm (seq_assoc _ _ _))
        _ ≋ seq (seq (matArrow (subsetMat n)ᵀ) (gCopy (2 ^ n - 1)))
              (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gEffects ν')
                  (gEffects (Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c)))) :=
            seq_cong (symm (matArrow_gCopy (subsetMat n)ᵀ)) (refl _)
        _ ≋ seq (matArrow (subsetMat n)ᵀ)
              (seq (gCopy (2 ^ n - 1)) (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gEffects ν')
                  (gEffects (Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c))))) :=
            seq_assoc _ _ _
        _ ≋ seq (matArrow (subsetMat n)ᵀ)
              (gEffects fun k ↦
                ν' k * Function.update (fun _ : Fin (2 ^ n - 1) ↦ (1 : ℝ≥0)) j₀ c k) :=
            seq_cong (refl _) (gEffects_mul _ _)

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
