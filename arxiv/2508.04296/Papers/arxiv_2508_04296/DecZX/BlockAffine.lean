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

public import Papers.arxiv_2508_04296.DecZX.RankNormal

/-!
# Block Affine Normal Form and Composition with Fourier Normal Forms

This module establishes Proposition 12 (`prop:banf`, `main.tex:428-430`), which rewrites every
affine decohered ZX-diagram `L : p → n` into block affine normal form (`banf`), and pushes a
full-support Fourier normal form `fnf Λ lam` through any affine diagram `L` (`fnf_seq_isAffine`),
producing either `scaleDiag 0 (rZeroState n)` or `fnf Λ' lam' ; matArrow A ; rShift x`
with `A` injective and strictly positive Fourier parameters.

## Main definitions

- `Papers.arxiv_2508_04296.DecZX.banf`: block affine normal form of Proposition 12.

## Main results

- `Papers.arxiv_2508_04296.DecZX.DiagramEq.prop_banf`: Proposition 12 (`prop:banf`).
- `Papers.arxiv_2508_04296.DecZX.DiagramEq.gUniform_eq_fnf`: `gUniform a ≋ fnf 1 (fun _ ↦ 1)`.
- `Papers.arxiv_2508_04296.DecZX.DiagramEq.fnf_seq_isAffine`: composing a full-support Fourier
  normal form with any affine diagram yields either `0` or an injective affine post-composition of
  a full-support Fourier normal form.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped NNReal Matrix

namespace DecZX

/-- Block affine normal form (`prop:banf`, `main.tex:428-430`) of an affine diagram `p → n`:
a shift `y`, an invertible linear map `P`, discarding `d` wires and post-selecting `c` wires
(leaving `r` identity wires), preparing `a` uniform states and `b` computational `|0⟩` states, an
invertible linear map `Q`, and an output shift `x`, up to a nonnegative scalar `s`. -/
@[expose] def banf {p n r d c a b : ℕ}
    (hp : r + (d + c) = p) (hn : r + (a + b) = n) (s : ℝ≥0)
    (y : QubitBasis p) (P : Matrix (Fin p) (Fin p) (ZMod 2))
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (x : QubitBasis n) : DecZX p n :=
  scaleDiag s
    (seq (rShift y)
      (seq (matArrow P)
        (seq (castDiag hp rfl (par (idDiag r) (par (gDiscard d) (rZeroEffect c))))
          (seq (castDiag rfl hn (par (idDiag r) (par (gUniform a) (rZeroState b))))
            (seq (matArrow Q) (rShift x))))))

namespace DiagramEq

/-! ### Auxiliary cast-normalizing helpers for Proposition 12 -/

private theorem step1_cast_factor {n p k r k' c : ℕ} (hk : r + k' = k) (hp : r + c = p)
    (C₁ : Matrix (Fin n) (Fin r) (ZMod 2)) (C₂ : Matrix (Fin n) (Fin k') (ZMod 2))
    (P₀_inv : DecZX p p) :
    seq (gUniform k)
      (seq (gCopy k) (par (castDiag hk rfl (matArrow (stackCols C₁ C₂)))
        (seq (castDiag hk hp (par (idDiag r) (seq (gDiscard k') (rZeroState c)))) P₀_inv))) ≋
    castDiag rfl (congrArg (n + ·) hp)
      (seq (seq (gUniform (r + k'))
          (seq (gCopy (r + k'))
            (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c))))))
        (par (matArrow (stackCols C₁ C₂))
          (seq (idDiag (r + c)) (castDiag hp.symm hp.symm P₀_inv)))) := by
  subst hk
  subst hp
  change seq (gUniform (r + k'))
      (seq (gCopy (r + k')) (par (matArrow (stackCols C₁ C₂))
        (seq (par (idDiag r) (seq (gDiscard k') (rZeroState c))) P₀_inv))) ≋
    seq (seq (gUniform (r + k'))
        (seq (gCopy (r + k'))
          (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c))))))
      (par (matArrow (stackCols C₁ C₂)) (seq (idDiag (r + c)) P₀_inv))
  have hp_fac :
      par (matArrow (stackCols C₁ C₂))
        (seq (par (idDiag r) (seq (gDiscard k') (rZeroState c))) P₀_inv) ≋
      seq (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c))))
        (par (matArrow (stackCols C₁ C₂)) (seq (idDiag (r + c)) P₀_inv)) :=
    trans (par_cong (symm (seq_id_left _)) (seq_cong (refl _) (symm (seq_id_left _))))
      (symm (interchange _ _ _ _))
  exact trans (seq_cong (refl _) (trans (seq_cong (refl _) hp_fac) (symm (seq_assoc _ _ _))))
    (symm (seq_assoc _ _ _))

private theorem step1_pull_right {n p m r c : ℕ} (hp : r + c = p)
    (S_id : DecZX 0 (m + (r + c))) (A : DecZX m n)
    (P₀_inv : DecZX p p) (rx : DecZX n n) (ry : DecZX p p) :
    seq (castDiag rfl (congrArg (n + ·) hp)
          (seq S_id (par A (seq (idDiag (r + c)) (castDiag hp.symm hp.symm P₀_inv)))))
      (par rx ry) ≋
    seq (castDiag rfl (congrArg (n + ·) hp) (seq S_id (par A (idDiag (r + c)))))
      (par rx (seq P₀_inv ry)) := by
  subst hp
  change seq (seq S_id (par A (seq (idDiag (r + c)) P₀_inv))) (par rx ry) ≋
    seq (seq S_id (par A (idDiag (r + c)))) (par rx (seq P₀_inv ry))
  have h : seq (par A (seq (idDiag (r + c)) P₀_inv)) (par rx ry) ≋
      seq (par A (idDiag (r + c))) (par rx (seq P₀_inv ry)) :=
    trans (interchange _ _ _ _)
      (trans (par_cong (refl _) (seq_assoc _ _ _)) (symm (interchange _ _ _ _)))
  exact trans (seq_assoc _ _ _) (trans (seq_cong (refl _) h) (symm (seq_assoc _ _ _)))

private theorem step4_center_aux {r' d c a b r e p n : ℕ}
    (hr : r' + d = r) (he : r' + b = e) (hp_rc : r + c = p) (hn_ae : a + e = n)
    (hp_fin : r' + (d + c) = p) (hn_fin : r' + (a + b) = n)
    (hswap_n : (r' + a) + b = n) (hswap_n' : (a + r') + b = n) :
    seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
      (castDiag (Nat.zero_add r) hn_ae
        (par (gUniform a)
          (castDiag hr he (par (idDiag r') (seq (gDiscard d) (rZeroState b)))))) ≋
    seq (castDiag hp_fin rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))))
      (seq (castDiag rfl hn_fin (par (idDiag r') (par (gUniform a) (rZeroState b))))
        (castDiag hswap_n hswap_n' (par (swapBlock r' a) (idDiag b)))) := by
  subst hr; subst he; subst hp_rc; subst hn_ae
  have hA :
      seq (castDiag rfl (Nat.add_zero (r' + d)) (par (idDiag (r' + d)) (rZeroEffect c)))
        (castDiag (Nat.zero_add (r' + d)) rfl
          (par (gUniform a) (par (idDiag r') (seq (gDiscard d) (rZeroState b))))) ≋
      seq (castDiag hp_fin rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))))
        (castDiag (Nat.zero_add r') rfl
          (par (gUniform a) (par (idDiag r') (rZeroState b)))) := by
    have h1 : par (idDiag r') (seq (gDiscard d) (rZeroState b)) ≋
        seq (par (idDiag r') (gDiscard d)) (par (idDiag r') (rZeroState b)) :=
      trans (par_cong (symm (seq_id_left _)) (refl _)) (symm (interchange _ _ _ _))
    have h2 : par (gUniform a) (par (idDiag r') (seq (gDiscard d) (rZeroState b))) ≋
        seq (par empty (par (idDiag r') (gDiscard d)))
          (par (gUniform a) (par (idDiag r') (rZeroState b))) :=
      trans (par_cong (symm (seq_id_left _)) h1) (symm (interchange _ _ _ _))
    have h2c := castDiag_cong (Nat.zero_add (r' + d)) rfl h2
    rw [castDiag_seq (Nat.zero_add (r' + d)) (Nat.zero_add r') rfl] at h2c
    have h3 :
        seq (castDiag rfl (Nat.add_zero (r' + d)) (par (idDiag (r' + d)) (rZeroEffect c)))
          (castDiag (Nat.zero_add (r' + d)) (Nat.zero_add r')
            (par empty (par (idDiag r') (gDiscard d)))) ≋
        castDiag hp_fin rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))) := by
      have hp_emp := par_empty_left (par (idDiag r') (gDiscard d))
      have h3a :
          seq (castDiag rfl (Nat.add_zero (r' + d)) (par (idDiag (r' + d)) (rZeroEffect c)))
            (castDiag rfl (Nat.add_zero r') (par (idDiag r') (gDiscard d))) ≋
          castDiag hp_fin rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))) := by
        have hpe := symm (par_empty_right (par (idDiag r') (gDiscard d)))
        have hi : seq (par (par (idDiag r') (idDiag d)) (rZeroEffect c))
              (par (par (idDiag r') (gDiscard d)) empty) ≋
            par (par (idDiag r') (gDiscard d)) (rZeroEffect c) :=
          trans (interchange _ _ _ _)
            (par_cong (trans (interchange _ _ _ _)
              (par_cong (seq_id_left _) (seq_id_left _))) (seq_id_right _))
        have hic := castDiag_cong rfl (by omega : (r' + 0) + 0 = r') hi
        rw [castDiag_seq rfl (Nat.add_zero (r' + d)) (by omega : (r' + 0) + 0 = r')] at hic
        have hpa := castDiag_cong hp_fin rfl (par_assoc (idDiag r') (gDiscard d) (rZeroEffect c))
        rw [castDiag_comp] at hpa
        exact trans (seq_cong (castDiag_cong rfl _ (par_cong (symm (idDiag_add r' d)) (refl _)))
          hpe) (trans hic hpa)
      exact trans (seq_cong (refl _) hp_emp) h3a
    exact trans (seq_cong (refl _) h2c) (trans (symm (seq_assoc _ _ _)) (seq_cong h3 (refl _)))
  have hB :
      castDiag (Nat.zero_add r') rfl
        (par (gUniform a) (par (idDiag r') (rZeroState b))) ≋
      seq (castDiag rfl hn_fin (par (idDiag r') (par (gUniform a) (rZeroState b))))
        (castDiag hswap_n hswap_n' (par (swapBlock r' a) (idDiag b))) := by
    have hnat := perm_nat_par (idDiag r') (gUniform a)
    have hsw0 := swapBlock_zero_right r'
    have hsw_ug :
        seq (castDiag (Nat.add_zero r') rfl (par (idDiag r') (gUniform a))) (swapBlock r' a) ≋
        castDiag (Nat.zero_add r') rfl (par (gUniform a) (idDiag r')) := by
      have hc := castDiag_cong (Nat.add_zero r') rfl (trans hnat (seq_cong hsw0 (refl _)))
      rw [castDiag_seq (Nat.add_zero r') rfl rfl,
        castDiag_seq (Nat.add_zero r') (Nat.zero_add r') rfl, castDiag_comp] at hc
      exact trans hc (seq_id_left _)
    have hpar_b :
        seq (par (castDiag (Nat.add_zero r') rfl (par (idDiag r') (gUniform a))) (rZeroState b))
          (par (swapBlock r' a) (idDiag b)) ≋
        par (castDiag (Nat.zero_add r') rfl (par (gUniform a) (idDiag r'))) (rZeroState b) :=
      trans (interchange _ _ _ _) (par_cong hsw_ug (seq_id_right _))
    have hpa1 := castDiag_cong (by omega : r' + (0 + 0) = r') (Nat.add_assoc r' a b).symm
      (symm (par_assoc (idDiag r') (gUniform a) (rZeroState b)))
    rw [castDiag_comp] at hpa1
    have hpa2 := castDiag_cong (by omega : 0 + (r' + 0) = r') (Nat.add_assoc a r' b).symm
      (symm (par_assoc (gUniform a) (idDiag r') (rZeroState b)))
    rw [castDiag_comp] at hpa2
    have hpc1 :
        castDiag (by omega : (r' + 0) + 0 = r') rfl
          (par (par (idDiag r') (gUniform a)) (rZeroState b)) =
        par (castDiag (Nat.add_zero r') rfl (par (idDiag r') (gUniform a))) (rZeroState b) :=
      castDiag_par (Nat.add_zero r') (rfl : r' + a = r' + a) (rfl : 0 = 0) (rfl : b = b) _ _
    have hpc2 :
        castDiag (by omega : (0 + r') + 0 = r') rfl
          (par (par (gUniform a) (idDiag r')) (rZeroState b)) =
        par (castDiag (Nat.zero_add r') rfl (par (gUniform a) (idDiag r'))) (rZeroState b) :=
      castDiag_par (Nat.zero_add r') (rfl : a + r' = a + r') (rfl : 0 = 0) (rfl : b = b) _ _
    have hRHS_eq :
        seq (castDiag rfl hn_fin (par (idDiag r') (par (gUniform a) (rZeroState b))))
          (castDiag hswap_n hswap_n' (par (swapBlock r' a) (idDiag b))) =
        castDiag rfl hswap_n'
          (seq (castDiag rfl (Nat.add_assoc r' a b).symm
              (par (idDiag r') (par (gUniform a) (rZeroState b))))
            (par (swapBlock r' a) (idDiag b))) := by
      rw [castDiag_seq rfl hswap_n hswap_n', castDiag_comp]
    rw [hRHS_eq]
    have hcomb :
        seq (castDiag rfl (Nat.add_assoc r' a b).symm
            (par (idDiag r') (par (gUniform a) (rZeroState b))))
          (par (swapBlock r' a) (idDiag b)) ≋
        castDiag rfl (Nat.add_assoc a r' b).symm
          (castDiag (Nat.zero_add r') rfl
            (par (gUniform a) (par (idDiag r') (rZeroState b)))) := by
      rw [castDiag_comp]
      rw [← hpc1] at hpar_b
      rw [← hpc2] at hpar_b
      exact trans (seq_cong hpa1 (refl _)) (trans hpar_b (symm hpa2))
    have hcomb_c := castDiag_cong rfl hswap_n' hcomb
    rw [castDiag_comp] at hcomb_c
    exact symm hcomb_c
  exact trans hA (seq_cong (refl _) hB)

/-! ### Proposition 12 (`prop:banf`, `main.tex:428-430`) -/

/-- Proposition 12 (`prop:banf`, `main.tex:428-430`): every affine decohered ZX-diagram `L : p → n`
can be rewritten into block affine normal form `banf hp hn s y P Q x` with invertible `P, Q`. -/
theorem prop_banf {p n : ℕ} {L : DecZX p n} (hL : IsAffine L) :
    ∃ (r d c a b : ℕ) (hp : r + (d + c) = p) (hn : r + (a + b) = n)
      (s : ℝ≥0) (y : QubitBasis p) (P : Matrix (Fin p) (Fin p) (ZMod 2))
      (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (x : QubitBasis n),
      IsUnit P ∧ IsUnit Q ∧ L ≋ banf hp hn s y P Q x := by
  -- Step 1: Put `nameDiag L` into SANF and decompose `M₂` via rank normal form.
  obtain ⟨k, s, M, w, hnm⟩ := isAffine_nameDiag_eq_sanf hL
  let M₁ : Matrix (Fin n) (Fin k) (ZMod 2) := Matrix.of fun i j ↦ M (Fin.castAdd p i) j
  let M₂ : Matrix (Fin p) (Fin k) (ZMod 2) := Matrix.of fun i j ↦ M (Fin.natAdd n i) j
  have hM_split : M = stackRows M₁ M₂ := by
    ext i j
    simp only [stackRows_apply, Matrix.of_apply, M₁, M₂]
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]; congr 1
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
  let x₀ : QubitBasis n := (splitBasis n p w).1
  let y₀ : QubitBasis p := (splitBasis n p w).2
  have hw_eq : w = (splitBasis n p).symm (x₀, y₀) := by simp [x₀, y₀]
  obtain ⟨r, P₀, U, hr_p, hr_k, hP₀, hU, hR₂⟩ := exists_isUnit_mul_mul_eq_rankNormalMat M₂
  set c := p - r
  set k' := k - r
  have hp_rc : r + c = p := Nat.add_sub_cancel' hr_p
  have hk_rk' : r + k' = k := Nat.add_sub_cancel' hr_k
  let C : Matrix (Fin n) (Fin (r + k')) (ZMod 2) :=
    (M₁ * U).reindex (Equiv.refl _) (finCongr hk_rk'.symm)
  let C₁ : Matrix (Fin n) (Fin r) (ZMod 2) := Matrix.of fun i j ↦ C i (Fin.castAdd k' j)
  let C₂ : Matrix (Fin n) (Fin k') (ZMod 2) := Matrix.of fun i j ↦ C i (Fin.natAdd r j)
  have hC_split : C = stackCols C₁ C₂ := by
    ext i j
    simp only [stackCols_apply, Matrix.of_apply, C₁, C₂]
    by_cases hj : j.val < r
    · simp only [hj, ↓reduceDIte]; congr 1
    · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
  have hM₂_eq : M₂ * U = P₀⁻¹ * rankNormalMat p k r := by
    have hd : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det P₀).mp hP₀
    calc M₂ * U = (P₀⁻¹ * P₀) * (M₂ * U) := by rw [Matrix.nonsing_inv_mul P₀ hd, Matrix.one_mul]
      _ = P₀⁻¹ * (P₀ * M₂ * U) := by simp [Matrix.mul_assoc]
      _ = P₀⁻¹ * rankNormalMat p k r := by rw [hR₂]
  have hM₁_re : M₁ * U = (stackCols C₁ C₂).reindex (Equiv.refl _) (finCongr hk_rk') := by
    rw [← hC_split]; ext i j; simp [C]
  let S_id : DecZX 0 ((r + k') + (r + c)) :=
    seq (gUniform (r + k'))
      (seq (gCopy (r + k'))
        (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c)))))
  let S₀ : DecZX 0 (n + p) :=
    seq (castDiag rfl (congrArg (n + ·) hp_rc)
      (seq S_id (par (matArrow (stackCols C₁ C₂)) (idDiag (r + c)))))
      (par (rShift x₀) (seq (matArrow P₀⁻¹) (rShift y₀)))
  have hnm_S₀ : nameDiag L ≋ scaleDiag s S₀ := by
    have hgu_cast : seq (gUniform k) (matArrow U) ≋ gUniform k := matArrow_gUniform_of_isUnit hU
    have hM_arrow : seq (gUniform k) (matArrow M) ≋
        castDiag rfl (congrArg (n + ·) hp_rc)
          (seq S_id (par (matArrow (stackCols C₁ C₂)) (seq (idDiag (r + c))
            (castDiag hp_rc.symm hp_rc.symm (matArrow P₀⁻¹))))) := by
      have h1 : seq (gUniform k) (matArrow M) ≋
          seq (gUniform k) (matArrow (stackRows (M₁ * U) (M₂ * U))) := by
        rw [hM_split, ← stackRows_mul]
        exact trans (seq_cong (symm hgu_cast) (refl _))
          (trans (seq_assoc _ _ _) (seq_cong (refl _) (matArrow_mul _ _)))
      have h2 : matArrow (stackRows (M₁ * U) (M₂ * U)) ≋
          seq (gCopy k) (par (matArrow (M₁ * U))
            (seq (matArrow (rankNormalMat p k r)) (matArrow P₀⁻¹))) := by
        rw [hM₂_eq]
        exact trans (matArrow_fromRows _ _)
          (seq_cong (refl _) (par_cong (refl _) (symm (matArrow_mul _ _))))
      have hC_re : matArrow (M₁ * U) ≋ castDiag hk_rk' rfl (matArrow (stackCols C₁ C₂)) := by
        rw [hM₁_re]
        exact matArrow_reindex rfl hk_rk' (stackCols C₁ C₂)
      have hR_re : matArrow (rankNormalMat p k r) ≋
          castDiag hk_rk' hp_rc (par (idDiag r) (seq (gDiscard k') (rZeroState c))) :=
        matArrow_rankNormalForm hp_rc hk_rk'
      exact trans h1 (trans (seq_cong (refl _) (trans h2
        (seq_cong (refl _) (par_cong hC_re (seq_cong hR_re (refl _))))))
        (step1_cast_factor hk_rk' hp_rc C₁ C₂ (matArrow P₀⁻¹)))
    have hpull_P₀ := step1_pull_right hp_rc S_id (matArrow (stackCols C₁ C₂))
      (matArrow P₀⁻¹) (rShift x₀) (rShift y₀)
    calc nameDiag L
        ≋ sanf s M w := hnm
      _ ≋ scaleDiag s (seq (seq (gUniform k) (matArrow M)) (rShift w)) := by
          rw [sanf_eq_scaleDiag]
          exact symm (scaleDiag_cong s (seq_assoc _ _ _))
      _ ≋ scaleDiag s (seq (seq (gUniform k) (matArrow M)) (par (rShift x₀) (rShift y₀))) := by
          rw [hw_eq]; exact scaleDiag_cong s (seq_cong (refl _) (rShift_add_block x₀ y₀))
      _ ≋ scaleDiag s S₀ := scaleDiag_cong s (trans (seq_cong hM_arrow (refl _)) hpull_P₀)
  -- Step 2: Bend `S₀` via `unnameDiag_post_par` and `unnameDiag_rankNormal_id`.
  have hB_bend :
      seq (par (seq (matArrow P₀⁻¹) (rShift y₀)) (idDiag p)) (capN p) ≋
      seq (par (idDiag p) (seq (rShift y₀) (matArrow P₀))) (capN p) := by
    have hP₀_bend : seq (par (matArrow P₀⁻¹) (idDiag p)) (capN p) ≋
        seq (par (idDiag p) (matArrow P₀)) (capN p) := by
      have h := capN_matArrow_of_isUnit (isUnit_inv hP₀)
      rwa [inv_inv_of_isUnit hP₀] at h
    exact capN_seq_comp _ _ _ _ hP₀_bend (capN_rShift y₀)
  have hL_step2 :
      L ≋ scaleDiag (s * (2 : ℝ≥0) ^ r)
        (seq (rShift y₀)
          (seq (matArrow P₀)
            (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
              (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
                (seq (matArrow (stackCols C₁ C₂)) (rShift x₀)))))) := by
    have hU_inner :
        unnameDiag (castDiag rfl (congrArg (n + ·) hp_rc)
          (seq S_id (par (matArrow (stackCols C₁ C₂)) (idDiag (r + c))))) ≋
        scaleDiag ((2 : ℝ≥0) ^ r)
          (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
            (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
              (matArrow (stackCols C₁ C₂)))) := by
      rw [unnameDiag_cast_right hp_rc]
      have h1 : unnameDiag (seq S_id (par (matArrow (stackCols C₁ C₂)) (idDiag (r + c)))) ≋
          seq (unnameDiag S_id) (matArrow (stackCols C₁ C₂)) :=
        trans (unnameDiag_post_par S_id (matArrow (stackCols C₁ C₂)) (idDiag (r + c))
          (idDiag (r + c)) (refl _)) (seq_id_left _)
      have h2 := trans h1 (trans (seq_cong (unnameDiag_rankNormal_id r k' c) (refl _))
        (trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong _ (seq_assoc _ _ _))))
      have h3 := castDiag_cong hp_rc rfl h2
      rw [scaleDiag_cast, castDiag_seq hp_rc rfl rfl, castDiag_comp] at h3
      exact h3
    have hU := trans (symm (unnameDiag_nameDiag L))
      (trans (unnameDiag_cong hnm_S₀) (trans (unnameDiag_scale s S₀)
        (scaleDiag_cong s (unnameDiag_post_par _ (rShift x₀) _ _ hB_bend))))
    have hU2 := trans hU (scaleDiag_cong s (seq_cong (refl _)
      (seq_cong hU_inner (refl _))))
    have hpull :
        seq (seq (rShift y₀) (matArrow P₀))
          (seq (scaleDiag ((2 : ℝ≥0) ^ r)
            (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
              (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
                (matArrow (stackCols C₁ C₂))))) (rShift x₀)) ≋
        scaleDiag ((2 : ℝ≥0) ^ r)
          (seq (rShift y₀)
            (seq (matArrow P₀)
              (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
                (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
                  (seq (matArrow (stackCols C₁ C₂)) (rShift x₀)))))) := by
      calc seq (seq (rShift y₀) (matArrow P₀))
              (seq (scaleDiag ((2 : ℝ≥0) ^ r)
                (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
                  (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
                    (matArrow (stackCols C₁ C₂))))) (rShift x₀))
          ≋ seq (seq (rShift y₀) (matArrow P₀))
              (scaleDiag ((2 : ℝ≥0) ^ r)
                (seq (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
                  (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
                    (matArrow (stackCols C₁ C₂)))) (rShift x₀))) :=
            seq_cong (refl _) (scaleDiag_seq_left _ _ _)
        _ ≋ scaleDiag ((2 : ℝ≥0) ^ r)
              (seq (seq (rShift y₀) (matArrow P₀))
                (seq (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
                  (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
                    (matArrow (stackCols C₁ C₂)))) (rShift x₀))) := scaleDiag_seq_right _ _ _
        _ ≋ _ := scaleDiag_cong _ (trans (seq_assoc _ _ _)
              (seq_cong (refl _) (seq_cong (refl _) (trans (seq_assoc _ _ _)
                (seq_cong (refl _) (seq_assoc _ _ _))))))
    exact trans hU2 (trans (scaleDiag_cong s hpull) (scaleDiag_mul s _ _))
  -- Step 3: Reduce `C₂` via `reduce_uniform_stackCols`.
  obtain ⟨a, e, f, hn_ae, D₂, Q₁, hQ₁, hstep3⟩ := reduce_uniform_stackCols C₁ C₂
  -- Step 4: Reduce `D₂ : e × r` via rank normal form.
  obtain ⟨r', Q₂, P₂, hr'_e, hr'_r, hQ₂, hP₂, hRD₂⟩ := exists_isUnit_mul_mul_eq_rankNormalMat D₂
  set b := e - r'
  set d := r - r'
  have he_r'b : r' + b = e := Nat.add_sub_cancel' hr'_e
  have hr_r'd : r' + d = r := Nat.add_sub_cancel' hr'_r
  have hp_final : r' + (d + c) = p := by omega
  have hn_final : r' + (a + b) = n := by omega
  have hD₂_eq : D₂ = Q₂⁻¹ * rankNormalMat e r r' * P₂⁻¹ := by
    have hdQ : IsUnit Q₂.det := (Matrix.isUnit_iff_isUnit_det Q₂).mp hQ₂
    have hdP : IsUnit P₂.det := (Matrix.isUnit_iff_isUnit_det P₂).mp hP₂
    calc D₂ = (Q₂⁻¹ * Q₂) * D₂ * (P₂ * P₂⁻¹) := by
          rw [Matrix.nonsing_inv_mul Q₂ hdQ, Matrix.mul_nonsing_inv P₂ hdP,
            Matrix.one_mul, Matrix.mul_one]
      _ = Q₂⁻¹ * (Q₂ * D₂ * P₂) * P₂⁻¹ := by simp [Matrix.mul_assoc]
      _ = Q₂⁻¹ * rankNormalMat e r r' * P₂⁻¹ := by rw [hRD₂]
  let P_blk : Matrix (Fin p) (Fin p) (ZMod 2) :=
    (blockDiag P₂⁻¹ (1 : Matrix (Fin c) (Fin c) (ZMod 2))).reindex
      (finCongr hp_rc) (finCongr hp_rc)
  let P_final : Matrix (Fin p) (Fin p) (ZMod 2) := P_blk * P₀
  let hswap_n : (r' + a) + b = n := by omega
  let hswap_n' : (a + r') + b = n := by omega
  let σ_swap : Equiv.Perm (Fin ((r' + a) + b)) :=
    sumPerm (swapBlockPerm r' a) (1 : Equiv.Perm (Fin b))
  let Q_swap : Matrix (Fin n) (Fin n) (ZMod 2) :=
    (permMat σ_swap).reindex (finCongr hswap_n) (finCongr hswap_n)
  let Q_blk : Matrix (Fin n) (Fin n) (ZMod 2) :=
    (blockDiag (1 : Matrix (Fin a) (Fin a) (ZMod 2)) Q₂⁻¹).reindex
      (finCongr hn_ae) (finCongr hn_ae)
  let Q_final : Matrix (Fin n) (Fin n) (ZMod 2) := Q₁⁻¹ * Q_blk * Q_swap
  have hP_unit : IsUnit P_final :=
    (isUnit_reindex hp_rc (isUnit_blockDiag (isUnit_inv hP₂) isUnit_one)).mul hP₀
  have hQ_swap_unit : IsUnit Q_swap :=
    isUnit_reindex hswap_n (isUnit_permMat σ_swap)
  have hQ_unit : IsUnit Q_final :=
    ((isUnit_inv hQ₁).mul
      (isUnit_reindex hn_ae (isUnit_blockDiag isUnit_one (isUnit_inv hQ₂)))).mul hQ_swap_unit
  refine ⟨r', d, c, a, b, hp_final, hn_final, s * (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ f,
    y₀, P_final, Q_final, x₀, hP_unit, hQ_unit, ?_⟩
  have hcore_mid :
      seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
        (castDiag (Nat.zero_add r) hn_ae (par (gUniform a) (matArrow D₂))) ≋
      seq (matArrow P_blk)
        (seq (castDiag hp_final rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))))
          (seq (castDiag rfl hn_final (par (idDiag r') (par (gUniform a) (rZeroState b))))
            (seq (matArrow Q_swap) (matArrow Q_blk)))) := by
    have hD₂_arrow : matArrow D₂ ≋
        seq (matArrow P₂⁻¹)
          (seq (castDiag hr_r'd he_r'b (par (idDiag r') (seq (gDiscard d) (rZeroState b))))
            (matArrow Q₂⁻¹)) := by
      rw [hD₂_eq]
      exact trans (symm (matArrow_mul _ _))
        (seq_cong (refl _) (trans (symm (matArrow_mul _ _))
          (seq_cong (matArrow_rankNormalForm he_r'b hr_r'd) (refl _))))
    have hP_slide :
        seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c))) (matArrow P₂⁻¹) ≋
        seq (matArrow P_blk) (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c))) := by
      have hPblk_arrow : matArrow P_blk ≋
          castDiag hp_rc hp_rc (par (matArrow P₂⁻¹) (idDiag c)) :=
        trans (matArrow_reindex hp_rc hp_rc _)
          (castDiag_cong hp_rc hp_rc
            (trans (matArrow_par _ _) (par_cong (refl _) (matArrow_one c))))
      have h1 : seq (par (idDiag r) (rZeroEffect c)) (par (matArrow P₂⁻¹) empty) ≋
          seq (par (matArrow P₂⁻¹) (idDiag c)) (par (idDiag r) (rZeroEffect c)) :=
        trans (interchange _ _ _ _)
          (trans (par_cong (trans (seq_id_left _) (symm (seq_id_right _)))
              (trans (seq_id_right _) (symm (seq_id_left _))))
            (symm (interchange _ _ _ _)))
      have hc := castDiag_cong hp_rc (Nat.add_zero r) h1
      rw [castDiag_seq hp_rc (Nat.add_zero r) (Nat.add_zero r),
        castDiag_seq hp_rc hp_rc (Nat.add_zero r)] at hc
      have h2 := trans (seq_cong (refl _) (symm (par_empty_right (matArrow P₂⁻¹)))) hc
      exact trans h2 (seq_cong (symm hPblk_arrow) (refl _))
    have hQblk_arrow : matArrow Q_blk ≋
        castDiag hn_ae hn_ae (par (idDiag a) (matArrow Q₂⁻¹)) :=
      trans (matArrow_reindex hn_ae hn_ae _)
        (castDiag_cong hn_ae hn_ae (trans (matArrow_par _ _) (par_cong (matArrow_one a) (refl _))))
    have hQsw_arrow : matArrow Q_swap ≋
        castDiag hswap_n hswap_n' (par (swapBlock r' a) (idDiag b)) := by
      have hp_sw : castDiag rfl (congrArg (· + b) (Nat.add_comm r' a))
            (par (permDiag (swapBlockPerm r' a)) (idDiag b)) =
          par (swapBlock r' a) (idDiag b) :=
        castDiag_par (rfl : r' + a = r' + a) (Nat.add_comm r' a) (rfl : b = b) (rfl : b = b) _ _
      have hc : castDiag hswap_n hswap_n (permDiag σ_swap) ≋
          castDiag hswap_n hswap_n' (par (swapBlock r' a) (idDiag b)) := by
        rw [← hp_sw, castDiag_comp]
        exact castDiag_cong hswap_n hswap_n
          (trans (symm (perm_par _ _)) (par_cong (refl _) (perm_id b)))
      exact trans (matArrow_reindex hswap_n hswap_n _)
        (trans (castDiag_cong hswap_n hswap_n (matArrow_perm σ_swap)) hc)
    have hcenter := step4_center_aux hr_r'd he_r'b hp_rc hn_ae hp_final hn_final hswap_n hswap_n'
    have hsplit_P_Q :
        castDiag (Nat.zero_add r) hn_ae (par (gUniform a) (matArrow D₂)) ≋
        seq (matArrow P₂⁻¹)
          (seq (castDiag (Nat.zero_add r) hn_ae
              (par (gUniform a)
                (castDiag hr_r'd he_r'b (par (idDiag r') (seq (gDiscard d) (rZeroState b))))))
            (matArrow Q_blk)) := by
      have h1 : par (gUniform a) (matArrow D₂) ≋
          seq (par empty (matArrow P₂⁻¹))
            (seq (par (gUniform a)
                (castDiag hr_r'd he_r'b (par (idDiag r') (seq (gDiscard d) (rZeroState b)))))
              (par (idDiag a) (matArrow Q₂⁻¹))) :=
        trans (par_cong (refl _) hD₂_arrow)
          (trans (par_cong (trans (symm (seq_id_left _))
              (seq_cong (refl _) (symm (seq_id_right _)))) (refl _))
            (trans (symm (interchange _ _ _ _))
              (seq_cong (refl _) (symm (interchange _ _ _ _)))))
      have h1c := castDiag_cong (Nat.zero_add r) hn_ae h1
      rw [castDiag_seq (Nat.zero_add r) (Nat.zero_add r) hn_ae,
        castDiag_seq (Nat.zero_add r) hn_ae hn_ae] at h1c
      exact trans h1c (seq_cong (par_empty_left _) (seq_cong (refl _) (symm hQblk_arrow)))
    calc seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
            (castDiag (Nat.zero_add r) hn_ae (par (gUniform a) (matArrow D₂)))
        ≋ seq (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c))) (matArrow P₂⁻¹))
            (seq (castDiag (Nat.zero_add r) hn_ae
                (par (gUniform a)
                  (castDiag hr_r'd he_r'b (par (idDiag r') (seq (gDiscard d) (rZeroState b))))))
              (matArrow Q_blk)) :=
          trans (seq_cong (refl _) hsplit_P_Q) (symm (seq_assoc _ _ _))
      _ ≋ seq (matArrow P_blk)
            (seq (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
                (castDiag (Nat.zero_add r) hn_ae
                  (par (gUniform a)
                    (castDiag hr_r'd he_r'b (par (idDiag r') (seq (gDiscard d) (rZeroState b)))))))
              (matArrow Q_blk)) :=
          trans (seq_cong hP_slide (refl _))
            (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _))))
      _ ≋ seq (matArrow P_blk)
            (seq (castDiag hp_final rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))))
              (seq (castDiag rfl hn_final (par (idDiag r') (par (gUniform a) (rZeroState b))))
                (seq (matArrow Q_swap) (matArrow Q_blk)))) :=
          seq_cong (refl _)
            (trans (seq_cong hcenter (refl _))
              (trans (seq_assoc _ _ _)
                (seq_cong (refl _) (trans (seq_assoc _ _ _)
                  (seq_cong (refl _) (seq_cong (symm hQsw_arrow) (refl _)))))))
  unfold banf
  have hL_s3 :
      L ≋ scaleDiag (s * (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ f)
        (seq (rShift y₀)
          (seq (matArrow P₀)
            (seq (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
                (castDiag (Nat.zero_add r) hn_ae (par (gUniform a) (matArrow D₂))))
              (seq (matArrow Q₁⁻¹) (rShift x₀))))) := by
    have hinner := trans (symm (seq_assoc _ _ _)) (seq_cong hstep3 (refl (rShift x₀)))
    have hpull1 := trans
      (seq_cong (refl (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))) hinner)
      (trans (seq_cong (refl _) (scaleDiag_seq_left _ _ _)) (scaleDiag_seq_right _ _ _))
    have hpull2 := trans (seq_cong (refl (matArrow P₀)) hpull1) (scaleDiag_seq_right _ _ _)
    have hpull3 := trans (seq_cong (refl (rShift y₀)) hpull2) (scaleDiag_seq_right _ _ _)
    have hfin := trans hL_step2 (trans (scaleDiag_cong _ hpull3) (scaleDiag_mul _ _ _))
    refine trans hfin (scaleDiag_cong _ (seq_cong (refl _) (seq_cong (refl _) ?_)))
    exact trans (symm (seq_assoc _ _ _))
      (trans (seq_cong (symm (seq_assoc _ _ _)) (refl _)) (seq_assoc _ _ _))
  refine trans hL_s3 (scaleDiag_cong _ (seq_cong (refl (rShift y₀)) ?_))
  have hP_merge : seq (matArrow P₀) (matArrow P_blk) ≋ matArrow P_final := matArrow_mul P_blk P₀
  have hQ_merge :
      seq (matArrow Q_swap) (seq (matArrow Q_blk) (matArrow Q₁⁻¹)) ≋ matArrow Q_final :=
    trans (seq_cong (refl _) (matArrow_mul Q₁⁻¹ Q_blk)) (matArrow_mul (Q₁⁻¹ * Q_blk) Q_swap)
  calc seq (matArrow P₀)
          (seq (seq (castDiag hp_rc rfl (par (idDiag r) (rZeroEffect c)))
              (castDiag (Nat.zero_add r) hn_ae (par (gUniform a) (matArrow D₂))))
            (seq (matArrow Q₁⁻¹) (rShift x₀)))
      ≋ seq (matArrow P₀)
          (seq (seq (matArrow P_blk)
              (seq (castDiag hp_final rfl
                  (par (idDiag r') (par (gDiscard d) (rZeroEffect c))))
                (seq (castDiag rfl hn_final (par (idDiag r') (par (gUniform a) (rZeroState b))))
                  (seq (matArrow Q_swap) (matArrow Q_blk)))))
            (seq (matArrow Q₁⁻¹) (rShift x₀))) :=
        seq_cong (refl _) (seq_cong hcore_mid (refl _))
    _ ≋ seq (seq (matArrow P₀) (matArrow P_blk))
          (seq (castDiag hp_final rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))))
            (seq (castDiag rfl hn_final (par (idDiag r') (par (gUniform a) (rZeroState b))))
              (seq (seq (matArrow Q_swap) (seq (matArrow Q_blk) (matArrow Q₁⁻¹))) (rShift x₀)))) :=
        trans (symm (seq_assoc _ _ _))
          (trans (seq_cong (symm (seq_assoc _ _ _)) (refl _))
            (trans (seq_assoc _ _ _)
              (seq_cong (refl _)
                (trans (seq_assoc _ _ _)
                  (seq_cong (refl _)
                    (trans (seq_assoc _ _ _)
                      (seq_cong (refl _)
                        (trans (seq_assoc _ _ _)
                          (trans (seq_cong (refl _) (symm (seq_assoc _ _ _)))
                            (symm (seq_assoc _ _ _)))))))))))
    _ ≋ seq (matArrow P_final)
          (seq (castDiag hp_final rfl (par (idDiag r') (par (gDiscard d) (rZeroEffect c))))
            (seq (castDiag rfl hn_final (par (idDiag r') (par (gUniform a) (rZeroState b))))
              (seq (matArrow Q_final) (rShift x₀)))) :=
        seq_cong hP_merge (seq_cong (refl _) (seq_cong (refl _) (seq_cong hQ_merge (refl _))))

/-! ### Pushing a Fourier normal form through an affine diagram -/

private theorem gEffects_ones (m : ℕ) : gEffects (fun _ : Fin m ↦ (1 : ℝ≥0)) = gDiscard m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gEffects_succ, gDiscard_succ, ih]

/-- The uniform state `gUniform a` is a full-support Fourier normal form with `Λ = 1` and all
parameters equal to `1`. -/
theorem gUniform_eq_fnf (a : ℕ) : gUniform a ≋ fnf 1 (fun _ ↦ 1) := by
  rw [fnf_eq_scaleDiag]
  rw [gEffects_ones]
  have h1 : seq (matArrow (subsetMat a)ᵀ) (gDiscard (2 ^ a - 1)) ≋ gDiscard a :=
    matArrow_gDiscard (subsetMat a)ᵀ
  have h2 : seq (gCopy a) (castDiag rfl (Nat.add_zero a) (par (idDiag a) (gDiscard a))) ≋
      idDiag a := gCopy_gDiscard_right a
  exact symm (trans (scaleDiag_one _)
    (trans (seq_cong (refl _) (trans (seq_cong (refl _)
      (castDiag_cong rfl _ (par_cong (refl _) h1))) h2)) (seq_id_right _)))

private theorem fnf_castDiag {m n : ℕ} (h : m = n) (Λ : ℝ≥0) (lam : Fin (2 ^ m - 1) → ℝ≥0) :
    castDiag rfl h (fnf Λ lam) = fnf Λ (lam ∘ finCongr (by rw [h])) := by
  subst h; rfl

/-- Composing a full-support Fourier normal form `fnf Λ lam` (`0 < Λ`, `∀ j, 0 < lam j`) with any
affine diagram `L : p → n` yields either `0` (`scaleDiag 0 (rZeroState n)`) or a full-support
Fourier normal form followed by an injective matrix arrow `matArrow A` and shift `rShift x`. -/
theorem fnf_seq_isAffine {p n : ℕ} (Λ : ℝ≥0) (hΛ : 0 < Λ)
    (lam : Fin (2 ^ p - 1) → ℝ≥0) (hlam : ∀ j, 0 < lam j)
    {L : DecZX p n} (hL : IsAffine L) :
    seq (fnf Λ lam) L ≋ scaleDiag 0 (rZeroState n) ∨
    ∃ (k : ℕ) (Λ' : ℝ≥0) (lam' : Fin (2 ^ k - 1) → ℝ≥0)
      (A : Matrix (Fin n) (Fin k) (ZMod 2)) (x : QubitBasis n),
      0 < Λ' ∧ (∀ j, 0 < lam' j) ∧ Function.Injective A.mulVec ∧
      seq (fnf Λ lam) L ≋ seq (fnf Λ' lam') (seq (matArrow A) (rShift x)) := by
  obtain ⟨r, d, c, a, b, hp, hn, s, y, P, Q, x, hP, hQ, hbanf⟩ := prop_banf hL
  by_cases hs : s = 0
  · left
    subst hs
    unfold banf at hbanf
    exact trans (seq_cong (refl _) hbanf)
      (trans (scaleDiag_seq_right 0 _ _) (scalar_zero_absorb _ _))
  · right
    have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs
    have hstep1 : seq (fnf Λ lam) (rShift y) ≋
        fnf (Λ * ∏ j : Fin (2 ^ p - 1), if ((subsetMat p)ᵀ.mulVec y) j = 0 then 1 else lam j)
          (fun j ↦ if ((subsetMat p)ᵀ.mulVec y) j = 0 then lam j else (lam j)⁻¹) :=
      fnf_rShift Λ lam (fun j ↦ ne_of_gt (hlam j)) y
    set Λ₁ := s * (Λ * ∏ j : Fin (2 ^ p - 1),
      if ((subsetMat p)ᵀ.mulVec y) j = 0 then 1 else lam j)
    set lam₁ : Fin (2 ^ p - 1) → ℝ≥0 :=
      (fun j ↦ if ((subsetMat p)ᵀ.mulVec y) j = 0 then lam j else (lam j)⁻¹) ∘ subsetPerm hP
    have hΛ₁ : 0 < Λ₁ :=
      mul_pos hs_pos (mul_pos hΛ (Finset.prod_pos fun j _ ↦ by
        split_ifs; exacts [zero_lt_one, hlam j]))
    have hlam₁ : ∀ j, 0 < lam₁ j := fun j ↦ by
      dsimp only [lam₁, Function.comp_apply]
      split_ifs; exacts [hlam _, inv_pos.mpr (hlam _)]
    have hA : scaleDiag s (seq (fnf Λ lam) (seq (rShift y) (matArrow P))) ≋ fnf Λ₁ lam₁ :=
      trans (scaleDiag_cong s (trans (symm (seq_assoc _ _ _))
        (trans (seq_cong hstep1 (refl _)) (prop_perm _ _ hP)))) (fnf_scale s _ _)
    have hp_assoc : (r + d) + c = p := by omega
    let lam₁' : Fin (2 ^ ((r + d) + c) - 1) → ℝ≥0 := lam₁ ∘ finCongr (by rw [hp_assoc])
    have hlam₁' : ∀ j, 0 < lam₁' j := fun j ↦ hlam₁ _
    obtain ⟨Λ₂, lam₂, hΛ₂, hlam₂, hpost⟩ := fnf_postselect_rZeroEffect Λ₁ hΛ₁ lam₁' hlam₁'
    obtain ⟨Λ₃, lam₃, hΛ₃, hlam₃, hdisc⟩ := fnf_discard_gDiscard Λ₂ hΛ₂ lam₂ hlam₂
    have hB_split :
        castDiag hp rfl (par (idDiag r) (par (gDiscard d) (rZeroEffect c))) ≋
        seq (castDiag hp_assoc (Nat.add_zero (r + d)) (par (idDiag (r + d)) (rZeroEffect c)))
          (castDiag rfl (Nat.add_zero r) (par (idDiag r) (gDiscard d))) := by
      have hi : par (par (idDiag r) (gDiscard d)) (rZeroEffect c) ≋
          seq (par (par (idDiag r) (idDiag d)) (rZeroEffect c))
            (par (par (idDiag r) (gDiscard d)) empty) :=
        trans (par_cong (symm (trans (interchange _ _ _ _)
            (par_cong (seq_id_left _) (seq_id_left _)))) (symm (seq_id_right _)))
          (symm (interchange _ _ _ _))
      have hpa := castDiag_cong hp rfl
        (trans (symm (par_assoc (idDiag r) (gDiscard d) (rZeroEffect c)))
          (castDiag_cong (Nat.add_assoc r d c) (Nat.add_assoc r 0 0) hi))
      rw [castDiag_comp, castDiag_seq hp_assoc (Nat.add_zero (r + d)) rfl] at hpa
      have hL : castDiag hp_assoc (Nat.add_zero (r + d))
            (par (par (idDiag r) (idDiag d)) (rZeroEffect c)) ≋
          castDiag hp_assoc (Nat.add_zero (r + d)) (par (idDiag (r + d)) (rZeroEffect c)) :=
        castDiag_cong _ _ (par_cong (idDiag_add r d) (refl _))
      have hR : castDiag (Nat.add_zero (r + d)) rfl (par (par (idDiag r) (gDiscard d)) empty) ≋
          castDiag rfl (Nat.add_zero r) (par (idDiag r) (gDiscard d)) :=
        par_empty_right (par (idDiag r) (gDiscard d))
      exact trans hpa (seq_cong hL hR)
    have hB : seq (fnf Λ₁ lam₁)
          (castDiag hp rfl (par (idDiag r) (par (gDiscard d) (rZeroEffect c)))) ≋
        fnf Λ₃ lam₃ := by
      calc seq (fnf Λ₁ lam₁)
              (castDiag hp rfl (par (idDiag r) (par (gDiscard d) (rZeroEffect c))))
          ≋ seq (seq (fnf Λ₁ lam₁)
                (castDiag hp_assoc (Nat.add_zero (r + d))
                  (par (idDiag (r + d)) (rZeroEffect c))))
              (castDiag rfl (Nat.add_zero r) (par (idDiag r) (gDiscard d))) :=
            trans (seq_cong (refl _) hB_split) (symm (seq_assoc _ _ _))
        _ = seq (seq (castDiag rfl hp_assoc.symm (fnf Λ₁ lam₁))
                (castDiag rfl (Nat.add_zero (r + d)) (par (idDiag (r + d)) (rZeroEffect c))))
              (castDiag rfl (Nat.add_zero r) (par (idDiag r) (gDiscard d))) := by
            rw [seq_castDiag_mid hp_assoc.symm (fnf Λ₁ lam₁)
              (castDiag rfl (Nat.add_zero (r + d)) (par (idDiag (r + d)) (rZeroEffect c)))]
            rfl
        _ ≋ seq (fnf Λ₂ lam₂) (castDiag rfl (Nat.add_zero r) (par (idDiag r) (gDiscard d))) := by
            rw [fnf_castDiag hp_assoc.symm]
            exact seq_cong hpost (refl _)
        _ ≋ fnf Λ₃ lam₃ := hdisc
    obtain ⟨lam₄, hlam₄_pos, hfnf_par⟩ := fnf_par Λ₃ 1 lam₃ (fun _ : Fin (2 ^ a - 1) ↦ (1 : ℝ≥0))
    have hlam₄ : ∀ j, 0 < lam₄ j := hlam₄_pos hlam₃ (fun _ ↦ zero_lt_one)
    have hΛ₄ : 0 < Λ₃ * 1 := by simpa using hΛ₃
    have hn_assoc : (r + a) + b = n := by omega
    have hC_split :
        castDiag rfl hn (par (idDiag r) (par (gUniform a) (rZeroState b))) ≋
        seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
          (castDiag (Nat.add_zero (r + a)) hn_assoc (par (idDiag (r + a)) (rZeroState b))) := by
      have hi : par (par (idDiag r) (gUniform a)) (rZeroState b) ≋
          seq (par (par (idDiag r) (gUniform a)) empty)
            (par (par (idDiag r) (idDiag a)) (rZeroState b)) :=
        trans (par_cong (symm (trans (interchange _ _ _ _)
            (par_cong (seq_id_right _) (seq_id_right _)))) (symm (seq_id_left _)))
          (symm (interchange _ _ _ _))
      have hpa := castDiag_cong rfl hn
        (trans (symm (par_assoc (idDiag r) (gUniform a) (rZeroState b)))
          (castDiag_cong (Nat.add_assoc r 0 0) (Nat.add_assoc r a b) hi))
      rw [castDiag_comp, castDiag_seq rfl (Nat.add_zero (r + a)) hn_assoc] at hpa
      have hL : castDiag rfl (Nat.add_zero (r + a))
            (par (par (idDiag r) (gUniform a)) empty) ≋
          castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)) :=
        par_empty_right (par (idDiag r) (gUniform a))
      have hR : castDiag (Nat.add_zero (r + a)) hn_assoc
            (par (par (idDiag r) (idDiag a)) (rZeroState b)) ≋
          castDiag (Nat.add_zero (r + a)) hn_assoc (par (idDiag (r + a)) (rZeroState b)) :=
        castDiag_cong _ _ (par_cong (idDiag_add r a) (refl _))
      exact trans hpa (seq_cong hL hR)
    have hC_uni :
        seq (fnf Λ₃ lam₃) (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) ≋
        fnf (Λ₃ * 1) lam₄ := by
      have h1 : seq (fnf Λ₃ lam₃) (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) ≋
          castDiag (by omega : 0 + 0 = 0) rfl (par (fnf Λ₃ lam₃) (gUniform a)) := by
        have hpe := symm (par_empty_right (fnf Λ₃ lam₃))
        calc seq (fnf Λ₃ lam₃) (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
            ≋ seq (castDiag (by omega : 0 + 0 = 0) (Nat.add_zero r) (par (fnf Λ₃ lam₃) empty))
                (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) :=
              seq_cong hpe (refl _)
          _ = castDiag (by omega : 0 + 0 = 0) rfl
                (seq (par (fnf Λ₃ lam₃) empty) (par (idDiag r) (gUniform a))) :=
              (castDiag_seq (by omega : 0 + 0 = 0) (Nat.add_zero r) rfl _ _).symm
          _ ≋ castDiag (by omega : 0 + 0 = 0) rfl (par (fnf Λ₃ lam₃) (gUniform a)) :=
              castDiag_cong _ rfl (trans (interchange _ _ _ _)
                (par_cong (seq_id_right _) (seq_id_left _)))
      exact trans h1 (trans (castDiag_cong _ rfl (par_cong (refl _) (gUniform_eq_fnf a))) hfnf_par)
    let Q_re : Matrix (Fin n) (Fin ((r + a) + b)) (ZMod 2) :=
      Q.reindex (Equiv.refl _) (finCongr hn_assoc.symm)
    let Q₁ : Matrix (Fin n) (Fin (r + a)) (ZMod 2) :=
      Matrix.of fun i j ↦ Q_re i (Fin.castAdd b j)
    let Q₂ : Matrix (Fin n) (Fin b) (ZMod 2) :=
      Matrix.of fun i j ↦ Q_re i (Fin.natAdd (r + a) j)
    have hQ_split : Q_re = stackCols Q₁ Q₂ := by
      ext i j
      simp only [stackCols_apply, Matrix.of_apply, Q₁, Q₂]
      by_cases hj : j.val < r + a
      · simp only [hj, ↓reduceDIte]; congr 1
      · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
    have hQ₁_inj : Function.Injective Q₁.mulVec :=
      mulVec_injective_of_isUnit_stackCols hQ hn_assoc Q₁ Q₂ hQ_split
    have hD :
        seq (castDiag (Nat.add_zero (r + a)) hn_assoc (par (idDiag (r + a)) (rZeroState b)))
          (matArrow Q) ≋ matArrow Q₁ := by
      have hQ_eq : Q = (stackCols Q₁ Q₂).reindex (Equiv.refl _) (finCongr hn_assoc) := by
        rw [← hQ_split]; ext i j; simp [Q_re]
      have hre : matArrow Q ≋ castDiag hn_assoc rfl (matArrow (stackCols Q₁ Q₂)) := by
        rw [hQ_eq]; exact matArrow_reindex rfl hn_assoc _
      have hcs :
          seq (castDiag (Nat.add_zero (r + a)) hn_assoc (par (idDiag (r + a)) (rZeroState b)))
            (castDiag hn_assoc rfl (matArrow (stackCols Q₁ Q₂))) =
          seq (castDiag (Nat.add_zero (r + a)) rfl (par (idDiag (r + a)) (rZeroState b)))
            (matArrow (stackCols Q₁ Q₂)) := by
        rw [← castDiag_seq (Nat.add_zero (r + a)) hn_assoc rfl,
          castDiag_seq (Nat.add_zero (r + a)) rfl rfl]
        simp only [castDiag_rfl]
      exact trans (seq_cong (refl _) hre)
        (by rw [hcs]; exact matArrow_stackCols_rZeroState_right Q₁ Q₂)
    refine ⟨r + a, Λ₃ * 1, lam₄, Q₁, x, hΛ₄, hlam₄, hQ₁_inj, ?_⟩
    unfold banf at hbanf
    calc seq (fnf Λ lam) L
        ≋ scaleDiag s
            (seq (fnf Λ lam)
              (seq (rShift y)
                (seq (matArrow P)
                  (seq (castDiag hp rfl (par (idDiag r) (par (gDiscard d) (rZeroEffect c))))
                    (seq (castDiag rfl hn (par (idDiag r) (par (gUniform a) (rZeroState b))))
                      (seq (matArrow Q) (rShift x))))))) :=
          trans (seq_cong (refl _) hbanf) (scaleDiag_seq_right s _ _)
      _ ≋ seq (scaleDiag s (seq (fnf Λ lam) (seq (rShift y) (matArrow P))))
            (seq (castDiag hp rfl (par (idDiag r) (par (gDiscard d) (rZeroEffect c))))
              (seq (castDiag rfl hn (par (idDiag r) (par (gUniform a) (rZeroState b))))
                (seq (matArrow Q) (rShift x)))) :=
          trans (scaleDiag_cong s (trans (seq_cong (refl _) (symm (seq_assoc _ _ _)))
            (symm (seq_assoc _ _ _)))) (symm (scaleDiag_seq_left s _ _))
      _ ≋ seq (seq (fnf Λ₁ lam₁)
              (castDiag hp rfl (par (idDiag r) (par (gDiscard d) (rZeroEffect c)))))
            (seq (castDiag rfl hn (par (idDiag r) (par (gUniform a) (rZeroState b))))
              (seq (matArrow Q) (rShift x))) :=
          trans (seq_cong hA (refl _)) (symm (seq_assoc _ _ _))
      _ ≋ seq (fnf Λ₃ lam₃)
            (seq (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
                (castDiag (Nat.add_zero (r + a)) hn_assoc (par (idDiag (r + a)) (rZeroState b))))
              (seq (matArrow Q) (rShift x))) :=
          seq_cong hB (seq_cong hC_split (refl _))
      _ ≋ seq (seq (fnf Λ₃ lam₃) (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))))
            (seq (seq (castDiag (Nat.add_zero (r + a)) hn_assoc
                (par (idDiag (r + a)) (rZeroState b)))
              (matArrow Q)) (rShift x)) :=
          trans (symm (seq_assoc _ _ _))
            (trans (seq_cong (symm (seq_assoc _ _ _)) (refl _))
              (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))))
      _ ≋ seq (fnf (Λ₃ * 1) lam₄) (seq (matArrow Q₁) (rShift x)) :=
          seq_cong hC_uni (seq_cong hD (refl _))

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
