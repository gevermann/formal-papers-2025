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

public import Papers.arxiv_2508_04296.DecZX.Defs

/-!
# Decohered ZX-Calculus: Scalable Combinators, Matrix Arrows, and Equational Rules

This module defines the scalable spider combinators, matrix arrows `matArrow A`, the subset
matrix `subsetMat n`, the left/right diagrams of Rule `L`, and the full inductive equational
theory `DecZX.DiagramEq` of Carette, Cojocaru, and Vilmart, *The decohered ZX-calculus*
(`arXiv:2508.04296`, `main.tex:314-379`).

## Main definitions

- Scaled green/red combinators: `DecZX.gDiscard`, `DecZX.gEffects`, `DecZX.gState`,
  `DecZX.gStateOne`, `DecZX.gUniform`, `DecZX.gCopy`, `DecZX.rState`, `DecZX.rZeroState`,
  `DecZX.rZeroEffect`, `DecZX.rShift`, `DecZX.rXor`.
- `DecZX.matArrowRow`, `DecZX.matArrow` (`main.tex:362-365`): Matrix arrows indexed by
  `A ∈ M_{m × n}(𝔽₂)`.
- `DecZX.nonzeroBasisEquiv`, `DecZX.subsetMat`, `DecZX.ruleLVec`, `DecZX.fourierParamNNReal`,
  `DecZX.ruleLLHS`, `DecZX.ruleLRHS` (`main.tex:378`).
- `DecZX.DiagramEq` (`main.tex:314-379`, Figures `fig2` & `fig3`): Compact-closed PROP,
  flexsymmetry, scalar, `F1`, `F2`, `V1`, `V2`, `B1`–`B4`, `M`, and `L` rewrite rules.

## Main results

- `DecZX.interp_gDiscard`, `DecZX.interp_gEffects`, `DecZX.interp_gState`,
  `DecZX.interp_gUniform`, `DecZX.interp_gCopy`, `DecZX.interp_rZeroState`,
  `DecZX.interp_rZeroEffect`, `DecZX.interp_rShift`, `DecZX.interp_rXor`,
  `DecZX.interp_matArrowRow`, `DecZX.interp_matArrow`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

/-! ### Scaled spiders, states, effects, and matrix arrows (`main.tex:356-378`) -/

/-- `n`-qubit green discard effect `gDiscard n : n → 0` (tensor of `gSpider 1 0 1`). -/
@[expose] def gDiscard : (n : ℕ) → DecZX n 0
  | 0 => empty
  | n + 1 => castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1))

theorem interp_gDiscard (n : ℕ) :
    (gDiscard n).interp = detMatNNReal (fun (_ : QubitBasis n) ↦ (0 : QubitBasis 0)) := by
  induction n with
  | zero =>
    ext u z
    have h1 : u = z := funext fun i ↦ Fin.elim0 i
    have h2 : z = 0 := funext fun i ↦ Fin.elim0 i
    simp only [gDiscard, interp_empty, Matrix.one_apply, detMatNNReal_apply, h1, h2, ↓reduceIte]
  | succ n ih =>
    ext u z
    simp only [gDiscard, interp_castDiag, interp_par, ih, interp_gSpider, castMat_apply,
      tensorMat_apply, detMatNNReal_apply, gSpiderMatNNReal_apply, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul]
    have hu0 : u = 0 := funext fun i ↦ Fin.elim0 i
    have h00 : (splitBasis 0 0 ((castBasis (by omega : 0 + 0 = 0)).symm u)).1 = 0 :=
      funext fun i ↦ Fin.elim0 i
    set d : QubitBasis 0 := (splitBasis 0 0 ((castBasis (by omega : 0 + 0 = 0)).symm u)).2
    have hd0 : d = 0 := funext fun i ↦ Fin.elim0 i
    have hd1 : d = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    rw [h00]
    simp only [hu0, ↓reduceIte, one_mul]
    have hrf : (castBasis (rfl : n + 1 = n + 1)).symm z = z := by
      funext i; rw [castBasis_symm_apply]; rfl
    rw [hrf]
    set b : QubitBasis 1 := (splitBasis n 1 z).2
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    rcases zmod2_eq_zero_or_one (b 0) with hb | hb
    · have hb0 : b = 0 := by funext i; fin_cases i; exact hb
      have hb1 : b ≠ (fun _ ↦ 1) := fun h ↦ h01 (hb0.symm.trans h)
      have ha : d = 0 ∧ b = 0 := ⟨hd0, hb0⟩
      have hb' : ¬(d = (fun _ ↦ 1) ∧ b = (fun _ ↦ 1)) := fun h ↦ hb1 h.2
      simp only [eq_true ha, eq_false hb', ↓reduceIte, add_zero]
    · have hb1 : b = (fun _ ↦ 1) := by funext i; fin_cases i; exact hb
      have hb0 : b ≠ 0 := fun h ↦ h01 (h.symm.trans hb1)
      have ha : ¬(d = 0 ∧ b = 0) := fun h ↦ hb0 h.2
      have hb' : d = (fun _ ↦ 1) ∧ b = (fun _ ↦ 1) := ⟨hd1, hb1⟩
      simp only [eq_false ha, eq_true hb', ↓reduceIte, zero_add]

/-- Tensor product of green effects `gSpider 1 0 (μ i)` on `n` wires. -/
@[expose] def gEffects : {n : ℕ} → (Fin n → ℝ≥0) → DecZX n 0
  | 0, _ => empty
  | n + 1, μ =>
    castDiag rfl (by omega : 0 + 0 = 0)
      (par (gEffects fun i : Fin n ↦ μ (Fin.castAdd 1 i)) (gSpider 1 0 (μ (Fin.natAdd n 0))))

theorem interp_gEffects :
    ∀ {n : ℕ} (μ : Fin n → ℝ≥0) (u : QubitBasis 0) (z : QubitBasis n),
      (gEffects μ).interp u z = ∏ i : Fin n, μ i ^ (z i).val
  | 0, _, u, z => by
    have hu : u = z := Subsingleton.elim _ _
    simp [gEffects, hu]
  | n + 1, μ, u, z => by
    simp only [gEffects, interp_castDiag, interp_par, interp_gSpider, castMat_apply,
      tensorMat_apply, interp_gEffects, gSpiderMatNNReal_apply, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul]
    have hrf : (castBasis (rfl : n + 1 = n + 1)).symm z = z := by
      funext i; rw [castBasis_symm_apply]; rfl
    rw [hrf, Fin.prod_univ_castSucc]
    have hprod : (∏ i : Fin n, μ (Fin.castAdd 1 i) ^ ((splitBasis n 1 z).1 i).val) =
        ∏ i : Fin n, μ i.castSucc ^ (z i.castSucc).val := by
      apply Finset.prod_congr rfl
      intro i _
      have heq : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
      rw [splitBasis_apply_fst, heq]
    rw [hprod]
    congr 1
    set d : QubitBasis 0 := (splitBasis 0 0 ((castBasis (by omega : 0 + 0 = 0)).symm u)).2
    have hd0 : d = 0 := Subsingleton.elim _ _
    have hd1 : d = (fun _ ↦ 1) := Subsingleton.elim _ _
    set b : QubitBasis 1 := (splitBasis n 1 z).2
    have hlast : z (Fin.last n) = b 0 := by
      rw [show b 0 = z (Fin.natAdd n 0) from splitBasis_apply_snd n 1 z 0]
      congr 1
    have hmlast : μ (Fin.natAdd n 0) = μ (Fin.last n) := by congr 1
    rw [hlast, hmlast]
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    rcases zmod2_eq_zero_or_one (b 0) with hb | hb
    · have hb0 : b = 0 := by funext i; fin_cases i; exact hb
      have hb1 : b ≠ (fun _ ↦ 1) := fun h ↦ h01 (hb0.symm.trans h)
      have ha : d = 0 ∧ b = 0 := ⟨hd0, hb0⟩
      have hb' : ¬(d = (fun _ ↦ 1) ∧ b = (fun _ ↦ 1)) := fun h ↦ hb1 h.2
      simp only [eq_true ha, eq_false hb', ↓reduceIte, add_zero]
      simp only [hb, ZMod.val_zero, pow_zero]
    · have hb1 : b = (fun _ ↦ 1) := by funext i; fin_cases i; exact hb
      have hb0 : b ≠ 0 := fun h ↦ h01 (h.symm.trans hb1)
      have ha : ¬(d = 0 ∧ b = 0) := fun h ↦ hb0 h.2
      have hb' : d = (fun _ ↦ 1) ∧ b = (fun _ ↦ 1) := ⟨hd1, hb1⟩
      simp only [eq_false ha, eq_true hb', ↓reduceIte, zero_add]
      simp only [hb, ZMod.val_one, pow_one]

/-- Tensor product of green states `gSpider 0 1 (μ i)` on `n` wires. -/
@[expose] def gState : {n : ℕ} → (Fin n → ℝ≥0) → DecZX 0 n
  | 0, _ => empty
  | n + 1, μ =>
    castDiag (by omega : 0 + 0 = 0) rfl
      (par (gState fun i : Fin n ↦ μ (Fin.castAdd 1 i)) (gSpider 0 1 (μ (Fin.natAdd n 0))))

theorem interp_gState :
    ∀ {n : ℕ} (μ : Fin n → ℝ≥0) (u : QubitBasis n) (z : QubitBasis 0),
      (gState μ).interp u z = ((2 : ℝ≥0) ^ n)⁻¹ * ∏ i : Fin n, μ i ^ (u i).val
  | 0, _, u, z => by
    have huz : u = z := Subsingleton.elim _ _
    simp [gState, huz]
  | n + 1, μ, u, z => by
    simp only [gState, interp_castDiag, interp_par, interp_gSpider, castMat_apply,
      tensorMat_apply, interp_gState, gSpiderMatNNReal_apply, pow_zero]
    have hrf : (castBasis (rfl : n + 1 = n + 1)).symm u = u := by
      funext i; rw [castBasis_symm_apply]; rfl
    rw [hrf, Fin.prod_univ_castSucc, pow_succ, mul_inv]
    have hprod : (∏ i : Fin n, μ (Fin.castAdd 1 i) ^ ((splitBasis n 1 u).1 i).val) =
        ∏ i : Fin n, μ i.castSucc ^ (u i.castSucc).val := by
      apply Finset.prod_congr rfl
      intro i _
      have heq : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
      rw [splitBasis_apply_fst, heq]
    rw [hprod]
    set d : QubitBasis 0 := (splitBasis 0 0 ((castBasis (by omega : 0 + 0 = 0)).symm z)).2
    have hd0 : d = 0 := Subsingleton.elim _ _
    have hd1 : d = (fun _ ↦ 1) := Subsingleton.elim _ _
    set b : QubitBasis 1 := (splitBasis n 1 u).2
    have hlast : u (Fin.last n) = b 0 := by
      rw [show b 0 = u (Fin.natAdd n 0) from splitBasis_apply_snd n 1 u 0]
      congr 1
    have hmlast : μ (Fin.natAdd n 0) = μ (Fin.last n) := by congr 1
    rw [hlast, hmlast, one_div]
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    rcases zmod2_eq_zero_or_one (b 0) with hb | hb
    · have hb0 : b = 0 := by funext i; fin_cases i; exact hb
      have hb1 : b ≠ (fun _ ↦ 1) := fun h ↦ h01 (hb0.symm.trans h)
      have ha : b = 0 ∧ d = 0 := ⟨hb0, hd0⟩
      have hb' : ¬(b = (fun _ ↦ 1) ∧ d = (fun _ ↦ 1)) := fun h ↦ hb1 h.1
      simp only [eq_true ha, eq_false hb', ↓reduceIte, add_zero]
      simp only [hb, ZMod.val_zero, pow_zero, mul_one]
      ring
    · have hb1 : b = (fun _ ↦ 1) := by funext i; fin_cases i; exact hb
      have hb0 : b ≠ 0 := fun h ↦ h01 (h.symm.trans hb1)
      have ha : ¬(b = 0 ∧ d = 0) := fun h ↦ hb0 h.1
      have hb' : b = (fun _ ↦ 1) ∧ d = (fun _ ↦ 1) := ⟨hb1, hd1⟩
      simp only [eq_false ha, eq_true hb', ↓reduceIte, zero_add]
      simp only [hb, ZMod.val_one, pow_one]
      ring

/-- Tensor product of `n` phaseless green states `gSpider 0 1 1`. -/
@[expose] def gStateOne (n : ℕ) : DecZX 0 n := gState (fun _ ↦ 1)

theorem gDiscard_zero : gDiscard 0 = empty := by rfl

theorem gDiscard_succ (n : ℕ) :
    gDiscard (n + 1) = castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1)) := by
  rfl

theorem gEffects_zero (μ : Fin 0 → ℝ≥0) : gEffects μ = empty := by rfl

theorem gEffects_succ {n : ℕ} (μ : Fin (n + 1) → ℝ≥0) :
    gEffects μ =
      castDiag rfl (by omega : 0 + 0 = 0)
        (par (gEffects fun i : Fin n ↦ μ (Fin.castAdd 1 i)) (gSpider 1 0 (μ (Fin.natAdd n 0)))) :=
  by rfl

theorem gStateOne_zero : gStateOne 0 = empty := by rfl

theorem gStateOne_one :
    gStateOne 1 = castDiag (by omega : 0 + 0 = 0) rfl (par empty (gSpider 0 1 1)) := by rfl

/-- Uniform state `∑_{x ∈ 𝔽₂ⁿ} |x⟩` (`2^n · gStateOne n`). -/
@[expose] def gUniform (n : ℕ) : DecZX 0 n := scaleDiag ((2 : ℝ≥0) ^ n) (gStateOne n)

theorem gUniform_eq_scaleDiag (n : ℕ) :
    gUniform n = scaleDiag ((2 : ℝ≥0) ^ n) (gStateOne n) := by rfl

theorem gUniform_zero : gUniform 0 = scaleDiag 1 empty := by
  simp [gUniform, gStateOne, gState]

theorem gUniform_one :
    gUniform 1 = scaleDiag 2 (castDiag (by omega : 0 + 0 = 0) rfl (par empty (gSpider 0 1 1))) := by
  simp [gUniform, gStateOne, gState]

theorem interp_gUniform (n : ℕ) (u : QubitBasis n) (z : QubitBasis 0) :
    (gUniform n).interp u z = 1 := by
  simp only [gUniform, gStateOne, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_gState,
    one_pow, Finset.prod_const_one, mul_one]
  exact mul_inv_cancel₀ (pow_ne_zero n (by norm_num))

/-- `n`-qubit green copy diagram `gCopy n : n → n + n` (`|x⟩ ↦ |x, x⟩`). -/
@[expose] def gCopy : (n : ℕ) → DecZX n (n + n)
  | 0 => empty
  | n + 1 =>
    seq (par (gCopy n) (gSpider 1 2 1))
      (castDiag (by omega : (n + 1) + (n + 1) = (n + n) + 2) rfl
        (permDiag (pairLastPerm n).symm))

theorem interp_gCopy (n : ℕ) :
    (gCopy n).interp = detMatNNReal (fun z ↦ (splitBasis n n).symm (z, z)) := by
  induction n with
  | zero =>
    ext u z
    have h1 : u = z := funext fun i ↦ Fin.elim0 i
    have h2 : (splitBasis 0 0).symm (z, z) = z := funext fun i ↦ Fin.elim0 i
    simp only [gCopy, interp_empty, Matrix.one_apply, detMatNNReal_apply, h1, h2, ↓reduceIte]
  | succ n ih =>
    have hg12 : gSpiderMatNNReal 1 2 1 = detMatNNReal (fun z _ ↦ z 0) := by
      ext u z
      simp only [gSpiderMatNNReal_apply, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
        one_mul, detMatNNReal_apply]
      have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
      rcases zmod2_eq_zero_or_one (z 0) with hz | hz
      · have hz0 : z = 0 := by funext i; fin_cases i; exact hz
        have hz1 : z ≠ (fun _ ↦ 1) := fun h ↦ h01 (hz0.symm.trans h)
        have hfun : (fun _ : Fin 2 ↦ z 0) = 0 := by funext i; exact hz
        have hne : ¬(u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1)) := fun h ↦ hz1 h.2
        simp only [hfun, eq_true hz0, eq_false hne, and_true, ↓reduceIte, add_zero]
      · have hz1 : z = (fun _ ↦ 1) := by funext i; fin_cases i; exact hz
        have hz0 : z ≠ 0 := fun h ↦ h01 (h.symm.trans hz1)
        have hfun : (fun _ : Fin 2 ↦ z 0) = (fun _ ↦ 1) := by funext i; exact hz
        have hne : ¬(u = 0 ∧ z = 0) := fun h ↦ hz0 h.2
        simp only [hfun, eq_true hz1, eq_false hne, and_true, ↓reduceIte, zero_add]
    simp only [gCopy, interp_seq, interp_castDiag, interp_par, interp_gSpider, interp_permDiag,
      ih, hg12, detMatNNReal_tensor, detMatNNReal_cast, detMatNNReal_mul]
    apply detMatNNReal_congr
    intro z
    funext i
    simp only [Function.comp_apply, castBasis_apply, castBasis_symm_apply, permBasis_apply,
      Equiv.symm_symm, finCongr_refl, Equiv.refl_apply]
    have hval := pairLastPerm_apply n i
    by_cases h1 : i.val < n
    · rw [splitBasis_symm_apply_lt _ _ _
          (by simp only [finCongr_apply, Fin.val_cast, hval]; split_ifs; omega),
        splitBasis_symm_apply_lt _ _ _
          (by simp only [finCongr_apply, Fin.val_cast, hval]; split_ifs; omega),
        splitBasis_symm_apply_lt _ _ _ (by omega),
        splitBasis_apply_fst]
      congr 1; ext; simp [hval, h1]
    · by_cases h2 : i.val = n
      · rw [splitBasis_symm_apply_ge _ _ _
            (by simp only [finCongr_apply, Fin.val_cast, hval]; split_ifs; omega),
          splitBasis_symm_apply_lt _ _ _ (by omega),
          splitBasis_apply_snd]
        congr 1; ext; simp; omega
      · by_cases h3 : i.val < n + 1 + n
        · rw [splitBasis_symm_apply_lt _ _ _
              (by simp only [finCongr_apply, Fin.val_cast, hval]; split_ifs; omega),
            splitBasis_symm_apply_ge _ _ _
              (by simp only [finCongr_apply, Fin.val_cast, hval]; split_ifs; omega),
            splitBasis_symm_apply_ge _ _ _ (by omega),
            splitBasis_apply_fst]
          congr 1; ext; simp [hval, h1, h2, h3]; omega
        · rw [splitBasis_symm_apply_ge _ _ _
              (by simp only [finCongr_apply, Fin.val_cast, hval]; split_ifs; omega),
            splitBasis_symm_apply_ge _ _ _ (by omega),
            splitBasis_apply_snd]
          congr 1; ext; simp; omega

/-- Tensor product of red states `rSpider 0 1 (p i)` on `n` wires. -/
@[expose] def rState : {n : ℕ} → (Fin n → Prob) → DecZX 0 n
  | 0, _ => empty
  | n + 1, p =>
    castDiag (by omega : 0 + 0 = 0) rfl
      (par (rState fun i : Fin n ↦ p (Fin.castAdd 1 i)) (rSpider 0 1 (p (Fin.natAdd n 0))))

/-- `n`-qubit computational zero state `|0...0⟩` (`rZeroState n : 0 → n`). -/
@[expose] def rZeroState (n : ℕ) : DecZX 0 n := rState (fun _ ↦ Prob.zero)

theorem interp_rZeroState (n : ℕ) :
    (rZeroState n).interp = detMatNNReal (fun (_ : QubitBasis 0) ↦ (0 : QubitBasis n)) := by
  induction n with
  | zero =>
    ext u z
    have h1 : u = z := funext fun i ↦ Fin.elim0 i
    have h2 : z = 0 := funext fun i ↦ Fin.elim0 i
    simp only [rZeroState, rState, interp_empty, Matrix.one_apply, detMatNNReal_apply, h1, h2,
      ↓reduceIte]
  | succ n ih =>
    have hr01 : rSpiderMatNNReal 0 1 Prob.zero = detMatNNReal (fun _ ↦ (0 : QubitBasis 1)) := by
      ext u z
      simp only [rSpiderMatNNReal_apply, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
        one_mul, parityZMod_one, parityZMod_zero_dim, add_zero, Prob.compl_zero, Prob.one_val,
        Prob.zero_val, detMatNNReal_apply]
      have hu0 : u = 0 ↔ u 0 = 0 :=
        ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
      rcases zmod2_eq_zero_or_one (u 0) with hu | hu
      · rw [hu, hu0.mpr hu]; simp
      · have hne : u ≠ 0 := fun h ↦ one_ne_zero (hu.symm.trans (hu0.mp h))
        rw [hu]; simp [hne]
    simp only [rZeroState, rState] at ih ⊢
    simp only [interp_castDiag, interp_par, ih, interp_rSpider, hr01, detMatNNReal_tensor,
      detMatNNReal_cast]
    apply detMatNNReal_congr
    intro z; funext i
    simp only [Function.comp_apply, castBasis_apply, finCongr_refl, Equiv.refl_apply]
    by_cases hi : i.val < n
    · rw [splitBasis_symm_apply_lt _ _ _ hi]; rfl
    · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]; rfl

/-- `n`-qubit computational zero effect `2^n ⟨0...0|` (`rZeroEffect n : n → 0`). -/
@[expose] def rZeroEffect : (n : ℕ) → DecZX n 0
  | 0 => empty
  | n + 1 => castDiag rfl (by omega : 0 + 0 = 0) (par (rZeroEffect n) (rSpider 1 0 Prob.zero))

theorem interp_rZeroEffect (n : ℕ) (u : QubitBasis 0) (z : QubitBasis n) :
    (rZeroEffect n).interp u z = if z = 0 then (2 : ℝ≥0) ^ n else 0 := by
  induction n generalizing u with
  | zero =>
    have h1 : u = z := funext fun i ↦ Fin.elim0 i
    have h2 : z = 0 := funext fun i ↦ Fin.elim0 i
    simp only [rZeroEffect, interp_empty, Matrix.one_apply, h1, h2, ↓reduceIte, pow_zero]
  | succ n ih =>
    simp only [rZeroEffect, interp_castDiag, interp_par, interp_rSpider, castMat_apply,
      tensorMat_apply, ih, rSpiderMatNNReal_apply, pow_zero, div_one, parityZMod_zero_dim,
      parityZMod_one, zero_add, Prob.compl_zero, Prob.one_val, Prob.zero_val]
    have hrf : (castBasis (rfl : n + 1 = n + 1)).symm z = z := by
      funext i; rw [castBasis_symm_apply]; rfl
    rw [hrf]
    have hsplit0 : splitBasis n 1 (0 : QubitBasis (n + 1)) = (0, 0) :=
      Prod.ext (by funext i; simp [splitBasis_apply_fst]) (by funext i; simp [splitBasis_apply_snd])
    have hiff : ((splitBasis n 1 z).1 = 0 ∧ (splitBasis n 1 z).2 0 = 0) ↔ z = 0 := by
      constructor
      · rintro ⟨h1, h2⟩
        apply (splitBasis n 1).injective
        rw [hsplit0]
        refine Prod.ext h1 ?_
        funext i; fin_cases i; exact h2
      · intro h; subst h; rw [hsplit0]; exact ⟨rfl, rfl⟩
    by_cases hz : z = 0
    · rw [hz, hsplit0]; simp [pow_succ]
    · have h' : ¬((splitBasis n 1 z).1 = 0 ∧ (splitBasis n 1 z).2 0 = 0) :=
        fun hx ↦ hz (hiff.mp hx)
      by_cases h1 : (splitBasis n 1 z).1 = 0
      · have h2 : (splitBasis n 1 z).2 0 ≠ 0 := fun h2 ↦ h' ⟨h1, h2⟩
        simp only [hz, h1, h2, ↓reduceIte, mul_zero]
      · simp only [hz, h1, ↓reduceIte, zero_mul]

/-- `n`-qubit bit-flip shift `|z⟩ ↦ |z + x⟩` (`rShift x : n → n`). -/
@[expose] def rShift : {n : ℕ} → QubitBasis n → DecZX n n
  | 0, _ => empty
  | n + 1, x =>
    par (rShift (splitBasis n 1 x).1) (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0)))

theorem interp_rShift :
    ∀ {n : ℕ} (x : QubitBasis n), (rShift x).interp = detMatNNReal (fun z ↦ z + x)
  | 0, x => by
    simp only [rShift, interp_empty, ← detMatNNReal_id]
    apply detMatNNReal_congr; intro z; exact Subsingleton.elim _ _
  | n + 1, x => by
    have hr11 : ∀ b : ZMod 2,
        rSpiderMatNNReal 1 1 (Prob.ofBit b) = detMatNNReal (fun z i ↦ z i + b) := by
      intro b; ext u z
      simp only [rSpiderMatNNReal_apply, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
        one_mul, parityZMod_one, detMatNNReal_apply]
      have hiff : (u 0 + z 0 = b) ↔ u = fun i ↦ z i + b := by
        constructor
        · intro h; funext i; fin_cases i
          rcases zmod2_eq_zero_or_one (u 0) with hu | hu <;>
            rcases zmod2_eq_zero_or_one (z 0) with hz | hz <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            simp_all [show (1 + 1 : ZMod 2) = 0 by decide]
        · intro h
          have h0 : u 0 = z 0 + b := congr_fun h 0
          rw [h0]
          rcases zmod2_eq_zero_or_one (z 0) with hz | hz <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            simp [hz, show (1 + 1 : ZMod 2) = 0 by decide]
      rcases zmod2_eq_zero_or_one b with rfl | rfl
      · simp only [Prob.ofBit_zero, Prob.compl_zero, Prob.one_val, Prob.zero_val]
        by_cases h : u 0 + z 0 = 0
        · rw [h, hiff.mp h]; simp
        · have hne : u ≠ fun i ↦ z i + 0 := fun hx ↦ h (hiff.mpr hx)
          simp only [h, hne, ↓reduceIte]
      · simp only [Prob.ofBit_one, Prob.compl_one, Prob.zero_val, Prob.one_val]
        rcases zmod2_eq_zero_or_one (u 0 + z 0) with h | h
        · have hne : u ≠ fun i ↦ z i + 1 := fun hx ↦ zero_ne_one (h.symm.trans (hiff.mpr hx))
          simp only [h, hne, ↓reduceIte]
        · rw [h, hiff.mp h]; simp
    simp only [rShift, interp_par, interp_rShift, interp_rSpider, hr11, detMatNNReal_tensor]
    apply detMatNNReal_congr
    intro z; funext i
    by_cases hi : i.val < n
    · rw [splitBasis_symm_apply_lt _ _ _ hi]; simp [splitBasis_apply_fst]
    · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
      have hidx : (⟨i.val - n, by omega⟩ : Fin 1) = 0 := Fin.ext (by omega)
      rw [hidx, splitBasis_apply_snd, splitBasis_apply_snd]
      have heq : Fin.natAdd n (0 : Fin 1) = i := Fin.ext (by simp; omega)
      rw [heq]; rfl

/-- `n`-qubit componentwise XOR `|a, b⟩ ↦ |a + b⟩` (`rXor n : n + n → n`). -/
@[expose] def rXor : (n : ℕ) → DecZX (n + n) n
  | 0 => empty
  | n + 1 =>
    seq (castDiag rfl (by omega : (n + 1) + (n + 1) = (n + n) + 2) (permDiag (pairLastPerm n)))
      (par (rXor n) (rSpider 2 1 Prob.zero))

theorem interp_rXor (n : ℕ) :
    (rXor n).interp = detMatNNReal (fun z ↦ (splitBasis n n z).1 + (splitBasis n n z).2) := by
  induction n with
  | zero =>
    ext u z
    have h1 : u = z := funext fun i ↦ Fin.elim0 i
    have h2 : (splitBasis 0 0 z).1 + (splitBasis 0 0 z).2 = z := funext fun i ↦ Fin.elim0 i
    simp only [rXor, interp_empty, Matrix.one_apply, detMatNNReal_apply, h1, h2, ↓reduceIte]
  | succ n ih =>
    have hr21 : rSpiderMatNNReal 2 1 Prob.zero = detMatNNReal (fun z _ ↦ z 0 + z 1) := by
      ext u z
      simp only [rSpiderMatNNReal_apply, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
        one_mul, parityZMod_one, Prob.compl_zero, Prob.one_val, Prob.zero_val, detMatNNReal_apply]
      have hpar : parityZMod z = z 0 + z 1 := by
        have h := parityZMod_splitBasis (n := 1) (m := 1) z
        rw [parityZMod_one, parityZMod_one, splitBasis_apply_fst, splitBasis_apply_snd] at h
        exact h
      rw [hpar]
      have hiff : u 0 + (z 0 + z 1) = 0 ↔ u = (fun _ ↦ z 0 + z 1) := by
        constructor
        · intro h; funext i; fin_cases i
          rcases zmod2_eq_zero_or_one (u 0) with hu | hu <;>
            rcases zmod2_eq_zero_or_one (z 0 + z 1) with hz | hz <;>
            simp_all [show (1 + 1 : ZMod 2) = 0 by decide]
        · intro h
          rw [congr_fun h 0]
          rcases zmod2_eq_zero_or_one (z 0 + z 1) with hz | hz <;>
            simp [hz, show (1 + 1 : ZMod 2) = 0 by decide]
      by_cases h : u 0 + (z 0 + z 1) = 0
      · rw [h, hiff.mp h]; simp
      · have hne : u ≠ (fun _ ↦ z 0 + z 1) := fun hx ↦ h (hiff.mpr hx)
        simp only [h, hne, ↓reduceIte]
    simp only [rXor, interp_seq, interp_castDiag, interp_par, interp_rSpider, interp_permDiag,
      ih, hr21, detMatNNReal_tensor, detMatNNReal_cast, detMatNNReal_mul]
    apply detMatNNReal_congr
    intro z
    let e : (n + 1) + (n + 1) = (n + n) + 2 := by omega
    set w0 : QubitBasis ((n + n) + 2) := castBasis e (permBasis (pairLastPerm n) z)
    have hsub : (castBasis e) (permBasis (pairLastPerm n) ((castBasis rfl).symm z)) = w0 := by
      funext i; simp only [w0, castBasis_apply, castBasis_symm_apply, permBasis_apply]; rfl
    simp only [Function.comp_apply, hsub]
    have hw_eval : ∀ (idx : Fin ((n + 1) + (n + 1))),
        w0 (finCongr e (pairLastPerm n idx)) = z idx := by
      intro idx
      simp only [w0, castBasis_apply, permBasis_apply]
      have h1 : (finCongr e.symm) (finCongr e (pairLastPerm n idx)) = pairLastPerm n idx :=
        Fin.ext (by simp)
      rw [h1, Equiv.symm_apply_apply]
    funext i
    by_cases hi : i.val < n
    · rw [splitBasis_symm_apply_lt _ _ _ hi]
      simp only [Pi.add_apply, splitBasis_apply_fst, splitBasis_apply_snd]
      have h1 : Fin.castAdd 2 (Fin.castAdd n ⟨i.val, hi⟩) =
          finCongr e (pairLastPerm n (Fin.castAdd (n + 1) i)) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, pairLastPerm_apply]
        split_ifs; omega
      have h2 : Fin.castAdd 2 (Fin.natAdd n ⟨i.val, hi⟩) =
          finCongr e (pairLastPerm n (Fin.natAdd (n + 1) i)) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
          pairLastPerm_apply]
        split_ifs <;> omega
      rw [h1, h2, hw_eval, hw_eval]
    · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
      simp only [Pi.add_apply, splitBasis_apply_fst, splitBasis_apply_snd]
      have heq : i = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp; omega)
      rw [heq]
      have h1 : Fin.natAdd (n + n) (0 : Fin 2) =
          finCongr e (pairLastPerm n (Fin.castAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
          Fin.val_zero, pairLastPerm_apply]
        split_ifs <;> omega
      have h2 : Fin.natAdd (n + n) (1 : Fin 2) =
          finCongr e (pairLastPerm n (Fin.natAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_zero, Fin.val_one,
          pairLastPerm_apply]
        split_ifs <;> omega
      rw [h1, h2, hw_eval, hw_eval]

/-- Single-row matrix arrow `|z⟩ ↦ |r · z⟩` (`matArrowRow r : n → 1`). -/
@[expose] def matArrowRow : {n : ℕ} → QubitBasis n → DecZX n 1
  | 0, _ => rSpider 0 1 Prob.zero
  | n + 1, r =>
    if (splitBasis n 1 r).2 0 = 0 then
      castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow (splitBasis n 1 r).1) (gSpider 1 0 1))
    else
      seq (par (matArrowRow (splitBasis n 1 r).1) wire) (rSpider 2 1 Prob.zero)

theorem matArrowRow_succ_eq {n : ℕ} (r : QubitBasis (n + 1)) :
    matArrowRow r =
      if (splitBasis n 1 r).2 0 = 0 then
        castDiag rfl (by omega : 1 + 0 = 1)
          (par (matArrowRow (splitBasis n 1 r).1) (gSpider 1 0 1))
      else
        seq (par (matArrowRow (splitBasis n 1 r).1) wire) (rSpider 2 1 Prob.zero) := by rfl

theorem interp_matArrowRow :
    ∀ {n : ℕ} (r : QubitBasis n),
      (matArrowRow r).interp = detMatNNReal (fun z _ ↦ bitDot r z)
  | 0, r => by
    ext u z
    simp only [matArrowRow, interp_rSpider, rSpiderMatNNReal_apply, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul, parityZMod_one, parityZMod_zero_dim,
      add_zero, Prob.compl_zero, Prob.one_val, Prob.zero_val, detMatNNReal_apply, bitDot_zero_dim]
    have hu0 : u = (fun _ ↦ 0) ↔ u 0 = 0 :=
      ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
    rcases zmod2_eq_zero_or_one (u 0) with hu | hu
    · rw [hu, hu0.mpr hu]; simp
    · have hne : u ≠ (fun _ ↦ 0) := fun h ↦ one_ne_zero (hu.symm.trans (hu0.mp h))
      rw [hu]; simp [hne]
  | n + 1, r => by
    have hg10 : gSpiderMatNNReal 1 0 1 = detMatNNReal (fun _ ↦ (0 : QubitBasis 0)) := by
      ext u z
      have hu0 : u = 0 := funext fun i ↦ Fin.elim0 i
      have hu1 : u = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
      simp only [gSpiderMatNNReal_apply, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
        one_mul, detMatNNReal_apply]
      have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
      rcases zmod2_eq_zero_or_one (z 0) with hz | hz
      · have hz0 : z = 0 := by funext i; fin_cases i; exact hz
        have hz1 : z ≠ (fun _ ↦ 1) := fun h ↦ h01 (hz0.symm.trans h)
        have ha : u = 0 ∧ z = 0 := ⟨hu0, hz0⟩
        have hb' : ¬(u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1)) := fun h ↦ hz1 h.2
        simp only [eq_true ha, eq_false hb', ↓reduceIte, add_zero]
        simp only [hu0, ↓reduceIte]
      · have hz1 : z = (fun _ ↦ 1) := by funext i; fin_cases i; exact hz
        have hz0 : z ≠ 0 := fun h ↦ h01 (h.symm.trans hz1)
        have ha : ¬(u = 0 ∧ z = 0) := fun h ↦ hz0 h.2
        have hb' : u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) := ⟨hu1, hz1⟩
        simp only [eq_false ha, eq_true hb', ↓reduceIte, zero_add]
        simp only [hu0, ↓reduceIte]
    have hr21 : rSpiderMatNNReal 2 1 Prob.zero = detMatNNReal (fun z _ ↦ z 0 + z 1) := by
      ext u z
      simp only [rSpiderMatNNReal_apply, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
        one_mul, parityZMod_one, Prob.compl_zero, Prob.one_val, Prob.zero_val, detMatNNReal_apply]
      have hpar : parityZMod z = z 0 + z 1 := by
        have h := parityZMod_splitBasis (n := 1) (m := 1) z
        rw [parityZMod_one, parityZMod_one, splitBasis_apply_fst, splitBasis_apply_snd] at h
        exact h
      rw [hpar]
      have hiff : u 0 + (z 0 + z 1) = 0 ↔ u = (fun _ ↦ z 0 + z 1) := by
        constructor
        · intro h; funext i; fin_cases i
          rcases zmod2_eq_zero_or_one (u 0) with hu | hu <;>
            rcases zmod2_eq_zero_or_one (z 0 + z 1) with hz | hz <;>
            simp_all [show (1 + 1 : ZMod 2) = 0 by decide]
        · intro h; rw [congr_fun h 0]
          rcases zmod2_eq_zero_or_one (z 0 + z 1) with hz | hz <;>
            simp [hz, show (1 + 1 : ZMod 2) = 0 by decide]
      by_cases h : u 0 + (z 0 + z 1) = 0
      · rw [h, hiff.mp h]; simp
      · have hne : u ≠ (fun _ ↦ z 0 + z 1) := fun hx ↦ h (hiff.mpr hx)
        simp only [h, hne, ↓reduceIte]
    unfold matArrowRow
    split_ifs with hr
    · simp only [interp_castDiag, interp_par, interp_matArrowRow, interp_gSpider, hg10,
        detMatNNReal_tensor, detMatNNReal_cast]
      apply detMatNNReal_congr
      intro z; funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rw [Function.comp_apply, Function.comp_apply, castBasis_apply,
        splitBasis_symm_apply_lt _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega)]
      have hdot := bitDot_splitBasis (n := n) (m := 1) r z
      rw [bitDot_one, hr, zero_mul, add_zero] at hdot
      have hz' : (castBasis (rfl : n + 1 = n + 1)).symm z = z := by
        funext j; rw [castBasis_symm_apply]; rfl
      rw [hz', hdot]
    · have hr1 : (splitBasis n 1 r).2 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hr
      simp only [interp_seq, interp_par, interp_matArrowRow, interp_wire, interp_rSpider,
        hr21, ← detMatNNReal_id, detMatNNReal_tensor, detMatNNReal_mul]
      apply detMatNNReal_congr
      intro z; funext i
      simp only [Function.comp_apply, id_eq]
      have h0 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
      have h1 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
      rw [h0, splitBasis_symm_castAdd, h1, splitBasis_symm_natAdd]
      have hdot := bitDot_splitBasis (n := n) (m := 1) r z
      rw [bitDot_one, hr1, one_mul] at hdot
      rw [hdot]

/-- Matrix arrow diagram `matArrow A : n → m` implementing `|z⟩ ↦ |A z⟩` for
`A : Matrix (Fin m) (Fin n) (ZMod 2)` (`main.tex:362-365`). -/
@[expose] def matArrow : {m n : ℕ} → Matrix (Fin m) (Fin n) (ZMod 2) → DecZX n m
  | 0, n, _ => gDiscard n
  | m + 1, n, A =>
    seq (gCopy n)
      (par (matArrow (Matrix.of fun (i : Fin m) j ↦ A (Fin.castAdd 1 i) j))
        (matArrowRow fun j ↦ A (Fin.natAdd m 0) j))

theorem bitDot_eq_sum :
    ∀ {n : ℕ} (x y : QubitBasis n), bitDot x y = ∑ i : Fin n, x i * y i
  | 0, x, y => by simp [bitDot_zero_dim]
  | n + 1, x, y => by
    rw [bitDot_splitBasis, bitDot_eq_sum, bitDot_one, Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have h : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
      rw [splitBasis_apply_fst, splitBasis_apply_fst, h]
    · rw [splitBasis_apply_snd, splitBasis_apply_snd]
      have h : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
      rw [h]

theorem interp_matArrow :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (matArrow A).interp = detMatNNReal A.mulVec
  | 0, n, A => by
    simp only [matArrow, interp_gDiscard]
    apply detMatNNReal_congr
    intro z; exact Subsingleton.elim _ _
  | m + 1, n, A => by
    simp only [matArrow, interp_seq, interp_gCopy, interp_par, interp_matArrow, interp_matArrowRow,
      detMatNNReal_tensor, detMatNNReal_mul]
    apply detMatNNReal_congr
    intro z
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    by_cases hi : i.val < m
    · rw [splitBasis_symm_apply_lt _ _ _ hi]
      change (∑ j : Fin n, A (Fin.castAdd 1 ⟨i.val, hi⟩) j * z j) = ∑ j : Fin n, A i j * z j
      have heq : Fin.castAdd 1 ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [heq]
    · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
      have heq : Fin.natAdd m (0 : Fin 1) = i := Fin.ext (by simp; omega)
      rw [heq, bitDot_eq_sum]
      rfl

/-! ### Subset matrix and Rule `L` (`main.tex:378`) -/

/-- Canonical enumeration of nonzero `n`-bit vectors `Fin (2^n - 1) ≃ {x // x ≠ 0}`. -/
noncomputable def nonzeroBasisEquiv (n : ℕ) : Fin (2 ^ n - 1) ≃ { x : QubitBasis n // x ≠ 0 } :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [Fintype.card_pi])).symm

/-- The subset matrix `𝔰_n ∈ M_{n × (2^n - 1)}(𝔽₂)` whose `j`-th column is the `j`-th
nonzero vector in `𝔽₂ⁿ` (`main.tex:378`). -/
noncomputable def subsetMat (n : ℕ) : Matrix (Fin n) (Fin (2 ^ n - 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ (nonzeroBasisEquiv n j).1 i

theorem subsetMat_transpose_mulVec (n : ℕ) (x : QubitBasis n) (j : Fin (2 ^ n - 1)) :
    ((subsetMat n)ᵀ.mulVec x) j = bitDot x (nonzeroBasisEquiv n j).1 := by
  rw [bitDot_eq_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subsetMat, Matrix.of_apply]
  apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _

/-- Vector `v_y = ∏_i μ_i^{y_i} + λ ∏_i μ_i^{1 - y_i}` appearing in Rule `L` (`main.tex:378`). -/
@[expose] def ruleLVec {n : ℕ} (lam : ℝ≥0) (mu : Fin n → ℝ≥0) (y : QubitBasis n) : ℝ≥0 :=
  (∏ i : Fin n, mu i ^ (y i).val) + lam * ∏ i : Fin n, mu i ^ (1 - (y i).val)

theorem ruleLVec_zero {n : ℕ} (lam : ℝ≥0) (mu : Fin n → ℝ≥0) :
    ruleLVec lam mu 0 = 1 + lam * ∏ i : Fin n, mu i := by
  simp [ruleLVec]

theorem ruleLVec_pos {n : ℕ} {lam : ℝ≥0} {mu : Fin n → ℝ≥0} (hmu : ∀ i, 0 < mu i)
    (y : QubitBasis n) : 0 < ruleLVec lam mu y := by
  unfold ruleLVec
  have h1 : 0 < ∏ i : Fin n, mu i ^ (y i).val :=
    Finset.prod_pos fun i _ ↦ pow_pos (hmu i) _
  exact lt_of_lt_of_le h1 le_self_add

/-- Fourier parameter `ν_x ∈ ℝ₊*` in Rule `L` and Proposition 7 (`main.tex:378, 391`). -/
@[expose] noncomputable def fourierParamNNReal {n : ℕ} (v : QubitBasis n → ℝ≥0)
    (j : Fin (2 ^ n - 1)) : ℝ≥0 :=
  fourierParam v (nonzeroBasisEquiv n j).1

theorem fourierParamNNReal_apply {n : ℕ} (v : QubitBasis n → ℝ≥0) (j : Fin (2 ^ n - 1)) :
    fourierParamNNReal v j = fourierParam v (nonzeroBasisEquiv n j).1 := by rfl

/-- Left-hand side effect `n → 0` of Rule `L` (`main.tex:378`). -/
@[expose] def ruleLLHS (n : ℕ) (lam : ℝ≥0) (mu : Fin n → ℝ≥0) : DecZX n 0 :=
  let ones : Matrix (Fin n) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  let prep : DecZX n (n + n) :=
    castDiag (by omega : n + 0 = n) rfl
      (par (idDiag n) (seq (scaleDiag 2 (gSpider 0 1 lam)) (matArrow ones)))
  seq prep (seq (rXor n) (gEffects mu))

theorem ruleLLHS_eq_seq (n : ℕ) (lam : ℝ≥0) (mu : Fin n → ℝ≥0) :
    ruleLLHS n lam mu =
      seq (castDiag (by omega : n + 0 = n) rfl
            (par (idDiag n)
              (seq (scaleDiag 2 (gSpider 0 1 lam))
                (matArrow (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ZMod 2))))))
        (seq (rXor n) (gEffects mu)) := by rfl

/-- Right-hand side effect `n → 0` of Rule `L` (`main.tex:378`). -/
@[expose] noncomputable def ruleLRHS (n : ℕ) (lam : ℝ≥0) (mu : Fin n → ℝ≥0) : DecZX n 0 :=
  let s : ℝ≥0 := 1 + lam * ∏ i : Fin n, mu i
  let ν : Fin (2 ^ n - 1) → ℝ≥0 := fourierParamNNReal (ruleLVec lam mu)
  scaleDiag s (seq (matArrow (subsetMat n)ᵀ) (gEffects ν))

theorem ruleLRHS_eq_scaleDiag (n : ℕ) (lam : ℝ≥0) (mu : Fin n → ℝ≥0) :
    ruleLRHS n lam mu =
      scaleDiag (1 + lam * ∏ i : Fin n, mu i)
        (seq (matArrow (subsetMat n)ᵀ) (gEffects (fourierParamNNReal (ruleLVec lam mu)))) := by
  rfl

/-! ### Equational theory `DecZX.DiagramEq` (`main.tex:314-379`, Figures 3 & 4) -/

/-- Equational theory of the decohered ZX-calculus (`main.tex:314-379`, Figures `fig2` & `fig3`),
comprising compact-closed PROP laws, spider flexsymmetry, scalar laws, spider fusion (`F1`, `F2`),
wire identities (`V1`, `V2`), bialgebra/Hopf/copy rules (`B1`–`B4`), mixing (`M`), and the
Fourier rule (`L`). -/
inductive DiagramEq : {n m : ℕ} → DecZX n m → DecZX n m → Prop where
  | refl {n m : ℕ} (D : DecZX n m) : DiagramEq D D
  | symm {n m : ℕ} {D₁ D₂ : DecZX n m} : DiagramEq D₁ D₂ → DiagramEq D₂ D₁
  | trans {n m : ℕ} {D₁ D₂ D₃ : DecZX n m} :
      DiagramEq D₁ D₂ → DiagramEq D₂ D₃ → DiagramEq D₁ D₃
  | par_cong {n₁ m₁ n₂ m₂ : ℕ} {A₁ A₂ : DecZX n₁ m₁} {B₁ B₂ : DecZX n₂ m₂} :
      DiagramEq A₁ A₂ → DiagramEq B₁ B₂ → DiagramEq (par A₁ B₁) (par A₂ B₂)
  | seq_cong {n k m : ℕ} {A₁ A₂ : DecZX n k} {B₁ B₂ : DecZX k m} :
      DiagramEq A₁ A₂ → DiagramEq B₁ B₂ → DiagramEq (seq A₁ B₁) (seq A₂ B₂)
  | seq_assoc {n k l m : ℕ} (A : DecZX n k) (B : DecZX k l) (C : DecZX l m) :
      DiagramEq (seq (seq A B) C) (seq A (seq B C))
  | seq_id_left {n m : ℕ} (D : DecZX n m) : DiagramEq (seq (idDiag n) D) D
  | seq_id_right {n m : ℕ} (D : DecZX n m) : DiagramEq (seq D (idDiag m)) D
  | par_assoc {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
      (A : DecZX n₁ m₁) (B : DecZX n₂ m₂) (C : DecZX n₃ m₃) :
      DiagramEq (castDiag (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc m₁ m₂ m₃) (par (par A B) C))
        (par A (par B C))
  | par_empty_left {n m : ℕ} (D : DecZX n m) :
      DiagramEq (castDiag (Nat.zero_add n) (Nat.zero_add m) (par empty D)) D
  | par_empty_right {n m : ℕ} (D : DecZX n m) :
      DiagramEq (castDiag (Nat.add_zero n) (Nat.add_zero m) (par D empty)) D
  | interchange {n₁ k₁ m₁ n₂ k₂ m₂ : ℕ}
      (A : DecZX n₁ k₁) (B : DecZX n₂ k₂) (C : DecZX k₁ m₁) (D : DecZX k₂ m₂) :
      DiagramEq (seq (par A B) (par C D)) (par (seq A C) (seq B D))
  | perm_id (n : ℕ) : DiagramEq (permDiag (1 : Equiv.Perm (Fin n))) (idDiag n)
  | perm_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
      DiagramEq (seq (permDiag σ) (permDiag τ)) (permDiag (τ * σ))
  | perm_par {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
      DiagramEq (par (permDiag σ) (permDiag τ)) (permDiag (sumPerm σ τ))
  | perm_swap : DiagramEq (permDiag (Equiv.swap (0 : Fin 2) 1)) swap
  | perm_nat_par {n₁ m₁ n₂ m₂ : ℕ} (D₁ : DecZX n₁ m₁) (D₂ : DecZX n₂ m₂) :
      DiagramEq (seq (par D₁ D₂) (swapBlock m₁ m₂)) (seq (swapBlock n₁ n₂) (par D₂ D₁))
  | snake_left :
      DiagramEq
        (seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire))
          (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap)))
        wire
  | snake_right :
      DiagramEq
        (seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire cup))
          (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 1 = 1) (par cap wire)))
        wire
  | cup_symm : DiagramEq (seq cup swap) cup
  | cap_symm : DiagramEq (seq swap cap) cap
  | gSpider_perm_in {n m : ℕ} (μ : ℝ≥0) (σ : Equiv.Perm (Fin n)) :
      DiagramEq (seq (permDiag σ) (gSpider n m μ)) (gSpider n m μ)
  | gSpider_perm_out {n m : ℕ} (μ : ℝ≥0) (σ : Equiv.Perm (Fin m)) :
      DiagramEq (seq (gSpider n m μ) (permDiag σ)) (gSpider n m μ)
  | rSpider_perm_in {n m : ℕ} (p : Prob) (σ : Equiv.Perm (Fin n)) :
      DiagramEq (seq (permDiag σ) (rSpider n m p)) (rSpider n m p)
  | rSpider_perm_out {n m : ℕ} (p : Prob) (σ : Equiv.Perm (Fin m)) :
      DiagramEq (seq (rSpider n m p) (permDiag σ)) (rSpider n m p)
  | gSpider_cap_bend (n m : ℕ) (μ : ℝ≥0) :
      DiagramEq
        (seq (castDiag rfl (by omega : (m + 1) + 1 = m + 2) (par (gSpider n (m + 1) μ) wire))
          (castDiag rfl (by omega : m + 0 = m) (par (idDiag m) cap)))
        (gSpider (n + 1) m μ)
  | gSpider_cup_bend (n m : ℕ) (μ : ℝ≥0) :
      DiagramEq
        (seq (castDiag (by omega : 0 + n = n) (by omega : 2 + n = 1 + (n + 1))
              (par cup (idDiag n)))
          (castDiag rfl (by omega : 1 + m = m + 1) (par wire (gSpider (n + 1) m μ))))
        (gSpider n (m + 1) μ)
  | rSpider_cap_bend (n m : ℕ) (p : Prob) :
      DiagramEq
        (seq (castDiag rfl (by omega : (m + 1) + 1 = m + 2) (par (rSpider n (m + 1) p) wire))
          (castDiag rfl (by omega : m + 0 = m) (par (idDiag m) cap)))
        (rSpider (n + 1) m p)
  | rSpider_cup_bend (n m : ℕ) (p : Prob) :
      DiagramEq
        (seq (castDiag (by omega : 0 + n = n) (by omega : 2 + n = 1 + (n + 1))
              (par cup (idDiag n)))
          (castDiag rfl (by omega : 1 + m = m + 1) (par wire (rSpider (n + 1) m p))))
        (rSpider n (m + 1) p)
  | scalar_one : DiagramEq (scalar 1) empty
  | scalar_mul (s t : ℝ≥0) : DiagramEq (seq (scalar s) (scalar t)) (scalar (s * t))
  | scalar_par (s t : ℝ≥0) :
      DiagramEq (castDiag (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0) (par (scalar s) (scalar t)))
        (scalar (s * t))
  | scalar_zero_absorb {n m : ℕ} (D₁ D₂ : DecZX n m) :
      DiagramEq (scaleDiag 0 D₁) (scaleDiag 0 D₂)
  | gSpider_zero_zero (μ : ℝ≥0) : DiagramEq (gSpider 0 0 μ) (scalar ((1 + μ) / 2))
  | rSpider_zero_zero (p : Prob) : DiagramEq (rSpider 0 0 p) (scalar (2 * p.compl.val))
  | f1 (n₁ m₁ n₂ m₂ : ℕ) (μ ν : ℝ≥0) :
      DiagramEq
        (seq (par (gSpider n₁ (m₁ + 1) μ) (idDiag n₂))
          (castDiag (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂) rfl
            (par (idDiag m₁) (gSpider (1 + n₂) m₂ ν))))
        (gSpider (n₁ + n₂) (m₁ + m₂) (μ * ν))
  | f1_loop (n m : ℕ) (μ : ℝ≥0) :
      DiagramEq
        (seq (gSpider n (m + 2) μ) (castDiag rfl (by omega : m + 0 = m) (par (idDiag m) cap)))
        (scaleDiag 2 (gSpider n m μ))
  | f2 (n₁ m₁ n₂ m₂ : ℕ) (p q : Prob) :
      DiagramEq
        (seq (par (rSpider n₁ (m₁ + 1) p) (idDiag n₂))
          (castDiag (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂) rfl
            (par (idDiag m₁) (rSpider (1 + n₂) m₂ q))))
        (rSpider (n₁ + n₂) (m₁ + m₂) (p.xor q))
  | f2_loop (n m : ℕ) (p : Prob) :
      DiagramEq
        (seq (rSpider n (m + 2) p) (castDiag rfl (by omega : m + 0 = m) (par (idDiag m) cap)))
        (rSpider n m p)
  | v1 : DiagramEq (gSpider 1 1 1) wire
  | v2 : DiagramEq (rSpider 1 1 Prob.zero) wire
  | b1 :
      DiagramEq
        (seq (rSpider 2 1 Prob.zero) (gSpider 1 2 1))
        (seq (par (gSpider 1 2 1) (gSpider 1 2 1))
          (seq (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
                (par wire (par swap wire)))
            (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))))
  | b2 :
      DiagramEq
        (seq (gSpider 1 2 1) (rSpider 2 1 Prob.zero))
        (seq (gSpider 1 0 1) (rSpider 0 1 Prob.zero))
  | b3_copy (b : ZMod 2) :
      DiagramEq
        (seq (rSpider 0 1 (Prob.ofBit b)) (gSpider 1 2 1))
        (castDiag (by omega : 0 + 0 = 0) rfl
          (par (rSpider 0 1 (Prob.ofBit b)) (rSpider 0 1 (Prob.ofBit b))))
  | b3_erase (b : ZMod 2) :
      DiagramEq (seq (rSpider 0 1 (Prob.ofBit b)) (gSpider 1 0 1)) empty
  | b4_copy :
      DiagramEq
        (seq (gSpider 0 1 1) (rSpider 1 2 Prob.zero))
        (castDiag (by omega : 0 + 0 = 0) rfl (par (gSpider 0 1 1) (gSpider 0 1 1)))
  | b4_erase :
      DiagramEq (seq (gSpider 0 1 1) (rSpider 1 0 Prob.zero)) empty
  | rule_m (μ : ℝ≥0) :
      DiagramEq (gSpider 0 1 μ) (scaleDiag ((1 + μ) / 2) (rSpider 0 1 (Prob.fromParam μ)))
  | rule_l {n : ℕ} {lam : ℝ≥0} {mu : Fin n → ℝ≥0} (hlam : 0 < lam) (hmu : ∀ i, 0 < mu i) :
      DiagramEq (ruleLLHS n lam mu) (ruleLRHS n lam mu)

end DecZX
end Papers.arxiv_2508_04296
