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

public import Papers.arxiv_2508_04296.DiscardZX
import Papers.arxiv_2508_04296.Purification
import Papers.arxiv_2508_04296.WalshFourier
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Universality of the Discard ZX-Calculus

This module proves Proposition 4 (`prop:univcpm`, `main.tex:245-247`) of Carette, Cojocaru, and
Vilmart, *The decohered ZX-calculus* (`arXiv:2508.04296`): every completely positive map
`f : CPMap n m` is the interpretation of a discard ZX-diagram `D : DiscardZX n m`.

## Main definitions

- `DiscardZX.pureSynth` (`main.tex:245-247`): Explicit synthesis of a pure discard ZX-diagram
  implementing any complex matrix `A ∈ M_{2^m × 2^n}(ℂ)` via Walsh–Hadamard phase gadgets and
  multiplexed state synthesis.

## Main results

- `DiscardZX.interp_pureSynth`: Exact soundness of `pureSynth`.
- `DiscardZX.discardZX_universal` (Proposition 4 / `prop:univcpm`, `main.tex:245-247`): Every CP
  map `f : CPMap n m` is realized by a discard ZX-diagram.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix ComplexOrder NNReal

namespace DiscardZX

/-! ### Index-arithmetic helpers for `splitBasis` -/

private theorem splitBasis_symm_apply_lt {a b : ℕ} (x : QubitBasis a) (y : QubitBasis b)
    (i : Fin (a + b)) (hi : i.val < a) :
    (splitBasis a b).symm (x, y) i = x ⟨i.val, hi⟩ := by
  have heq : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  exact splitBasis_symm_castAdd a b x y ⟨i.val, hi⟩

private theorem splitBasis_symm_apply_ge {a b : ℕ} (x : QubitBasis a) (y : QubitBasis b)
    (i : Fin (a + b)) (hi : a ≤ i.val) :
    (splitBasis a b).symm (x, y) i = y ⟨i.val - a, by omega⟩ := by
  have heq : i = Fin.natAdd a ⟨i.val - a, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [heq]
  exact splitBasis_symm_natAdd a b x y ⟨i.val - a, by omega⟩

/-! ### Deterministic basis-function matrices -/

/-- Matrix implementing a deterministic map `|z⟩ ↦ |f z⟩` on computational basis states. -/
private def detMat {n m : ℕ} (f : QubitBasis n → QubitBasis m) :
    Matrix (QubitBasis m) (QubitBasis n) ℂ :=
  Matrix.of fun u z ↦ if u = f z then 1 else 0

private theorem detMat_congr {n m : ℕ} {f g : QubitBasis n → QubitBasis m}
    (h : ∀ z, f z = g z) : detMat f = detMat g := by
  ext u z; simp [detMat, h z]

private theorem detMat_id (n : ℕ) :
    detMat (id : QubitBasis n → QubitBasis n) = 1 := by
  ext u z; simp [detMat, Matrix.one_apply]

private theorem mul_detMat {n k m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis k) ℂ)
    (f : QubitBasis n → QubitBasis k) (u : QubitBasis m) (z : QubitBasis n) :
    (A * detMat f) u z = A u (f z) := by
  simp only [Matrix.mul_apply, detMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f z)]
  · simp
  · intro w _ hw; simp [hw]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

private theorem detMat_mul {n k m : ℕ} (g : QubitBasis k → QubitBasis m)
    (f : QubitBasis n → QubitBasis k) :
    detMat g * detMat f = detMat (g ∘ f) := by
  ext u z
  rw [mul_detMat]
  rfl

private theorem detMat_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (f : QubitBasis n₁ → QubitBasis m₁) (g : QubitBasis n₂ → QubitBasis m₂) :
    tensorMat (detMat f) (detMat g) =
      detMat (fun z ↦ (splitBasis m₁ m₂).symm
        (f (splitBasis n₁ n₂ z).1, g (splitBasis n₁ n₂ z).2)) := by
  ext u z
  simp only [tensorMat_apply, detMat, Matrix.of_apply]
  have hiff :
      ((splitBasis m₁ m₂ u).1 = f (splitBasis n₁ n₂ z).1 ∧
       (splitBasis m₁ m₂ u).2 = g (splitBasis n₁ n₂ z).2) ↔
      u = (splitBasis m₁ m₂).symm (f (splitBasis n₁ n₂ z).1, g (splitBasis n₁ n₂ z).2) := by
    constructor
    · rintro ⟨h1, h2⟩
      apply (splitBasis m₁ m₂).injective
      simpa using Prod.ext h1 h2
    · intro h; subst h; simp
  by_cases h : u = (splitBasis m₁ m₂).symm (f (splitBasis n₁ n₂ z).1, g (splitBasis n₁ n₂ z).2)
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_cases h1 : (splitBasis m₁ m₂ u).1 = f (splitBasis n₁ n₂ z).1
    · have h2 : (splitBasis m₁ m₂ u).2 ≠ g (splitBasis n₁ n₂ z).2 :=
        fun h2 ↦ h (hiff.mp ⟨h1, h2⟩)
      simp [h2]
    · simp [h1]

private theorem detMat_cast {n₁ m₁ n₂ m₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : QubitBasis n₁ → QubitBasis m₁) :
    castMat hm hn (detMat f) = detMat (castBasis hm ∘ f ∘ (castBasis hn).symm) := by
  ext u z
  simp only [castMat_apply, detMat, Matrix.of_apply, Function.comp_apply]
  have hiff : (castBasis hm).symm u = f ((castBasis hn).symm z) ↔
      u = castBasis hm (f ((castBasis hn).symm z)) :=
    Equiv.symm_apply_eq (castBasis hm)
  by_cases h : u = castBasis hm (f ((castBasis hn).symm z))
  · simp [h]
  · have h' : (castBasis hm).symm u ≠ f ((castBasis hn).symm z) := fun hx ↦ h (hiff.mp hx)
    simp [h, h']

private theorem swapMat_eq_detMat :
    swapMat = detMat (fun z i ↦ if i = 0 then z 1 else z 0) := by
  ext u z
  simp only [swapMat_apply, detMat, Matrix.of_apply]
  have hiff : (u 0 = z 1 ∧ u 1 = z 0) ↔ u = fun i ↦ if i = 0 then z 1 else z 0 := by
    constructor
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
    · intro h; subst h; simp
  by_cases h : u = fun i ↦ if i = 0 then z 1 else z 0
  · simp [h]
  · have h' : ¬(u 0 = z 1 ∧ u 1 = z 0) := fun hx ↦ h (hiff.mp hx)
    simp [h, h']

private theorem gSpiderMat_12_eq_detMat :
    gSpiderMat 1 2 0 = detMat (fun z _ ↦ z 0) := by
  ext u z
  simp only [gSpiderMat_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, detMat,
    Matrix.of_apply]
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

private theorem rSpiderMat_01_eq_detMat :
    rSpiderMat 0 1 0 = detMat (fun _ _ ↦ 0) := by
  ext u z
  simp only [rSpiderMat_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    parityZMod_one, parityZMod_zero_dim, add_zero, detMat, Matrix.of_apply]
  have hu0 : u = 0 ↔ u 0 = 0 :=
    ⟨fun h ↦ congr_fun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩
  rcases zmod2_eq_zero_or_one (u 0) with hu | hu
  · have h1 : u = (fun _ ↦ 0) := hu0.mpr hu
    simp [h1]
  · have h1 : u ≠ (fun _ ↦ 0) := fun h ↦ one_ne_zero (hu.symm.trans (hu0.mp h))
    simp [hu, h1, ZMod.val_one]

private theorem rSpiderMat_21_eq_detMat :
    rSpiderMat 2 1 0 = detMat (fun z _ ↦ z 0 + z 1) := by
  ext u z
  simp only [rSpiderMat_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    parityZMod_one, detMat, Matrix.of_apply]
  have hpar : parityZMod z = z 0 + z 1 := by
    have h := parityZMod_splitBasis (n := 1) (m := 1) z
    rw [parityZMod_one, parityZMod_one, splitBasis_apply_fst, splitBasis_apply_snd] at h
    exact h
  rw [hpar]
  have hiff : u 0 + (z 0 + z 1) = 0 ↔ u = (fun _ ↦ z 0 + z 1) := by
    constructor
    · intro h
      funext i; fin_cases i
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rcases zmod2_eq_zero_or_one (u 0) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (z 0 + z 1) with hz | hz <;>
        simp_all
    · intro h
      have h0 : u 0 = z 0 + z 1 := congr_fun h 0
      rw [h0]
      rcases zmod2_eq_zero_or_one (z 0 + z 1) with hz | hz <;>
        simp [hz, show (1 + 1 : ZMod 2) = 0 by decide]
  rcases zmod2_eq_zero_or_one (u 0 + (z 0 + z 1)) with h | h
  · rw [h]
    simp [hiff.mp h]
  · have hne : u ≠ (fun _ ↦ z 0 + z 1) := fun hx ↦ one_ne_zero (h.symm.trans (hiff.mpr hx))
    simp [h, hne, ZMod.val_one]

/-! ### Phase gadgets and diagonal phase synthesis -/

/-- Basis map `z ↦ (z, z · y)` on `QubitBasis n → QubitBasis (n + 1)`. -/
private def parityCopyFun {n : ℕ} (y : QubitBasis n) (z : QubitBasis n) : QubitBasis (n + 1) :=
  (splitBasis n 1).symm (z, fun _ ↦ bitDot z y)

/-- Discard ZX diagram computing `|z⟩ ↦ |z, z · y⟩` with scalar `1`. -/
private noncomputable def parityCopy : {n : ℕ} → QubitBasis n → DiscardZX n (n + 1)
  | 0, _ => rSpider 0 1 0
  | n + 1, y =>
    let y' : QubitBasis n := (splitBasis n 1 y).1
    if (splitBasis n 1 y).2 0 = 0 then
      seq (castDiag (rfl : n + 1 = n + 1) (by omega : (n + 1) + 1 = n + 2)
            (par (parityCopy y') wire))
        (castDiag (rfl : n + 2 = n + 2) (by omega : n + 2 = (n + 1) + 1)
            (par (idDiag n) swap))
    else
      seq (castDiag (rfl : n + 1 = n + 1) (by omega : (n + 1) + 2 = n + (2 + 1))
            (par (parityCopy y') (gSpider 1 2 0)))
        (seq (castDiag (rfl : n + (2 + 1) = n + (2 + 1))
                (by omega : n + (2 + 1) = (n + 1) + 2)
                (par (idDiag n) (par swap wire)))
          (castDiag (rfl : (n + 1) + 2 = (n + 1) + 2)
                (rfl : (n + 1) + 1 = (n + 1) + 1)
                (par (idDiag (n + 1)) (rSpider 2 1 0))))

private theorem interp_parityCopy {n : ℕ} (y : QubitBasis n) :
    (parityCopy y).interp = pureMap (detMat (parityCopyFun y)) := by
  induction n with
  | zero =>
    simp only [parityCopy, interp_rSpider, zero_add, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), CPMap.smulNNReal_one]
    rw [show rSpiderMat 0 (0 + 1) 0 = detMat (fun _ _ ↦ 0) from rSpiderMat_01_eq_detMat]
    apply congr_arg pureMap
    apply detMat_congr
    intro z
    funext i
    have hi : i = Fin.natAdd 0 (0 : Fin 1) := Fin.ext (by omega)
    rw [hi, parityCopyFun, splitBasis_symm_natAdd, bitDot_zero_dim]
  | succ n ih =>
    let y' : QubitBasis n := (splitBasis n 1 y).1
    have hdot : ∀ z : QubitBasis (n + 1),
        bitDot z y = bitDot (splitBasis n 1 z).1 y' +
          (splitBasis n 1 z).2 0 * (splitBasis n 1 y).2 0 := by
      intro z
      rw [bitDot_splitBasis (n := n) (m := 1) z y, bitDot_one]
    unfold parityCopy
    dsimp only
    split_ifs with hb
    · simp only [interp_seq, interp_castDiag, interp_par, ih, interp_wire, interp_idDiag,
        interp_swap, ← pureMap_one, ← detMat_id, swapMat_eq_detMat, ← pureMap_tensor, detMat_tensor,
        CPMap.cast_pureMap, detMat_cast, ← pureMap_mul, detMat_mul]
      apply congr_arg pureMap
      apply detMat_congr
      intro z
      funext i
      simp only [Function.comp_apply, castBasis_rfl, Equiv.refl_symm, Equiv.coe_refl, id_eq,
        parityCopyFun]
      by_cases hi : i.val < n
      · rw [splitBasis_symm_apply_lt _ _ _ hi,
          splitBasis_symm_apply_lt _ _ _ (by omega),
          splitBasis_apply_fst,
          splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
          splitBasis_symm_apply_lt _ _ _ hi,
          splitBasis_apply_fst]
        congr 1
      · by_cases hi2 : i.val = n
        · rw [splitBasis_symm_apply_ge _ _ _ (by omega),
            splitBasis_symm_apply_lt _ _ _ (by omega)]
          have h0 : (⟨i.val - n, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp; omega)
          simp only [h0, ↓reduceIte, splitBasis_apply_snd]
          rw [splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_one]; omega),
            splitBasis_apply_snd]
          congr 1; ext; simp; omega
        · rw [splitBasis_symm_apply_ge _ _ _ (by omega),
            splitBasis_symm_apply_ge _ _ _ (by omega)]
          have h1 : (⟨i.val - n, by omega⟩ : Fin 2) ≠ 0 := fun h ↦ by
            have := congr_arg Fin.val h; simp at this; omega
          simp only [h1, ↓reduceIte, splitBasis_apply_snd]
          rw [splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_natAdd, Fin.val_zero]; omega),
            splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd]; omega)]
          simp [y', hdot z, hb]
    · have hb1 : (splitBasis n 1 y).2 0 = 1 :=
        (zmod2_eq_zero_or_one _).resolve_left hb
      simp only [interp_seq, interp_castDiag, interp_par, ih, interp_wire, interp_idDiag,
        interp_swap, interp_gSpider, interp_rSpider, pow_one,
        div_self (by norm_num : (2 : ℝ≥0) ≠ 0), CPMap.smulNNReal_one, ← pureMap_one, ← detMat_id,
        swapMat_eq_detMat, gSpiderMat_12_eq_detMat, rSpiderMat_21_eq_detMat, ← pureMap_tensor,
        detMat_tensor, CPMap.cast_pureMap, detMat_cast, ← pureMap_mul, detMat_mul]
      apply congr_arg pureMap
      apply detMat_congr
      intro z
      funext i
      simp only [Function.comp_apply, castBasis_rfl, Equiv.refl_symm, Equiv.coe_refl, id_eq,
        parityCopyFun]
      by_cases hi : i.val < n
      · rw [splitBasis_symm_apply_lt _ _ _ (by omega),
          splitBasis_symm_apply_lt _ _ _ (by omega),
          splitBasis_apply_fst,
          splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
          splitBasis_apply_fst,
          splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
          splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
          splitBasis_apply_fst]
        congr 1
      · by_cases hi2 : i.val = n
        · rw [splitBasis_symm_apply_lt _ _ _ (by omega),
            splitBasis_symm_apply_lt _ _ _ (by omega),
            splitBasis_apply_fst,
            splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_castAdd]; omega),
            splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd]; omega)]
          have h0 : (⟨(Fin.castAdd 2 (⟨i.val, by omega⟩ : Fin (n + 1))).val - n,
              by simp only [Fin.val_castAdd]; omega⟩ : Fin 2) = 0 := Fin.ext (by simp; omega)
          simp only [h0, ↓reduceIte, splitBasis_apply_fst, splitBasis_apply_snd]
          rw [splitBasis_symm_apply_ge _ _ _
                (by simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_one]; omega)]
          congr 1; ext; simp; omega
        · rw [splitBasis_symm_apply_ge _ _ _ (by omega),
            splitBasis_symm_apply_ge _ _ _ (by omega),
            splitBasis_apply_snd, splitBasis_apply_snd,
            splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_zero]; omega),
            splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_natAdd, Fin.val_zero]; omega)]
          have hne0 : (⟨(Fin.natAdd (n + 1) (0 : Fin 2)).val - n,
              by simp only [Fin.val_natAdd, Fin.val_zero]; omega⟩ : Fin 2) ≠ 0 :=
            fun h ↦ by have := congr_arg Fin.val h; simp at this
          simp only [hne0, ↓reduceIte, splitBasis_apply_fst, splitBasis_apply_snd]
          rw [splitBasis_symm_apply_lt _ _ _
                (by simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]; omega),
            splitBasis_symm_apply_ge _ _ _
                (by simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]; omega),
            splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_one]; omega),
            splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_one]; omega),
            splitBasis_apply_snd, splitBasis_apply_snd,
            splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd]; omega)]
          simp [y', hdot z, hb1]

/-- Diagonal phase gadget diagram `|z⟩ ↦ e^{i α (z · y)} |z⟩`. -/
private noncomputable def phaseGadget {n : ℕ} (y : QubitBasis n) (α : ℝ) : DiscardZX n n :=
  seq (parityCopy y) (castDiag (rfl : n + 1 = n + 1) (by omega : n + 0 = n)
    (par (idDiag n) (gSpider 1 0 α)))

private theorem interp_phaseGadget {n : ℕ} (y : QubitBasis n) (α : ℝ) :
    (phaseGadget y α).interp =
      pureMap (Matrix.diagonal fun z : QubitBasis n ↦
        Complex.exp (Complex.I * (α * ((bitDot z y).val : ℝ)))) := by
  simp only [phaseGadget, interp_seq, interp_parityCopy, interp_castDiag, interp_par,
    interp_idDiag, interp_gSpider, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
    CPMap.smulNNReal_one, ← pureMap_one, ← pureMap_tensor, CPMap.cast_pureMap, ← pureMap_mul]
  apply congr_arg pureMap
  ext u z
  rw [mul_detMat]
  simp only [castMat_apply, tensorMat_apply, Matrix.one_apply, gSpiderMat_apply,
    Matrix.diagonal_apply, parityCopyFun]
  have hu : (splitBasis n 0 ((castBasis (by omega : n + 0 = n)).symm u)).1 = u := by
    funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
  have hz1 : (castBasis (rfl : n + 1 = n + 1)).symm
      ((splitBasis n 1).symm (z, fun _ ↦ bitDot z y)) =
      (splitBasis n 1).symm (z, fun _ ↦ bitDot z y) := by
    funext i; rw [castBasis_symm_apply]; rfl
  rw [hu, hz1, Equiv.apply_symm_apply]
  by_cases huz : u = z
  · subst huz
    simp only [↓reduceIte, one_mul]
    set d : QubitBasis 0 := (splitBasis n 0 ((castBasis (by omega : n + 0 = n)).symm u)).2
    have hd0 : d = 0 := Subsingleton.elim _ _
    have hd1 : d = (fun _ ↦ 1) := Subsingleton.elim _ _
    rcases zmod2_eq_zero_or_one (bitDot u y) with hb | hb
    · have h0 : (fun _ : Fin 1 ↦ bitDot u y) = 0 := by funext i; exact hb
      have h1 : (fun _ : Fin 1 ↦ bitDot u y) ≠ (fun _ ↦ 1) := fun h ↦
        zero_ne_one (hb.symm.trans (congr_fun h 0))
      have ha : d = 0 ∧ (fun _ : Fin 1 ↦ bitDot u y) = 0 := ⟨hd0, h0⟩
      have hb' : ¬(d = (fun _ ↦ 1) ∧ (fun _ : Fin 1 ↦ bitDot u y) = (fun _ ↦ 1)) := fun h ↦ h1 h.2
      simp only [eq_true ha, eq_false hb', ↓reduceIte, add_zero]
      simp only [hb, ZMod.val_zero, Nat.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero]
    · have h1 : (fun _ : Fin 1 ↦ bitDot u y) = (fun _ ↦ 1) := by funext i; exact hb
      have h0 : (fun _ : Fin 1 ↦ bitDot u y) ≠ 0 := fun h ↦
        one_ne_zero (hb.symm.trans (congr_fun h 0))
      have ha : ¬(d = 0 ∧ (fun _ : Fin 1 ↦ bitDot u y) = 0) := fun h ↦ h0 h.2
      have hb' : d = (fun _ ↦ 1) ∧ (fun _ : Fin 1 ↦ bitDot u y) = (fun _ ↦ 1) := ⟨hd1, h1⟩
      simp only [eq_false ha, eq_true hb', ↓reduceIte, zero_add]
      simp only [hb, ZMod.val_one, Nat.cast_one, Complex.ofReal_one, mul_one]
  · simp [huz]

/-- Sequential composition of a list of `n → n` diagrams. -/
private def seqList {n : ℕ} : List (DiscardZX n n) → DiscardZX n n
  | [] => idDiag n
  | D :: Ds => seq D (seqList Ds)

/-- Diagonal phase oracle diagram `|z⟩ ↦ e^{i φ(z)} |z⟩` (up to global phase `e^{-i φ(0)}`),
constructed via additive Walsh–Hadamard expansion (`walsh_additive_expansion`). -/
private noncomputable def diagPhase {n : ℕ} (φ : QubitBasis n → ℝ) : DiscardZX n n :=
  let c : QubitBasis n → ℝ := fun y ↦
    if y = 0 then 0
    else (-2 : ℝ) / (2 : ℝ) ^ n *
      ∑ z : QubitBasis n, (φ z - φ 0) * (-1 : ℝ) ^ (bitDot z y).val
  seqList ((Finset.univ : Finset (QubitBasis n)).toList.map fun y ↦ phaseGadget y (c y))

private theorem interp_seqList_diagonal {n : ℕ} (L : List (QubitBasis n × ℝ)) :
    (seqList (L.map fun p ↦ phaseGadget p.1 p.2)).interp =
      pureMap (Matrix.diagonal fun z : QubitBasis n ↦
        Complex.exp (Complex.I * (L.map fun p ↦ p.2 * ((bitDot z p.1).val : ℝ)).sum)) := by
  induction L with
  | nil =>
    simp only [List.map_nil, seqList, interp_idDiag, List.sum_nil, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    rw [Matrix.diagonal_one, pureMap_one]
  | cons p ps ih =>
    simp only [List.map_cons, seqList, interp_seq, interp_phaseGadget, ih, ← pureMap_mul,
      Matrix.diagonal_mul_diagonal]
    apply congr_arg pureMap
    ext z w
    by_cases hzw : z = w
    · subst hzw
      simp only [Matrix.diagonal_apply_eq, List.sum_cons, Complex.ofReal_add, mul_add,
        Complex.exp_add, mul_comm]
      push_cast
      rfl
    · simp [hzw]

private theorem interp_diagPhase {n : ℕ} (φ : QubitBasis n → ℝ) :
    (diagPhase φ).interp =
      pureMap (Matrix.diagonal fun z : QubitBasis n ↦ Complex.exp (Complex.I * φ z)) := by
  let c : QubitBasis n → ℝ := fun y ↦
    if y = 0 then 0
    else (-2 : ℝ) / (2 : ℝ) ^ n *
      ∑ z : QubitBasis n, (φ z - φ 0) * (-1 : ℝ) ^ (bitDot z y).val
  let L : List (QubitBasis n × ℝ) :=
    (Finset.univ : Finset (QubitBasis n)).toList.map fun y ↦ (y, c y)
  have hdiag : diagPhase φ = seqList (L.map fun p ↦ phaseGadget p.1 p.2) := by
    simp [diagPhase, L, c, List.map_map, Function.comp_def]
  rw [hdiag, interp_seqList_diagonal L]
  rw [pureMap_eq_iff]
  refine ⟨Complex.exp (Complex.I * ((-φ 0 : ℝ) : ℂ)), ?_, ?_⟩
  · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (-φ 0)
  · ext z w
    by_cases hzw : z = w
    · subst hzw
      have hsum : (L.map fun p ↦ p.2 * ((bitDot z p.1).val : ℝ)).sum = φ z - φ 0 := by
        have hlist : (L.map fun p ↦ p.2 * ((bitDot z p.1).val : ℝ)).sum =
            ∑ y : QubitBasis n, c y * ((bitDot z y).val : ℝ) := by
          simp only [L, List.map_map, Function.comp_def]
          have hm : ((Finset.univ : Finset (QubitBasis n)).toList.map
              fun y ↦ c y * ((bitDot z y).val : ℝ)).sum =
              ((Finset.univ : Finset (QubitBasis n)).val.map
                fun y ↦ c y * ((bitDot z y).val : ℝ)).sum := by
            rw [← Finset.coe_toList]; rfl
          exact hm
        rw [hlist]
        have hexp := walsh_additive_expansion φ z
        linarith
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, hsum, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [hzw]

/-! ### Multiplexed pure state synthesis -/

/-- Column vector matrix `|ψ⟩ ∈ M_{2^n × 1}(ℂ)`. -/
private def ketMat {n : ℕ} (ψ : QubitBasis n → ℂ) : Matrix (QubitBasis n) (QubitBasis 0) ℂ :=
  Matrix.of fun x _ ↦ ψ x

/-- Pure state synthesis: every complex state vector `ψ : 𝔽₂ⁿ → ℂ` is realized as a pure
discard ZX-diagram `0 → n` (`main.tex:245-247`). -/
private noncomputable def stateSynth : (n : ℕ) → (QubitBasis n → ℂ) → DiscardZX 0 n
  | 0, ψ => scalar (‖ψ Fin.elim0‖₊ ^ 2)
  | n + 1, ψ =>
    let a : QubitBasis n → ℂ := fun x ↦ ψ ((splitBasis n 1).symm (x, 0))
    let b : QubitBasis n → ℂ := fun x ↦ ψ ((splitBasis n 1).symm (x, fun _ ↦ 1))
    let r : QubitBasis n → ℝ := fun x ↦ Real.sqrt (‖a x‖ ^ 2 + ‖b x‖ ^ 2)
    let θ : QubitBasis n → ℝ := fun x ↦ if r x = 0 then 0 else 2 * Real.arccos (‖a x‖ / r x)
    let f₁ : QubitBasis (n + 1) → ℝ := fun z ↦
      if (splitBasis n 1 z).2 0 = 0 then 0 else θ (splitBasis n 1 z).1
    let f₂ : QubitBasis (n + 1) → ℝ := fun z ↦
      let x := (splitBasis n 1 z).1
      if (splitBasis n 1 z).2 0 = 0 then
        Complex.arg (a x) - θ x / 2
      else
        Complex.arg (b x) - (θ x / 2 - Real.pi / 2)
    let prep : DiscardZX 0 (n + 1) :=
      castDiag (by omega : 0 + 0 = 0) rfl (par (stateSynth n fun x ↦ (r x : ℂ)) (rSpider 0 1 0))
    let hLast : DiscardZX (n + 1) (n + 1) := par (idDiag n) had
    seq prep (seq hLast (seq (diagPhase f₁) (seq hLast (diagPhase f₂))))

private theorem cos_sin_half_arccos_polar (a b : ℂ) :
    let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
    let θ : ℝ := if r = 0 then 0 else 2 * Real.arccos (‖a‖ / r)
    ((r : ℂ) * ((1 + Complex.exp (Complex.I * θ)) / 2) *
        Complex.exp (Complex.I * ((Complex.arg a - θ / 2 : ℝ) : ℂ)) = a) ∧
    ((r : ℂ) * ((1 - Complex.exp (Complex.I * θ)) / 2) *
        Complex.exp (Complex.I * ((Complex.arg b - (θ / 2 - Real.pi / 2) : ℝ) : ℂ)) = b) := by
  intro r θ
  have h1 : (1 + Complex.exp (Complex.I * θ)) / 2 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ) := by
    have hexp1 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.ofReal_cos, Complex.cos,
      show ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) by ring,
      show -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) by ring]
    calc (1 + Complex.exp (Complex.I * θ)) / 2
        = (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) +
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) / 2 := by
            rw [hexp1, hexp2]
      _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          ((Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
            Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) / 2) := by ring
  have h2 : (1 - Complex.exp (Complex.I * θ)) / 2 =
      Complex.exp (Complex.I * ((θ / 2 - Real.pi / 2 : ℝ) : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
    have hexpPi : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg,
        show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hsplit : Complex.exp (Complex.I * ((θ / 2 - Real.pi / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-Complex.I) := by
      rw [← hexpPi, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hexp1 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hsplit, Complex.ofReal_sin, Complex.sin,
      show ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) by ring,
      show -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) by ring]
    have hI : (-Complex.I) * Complex.I = 1 := by simp
    calc (1 - Complex.exp (Complex.I * θ)) / 2
        = ((-Complex.I) * Complex.I) *
          ((Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) -
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) / 2) := by
            rw [hI, one_mul, hexp1, hexp2]
      _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-Complex.I) *
          ((Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) -
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) * Complex.I / 2) := by ring
  by_cases hr : r = 0
  · have hab0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2)
      rw [← this]; change r ^ 2 = 0; simp [hr]
    have ha0 : a = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))
    have hb0 : b = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))
    simp [hr, ha0, hb0]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr_sq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hu_le : ‖a‖ / r ≤ 1 := by
      rw [div_le_one hr_pos]
      have : ‖a‖ ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg ‖b‖]
      nlinarith [norm_nonneg a]
    have hu_ge : -1 ≤ ‖a‖ / r := by linarith [div_nonneg (norm_nonneg a) hr_pos.le]
    have hθ : θ / 2 = Real.arccos (‖a‖ / r) := by simp [θ, hr]
    have hcos : Real.cos (θ / 2) = ‖a‖ / r := by
      rw [hθ, Real.cos_arccos hu_ge hu_le]
    have hsin : Real.sin (θ / 2) = ‖b‖ / r := by
      rw [hθ, Real.sin_arccos]
      have hsub : 1 - (‖a‖ / r) ^ 2 = (‖b‖ / r) ^ 2 := by
        field_simp [hr]
        linarith
      rw [hsub, Real.sqrt_sq (div_nonneg (norm_nonneg b) hr_pos.le)]
    have hrcos : r * Real.cos (θ / 2) = ‖a‖ := by rw [hcos, mul_div_cancel₀ _ hr]
    have hrsin : r * Real.sin (θ / 2) = ‖b‖ := by rw [hsin, mul_div_cancel₀ _ hr]
    constructor
    · rw [h1]
      have hphase : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Complex.arg a - θ / 2 : ℝ) : ℂ)) =
          Complex.exp ((Complex.arg a : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (r : ℂ) * (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ)) *
            Complex.exp (Complex.I * ((Complex.arg a - θ / 2 : ℝ) : ℂ))
          = ((r * Real.cos (θ / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Complex.arg a - θ / 2 : ℝ) : ℂ))) := by
              push_cast; ring
        _ = (‖a‖ : ℂ) * Complex.exp ((Complex.arg a : ℂ) * Complex.I) := by rw [hrcos, hphase]
        _ = a := Complex.norm_mul_exp_arg_mul_I a
    · rw [h2]
      have hphase : Complex.exp (Complex.I * ((θ / 2 - Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Complex.arg b - (θ / 2 - Real.pi / 2) : ℝ) : ℂ)) =
          Complex.exp ((Complex.arg b : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (r : ℂ) * (Complex.exp (Complex.I * ((θ / 2 - Real.pi / 2 : ℝ) : ℂ)) *
            (Real.sin (θ / 2) : ℂ)) *
            Complex.exp (Complex.I * ((Complex.arg b - (θ / 2 - Real.pi / 2) : ℝ) : ℂ))
          = ((r * Real.sin (θ / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((θ / 2 - Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Complex.arg b - (θ / 2 - Real.pi / 2) : ℝ) : ℂ))) := by
              push_cast; ring
        _ = (‖b‖ : ℂ) * Complex.exp ((Complex.arg b : ℂ) * Complex.I) := by rw [hrsin, hphase]
        _ = b := Complex.norm_mul_exp_arg_mul_I b

private theorem interp_stateSynth (n : ℕ) (ψ : QubitBasis n → ℂ) :
    (stateSynth n ψ).interp = pureMap (ketMat ψ) := by
  induction n with
  | zero =>
    ext ρ a b
    rw [stateSynth, interp_scalar, CPMap.smulNNReal_toLinearMap, LinearMap.smul_apply,
      CPMap.id_apply, pureMap_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ketMat, Matrix.of_apply, Fintype.sum_unique, NNReal.coe_pow, coe_nnNorm]
    have hψ : ∀ x : QubitBasis 0, ψ x = ψ Fin.elim0 := fun x ↦ congr_arg ψ (Subsingleton.elim _ _)
    have hρ : ∀ x : QubitBasis 0, ρ x x = ρ a b := fun x ↦ by
      congr 1 <;> exact Subsingleton.elim _ _
    rw [hψ a, hψ b, hρ]
    have hcc : ψ Fin.elim0 * star (ψ Fin.elim0) = ((‖ψ Fin.elim0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((‖ψ Fin.elim0‖ ^ 2 : ℝ) : ℂ) * ρ a b
        = (ψ Fin.elim0 * star (ψ Fin.elim0)) * ρ a b := by rw [hcc]
      _ = ψ Fin.elim0 * ρ a b * star (ψ Fin.elim0) := by ring
  | succ n ih =>
    unfold stateSynth
    dsimp only
    simp only [interp_seq, interp_castDiag, interp_par, ih, interp_idDiag, interp_had,
      interp_rSpider, interp_diagPhase, pow_one, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
      CPMap.smulNNReal_one, ← pureMap_one, ← pureMap_tensor, CPMap.cast_pureMap, ← pureMap_mul]
    apply congr_arg pureMap
    ext z u
    set a : QubitBasis n → ℂ := fun x ↦ ψ ((splitBasis n 1).symm (x, 0))
    set b : QubitBasis n → ℂ := fun x ↦ ψ ((splitBasis n 1).symm (x, fun _ ↦ 1))
    set r : QubitBasis n → ℝ := fun x ↦ Real.sqrt (‖a x‖ ^ 2 + ‖b x‖ ^ 2)
    set θ : QubitBasis n → ℝ := fun x ↦ if r x = 0 then 0 else 2 * Real.arccos (‖a x‖ / r x)
    let x : QubitBasis n := (splitBasis n 1 z).1
    let bz : ZMod 2 := (splitBasis n 1 z).2 0
    have hz : z = (splitBasis n 1).symm (x, fun _ ↦ bz) := by
      apply (splitBasis n 1).injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext rfl ?_
      funext i; fin_cases i; rfl
    simp only [Matrix.mul_assoc]
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, tensorMat_apply, Matrix.one_apply,
      hadMat_apply, ketMat, rSpiderMat_apply, castMat_apply, Matrix.of_apply, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, parityZMod_one, parityZMod_zero_dim, add_zero,
      castBasis_rfl, Equiv.refl_symm, Equiv.coe_refl, id_eq]
    let z0 : QubitBasis (n + 1) := (splitBasis n 1).symm (x, 0)
    let z1 : QubitBasis (n + 1) := (splitBasis n 1).symm (x, fun _ ↦ 1)
    have hbase : ∀ w : QubitBasis (n + 1),
        (∑ v : QubitBasis (n + 1),
          ((if (splitBasis n 1 w).1 = (splitBasis n 1 v).1 then (1 : ℂ) else 0) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (-1 : ℂ) ^ ((splitBasis n 1 w).2 0 * (splitBasis n 1 v).2 0).val)) *
          ((r (splitBasis n 1 v).1 : ℂ) *
            ((1 + (-1 : ℂ) ^ ((splitBasis n 1 v).2 0).val) / 2))) =
        (r (splitBasis n 1 w).1 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      intro w
      let w0 : QubitBasis (n + 1) := (splitBasis n 1).symm ((splitBasis n 1 w).1, 0)
      rw [Finset.sum_eq_single w0]
      · simp only [w0, Equiv.apply_symm_apply, Pi.zero_apply, mul_zero, ZMod.val_zero, pow_zero,
          mul_one, ↓reduceIte, one_mul]
        ring
      · intro v _ hv
        by_cases h1 : (splitBasis n 1 w).1 = (splitBasis n 1 v).1
        · have hv0 : (splitBasis n 1 v).2 0 = 1 := by
            rcases zmod2_eq_zero_or_one ((splitBasis n 1 v).2 0) with h | h
            · exfalso; apply hv
              apply (splitBasis n 1).injective
              rw [show (splitBasis n 1) w0 = ((splitBasis n 1 w).1, 0) by simp [w0]]
              refine Prod.ext h1.symm ?_
              funext i; fin_cases i; exact h
            · exact h
          simp [hv0, ZMod.val_one]
        · simp [h1]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hmid :
        (∑ w : QubitBasis (n + 1),
          ((if (splitBasis n 1 z).1 = (splitBasis n 1 w).1 then (1 : ℂ) else 0) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (-1 : ℂ) ^ ((splitBasis n 1 z).2 0 * (splitBasis n 1 w).2 0).val)) *
          (Complex.exp (Complex.I * ((if (splitBasis n 1 w).2 0 = 0 then 0
              else θ (splitBasis n 1 w).1 : ℝ) : ℂ)) *
            ∑ v : QubitBasis (n + 1),
              ((if (splitBasis n 1 w).1 = (splitBasis n 1 v).1 then 1 else 0) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                  (-1 : ℂ) ^ ((splitBasis n 1 w).2 0 * (splitBasis n 1 v).2 0).val)) *
              ((r (splitBasis n 1 v).1 : ℂ) *
                ((1 + (-1 : ℂ) ^ ((splitBasis n 1 v).2 0).val) / 2)))) =
        (r x : ℂ) * ((1 + (-1 : ℂ) ^ bz.val * Complex.exp (Complex.I * θ x)) / 2) := by
      have hrew : ∀ w : QubitBasis (n + 1),
          ((if (splitBasis n 1 z).1 = (splitBasis n 1 w).1 then (1 : ℂ) else 0) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (-1 : ℂ) ^ ((splitBasis n 1 z).2 0 * (splitBasis n 1 w).2 0).val)) *
          (Complex.exp (Complex.I * ((if (splitBasis n 1 w).2 0 = 0 then 0
              else θ (splitBasis n 1 w).1 : ℝ) : ℂ)) *
            ∑ v : QubitBasis (n + 1),
              ((if (splitBasis n 1 w).1 = (splitBasis n 1 v).1 then 1 else 0) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                  (-1 : ℂ) ^ ((splitBasis n 1 w).2 0 * (splitBasis n 1 v).2 0).val)) *
              ((r (splitBasis n 1 v).1 : ℂ) *
                ((1 + (-1 : ℂ) ^ ((splitBasis n 1 v).2 0).val) / 2))) =
          if w = z0 then (r x : ℂ) * (1 / 2 : ℂ)
          else if w = z1 then (r x : ℂ) * ((-1 : ℂ) ^ bz.val * Complex.exp (Complex.I * θ x) / 2)
          else 0 := by
        intro w
        rw [hbase w]
        have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        by_cases hw0 : w = z0
        · subst hw0
          simp only [z0, x, Equiv.apply_symm_apply, Pi.zero_apply, mul_zero, ZMod.val_zero,
            pow_zero, mul_one, ↓reduceIte, Complex.ofReal_zero, Complex.exp_zero, one_mul]
          calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((r (splitBasis n 1 z).1 : ℂ) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ))
              = (r (splitBasis n 1 z).1 : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
            _ = (r (splitBasis n 1 z).1 : ℂ) * (1 / 2 : ℂ) := by rw [hsq]
        · by_cases hw1 : w = z1
          · subst hw1
            simp only [z1, x, bz, hw0, Equiv.apply_symm_apply, mul_one, ↓reduceIte, one_ne_zero,
              one_mul]
            calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((splitBasis n 1 z).2 0).val) *
                  (Complex.exp (Complex.I * θ (splitBasis n 1 z).1) *
                    ((r (splitBasis n 1 z).1 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)))
                = (r (splitBasis n 1 z).1 : ℂ) *
                  (((-1 : ℂ) ^ ((splitBasis n 1 z).2 0).val *
                      Complex.exp (Complex.I * θ (splitBasis n 1 z).1)) *
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ))) := by ring
              _ = (r (splitBasis n 1 z).1 : ℂ) *
                  ((-1 : ℂ) ^ ((splitBasis n 1 z).2 0).val *
                    Complex.exp (Complex.I * θ (splitBasis n 1 z).1) / 2) := by
                  rw [hsq]; ring
          · have hne : (splitBasis n 1 z).1 ≠ (splitBasis n 1 w).1 := by
              intro h
              rcases zmod2_eq_zero_or_one ((splitBasis n 1 w).2 0) with hb0 | hb1
              · apply hw0
                apply (splitBasis n 1).injective
                rw [show (splitBasis n 1) z0 = (x, 0) by simp [z0]]
                refine Prod.ext h.symm ?_
                funext i; fin_cases i; exact hb0
              · apply hw1
                apply (splitBasis n 1).injective
                rw [show (splitBasis n 1) z1 = (x, fun _ ↦ 1) by simp [z1]]
                refine Prod.ext h.symm ?_
                funext i; fin_cases i; exact hb1
            simp [hw0, hw1, hne]
      rw [Finset.sum_congr rfl fun w _ ↦ hrew w]
      have hz01 : z0 ≠ z1 := fun h ↦ by
        have := congr_fun (congr_arg (fun p ↦ (splitBasis n 1 p).2) h) 0
        simp [z0, z1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      simp only [↓reduceIte]
      have herase :
          (∑ w ∈ Finset.univ.erase z0,
            if w = z0 then (r x : ℂ) * (1 / 2 : ℂ)
            else if w = z1 then (r x : ℂ) * ((-1 : ℂ) ^ bz.val * Complex.exp (Complex.I * θ x) / 2)
            else 0) =
          (r x : ℂ) * ((-1 : ℂ) ^ bz.val * Complex.exp (Complex.I * θ x) / 2) := by
        rw [Finset.sum_eq_single z1]
        · simp [Ne.symm hz01]
        · intro w hw_mem hw1
          have hw0 : w ≠ z0 := (Finset.mem_erase.mp hw_mem).1
          simp [hw0, hw1]
        · intro hmem
          exfalso; exact hmem (Finset.mem_erase.mpr ⟨Ne.symm hz01, Finset.mem_univ z1⟩)
      rw [herase]
      ring
    rw [hmid]
    have hpol := cos_sin_half_arccos_polar (a x) (b x)
    rcases zmod2_eq_zero_or_one bz with hbz | hbz
    · have hz' : z = (splitBasis n 1).symm (x, 0) := by
        rw [hz]; congr 1; refine Prod.ext rfl ?_; funext i; exact hbz
      have hsub : (splitBasis n 1 z).2 0 = 0 := hbz
      simp only [hsub, ↓reduceIte, hbz, ZMod.val_zero, pow_zero, one_mul]
      rw [mul_comm]
      have hres := hpol.1
      simpa only [a, b, r, θ, x, ← hz'] using hres
    · have hz' : z = (splitBasis n 1).symm (x, fun _ ↦ 1) := by
        rw [hz]; congr 1; refine Prod.ext rfl ?_; funext i; exact hbz
      have hsub : (splitBasis n 1 z).2 0 = 1 := hbz
      simp only [hsub, one_ne_zero, ↓reduceIte, hbz, ZMod.val_one, pow_one, neg_mul, one_mul,
        ← sub_eq_add_neg]
      rw [mul_comm]
      have hres := hpol.2
      simpa only [a, b, r, θ, x, ← hz'] using hres

/-! ### `n`-qubit Bell effect and pure matrix synthesis -/

/-- `n`-qubit Bell effect matrix `⟨Φ_n| : 2n → 0` sending `|x, y⟩ ↦ δ_{x = y}`. -/
private def capNMat (n : ℕ) : Matrix (QubitBasis 0) (QubitBasis (n + n)) ℂ :=
  Matrix.of fun _ z ↦ if (splitBasis n n z).1 = (splitBasis n n z).2 then 1 else 0

/-- Basis map moving the first wire of `1 + k` to the last wire of `k + 1`. -/
private def moveFirstFun (k : ℕ) (z : QubitBasis (1 + k)) : QubitBasis (k + 1) :=
  (splitBasis k 1).symm ((splitBasis 1 k z).2, (splitBasis 1 k z).1)

/-- Move the first wire of `1 + k` to the last wire: `1 + k → k + 1`. -/
private def moveFirstToLast : (k : ℕ) → DiscardZX (1 + k) (k + 1)
  | 0 => wire
  | k + 1 =>
    seq (castDiag (by omega : 2 + k = 1 + (k + 1)) (by omega : 2 + k = 1 + (1 + k))
          (par swap (idDiag k)))
      (castDiag (rfl : 1 + (1 + k) = 1 + (1 + k)) (by omega : 1 + (k + 1) = (k + 1) + 1)
          (par wire (moveFirstToLast k)))

private theorem interp_moveFirstToLast (k : ℕ) :
    (moveFirstToLast k).interp = pureMap (detMat (moveFirstFun k)) := by
  induction k with
  | zero =>
    simp only [moveFirstToLast, interp_wire, ← pureMap_one, ← detMat_id]
    apply congr_arg pureMap
    apply detMat_congr
    intro z
    funext i
    have hi : i = Fin.natAdd 0 (0 : Fin 1) := Fin.ext (by omega)
    rw [hi, moveFirstFun, splitBasis_symm_natAdd, splitBasis_apply_fst]
    rfl
  | succ k ih =>
    simp only [moveFirstToLast, interp_seq, interp_castDiag, interp_par, interp_swap, interp_idDiag,
      interp_wire, ih, ← pureMap_one, ← detMat_id, swapMat_eq_detMat, ← pureMap_tensor,
      detMat_tensor, CPMap.cast_pureMap, detMat_cast, ← pureMap_mul, detMat_mul]
    apply congr_arg pureMap
    apply detMat_congr
    intro z
    funext i
    simp only [Function.comp_apply, castBasis_rfl, Equiv.refl_symm, Equiv.coe_refl, id_eq,
      castBasis_apply, moveFirstFun]
    by_cases hi0 : i.val = 0
    · rw [splitBasis_symm_apply_lt _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
        splitBasis_symm_apply_lt _ _ _ (by omega),
        splitBasis_apply_fst, splitBasis_apply_snd, castBasis_apply,
        splitBasis_symm_apply_lt _ _ _
          (by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega)]
      have h0 : (⟨(finCongr (by omega : 1 + (1 + k) = 2 + k)
          (Fin.castAdd (1 + k) ⟨(finCongr (by omega : (k + 1) + 1 = 1 + (k + 1)) i).val,
            by simp only [finCongr_apply, Fin.val_cast]; omega⟩)).val,
          by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega⟩ : Fin 2) = 0 :=
        Fin.ext (by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_zero]; omega)
      simp only [h0, ↓reduceIte, splitBasis_apply_fst, castBasis_symm_apply]
      congr 1; ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        Fin.val_one]; omega
    · by_cases hik : i.val < k + 1
      · rw [splitBasis_symm_apply_ge _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
          splitBasis_symm_apply_lt _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
          splitBasis_symm_apply_lt _ _ _ (by omega),
          splitBasis_apply_snd, splitBasis_apply_snd, splitBasis_apply_snd, castBasis_apply,
          splitBasis_symm_apply_ge _ _ _
            (by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega),
          splitBasis_apply_snd, castBasis_symm_apply]
        congr 1; ext; simp; omega
      · rw [splitBasis_symm_apply_ge _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
          splitBasis_symm_apply_ge _ _ _ (by simp only [finCongr_apply, Fin.val_cast]; omega),
          splitBasis_symm_apply_ge _ _ _ (by omega),
          splitBasis_apply_fst, splitBasis_apply_snd, splitBasis_apply_fst, castBasis_apply,
          splitBasis_symm_apply_lt _ _ _
            (by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]; omega)]
        have h1 : (⟨(finCongr (by omega : 1 + (1 + k) = 2 + k)
            (Fin.natAdd 1 (Fin.castAdd k ⟨(finCongr (by omega : (k + 1) + 1 = 1 + (k + 1)) i).val -
              1 - k, by simp only [finCongr_apply, Fin.val_cast]; omega⟩))).val,
            by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd,
              Fin.val_castAdd]; omega⟩ : Fin 2) ≠ 0 := fun h ↦ by
          have := congr_arg Fin.val h; simp at this
        simp only [h1, ↓reduceIte, splitBasis_apply_fst, castBasis_symm_apply]
        congr 1; ext; simp; omega

/-- `n`-qubit Bell effect diagram `capN n : n + n → 0`. -/
private def capN : (n : ℕ) → DiscardZX (n + n) 0
  | 0 => empty
  | n + 1 =>
    seq (castDiag (by omega : n + ((1 + n) + 1) = (n + 1) + (n + 1))
          (by omega : n + ((n + 1) + 1) = (n + n) + 2)
          (par (idDiag n) (par (moveFirstToLast n) wire)))
      (castDiag (rfl : (n + n) + 2 = (n + n) + 2) (by omega : 0 + 0 = 0)
          (par (capN n) cap))

private theorem interp_capN (n : ℕ) :
    (capN n).interp = CPMap.smulNNReal ((2 : ℝ≥0) ^ n) (pureMap (capNMat n)) := by
  induction n with
  | zero =>
    simp only [capN, interp_empty, pow_zero, CPMap.smulNNReal_one, ← pureMap_one]
    apply congr_arg pureMap
    ext x y
    have hx : x = y := Subsingleton.elim _ _
    have hsp : (splitBasis 0 0 y).1 = (splitBasis 0 0 y).2 := Subsingleton.elim _ _
    simp [capNMat, Matrix.one_apply, hx, hsp]
  | succ n ih =>
    simp only [capN, interp_seq, interp_castDiag, interp_par, interp_idDiag, interp_moveFirstToLast,
      interp_wire, ih, interp_cap, CPMap.smulNNReal_tensor, CPMap.tensor_smulNNReal,
      CPMap.cast_smulNNReal, CPMap.smulNNReal_comp, CPMap.smulNNReal_smulNNReal, ← pureMap_one,
      ← detMat_id, ← pureMap_tensor, detMat_tensor, CPMap.cast_pureMap, detMat_cast, ← pureMap_mul]
    rw [show (2 : ℝ≥0) * (2 : ℝ≥0) ^ n = (2 : ℝ≥0) ^ (n + 1) by ring]
    apply congr_arg (CPMap.smulNNReal ((2 : ℝ≥0) ^ (n + 1)))
    apply congr_arg pureMap
    ext u z
    rw [mul_detMat]
    simp only [castMat_apply, tensorMat_apply, capNMat, capMat_apply, Matrix.of_apply,
      Function.comp_apply, moveFirstFun, castBasis_rfl, Equiv.refl_symm, Equiv.coe_refl, id_eq]
    let a : QubitBasis n := (splitBasis n 1 (splitBasis (n + 1) (n + 1) z).1).1
    let aLast : ZMod 2 := (splitBasis n 1 (splitBasis (n + 1) (n + 1) z).1).2 0
    let b : QubitBasis n := (splitBasis n 1 (splitBasis (n + 1) (n + 1) z).2).1
    let bLast : ZMod 2 := (splitBasis n 1 (splitBasis (n + 1) (n + 1) z).2).2 0
    set w : QubitBasis ((n + n) + 2) :=
      (splitBasis n ((n + 1) + 1)).symm
        ((splitBasis n ((1 + n) + 1)
          ((castBasis (by omega : n + ((1 + n) + 1) = (n + 1) + (n + 1))).symm z)).1,
         (splitBasis (n + 1) 1).symm
           ((splitBasis n 1).symm
              ((splitBasis 1 n (splitBasis (1 + n) 1
                (splitBasis n ((1 + n) + 1)
                  ((castBasis (by omega : n + ((1 + n) + 1) = (n + 1) + (n + 1))).symm
                    z)).2).1).2,
               (splitBasis 1 n (splitBasis (1 + n) 1
                (splitBasis n ((1 + n) + 1)
                  ((castBasis (by omega : n + ((1 + n) + 1) = (n + 1) + (n + 1))).symm
                    z)).2).1).1),
            (splitBasis (1 + n) 1
              (splitBasis n ((1 + n) + 1)
                ((castBasis (by omega : n + ((1 + n) + 1) = (n + 1) + (n + 1))).symm
                  z)).2).2))
    have hA : (splitBasis n n (splitBasis (n + n) 2 w).1).1 = a := by
      funext i
      simp only [w, a, splitBasis_apply_fst]
      rw [splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd]; omega),
        splitBasis_apply_fst, castBasis_symm_apply]
      congr 1
    have hB : (splitBasis n n (splitBasis (n + n) 2 w).1).2 = b := by
      funext i
      simp only [w, b, splitBasis_apply_fst, splitBasis_apply_snd]
      rw [splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
        splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
        splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
        splitBasis_apply_snd, splitBasis_apply_fst, splitBasis_apply_snd, castBasis_symm_apply]
      congr 1; ext; simp; omega
    have hAL : (splitBasis (n + n) 2 w).2 0 = aLast := by
      simp only [w, aLast, splitBasis_apply_fst, splitBasis_apply_snd]
      rw [splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_zero]; omega),
        splitBasis_symm_apply_lt _ _ _ (by simp only [Fin.val_natAdd, Fin.val_zero]; omega),
        splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_zero]; omega),
        splitBasis_apply_fst, splitBasis_apply_fst, splitBasis_apply_snd, castBasis_symm_apply]
      congr 1; ext; simp
    have hBL : (splitBasis (n + n) 2 w).2 1 = bLast := by
      simp only [w, bLast, splitBasis_apply_snd]
      rw [splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_one]; omega),
        splitBasis_symm_apply_ge _ _ _ (by simp only [Fin.val_natAdd, Fin.val_one]; omega),
        splitBasis_apply_snd, splitBasis_apply_snd, castBasis_symm_apply]
      congr 1; ext; simp; omega
    rw [hA, hB, hAL, hBL]
    have hab : (a = b ∧ aLast = bLast) ↔
        (splitBasis (n + 1) (n + 1) z).1 = (splitBasis (n + 1) (n + 1) z).2 := by
      constructor
      · rintro ⟨h1, h2⟩
        apply (splitBasis n 1).injective
        refine Prod.ext h1 ?_
        funext i; fin_cases i; exact h2
      · intro h
        exact ⟨congr_arg (fun v ↦ (splitBasis n 1 v).1) h,
          congr_fun (congr_arg (fun v ↦ (splitBasis n 1 v).2) h) 0⟩
    by_cases h : (splitBasis (n + 1) (n + 1) z).1 = (splitBasis (n + 1) (n + 1) z).2
    · rcases hab.mpr h with ⟨h1, h2⟩; simp [h, h1, h2]
    · have h' : ¬(a = b ∧ aLast = bLast) := fun hx ↦ h (hab.mp hx)
      by_cases h1 : a = b
      · have h2 : aLast ≠ bLast := fun h2 ↦ h' ⟨h1, h2⟩
        simp [h, h1, h2]
      · simp [h, h1]

/-- Pure matrix synthesis: every matrix `A ∈ M_{2^m × 2^n}(ℂ)` is realized as a pure
discard ZX-diagram `pureSynth A : n → m` (`main.tex:245-247`). -/
noncomputable def pureSynth {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ) :
    DiscardZX n m :=
  let ψ : QubitBasis (n + m) → ℂ := fun z ↦ A (splitBasis n m z).2 (splitBasis n m z).1
  let body : DiscardZX n m :=
    seq (castDiag (by omega : n + 0 = n) (by omega : n + (n + m) = (n + n) + m)
          (par (idDiag n) (stateSynth (n + m) ψ)))
      (castDiag (rfl : (n + n) + m = (n + n) + m) (by omega : 0 + m = m)
          (par (capN n) (idDiag m)))
  castDiag (by omega : 0 + n = n) (by omega : 0 + m = m)
    (par (scalar (((2 : ℝ≥0) ^ n)⁻¹)) body)

theorem interp_pureSynth {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ) :
    (pureSynth A).interp = pureMap A := by
  let ψ : QubitBasis (n + m) → ℂ := fun z ↦ A (splitBasis n m z).2 (splitBasis n m z).1
  simp only [pureSynth, interp_castDiag, interp_par, interp_scalar, interp_seq, interp_idDiag,
    interp_stateSynth, interp_capN, CPMap.smulNNReal_tensor, CPMap.tensor_smulNNReal,
    CPMap.cast_smulNNReal, CPMap.smulNNReal_comp, CPMap.smulNNReal_smulNNReal, ← pureMap_one,
    ← pureMap_tensor, CPMap.cast_pureMap, ← pureMap_mul]
  have hinv : (2 : ℝ≥0) ^ n * ((2 : ℝ≥0) ^ n)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num))
  rw [hinv, CPMap.smulNNReal_one]
  apply congr_arg pureMap
  ext y x
  simp only [castMat_apply, tensorMat_apply, Matrix.one_apply, Matrix.mul_apply, capNMat, ketMat,
    Matrix.of_apply]
  have h00 : (splitBasis 0 m ((castBasis (by omega : 0 + m = m)).symm y)).1 =
      (splitBasis 0 n ((castBasis (by omega : 0 + n = n)).symm x)).1 := Subsingleton.elim _ _
  have hy0 : (splitBasis 0 m ((castBasis (by omega : 0 + m = m)).symm y)).2 = y := by
    funext i; simp
  have hx0 : (splitBasis 0 n ((castBasis (by omega : 0 + n = n)).symm x)).2 = x := by
    funext i; simp
  simp only [h00, ↓reduceIte, one_mul, hy0, hx0]
  let w0 : QubitBasis ((n + n) + m) :=
    (splitBasis (n + n) m).symm ((splitBasis n n).symm (x, x), y)
  have hx' : (splitBasis n 0 ((castBasis (by omega : n + 0 = n)).symm x)).1 = x := by
    funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
  have hw_rfl : ∀ w : QubitBasis ((n + n) + m),
      (castBasis (rfl : (n + n) + m = (n + n) + m)).symm w = w := fun _ ↦ by
    funext i; rw [castBasis_symm_apply]; rfl
  simp only [hx', hw_rfl]
  rw [Finset.sum_eq_single w0]
  · have h1 : (splitBasis n (n + m)
        ((castBasis (by omega : n + (n + m) = (n + n) + m)).symm w0)).1 = x := by
      funext i
      simp only [w0, splitBasis_apply_fst, castBasis_symm_apply]
      rw [splitBasis_symm_apply_lt _ _ _
            (by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega),
        splitBasis_symm_apply_lt _ _ _
            (by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega)]
      congr 1
    have h2 : (splitBasis n (n + m)
        ((castBasis (by omega : n + (n + m) = (n + n) + m)).symm w0)).2 =
        (splitBasis n m).symm (x, y) := by
      apply (splitBasis n m).injective
      refine Prod.ext ?_ ?_
      · funext i
        simp only [w0, splitBasis_apply_fst, splitBasis_apply_snd, castBasis_symm_apply,
          Equiv.apply_symm_apply]
        rw [splitBasis_symm_apply_lt _ _ _
              (by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]; omega),
          splitBasis_symm_apply_ge _ _ _
              (by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]; omega)]
        congr 1; ext; simp
      · funext i
        simp only [w0, splitBasis_apply_snd, castBasis_symm_apply, Equiv.apply_symm_apply]
        rw [splitBasis_symm_apply_ge _ _ _
              (by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)]
        congr 1; ext; simp; omega
    simp only [w0, h1, h2, Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one]
  · intro w _ hw
    have hne : ¬((splitBasis n n (splitBasis (n + n) m w).1).1 =
        (splitBasis n n (splitBasis (n + n) m w).1).2 ∧
        y = (splitBasis (n + n) m w).2 ∧
        (splitBasis n (n + m) ((castBasis (by omega)).symm w)).1 = x) := by
      rintro ⟨hEq, hY, hX⟩
      apply hw
      apply (splitBasis (n + n) m).injective
      refine Prod.ext ?_ ?_
      · apply (splitBasis n n).injective
        have hX' : (splitBasis n n (splitBasis (n + n) m w).1).1 = x := by
          funext i
          have hXi := congr_fun hX i
          simp only [splitBasis_apply_fst, castBasis_symm_apply] at hXi ⊢
          convert hXi using 2
          ext; simp
        refine Prod.ext ?_ ?_
        · simpa [w0] using hX'
        · simpa [w0] using hEq.symm.trans hX'
      · simpa [w0] using hY.symm
    by_cases hEq : (splitBasis n n (splitBasis (n + n) m w).1).1 =
        (splitBasis n n (splitBasis (n + n) m w).1).2
    · by_cases hY : y = (splitBasis (n + n) m w).2
      · have hX : (splitBasis n (n + m) ((castBasis (by omega)).symm w)).1 ≠ x :=
          fun hX ↦ hne ⟨hEq, hY, hX⟩
        simp [hX]
      · simp [hY]
    · simp [hEq]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- **Proposition 4 (`prop:univcpm`, `main.tex:245-247`) — Universality of Discard ZX-Calculus**:
For every completely positive map `f : CPMap n m`, there exists a discard ZX-diagram
`D : DiscardZX n m` whose interpretation is `f`. -/
theorem discardZX_universal {n m : ℕ} (f : CPMap n m) :
    ∃ D : DiscardZX n m, D.interp = f := by
  rcases cpMap_exists_purification f with ⟨k, A, rfl⟩
  refine ⟨seq (pureSynth A) (castDiag rfl (by omega : 0 + m = m) (par (discN k) (idDiag m))), ?_⟩
  simp only [interp_seq, interp_pureSynth, interp_castDiag, interp_par, interp_discN, interp_idDiag]
  congr 1
  ext ρ y₁ y₂
  rw [CPMap.cast_apply]
  have hre : Matrix.reindex (castBasis (rfl : k + m = k + m)).symm
      (castBasis (rfl : k + m = k + m)).symm ρ = ρ := by simp
  have hy₁ : (castBasis (by omega : 0 + m = m)).symm y₁ =
      (splitBasis 0 m).symm (Fin.elim0, y₁) := by
    funext i
    have hi : i = Fin.natAdd 0 (finCongr (by omega : 0 + m = m) i) := by ext; simp
    conv_rhs => rw [hi]
    rw [splitBasis_symm_natAdd, castBasis_symm_apply]
  have hy₂ : (castBasis (by omega : 0 + m = m)).symm y₂ =
      (splitBasis 0 m).symm (Fin.elim0, y₂) := by
    funext i
    have hi : i = Fin.natAdd 0 (finCongr (by omega : 0 + m = m) i) := by ext; simp
    conv_rhs => rw [hi]
    rw [splitBasis_symm_natAdd, castBasis_symm_apply]
  rw [hre, hy₁, hy₂, discardMap_tensor_id_apply, partialTraceCP_apply,
    Cslib.Quantum.partialTraceLeft_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]

end DiscardZX

end Papers.arxiv_2508_04296
