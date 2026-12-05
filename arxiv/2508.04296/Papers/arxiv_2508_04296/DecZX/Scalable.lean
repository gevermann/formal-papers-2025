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

public import Papers.arxiv_2508_04296.DecZX.DerivedRules
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Decohered ZX-Calculus: Supports, Block-Interchange Coherence, and Scalable Spiders

This module formalizes matrix support, full support, and affine support (`main.tex:344-346`),
1-qubit derived rules needed for scalable notation, four-block middle-swap coherence
(`midSwapBlock`), permutation-diagram composition normal forms, and scalable spider/shift
identities for Carette, Cojocaru, and Vilmart, *The decohered ZX-calculus* (`arXiv:2508.04296`).

## Main definitions

- `DecZX.matSupport`, `DecZX.HasFullSupport`, `DecZX.HasAffineSupport`, `DecZX.vecSupport`
  (`main.tex:344-346`): Support, full support, and affine support (including empty support `∅`
  for the zero matrix) of matrices in `M_{2^m × 2^n}(ℝ≥0)`.
- `DecZX.permMat`: Permutation matrix over `ZMod 2` associated to `σ : Equiv.Perm (Fin n)`.
- `DecZX.midSwapBlock`, `DecZX.midSwapPerm`: Four-block middle-wire swap
  `(a + b) + (c + d) → (a + c) + (b + d)` and its underlying permutation.

## Main results

- 1-qubit derived rules: `coin_rule_effect`, `rSpider_xor_discard`,
  `rSpider_zero_gSpider_effect`, `rSpider_one_gSpider_effect`, `rSpider_xor_symm`,
  `gSpider_copy_symm`, `rSpider_xor_assoc`, `gSpider_copy_assoc`, `rSpider_xor_rShift`,
  `rSpider_xor_four_interchange`, `gSpider_copy_four_interchange`.
- Coherence: `midSwapBlock_nat`, `midSwapBlock_self`, `midSwapBlock_zero_b`,
  `midSwapBlock_zero_c`, `pairLastPerm_eq_midSwapBlock`, `pairLastPerm_symm_eq_midSwapBlock`,
  `permDiag_seq_cast`, `permDiag_par_cast`, `midSwapBlock_eq_permDiag`.
- Scalable laws: `gCopy_gDiscard_right`, `gCopy_gDiscard_left`, `gCopy_four_midSwap`,
  `rShift_zero`, `rShift_add`, `rShift_gDiscard`, `rShift_gCopy`, `rShift_gUniform`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

/-! ### Support, full support, and affine support (`main.tex:344-346`) -/

/-- Support of a matrix `M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0` as a subset of
`QubitBasis (m + n)` via `splitBasis m n` (`main.tex:344-346`). -/
def matSupport {m n : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) :
    Set (QubitBasis (m + n)) :=
  { w | M (splitBasis m n w).1 (splitBasis m n w).2 ≠ 0 }

theorem mem_matSupport {m n : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0)
    (w : QubitBasis (m + n)) :
    w ∈ matSupport M ↔ M (splitBasis m n w).1 (splitBasis m n w).2 ≠ 0 := Iff.rfl

/-- A nonnegative matrix has full support when every entry is nonzero (`main.tex:345`). -/
def HasFullSupport {m n : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) : Prop :=
  matSupport M = Set.univ

theorem hasFullSupport_iff {m n : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) :
    HasFullSupport M ↔ ∀ u z, M u z ≠ 0 := by
  constructor
  · intro h u z
    have hw : (splitBasis m n).symm (u, z) ∈ matSupport M := by rw [h]; trivial
    simpa [mem_matSupport, Equiv.apply_symm_apply] using hw
  · intro h
    ext w
    simp [mem_matSupport, h]

/-- A nonnegative matrix has affine support when `matSupport M` is the carrier of an affine
subspace of `𝔽₂^{m+n}` (including the empty subspace `⊥ : AffineSubspace (ZMod 2) _` for
`M = 0`; `main.tex:345, 408`). -/
def HasAffineSupport {m n : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) : Prop :=
  ∃ S : AffineSubspace (ZMod 2) (QubitBasis (m + n)), (S : Set (QubitBasis (m + n))) = matSupport M

theorem hasAffineSupport_iff {m n : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) :
    HasAffineSupport M ↔
      ∃ S : AffineSubspace (ZMod 2) (QubitBasis (m + n)),
        (S : Set (QubitBasis (m + n))) = matSupport M := Iff.rfl

theorem hasAffineSupport_zero (m n : ℕ) :
    HasAffineSupport (0 : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0) := by
  refine ⟨⊥, ?_⟩
  ext w
  simp [matSupport]

theorem hasAffineSupport_of_fullSupport {m n : ℕ}
    {M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0} (h : HasFullSupport M) :
    HasAffineSupport M :=
  ⟨⊤, by simp [h.symm]⟩

/-- State vector support `vecSupport v = {x | v x ≠ 0}` for `v : QubitBasis n → ℝ≥0`. -/
def vecSupport {n : ℕ} (v : QubitBasis n → ℝ≥0) : Set (QubitBasis n) :=
  { x | v x ≠ 0 }

theorem mem_vecSupport {n : ℕ} (v : QubitBasis n → ℝ≥0) (x : QubitBasis n) :
    x ∈ vecSupport v ↔ v x ≠ 0 := Iff.rfl

/-- Permutation matrix `(permMat σ) i j = if i = σ j then 1 else 0` over `ZMod 2`, so that
`(permMat σ).mulVec z = permBasis σ z`. -/
@[expose] def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

theorem permMat_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMat σ i j = if i = σ j then 1 else 0 := by rfl

theorem permMat_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : QubitBasis n) :
    (permMat σ).mulVec z = permBasis σ z := by
  funext i
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, permBasis_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [Equiv.apply_symm_apply]
  · intro j _ hj
    have hne : i ≠ σ j := fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem permMat_one (n : ℕ) : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; simp only [permMat, Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]; rfl

theorem permMat_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat (τ * σ) = permMat τ * permMat σ := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte, mul_one]; rfl
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Four-block middle swap `midSwapBlock` and extra 1-qubit derived rules -/

/-- Four-block wire interchange `(a + b) + (c + d) → (a + c) + (b + d)` swapping the middle
two registers of sizes `b` and `c`. -/
@[expose] def midSwapBlock (a b c d : ℕ) : DecZX ((a + b) + (c + d)) ((a + c) + (b + d)) :=
  castDiag (by omega : a + ((b + c) + d) = (a + b) + (c + d))
    (by omega : a + ((c + b) + d) = (a + c) + (b + d))
    (par (idDiag a) (par (swapBlock b c) (idDiag d)))

theorem midSwapBlock_eq_par (a b c d : ℕ) :
    midSwapBlock a b c d =
      castDiag (by omega : a + ((b + c) + d) = (a + b) + (c + d))
        (by omega : a + ((c + b) + d) = (a + c) + (b + d))
        (par (idDiag a) (par (swapBlock b c) (idDiag d))) := by rfl

/-- Underlying permutation of `midSwapBlock a b c d` on `Fin ((a + b) + (c + d))`. -/
def midSwapPerm (a b c d : ℕ) : Equiv.Perm (Fin ((a + b) + (c + d))) :=
  (finCongr (by omega : a + ((b + c) + d) = (a + b) + (c + d))).symm.trans
    ((sumPerm (1 : Equiv.Perm (Fin a)) (sumPerm (swapBlockPerm b c) (1 : Equiv.Perm (Fin d)))).trans
      (finCongr (by omega : a + ((b + c) + d) = (a + b) + (c + d))))

theorem midSwapPerm_apply (a b c d : ℕ) (i : Fin ((a + b) + (c + d))) :
    (midSwapPerm a b c d i).val =
      if i.val < a then i.val
      else if i.val < a + b then i.val + c
      else if i.val < a + b + c then i.val - b
      else i.val := by
  simp only [midSwapPerm, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  by_cases h1 : i.val < a
  · have hi : (finCongr (by omega : a + ((b + c) + d) = (a + b) + (c + d))).symm i =
        Fin.castAdd ((b + c) + d) ⟨i.val, h1⟩ := Fin.ext (by simp)
    rw [hi, sumPerm_castAdd]; simp [h1]
  · by_cases h2 : i.val < a + b
    · have hi : (finCongr (by omega : a + ((b + c) + d) = (a + b) + (c + d))).symm i =
          Fin.natAdd a (Fin.castAdd d (Fin.castAdd c ⟨i.val - a, by omega⟩)) :=
        Fin.ext (by simp; omega)
      rw [hi, sumPerm_natAdd, sumPerm_castAdd]
      have hsw : swapBlockPerm b c (Fin.castAdd c ⟨i.val - a, by omega⟩) =
          Fin.cast (Nat.add_comm c b) (Fin.natAdd c ⟨i.val - a, by omega⟩) :=
        swapBlockPerm_castAdd b c ⟨i.val - a, by omega⟩
      rw [hsw]; simp [h1, h2]; omega
    · by_cases h3 : i.val < a + b + c
      · have hi : (finCongr (by omega : a + ((b + c) + d) = (a + b) + (c + d))).symm i =
            Fin.natAdd a (Fin.castAdd d (Fin.natAdd b ⟨i.val - (a + b), by omega⟩)) :=
          Fin.ext (by simp; omega)
        rw [hi, sumPerm_natAdd, sumPerm_castAdd]
        have hsw : swapBlockPerm b c (Fin.natAdd b ⟨i.val - (a + b), by omega⟩) =
            Fin.cast (Nat.add_comm c b) (Fin.castAdd b ⟨i.val - (a + b), by omega⟩) :=
          swapBlockPerm_natAdd b c ⟨i.val - (a + b), by omega⟩
        rw [hsw]; simp [h1, h2, h3]; omega
      · have hi : (finCongr (by omega : a + ((b + c) + d) = (a + b) + (c + d))).symm i =
            Fin.natAdd a (Fin.natAdd (b + c) ⟨i.val - (a + b + c), by omega⟩) :=
          Fin.ext (by simp; omega)
        rw [hi, sumPerm_natAdd, sumPerm_natAdd]; simp [h1, h2, h3]; omega

namespace DiagramEq

/-- Effect coin rule: `gSpider 1 0 1 ≋ rSpider 1 0 (1/2)`. -/
theorem coin_rule_effect : gSpider 1 0 1 ≋ rSpider 1 0 Prob.half := by
  have hm := rule_m_effect 1
  have hsc : ((1 : ℝ≥0) + 1) / 2 = 1 := by norm_num
  have hfp : Prob.fromParam 1 = Prob.half := by apply Prob.ext; simp [Prob.half_val]
  rw [hsc, hfp] at hm
  exact trans hm (scaleDiag_one _)

/-- Discarding the output of an XOR spider discards both inputs. -/
theorem rSpider_xor_discard :
    seq (rSpider 2 1 Prob.zero) (gSpider 1 0 1) ≋
      castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1)) := by
  have h20 : seq (rSpider 2 1 Prob.zero) (gSpider 1 0 1) ≋ rSpider 2 0 Prob.half := by
    have hf : seq (rSpider 2 1 Prob.zero) (rSpider 1 0 Prob.half) ≋
        rSpider 2 0 (Prob.zero.xor Prob.half) :=
      trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
        (f2 2 0 0 0 Prob.zero Prob.half)
    rw [Prob.xor_comm, Prob.xor_zero] at hf
    exact trans (seq_cong (refl _) coin_rule_effect) hf
  have hbend : rSpider 2 0 Prob.half ≋
      seq (castDiag rfl (by omega : (0 + 1) + 1 = 0 + 2) (par (rSpider 1 1 Prob.half) wire))
        (castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap)) :=
    symm (rSpider_cap_bend 1 0 Prob.half)
  have hcap0 : castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap) ≋ cap :=
    par_empty_left cap
  have hL : seq (par (seq (gSpider 1 0 1) (gSpider 0 1 1)) wire) cap ≋
      castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1)) := by
    have hsplit : par (seq (gSpider 1 0 1) (gSpider 0 1 1)) wire ≋
        seq (par (gSpider 1 0 1) wire) (par (gSpider 0 1 1) wire) :=
      trans (par_cong (refl _) (symm (seq_wire_left wire))) (symm (interchange _ _ _ _))
    have hgb : seq (par (gSpider 0 1 1) wire) cap ≋ gSpider 1 0 1 :=
      trans (seq_cong (refl _) (symm hcap0)) (gSpider_cap_bend 0 0 1)
    have h1 : seq (par (gSpider 1 0 1) wire) (gSpider 1 0 1) ≋
        castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1)) := by
      have hi : seq (par (gSpider 1 0 1) wire) (par empty (gSpider 1 0 1)) ≋
          par (gSpider 1 0 1) (gSpider 1 0 1) :=
        trans (interchange _ _ _ _) (par_cong (seq_id_right _) (seq_wire_left _))
      have hc := castDiag_cong (rfl : 1 + 1 = 1 + 1) (by omega : 0 + 0 = 0) hi
      rw [castDiag_seq rfl (by omega : 0 + 1 = 1) (by omega : 0 + 0 = 0)] at hc
      have heq : castDiag (by omega : 0 + 1 = 1) (by omega : 0 + 0 = 0)
          (par empty (gSpider 1 0 1)) ≋ gSpider 1 0 1 := par_empty_left _
      have hcast_l : castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire) =
          par (gSpider 1 0 1) wire := rfl
      rw [hcast_l] at hc
      exact trans (seq_cong (refl _) (symm heq)) hc
    calc seq (par (seq (gSpider 1 0 1) (gSpider 0 1 1)) wire) cap
        ≋ seq (seq (par (gSpider 1 0 1) wire) (par (gSpider 0 1 1) wire)) cap :=
          seq_cong hsplit (refl cap)
      _ ≋ seq (par (gSpider 1 0 1) wire) (seq (par (gSpider 0 1 1) wire) cap) :=
          seq_assoc _ _ _
      _ ≋ seq (par (gSpider 1 0 1) wire) (gSpider 1 0 1) := seq_cong (refl _) hgb
      _ ≋ castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1)) := h1
  have hmid :
      seq (castDiag rfl (by omega : (0 + 1) + 1 = 0 + 2) (par (rSpider 1 1 Prob.half) wire))
        (castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap)) ≋
      seq (par (seq (gSpider 1 0 1) (gSpider 0 1 1)) wire) cap :=
    seq_cong (castDiag_cong rfl (by omega : (0 + 1) + 1 = 0 + 2)
      (par_cong rSpider_half_explode (refl wire))) hcap0
  exact trans h20 (trans hbend (trans hmid hL))

/-- `|0⟩ ; (⟨0| + μ ⟨1|) ≋ empty` for every `μ : ℝ≥0`. -/
theorem rSpider_zero_gSpider_effect (μ : ℝ≥0) :
    seq (rSpider 0 1 Prob.zero) (gSpider 1 0 μ) ≋ empty := by
  have hf : seq (rSpider 0 1 Prob.zero) (rSpider 1 0 (Prob.fromParam μ)) ≋
      rSpider 0 0 (Prob.zero.xor (Prob.fromParam μ)) :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 0 0 0 0 Prob.zero (Prob.fromParam μ))
  rw [Prob.xor_comm, Prob.xor_zero] at hf
  have hsc : ((1 + μ) / 2) * (2 * (Prob.fromParam μ).compl.val) = 1 := by
    have hpos : (1 : ℝ≥0) + μ ≠ 0 := by positivity
    rw [Prob.fromParam_compl_val]; field_simp [hpos]
  calc seq (rSpider 0 1 Prob.zero) (gSpider 1 0 μ)
      ≋ seq (rSpider 0 1 Prob.zero)
          (scaleDiag ((1 + μ) / 2) (rSpider 1 0 (Prob.fromParam μ))) :=
        seq_cong (refl _) (rule_m_effect μ)
    _ ≋ scaleDiag ((1 + μ) / 2)
          (seq (rSpider 0 1 Prob.zero) (rSpider 1 0 (Prob.fromParam μ))) :=
        scaleDiag_seq_right _ _ _
    _ ≋ scaleDiag ((1 + μ) / 2) (rSpider 0 0 (Prob.fromParam μ)) := scaleDiag_cong _ hf
    _ ≋ scaleDiag ((1 + μ) / 2) (scalar (2 * (Prob.fromParam μ).compl.val)) :=
        scaleDiag_cong _ (rSpider_zero_zero _)
    _ ≋ scalar (((1 + μ) / 2) * (2 * (Prob.fromParam μ).compl.val)) := scalar_par _ _
    _ = scalar 1 := by rw [hsc]
    _ ≋ empty := scalar_one

/-- `|1⟩ ; (⟨0| + μ ⟨1|) ≋ scalar μ` for every `μ : ℝ≥0`. -/
theorem rSpider_one_gSpider_effect (μ : ℝ≥0) :
    seq (rSpider 0 1 Prob.one) (gSpider 1 0 μ) ≋ scalar μ := by
  have hf : seq (rSpider 0 1 Prob.one) (rSpider 1 0 (Prob.fromParam μ)) ≋
      rSpider 0 0 (Prob.one.xor (Prob.fromParam μ)) :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 0 0 0 0 Prob.one (Prob.fromParam μ))
  rw [Prob.xor_comm, Prob.xor_one] at hf
  have hsc : ((1 + μ) / 2) * (2 * (Prob.fromParam μ).compl.compl.val) = μ := by
    have hpos : (1 : ℝ≥0) + μ ≠ 0 := by positivity
    rw [Prob.compl_compl, Prob.fromParam_val]; field_simp [hpos]
  calc seq (rSpider 0 1 Prob.one) (gSpider 1 0 μ)
      ≋ seq (rSpider 0 1 Prob.one)
          (scaleDiag ((1 + μ) / 2) (rSpider 1 0 (Prob.fromParam μ))) :=
        seq_cong (refl _) (rule_m_effect μ)
    _ ≋ scaleDiag ((1 + μ) / 2)
          (seq (rSpider 0 1 Prob.one) (rSpider 1 0 (Prob.fromParam μ))) :=
        scaleDiag_seq_right _ _ _
    _ ≋ scaleDiag ((1 + μ) / 2) (rSpider 0 0 (Prob.fromParam μ).compl) := scaleDiag_cong _ hf
    _ ≋ scaleDiag ((1 + μ) / 2) (scalar (2 * (Prob.fromParam μ).compl.compl.val)) :=
        scaleDiag_cong _ (rSpider_zero_zero _)
    _ ≋ scalar (((1 + μ) / 2) * (2 * (Prob.fromParam μ).compl.compl.val)) := scalar_par _ _
    _ = scalar μ := by rw [hsc]

/-- Symmetry of single-qubit XOR: `swap ; rSpider 2 1 0 ≋ rSpider 2 1 0`. -/
theorem rSpider_xor_symm : seq swap (rSpider 2 1 Prob.zero) ≋ rSpider 2 1 Prob.zero :=
  trans (seq_cong (symm perm_swap) (refl _)) (rSpider_perm_in Prob.zero (Equiv.swap 0 1))

/-- Symmetry of single-qubit green copy: `gSpider 1 2 1 ; swap ≋ gSpider 1 2 1`. -/
theorem gSpider_copy_symm : seq (gSpider 1 2 1) swap ≋ gSpider 1 2 1 :=
  trans (seq_cong (refl _) (symm perm_swap)) (gSpider_perm_out 1 (Equiv.swap 0 1))

/-- Helper: `permDiag` on a `castDiag` of a conjugated permutation. -/
theorem castDiag_permDiag_eq {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)) :
    castDiag h h (permDiag σ) =
      permDiag ((finCongr h).symm.trans (σ.trans (finCongr h))) := by
  subst h
  have hs : (finCongr rfl).symm.trans (σ.trans (finCongr rfl)) = σ := by ext i; rfl
  rw [hs]; rfl

/-- Permuting a `castDiag` of two `permDiag`s into a single `castDiag` of `permDiag`. -/
theorem permDiag_seq_cast {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    seq (castDiag rfl h1 (permDiag σ)) (castDiag rfl h2 (permDiag τ)) ≋
      castDiag rfl (h1.trans h2)
        (permDiag (((finCongr h1).trans (τ.trans (finCongr h1).symm)) * σ)) := by
  subst h1; subst h2
  have hτ : (finCongr rfl).trans (τ.trans (finCongr rfl).symm) = τ := by ext i; rfl
  rw [hτ]; exact perm_comp σ τ

/-- Parallel composition of two output-cast `permDiag`s into a single output-cast `permDiag`. -/
theorem permDiag_par_cast {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ = b₁) (h2 : a₂ = b₂)
    (σ : Equiv.Perm (Fin a₁)) (τ : Equiv.Perm (Fin a₂)) :
    par (castDiag rfl h1 (permDiag σ)) (castDiag rfl h2 (permDiag τ)) ≋
      castDiag rfl (congrArg₂ (· + ·) h1 h2) (permDiag (sumPerm σ τ)) := by
  subst h1; subst h2; exact perm_par σ τ

/-- Associativity of single-qubit XOR. -/
theorem rSpider_xor_assoc :
    seq (par (rSpider 2 1 Prob.zero) wire) (rSpider 2 1 Prob.zero) ≋
      seq (castDiag (by omega : 1 + 2 = 2 + 1) rfl (par wire (rSpider 2 1 Prob.zero)))
        (rSpider 2 1 Prob.zero) := by
  have h1 : seq (par (rSpider 2 1 Prob.zero) wire) (rSpider 2 1 Prob.zero) ≋
      rSpider 3 1 Prob.zero := by
    have hf := f2 2 0 1 1 Prob.zero Prob.zero
    rw [Prob.xor_zero] at hf
    have hL : par (rSpider 2 1 Prob.zero) (idDiag 1) ≋ par (rSpider 2 1 Prob.zero) wire :=
      par_cong (refl _) idDiag_one
    have hR : castDiag (by omega : 0 + (1 + 1) = (0 + 1) + 1) (Nat.zero_add 1)
        (par (idDiag 0) (rSpider 2 1 Prob.zero)) ≋ rSpider 2 1 Prob.zero := par_empty_left _
    have hc := castDiag_cong (rfl : 2 + 1 = 3) (Nat.zero_add 1) hf
    rw [castDiag_seq rfl (rfl : 1 + 1 = 2) (Nat.zero_add 1), castDiag_comp] at hc
    have hcr : castDiag (rfl : 2 + 1 = 3) (Nat.zero_add 1) (rSpider (2 + 1) (0 + 1) Prob.zero) =
        rSpider 3 1 Prob.zero := by
      have h : ∀ {a b : ℕ} (ha : a = 3) (hb : b = 1),
          castDiag ha hb (rSpider a b Prob.zero) = rSpider 3 1 Prob.zero := by
        intro a b ha hb; subst ha; subst hb; rfl
      exact h _ _
    rw [hcr] at hc
    exact trans (seq_cong (symm hL) (symm hR)) hc
  have h2 : seq (castDiag (by omega : 1 + 2 = 2 + 1) rfl (par wire (rSpider 2 1 Prob.zero)))
      (rSpider 2 1 Prob.zero) ≋ rSpider 3 1 Prob.zero := by
    have hnat := perm_nat_par (rSpider 2 1 Prob.zero) wire
    have hsw_r : seq (swapBlock 2 1)
          (seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero)) ≋
        rSpider 3 1 Prob.zero := by
      calc seq (swapBlock 2 1) (seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero))
          ≋ seq (seq (swapBlock 2 1) (par wire (rSpider 2 1 Prob.zero)))
              (rSpider 2 1 Prob.zero) := symm (seq_assoc _ _ _)
        _ ≋ seq (seq (par (rSpider 2 1 Prob.zero) wire) (swapBlock 1 1))
              (rSpider 2 1 Prob.zero) := seq_cong (symm hnat) (refl _)
        _ ≋ seq (par (rSpider 2 1 Prob.zero) wire)
              (seq (swapBlock 1 1) (rSpider 2 1 Prob.zero)) := seq_assoc _ _ _
        _ ≋ seq (par (rSpider 2 1 Prob.zero) wire) (rSpider 2 1 Prob.zero) :=
            seq_cong (refl _) (trans (seq_cong swapBlock_one_one (refl _)) rSpider_xor_symm)
        _ ≋ rSpider 3 1 Prob.zero := h1
    have h12 : seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero) ≋
        castDiag (by omega : 2 + 1 = 1 + 2) rfl (rSpider 3 1 Prob.zero) := by
      have hmul := seq_cong (refl (swapBlock 1 2)) hsw_r
      have hL' : seq (swapBlock 1 2)
            (seq (swapBlock 2 1) (seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero))) ≋
          seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero) :=
        trans (symm (seq_assoc _ _ _)) (trans (seq_cong (swapBlock_self 1 2) (refl _))
          (seq_id_left _))
      have hR' : seq (swapBlock 1 2) (rSpider 3 1 Prob.zero) ≋
          castDiag (by omega : 2 + 1 = 1 + 2) rfl (rSpider 3 1 Prob.zero) := by
        rw [swapBlock_eq_permDiag]
        have hgen : ∀ (k : ℕ) (hk : k = 3) (τ : Equiv.Perm (Fin k)),
            seq (castDiag rfl hk (permDiag τ)) (rSpider 3 1 Prob.zero) ≋
              castDiag hk.symm rfl (rSpider 3 1 Prob.zero) := by
          intro k hk τ; subst hk; exact rSpider_perm_in Prob.zero τ
        exact hgen (1 + 2) (by omega) (swapBlockPerm 1 2)
      exact trans (symm hL') (trans hmul hR')
    have hc := castDiag_cong (by omega : 1 + 2 = 2 + 1) rfl h12
    rw [castDiag_seq (by omega : 1 + 2 = 2 + 1) rfl rfl, castDiag_comp] at hc
    exact hc
  exact trans h1 (symm h2)

/-- Associativity of single-qubit green copy. -/
theorem gSpider_copy_assoc :
    seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire) ≋
      seq (gSpider 1 2 1)
        (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1))) := by
  have h2 : seq (gSpider 1 2 1)
      (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1))) ≋ gSpider 1 3 1 := by
    have hf := f1 1 1 0 2 1 1
    rw [mul_one] at hf
    have hc := castDiag_cong (Nat.add_zero 1) (by omega : 1 + 2 = 3) hf
    rw [castDiag_seq (Nat.add_zero 1) (by omega : 2 + 0 = 2) (by omega : 1 + 2 = 3),
      castDiag_comp] at hc
    have hcg : castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 3) (gSpider (1 + 0) (1 + 2) 1) =
        gSpider 1 3 1 := by
      have h : ∀ {a b : ℕ} (ha : a = 1) (hb : b = 3),
          castDiag ha hb (gSpider a b 1) = gSpider 1 3 1 := by
        intro a b ha hb; subst ha; subst hb; rfl
      exact h _ _
    rw [hcg] at hc
    have hL' : castDiag (Nat.add_zero 1) (by omega : 2 + 0 = 2) (par (gSpider 1 2 1) (idDiag 0)) ≋
        gSpider 1 2 1 := par_empty_right _
    have hR' : castDiag (by omega : 1 + 1 = 2) (by omega : 1 + 2 = 3)
          (par (idDiag 1) (gSpider 1 2 1)) ≋
        castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1)) :=
      castDiag_cong rfl (by omega : 1 + 2 = 2 + 1) (par_cong idDiag_one (refl _))
    exact trans (seq_cong (symm hL') (symm hR')) hc
  have h1 : seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire) ≋ gSpider 1 3 1 := by
    have hnat := perm_nat_par (gSpider 1 2 1) wire
    have hsw : seq (gSpider 1 2 1)
        (seq (par (gSpider 1 2 1) wire) (swapBlock 2 1)) ≋
        castDiag rfl (by omega : 3 = 1 + 2) (gSpider 1 3 1) := by
      have hc := castDiag_cong rfl (by omega : 3 = 1 + 2) h2
      rw [castDiag_seq rfl rfl (by omega : 3 = 1 + 2), castDiag_comp] at hc
      calc seq (gSpider 1 2 1) (seq (par (gSpider 1 2 1) wire) (swapBlock 2 1))
          ≋ seq (gSpider 1 2 1) (seq (swapBlock 1 1) (par wire (gSpider 1 2 1))) :=
            seq_cong (refl _) hnat
        _ ≋ seq (seq (gSpider 1 2 1) (swapBlock 1 1)) (par wire (gSpider 1 2 1)) :=
            symm (seq_assoc _ _ _)
        _ ≋ seq (gSpider 1 2 1) (par wire (gSpider 1 2 1)) :=
            seq_cong (trans (seq_cong (refl _) swapBlock_one_one) gSpider_copy_symm) (refl _)
        _ ≋ castDiag rfl (by omega : 3 = 1 + 2) (gSpider 1 3 1) := hc
    have hmul := seq_cong hsw (refl (swapBlock 1 2))
    have hL' : seq (seq (gSpider 1 2 1) (seq (par (gSpider 1 2 1) wire) (swapBlock 2 1)))
          (swapBlock 1 2) ≋ seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire) := by
      calc seq (seq (gSpider 1 2 1) (seq (par (gSpider 1 2 1) wire) (swapBlock 2 1)))
              (swapBlock 1 2)
          ≋ seq (gSpider 1 2 1)
              (seq (seq (par (gSpider 1 2 1) wire) (swapBlock 2 1)) (swapBlock 1 2)) :=
            seq_assoc _ _ _
        _ ≋ seq (gSpider 1 2 1)
              (seq (par (gSpider 1 2 1) wire) (seq (swapBlock 2 1) (swapBlock 1 2))) :=
            seq_cong (refl _) (seq_assoc _ _ _)
        _ ≋ seq (gSpider 1 2 1) (seq (par (gSpider 1 2 1) wire) (idDiag 3)) :=
            seq_cong (refl _) (seq_cong (refl _) (swapBlock_self 2 1))
        _ ≋ seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire) :=
            seq_cong (refl _) (seq_id_right _)
    have hR' : seq (castDiag rfl (by omega : 3 = 1 + 2) (gSpider 1 3 1)) (swapBlock 1 2) ≋
        gSpider 1 3 1 := by
      rw [swapBlock_eq_permDiag]
      have hgen : ∀ (k : ℕ) (hk : k = 3) (τ : Equiv.Perm (Fin k)),
          seq (castDiag rfl hk.symm (gSpider 1 3 1)) (castDiag rfl hk (permDiag τ)) ≋
            gSpider 1 3 1 := by
        intro k hk τ; subst hk; exact gSpider_perm_out 1 τ
      exact hgen (1 + 2) (by omega) (swapBlockPerm 1 2)
    exact trans (symm hL') (trans hmul hR')
  exact trans h1 (symm h2)

/-- Pushing a 1-qubit red bit-flip shift through a 1-qubit XOR spider. -/
theorem rSpider_xor_rShift (a b : ZMod 2) :
    seq (par (rSpider 1 1 (Prob.ofBit a)) (rSpider 1 1 (Prob.ofBit b))) (rSpider 2 1 Prob.zero) ≋
      seq (rSpider 2 1 Prob.zero) (rSpider 1 1 (Prob.ofBit (a + b))) := by
  have hL : seq (par (rSpider 1 1 (Prob.ofBit a)) (rSpider 1 1 (Prob.ofBit b)))
      (rSpider 2 1 Prob.zero) ≋ rSpider 2 1 (Prob.ofBit (a + b)) := by
    have hsplit : par (rSpider 1 1 (Prob.ofBit a)) (rSpider 1 1 (Prob.ofBit b)) ≋
        seq (par (rSpider 1 1 (Prob.ofBit a)) (idDiag 1))
          (par (idDiag 1) (rSpider 1 1 (Prob.ofBit b))) :=
      trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _))) (symm (interchange _ _ _ _))
    have hf_r : seq (par (idDiag 1) (rSpider 1 1 (Prob.ofBit b))) (rSpider 2 1 Prob.zero) ≋
        rSpider 2 1 (Prob.ofBit b) := by
      have h1 : seq (par (rSpider 1 1 (Prob.ofBit b)) (idDiag 1)) (rSpider 2 1 Prob.zero) ≋
          rSpider 2 1 (Prob.ofBit b) := by
        have hf := f2 1 0 1 1 (Prob.ofBit b) Prob.zero
        rw [Prob.xor_zero] at hf
        have hc := castDiag_cong (rfl : 1 + 1 = 2) (Nat.zero_add 1) hf
        rw [castDiag_seq rfl (rfl : 1 + 1 = 2) (Nat.zero_add 1), castDiag_comp] at hc
        have hcr : castDiag (rfl : 1 + 1 = 2) (Nat.zero_add 1)
            (rSpider (1 + 1) (0 + 1) (Prob.ofBit b)) = rSpider 2 1 (Prob.ofBit b) := by
          have h : ∀ {n m : ℕ} (hn : n = 2) (hm : m = 1),
              castDiag hn hm (rSpider n m (Prob.ofBit b)) = rSpider 2 1 (Prob.ofBit b) := by
            intro n m hn hm; subst hn; subst hm; rfl
          exact h _ _
        rw [hcr] at hc
        exact trans (seq_cong (refl _) (symm (par_empty_left _))) hc
      have hnat := perm_nat_par (idDiag 1) (rSpider 1 1 (Prob.ofBit b))
      calc seq (par (idDiag 1) (rSpider 1 1 (Prob.ofBit b))) (rSpider 2 1 Prob.zero)
          ≋ seq (par (idDiag 1) (rSpider 1 1 (Prob.ofBit b)))
              (seq swap (rSpider 2 1 Prob.zero)) := seq_cong (refl _) (symm rSpider_xor_symm)
        _ ≋ seq (seq (par (idDiag 1) (rSpider 1 1 (Prob.ofBit b))) (swapBlock 1 1))
              (rSpider 2 1 Prob.zero) :=
            trans (symm (seq_assoc _ _ _))
              (seq_cong (seq_cong (refl _) (symm swapBlock_one_one)) (refl _))
        _ ≋ seq (seq (swapBlock 1 1) (par (rSpider 1 1 (Prob.ofBit b)) (idDiag 1)))
              (rSpider 2 1 Prob.zero) := seq_cong hnat (refl _)
        _ ≋ seq swap (seq (par (rSpider 1 1 (Prob.ofBit b)) (idDiag 1))
              (rSpider 2 1 Prob.zero)) :=
            trans (seq_assoc _ _ _) (seq_cong swapBlock_one_one (refl _))
        _ ≋ seq swap (rSpider 2 1 (Prob.ofBit b)) := seq_cong (refl _) h1
        _ ≋ rSpider 2 1 (Prob.ofBit b) :=
            trans (seq_cong (symm perm_swap) (refl _))
              (rSpider_perm_in (Prob.ofBit b) (Equiv.swap 0 1))
    have hf_l : seq (par (rSpider 1 1 (Prob.ofBit a)) (idDiag 1)) (rSpider 2 1 (Prob.ofBit b)) ≋
        rSpider 2 1 (Prob.ofBit (a + b)) := by
      have hf := f2 1 0 1 1 (Prob.ofBit a) (Prob.ofBit b)
      rw [← Prob.ofBit_add] at hf
      have hc := castDiag_cong (rfl : 1 + 1 = 2) (Nat.zero_add 1) hf
      rw [castDiag_seq rfl (rfl : 1 + 1 = 2) (Nat.zero_add 1), castDiag_comp] at hc
      have hcr : castDiag (rfl : 1 + 1 = 2) (Nat.zero_add 1)
          (rSpider (1 + 1) (0 + 1) (Prob.ofBit (a + b))) = rSpider 2 1 (Prob.ofBit (a + b)) := by
        have h : ∀ {n m : ℕ} (hn : n = 2) (hm : m = 1),
            castDiag hn hm (rSpider n m (Prob.ofBit (a + b))) =
              rSpider 2 1 (Prob.ofBit (a + b)) := by
          intro n m hn hm; subst hn; subst hm; rfl
        exact h _ _
      rw [hcr] at hc
      exact trans (seq_cong (refl _) (symm (par_empty_left _))) hc
    calc seq (par (rSpider 1 1 (Prob.ofBit a)) (rSpider 1 1 (Prob.ofBit b)))
            (rSpider 2 1 Prob.zero)
        ≋ seq (seq (par (rSpider 1 1 (Prob.ofBit a)) (idDiag 1))
              (par (idDiag 1) (rSpider 1 1 (Prob.ofBit b)))) (rSpider 2 1 Prob.zero) :=
          seq_cong hsplit (refl _)
      _ ≋ seq (par (rSpider 1 1 (Prob.ofBit a)) (idDiag 1))
            (seq (par (idDiag 1) (rSpider 1 1 (Prob.ofBit b))) (rSpider 2 1 Prob.zero)) :=
          seq_assoc _ _ _
      _ ≋ seq (par (rSpider 1 1 (Prob.ofBit a)) (idDiag 1)) (rSpider 2 1 (Prob.ofBit b)) :=
          seq_cong (refl _) hf_r
      _ ≋ rSpider 2 1 (Prob.ofBit (a + b)) := hf_l
  have hR : seq (rSpider 2 1 Prob.zero) (rSpider 1 1 (Prob.ofBit (a + b))) ≋
      rSpider 2 1 (Prob.ofBit (a + b)) := by
    have hf := f2 2 0 0 1 Prob.zero (Prob.ofBit (a + b))
    rw [Prob.xor_comm, Prob.xor_zero] at hf
    exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) hf
  exact trans hL (symm hR)

/-! ### `midSwapBlock` naturality, involution, and `pairLastPerm` bridges -/

/-- Naturality of `midSwapBlock`: sliding four parallel diagrams past a middle-block swap. -/
theorem midSwapBlock_nat {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (A : DecZX a₁ a₂) (B : DecZX b₁ b₂) (C : DecZX c₁ c₂) (D : DecZX d₁ d₂) :
    seq (par (par A B) (par C D)) (midSwapBlock a₂ b₂ c₂ d₂) ≋
      seq (midSwapBlock a₁ b₁ c₁ d₁) (par (par A C) (par B D)) := by
  have hreassoc : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : ℕ}
      (X : DecZX x₁ x₂) (Y : DecZX y₁ y₂) (Z : DecZX z₁ z₂) (W : DecZX w₁ w₂),
      par (par X Y) (par Z W) ≋
        castDiag (by omega : x₁ + ((y₁ + z₁) + w₁) = (x₁ + y₁) + (z₁ + w₁))
          (by omega : x₂ + ((y₂ + z₂) + w₂) = (x₂ + y₂) + (z₂ + w₂))
          (par X (par (par Y Z) W)) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ X Y Z W
    have h1 := par_assoc X Y (par Z W)
    have h2 := par_cong (refl X) (symm (par_assoc Y Z W))
    have h3 : par X (castDiag (Nat.add_assoc y₁ z₁ w₁) (Nat.add_assoc y₂ z₂ w₂) (par (par Y Z) W)) =
        castDiag (by omega : x₁ + ((y₁ + z₁) + w₁) = x₁ + (y₁ + (z₁ + w₁)))
          (by omega : x₂ + ((y₂ + z₂) + w₂) = x₂ + (y₂ + (z₂ + w₂)))
          (par X (par (par Y Z) W)) := by
      have h := castDiag_par (rfl : x₁ = x₁) (rfl : x₂ = x₂)
        (Nat.add_assoc y₁ z₁ w₁) (Nat.add_assoc y₂ z₂ w₂) X (par (par Y Z) W)
      exact h.symm
    rw [h3] at h2
    have h4 := castDiag_cong (Nat.add_assoc x₁ y₁ (z₁ + w₁)).symm
      (Nat.add_assoc x₂ y₂ (z₂ + w₂)).symm (trans h1 h2)
    rw [castDiag_comp, castDiag_comp] at h4
    exact h4
  have hinner :
      seq (par A (par (par B C) D)) (par (idDiag a₂) (par (swapBlock b₂ c₂) (idDiag d₂))) ≋
      seq (par (idDiag a₁) (par (swapBlock b₁ c₁) (idDiag d₁))) (par A (par (par C B) D)) := by
    have hL : seq (par A (par (par B C) D))
          (par (idDiag a₂) (par (swapBlock b₂ c₂) (idDiag d₂))) ≋
        par A (par (seq (par B C) (swapBlock b₂ c₂)) D) :=
      trans (interchange _ _ _ _)
        (par_cong (seq_id_right A)
          (trans (interchange _ _ _ _) (par_cong (refl _) (seq_id_right D))))
    have hR : seq (par (idDiag a₁) (par (swapBlock b₁ c₁) (idDiag d₁)))
          (par A (par (par C B) D)) ≋
        par A (par (seq (swapBlock b₁ c₁) (par C B)) D) :=
      trans (interchange _ _ _ _)
        (par_cong (seq_id_left A)
          (trans (interchange _ _ _ _) (par_cong (refl _) (seq_id_left D))))
    exact trans hL (trans (par_cong (refl A) (par_cong (perm_nat_par B C) (refl D))) (symm hR))
  have hc := castDiag_cong
    (by omega : a₁ + ((b₁ + c₁) + d₁) = (a₁ + b₁) + (c₁ + d₁))
    (by omega : a₂ + ((c₂ + b₂) + d₂) = (a₂ + c₂) + (b₂ + d₂)) hinner
  rw [castDiag_seq (by omega) (by omega : a₂ + ((b₂ + c₂) + d₂) = (a₂ + b₂) + (c₂ + d₂)) (by omega),
    castDiag_seq (by omega) (by omega : a₁ + ((c₁ + b₁) + d₁) = (a₁ + c₁) + (b₁ + d₁)) (by omega)]
    at hc
  calc seq (par (par A B) (par C D)) (midSwapBlock a₂ b₂ c₂ d₂)
      ≋ seq (castDiag (by omega) (by omega) (par A (par (par B C) D)))
          (midSwapBlock a₂ b₂ c₂ d₂) := seq_cong (hreassoc A B C D) (refl _)
    _ ≋ seq (midSwapBlock a₁ b₁ c₁ d₁)
          (castDiag (by omega) (by omega) (par A (par (par C B) D))) := hc
    _ ≋ seq (midSwapBlock a₁ b₁ c₁ d₁) (par (par A C) (par B D)) :=
        seq_cong (refl _) (symm (hreassoc A C B D))

/-- `midSwapBlock` is self-inverse. -/
theorem midSwapBlock_self (a b c d : ℕ) :
    seq (midSwapBlock a b c d) (midSwapBlock a c b d) ≋ idDiag ((a + b) + (c + d)) := by
  have hinner :
      seq (par (idDiag a) (par (swapBlock b c) (idDiag d)))
        (par (idDiag a) (par (swapBlock c b) (idDiag d))) ≋
      idDiag (a + ((b + c) + d)) := by
    calc seq (par (idDiag a) (par (swapBlock b c) (idDiag d)))
            (par (idDiag a) (par (swapBlock c b) (idDiag d)))
        ≋ par (seq (idDiag a) (idDiag a))
            (seq (par (swapBlock b c) (idDiag d)) (par (swapBlock c b) (idDiag d))) :=
          interchange _ _ _ _
      _ ≋ par (idDiag a)
            (par (seq (swapBlock b c) (swapBlock c b)) (seq (idDiag d) (idDiag d))) :=
          par_cong (seq_id_left _) (interchange _ _ _ _)
      _ ≋ par (idDiag a) (par (idDiag (b + c)) (idDiag d)) :=
          par_cong (refl _) (par_cong (swapBlock_self b c) (seq_id_left _))
      _ ≋ par (idDiag a) (idDiag ((b + c) + d)) := par_cong (refl _) (idDiag_add (b + c) d)
      _ ≋ idDiag (a + ((b + c) + d)) := idDiag_add a ((b + c) + d)
  have hc := castDiag_cong
    (by omega : a + ((b + c) + d) = (a + b) + (c + d))
    (by omega : a + ((b + c) + d) = (a + b) + (c + d)) hinner
  rw [castDiag_seq (by omega) (by omega : a + ((c + b) + d) = (a + c) + (b + d)) (by omega)] at hc
  have hid : castDiag (by omega : a + ((b + c) + d) = (a + b) + (c + d))
      (by omega : a + ((b + c) + d) = (a + b) + (c + d)) (idDiag (a + ((b + c) + d))) =
      idDiag ((a + b) + (c + d)) :=
    castDiag_idDiag (a := a + ((b + c) + d)) (d := (a + b) + (c + d))
      (by omega) (by omega) (by omega)
  rw [hid] at hc; exact hc

/-- `midSwapBlock a 0 c d` is a pure dimension cast of `idDiag`. -/
theorem midSwapBlock_zero_b (a c d : ℕ) :
    midSwapBlock a 0 c d ≋
      castDiag rfl (by omega : (a + 0) + (c + d) = (a + c) + (0 + d))
        (idDiag ((a + 0) + (c + d))) := by
  have h1 : par (idDiag a) (par (swapBlock 0 c) (idDiag d)) ≋
      castDiag (by omega : a + (c + d) = a + ((0 + c) + d))
        (by omega : a + (c + d) = a + ((c + 0) + d)) (idDiag (a + (c + d))) := by
    have hsw := swapBlock_zero_left c
    have hpar : par (idDiag a) (par (castDiag (Nat.zero_add c).symm (Nat.add_zero c).symm
          (idDiag c)) (idDiag d)) =
        castDiag (by omega : a + (c + d) = a + ((0 + c) + d))
          (by omega : a + (c + d) = a + ((c + 0) + d))
          (par (idDiag a) (par (idDiag c) (idDiag d))) := by
      have ha := castDiag_par (Nat.zero_add c).symm (Nat.add_zero c).symm (rfl : d = d)
        (rfl : d = d) (idDiag c) (idDiag d)
      simp only [castDiag_rfl] at ha
      have hb := castDiag_par (rfl : a = a) (rfl : a = a)
        (congrArg₂ (· + ·) (Nat.zero_add c).symm (rfl : d = d))
        (congrArg₂ (· + ·) (Nat.add_zero c).symm (rfl : d = d))
        (idDiag a) (par (idDiag c) (idDiag d))
      simp only [castDiag_rfl] at hb
      rw [ha] at hb; exact hb.symm
    have hstep := par_cong (refl (idDiag a)) (par_cong hsw (refl (idDiag d)))
    rw [hpar] at hstep
    exact trans hstep (castDiag_cong _ _
      (trans (par_cong (refl _) (idDiag_add c d)) (idDiag_add a (c + d))))
  have hc := castDiag_cong (by omega : a + ((0 + c) + d) = (a + 0) + (c + d))
    (by omega : a + ((c + 0) + d) = (a + c) + (0 + d)) h1
  rw [castDiag_comp] at hc
  have hid : castDiag (by omega : a + (c + d) = (a + 0) + (c + d))
      (by omega : a + (c + d) = (a + c) + (0 + d)) (idDiag (a + (c + d))) =
      castDiag rfl (by omega : (a + 0) + (c + d) = (a + c) + (0 + d))
        (idDiag ((a + 0) + (c + d))) :=
    castDiag_idDiag (a := a + (c + d)) (d := (a + 0) + (c + d)) (by omega) (by omega) (by omega)
  rw [hid] at hc; exact hc

/-- `midSwapBlock a b 0 d` is a pure dimension cast of `idDiag`. -/
theorem midSwapBlock_zero_c (a b d : ℕ) :
    midSwapBlock a b 0 d ≋
      castDiag rfl (by omega : (a + b) + (0 + d) = (a + 0) + (b + d))
        (idDiag ((a + b) + (0 + d))) := by
  have h1 : par (idDiag a) (par (swapBlock b 0) (idDiag d)) ≋
      castDiag (by omega : a + (b + d) = a + ((b + 0) + d))
        (by omega : a + (b + d) = a + ((0 + b) + d)) (idDiag (a + (b + d))) := by
    have hsw := swapBlock_zero_right b
    have hpar : par (idDiag a) (par (castDiag (Nat.add_zero b).symm (Nat.zero_add b).symm
          (idDiag b)) (idDiag d)) =
        castDiag (by omega : a + (b + d) = a + ((b + 0) + d))
          (by omega : a + (b + d) = a + ((0 + b) + d))
          (par (idDiag a) (par (idDiag b) (idDiag d))) := by
      have ha := castDiag_par (Nat.add_zero b).symm (Nat.zero_add b).symm (rfl : d = d)
        (rfl : d = d) (idDiag b) (idDiag d)
      simp only [castDiag_rfl] at ha
      have hb := castDiag_par (rfl : a = a) (rfl : a = a)
        (congrArg₂ (· + ·) (Nat.add_zero b).symm (rfl : d = d))
        (congrArg₂ (· + ·) (Nat.zero_add b).symm (rfl : d = d))
        (idDiag a) (par (idDiag b) (idDiag d))
      simp only [castDiag_rfl] at hb
      rw [ha] at hb; exact hb.symm
    have hstep := par_cong (refl (idDiag a)) (par_cong hsw (refl (idDiag d)))
    rw [hpar] at hstep
    exact trans hstep (castDiag_cong _ _
      (trans (par_cong (refl _) (idDiag_add b d)) (idDiag_add a (b + d))))
  have hc := castDiag_cong (by omega : a + ((b + 0) + d) = (a + b) + (0 + d))
    (by omega : a + ((0 + b) + d) = (a + 0) + (b + d)) h1
  rw [castDiag_comp] at hc
  have hid : castDiag (by omega : a + (b + d) = (a + b) + (0 + d))
      (by omega : a + (b + d) = (a + 0) + (b + d)) (idDiag (a + (b + d))) =
      castDiag rfl (by omega : (a + b) + (0 + d) = (a + 0) + (b + d))
        (idDiag ((a + b) + (0 + d))) :=
    castDiag_idDiag (a := a + (b + d)) (d := (a + b) + (0 + d)) (by omega) (by omega) (by omega)
  rw [hid] at hc; exact hc

theorem midSwapBlock_eq_permDiag (a b c d : ℕ) :
    midSwapBlock a b c d ≋
      castDiag rfl (by omega : (a + b) + (c + d) = (a + c) + (b + d))
        (permDiag (midSwapPerm a b c d)) := by
  unfold midSwapBlock
  have h1 : par (idDiag a) (par (swapBlock b c) (idDiag d)) ≋
      castDiag rfl (by omega : a + ((b + c) + d) = a + ((c + b) + d))
        (permDiag (sumPerm (1 : Equiv.Perm (Fin a))
          (sumPerm (swapBlockPerm b c) (1 : Equiv.Perm (Fin d))))) := by
    have hsw : par (swapBlock b c) (idDiag d) ≋
        castDiag rfl (by omega : (b + c) + d = (c + b) + d)
          (permDiag (sumPerm (swapBlockPerm b c) (1 : Equiv.Perm (Fin d)))) :=
      trans (par_cong (refl _) (symm (perm_id d))) (permDiag_par_cast (Nat.add_comm b c) rfl _ _)
    exact trans (par_cong (symm (perm_id a)) hsw)
      (permDiag_par_cast rfl (by omega : (b + c) + d = (c + b) + d) _ _)
  have hc := castDiag_cong (by omega : a + ((b + c) + d) = (a + b) + (c + d))
    (by omega : a + ((c + b) + d) = (a + c) + (b + d)) h1
  rw [castDiag_comp] at hc
  have hpeq : castDiag (by omega : a + ((b + c) + d) = (a + b) + (c + d))
      (by omega : a + ((b + c) + d) = (a + c) + (b + d))
      (permDiag (sumPerm (1 : Equiv.Perm (Fin a))
        (sumPerm (swapBlockPerm b c) (1 : Equiv.Perm (Fin d))))) =
      castDiag rfl (by omega : (a + b) + (c + d) = (a + c) + (b + d))
        (permDiag (midSwapPerm a b c d)) := by
    have h2 : castDiag (by omega : a + ((b + c) + d) = (a + b) + (c + d))
        (by omega : a + ((b + c) + d) = (a + c) + (b + d))
        (permDiag (sumPerm (1 : Equiv.Perm (Fin a))
          (sumPerm (swapBlockPerm b c) (1 : Equiv.Perm (Fin d))))) =
        castDiag rfl (by omega : (a + b) + (c + d) = (a + c) + (b + d))
          (castDiag (by omega : a + ((b + c) + d) = (a + b) + (c + d))
            (by omega : a + ((b + c) + d) = (a + b) + (c + d))
            (permDiag (sumPerm (1 : Equiv.Perm (Fin a))
              (sumPerm (swapBlockPerm b c) (1 : Equiv.Perm (Fin d)))))) := by rw [castDiag_comp]
    rw [h2, castDiag_permDiag_eq]; rfl
  rw [hpeq] at hc; exact hc

/-- `pairLastPerm n` as a `midSwapBlock n 1 n 1`. -/
theorem pairLastPerm_eq_midSwapBlock (n : ℕ) :
    castDiag rfl (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) (permDiag (pairLastPerm n)) ≋
      midSwapBlock n 1 n 1 := by
  have hperm : pairLastPerm n = midSwapPerm n 1 n 1 := by
    ext i; rw [pairLastPerm_apply, midSwapPerm_apply]
    split_ifs <;> omega
  rw [hperm]; exact symm (midSwapBlock_eq_permDiag n 1 n 1)

/-- `(pairLastPerm n).symm` as `midSwapBlock n n 1 1`. -/
theorem pairLastPerm_symm_eq_midSwapBlock (n : ℕ) :
    castDiag (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl
        (permDiag (pairLastPerm n).symm) ≋
      midSwapBlock n n 1 1 := by
  have hL : seq (castDiag rfl (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1))
        (permDiag (pairLastPerm n)))
      (castDiag (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl
        (permDiag (pairLastPerm n).symm)) ≋ idDiag ((n + 1) + (n + 1)) := by
    rw [← castDiag_seq rfl (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl]
    exact permDiag_inv_right (pairLastPerm n)
  have h1 : seq (midSwapBlock n 1 n 1)
      (castDiag (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl
        (permDiag (pairLastPerm n).symm)) ≋ idDiag ((n + 1) + (n + 1)) :=
    trans (seq_cong (symm (pairLastPerm_eq_midSwapBlock n)) (refl _)) hL
  calc castDiag (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl
          (permDiag (pairLastPerm n).symm)
      ≋ seq (idDiag ((n + n) + (1 + 1)))
          (castDiag (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl
            (permDiag (pairLastPerm n).symm)) := symm (seq_id_left _)
    _ ≋ seq (seq (midSwapBlock n n 1 1) (midSwapBlock n 1 n 1))
          (castDiag (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl
            (permDiag (pairLastPerm n).symm)) :=
        seq_cong (symm (midSwapBlock_self n n 1 1)) (refl _)
    _ ≋ seq (midSwapBlock n n 1 1)
          (seq (midSwapBlock n 1 n 1)
            (castDiag (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1)) rfl
              (permDiag (pairLastPerm n).symm))) := seq_assoc _ _ _
    _ ≋ seq (midSwapBlock n n 1 1) (idDiag ((n + 1) + (n + 1))) := seq_cong (refl _) h1
    _ ≋ midSwapBlock n n 1 1 := seq_id_right _

theorem gCopy_succ_eq (n : ℕ) :
    gCopy (n + 1) ≋ seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1) :=
  seq_cong (refl _) (pairLastPerm_symm_eq_midSwapBlock n)

theorem rXor_succ_eq (n : ℕ) :
    rXor (n + 1) ≋ seq (midSwapBlock n 1 n 1) (par (rXor n) (rSpider 2 1 Prob.zero)) :=
  seq_cong (pairLastPerm_eq_midSwapBlock n) (refl _)

/-- Four-input red XOR interchange: `((a + b) + (c + d)) ≋ ((a + c) + (b + d))`. -/
theorem rSpider_xor_four_interchange :
    seq (midSwapBlock 1 1 1 1)
      (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero)) ≋
    seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero) := by
  have h1 : seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero) ≋
      rSpider 4 1 Prob.zero := by
    have hsplit : par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero) ≋
        seq (par (rSpider 2 1 Prob.zero) (idDiag 2)) (par wire (rSpider 2 1 Prob.zero)) :=
      trans (par_cong (symm (seq_wire_right _)) (symm (seq_id_left _))) (symm (interchange _ _ _ _))
    have hf1 : seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero) ≋
        castDiag (by omega : 2 + 1 = 1 + 2) rfl (rSpider 3 1 Prob.zero) := by
      have ha := symm rSpider_xor_assoc
      have h3 : seq (par (rSpider 2 1 Prob.zero) wire) (rSpider 2 1 Prob.zero) ≋
          rSpider 3 1 Prob.zero := by
        have hf := f2 2 0 1 1 Prob.zero Prob.zero
        rw [Prob.xor_zero] at hf
        have hc := castDiag_cong (rfl : 2 + 1 = 3) (Nat.zero_add 1) hf
        rw [castDiag_seq rfl (rfl : 1 + 1 = 2) (Nat.zero_add 1), castDiag_comp] at hc
        have hcr : castDiag (rfl : 2 + 1 = 3) (Nat.zero_add 1)
            (rSpider (2 + 1) (0 + 1) Prob.zero) = rSpider 3 1 Prob.zero := by
          have h : ∀ {a b : ℕ} (ha : a = 3) (hb : b = 1),
              castDiag ha hb (rSpider a b Prob.zero) = rSpider 3 1 Prob.zero := by
            intro a b ha hb; subst ha; subst hb; rfl
          exact h _ _
        rw [hcr] at hc
        exact trans (seq_cong (par_cong (refl _) (symm idDiag_one)) (symm (par_empty_left _))) hc
      have h3' := castDiag_cong (by omega : 2 + 1 = 1 + 2) rfl (trans ha h3)
      rw [castDiag_seq (by omega : 2 + 1 = 1 + 2) rfl rfl, castDiag_comp] at h3'
      exact h3'
    have hf2 : seq (par (rSpider 2 1 Prob.zero) (idDiag 2))
          (castDiag (by omega : 2 + 1 = 1 + 2) rfl (rSpider 3 1 Prob.zero)) ≋
        rSpider 4 1 Prob.zero := by
      have hf := f2 2 0 2 1 Prob.zero Prob.zero
      rw [Prob.xor_zero] at hf
      have hc := castDiag_cong (rfl : 2 + 2 = 4) (Nat.zero_add 1) hf
      rw [castDiag_seq rfl (by omega : 1 + 2 = 1 + 2) (Nat.zero_add 1), castDiag_comp] at hc
      have hcr : castDiag (rfl : 2 + 2 = 4) (Nat.zero_add 1)
          (rSpider (2 + 2) (0 + 1) Prob.zero) = rSpider 4 1 Prob.zero := by
        have h : ∀ {a b : ℕ} (ha : a = 4) (hb : b = 1),
            castDiag ha hb (rSpider a b Prob.zero) = rSpider 4 1 Prob.zero := by
          intro a b ha hb; subst ha; subst hb; rfl
        exact h _ _
      rw [hcr] at hc
      have hR : castDiag (by omega : 0 + (1 + 2) = 1 + 2) (Nat.zero_add 1)
          (par (idDiag 0) (rSpider (1 + 2) 1 Prob.zero)) ≋
          castDiag (by omega : 2 + 1 = 1 + 2) rfl (rSpider 3 1 Prob.zero) := by
        have hp := par_empty_left (rSpider (1 + 2) 1 Prob.zero)
        have hEq : rSpider (1 + 2) 1 Prob.zero =
            castDiag (by omega : 2 + 1 = 1 + 2) rfl (rSpider 3 1 Prob.zero) := by
          have h : ∀ {a : ℕ} (ha : 3 = a),
              rSpider a 1 Prob.zero = castDiag ha rfl (rSpider 3 1 Prob.zero) := by
            intro a ha; subst ha; rfl
          exact h (by omega)
        rw [← hEq]; exact hp
      exact trans (seq_cong (refl _) (symm hR)) hc
    exact trans (seq_cong hsplit (refl _)) (trans (seq_assoc _ _ _)
      (trans (seq_cong (refl _) hf1) hf2))
  have hms_perm : midSwapBlock 1 1 1 1 ≋ permDiag (Equiv.swap (1 : Fin 4) 2) := by
    have h1 := midSwapBlock_eq_permDiag 1 1 1 1
    have hp : midSwapPerm 1 1 1 1 = Equiv.swap (1 : Fin 4) 2 := by
      ext i; rw [midSwapPerm_apply]; fin_cases i <;> decide
    rw [hp] at h1; exact h1
  calc seq (midSwapBlock 1 1 1 1)
          (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero))
      ≋ seq (permDiag (Equiv.swap (1 : Fin 4) 2)) (rSpider 4 1 Prob.zero) :=
        seq_cong hms_perm h1
    _ ≋ rSpider 4 1 Prob.zero := rSpider_perm_in Prob.zero _
    _ ≋ seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero) :=
        symm h1

/-- Four-output green copy middle swap:
`gSpider 1 2 1 ; (copy ⊗ copy) ; midSwap ≋ gSpider 1 2 1 ; (copy ⊗ copy)`. -/
theorem gSpider_copy_four_interchange :
    seq (gSpider 1 2 1) (seq (par (gSpider 1 2 1) (gSpider 1 2 1)) (midSwapBlock 1 1 1 1)) ≋
      seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1)) := by
  have h4 : seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1)) ≋ gSpider 1 4 1 := by
    have hsplit : par (gSpider 1 2 1) (gSpider 1 2 1) ≋
        seq (par (gSpider 1 2 1) wire) (par (idDiag 2) (gSpider 1 2 1)) :=
      trans (par_cong (symm (seq_id_right _)) (symm (seq_wire_left _)))
        (symm (interchange _ _ _ _))
    have h3 : seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire) ≋ gSpider 1 3 1 := by
      have ha := gSpider_copy_assoc
      have hr : seq (gSpider 1 2 1)
          (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1))) ≋ gSpider 1 3 1 := by
        have hf := f1 1 1 0 2 1 1; rw [mul_one] at hf
        have hc := castDiag_cong (Nat.add_zero 1) (by omega : 1 + 2 = 3) hf
        rw [castDiag_seq (Nat.add_zero 1) (by omega : 2 + 0 = 2) (by omega : 1 + 2 = 3),
          castDiag_comp] at hc
        have hcg : castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 3) (gSpider (1 + 0) (1 + 2) 1) =
            gSpider 1 3 1 := by
          have h : ∀ {a b : ℕ} (ha : a = 1) (hb : b = 3),
              castDiag ha hb (gSpider a b 1) = gSpider 1 3 1 := by
            intro a b ha hb; subst ha; subst hb; rfl
          exact h _ _
        rw [hcg] at hc
        exact trans (seq_cong (symm (par_empty_right _))
          (symm (castDiag_cong rfl (by omega : 1 + 2 = 2 + 1) (par_cong idDiag_one (refl _))))) hc
      exact trans ha hr
    have hf4 : seq (gSpider 1 3 1) (par (idDiag 2) (gSpider 1 2 1)) ≋ gSpider 1 4 1 := by
      have hf := f1 1 2 0 2 1 1; rw [mul_one] at hf
      have hc := castDiag_cong (Nat.add_zero 1) (rfl : 2 + 2 = 4) hf
      rw [castDiag_seq (Nat.add_zero 1) (by omega : 3 + 0 = 3) rfl, castDiag_comp] at hc
      have hcg : castDiag (Nat.add_zero 1) (rfl : 2 + 2 = 4) (gSpider (1 + 0) (2 + 2) 1) =
          gSpider 1 4 1 := by
        have h : ∀ {a b : ℕ} (ha : a = 1) (hb : b = 4),
            castDiag ha hb (gSpider a b 1) = gSpider 1 4 1 := by
          intro a b ha hb; subst ha; subst hb; rfl
        exact h _ _
      rw [hcg] at hc
      exact trans (seq_cong (symm (par_empty_right _)) (refl _)) hc
    exact trans (seq_cong (refl _) hsplit) (trans (symm (seq_assoc _ _ _))
      (trans (seq_cong h3 (refl _)) hf4))
  have hms : midSwapBlock 1 1 1 1 ≋ permDiag (Equiv.swap (1 : Fin 4) 2) := by
    have h1 := midSwapBlock_eq_permDiag 1 1 1 1
    have hp : midSwapPerm 1 1 1 1 = Equiv.swap (1 : Fin 4) 2 := by
      ext i; rw [midSwapPerm_apply]; fin_cases i <;> decide
    rw [hp] at h1; exact h1
  calc seq (gSpider 1 2 1) (seq (par (gSpider 1 2 1) (gSpider 1 2 1)) (midSwapBlock 1 1 1 1))
      ≋ seq (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1))) (midSwapBlock 1 1 1 1) :=
        symm (seq_assoc _ _ _)
    _ ≋ seq (gSpider 1 4 1) (permDiag (Equiv.swap (1 : Fin 4) 2)) := seq_cong h4 hms
    _ ≋ gSpider 1 4 1 := gSpider_perm_out 1 _
    _ ≋ seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1)) := symm h4

/-! ### Scalable spider and shift laws -/

theorem gCopy_gDiscard_right (n : ℕ) :
    seq (gCopy n) (castDiag rfl (by omega : n + 0 = n) (par (idDiag n) (gDiscard n))) ≋
      idDiag n := by
  induction n with
  | zero => exact trans (seq_id_left _) (par_empty_left empty)
  | succ n ih =>
    have hpar_eq :
        castDiag rfl (by omega : (n + 1) + 0 = n + 1) (par (idDiag (n + 1)) (gDiscard (n + 1))) ≋
        castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1)
          (par (par (idDiag n) (idDiag 1)) (par (gDiscard n) (gSpider 1 0 1))) := by
      have h1 : par (idDiag (n + 1)) (gDiscard (n + 1)) ≋
          par (par (idDiag n) (idDiag 1))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1))) :=
        par_cong (symm (idDiag_add n 1)) (refl _)
      have hcast : par (par (idDiag n) (idDiag 1))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1))) =
          castDiag rfl (by omega : (n + 1) + (0 + 0) = (n + 1) + 0)
            (par (par (idDiag n) (idDiag 1)) (par (gDiscard n) (gSpider 1 0 1))) := by
        have h := castDiag_par (rfl : n + 1 = n + 1) (rfl : n + 1 = n + 1)
          (rfl : n + 1 = n + 1) (by omega : 0 + 0 = 0)
          (par (idDiag n) (idDiag 1)) (par (gDiscard n) (gSpider 1 0 1))
        exact h.symm
      rw [hcast] at h1
      have hc := castDiag_cong rfl (by omega : (n + 1) + 0 = n + 1) h1
      rw [castDiag_comp] at hc; exact hc
    have hsw : seq (midSwapBlock n n 1 1)
          (par (par (idDiag n) (idDiag 1)) (par (gDiscard n) (gSpider 1 0 1))) ≋
        seq (par (par (idDiag n) (gDiscard n)) (par (idDiag 1) (gSpider 1 0 1)))
          (midSwapBlock n 0 1 0) :=
      symm (midSwapBlock_nat (idDiag n) (gDiscard n) (idDiag 1) (gSpider 1 0 1))
    have hstep :
        seq (par (gCopy n) (gSpider 1 2 1))
          (par (par (idDiag n) (gDiscard n)) (par (idDiag 1) (gSpider 1 0 1))) ≋
        castDiag rfl (by omega : n + 1 = (n + 0) + (1 + 0)) (idDiag (n + 1)) := by
      have hleft : seq (gCopy n) (par (idDiag n) (gDiscard n)) ≋
          castDiag rfl (by omega : n = n + 0) (idDiag n) := by
        have hc := castDiag_cong rfl (by omega : n = n + 0) ih
        rw [castDiag_seq rfl rfl (by omega : n = n + 0), castDiag_comp] at hc
        exact hc
      have hright : seq (gSpider 1 2 1) (par (idDiag 1) (gSpider 1 0 1)) ≋
          castDiag rfl (by omega : 1 = 1 + 0) (idDiag 1) := by
        have h1 : seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) (gSpider 1 0 1))) ≋ idDiag 1 :=
          trans (seq_cong (refl _) (castDiag_cong rfl _ (par_cong idDiag_one (refl _))))
            (trans gSpider_copy_erase_right (symm idDiag_one))
        have hc := castDiag_cong rfl (by omega : 1 = 1 + 0) h1
        rw [castDiag_seq rfl rfl (by omega : 1 = 1 + 0), castDiag_comp] at hc
        exact hc
      have hpar_c : par (castDiag rfl (by omega : n = n + 0) (idDiag n))
            (castDiag rfl (by omega : 1 = 1 + 0) (idDiag 1)) =
          castDiag rfl (by omega : n + 1 = (n + 0) + (1 + 0)) (par (idDiag n) (idDiag 1)) :=
        (castDiag_par rfl (by omega : n = n + 0) rfl (by omega : 1 = 1 + 0)
          (idDiag n) (idDiag 1)).symm
      calc seq (par (gCopy n) (gSpider 1 2 1))
              (par (par (idDiag n) (gDiscard n)) (par (idDiag 1) (gSpider 1 0 1)))
          ≋ par (seq (gCopy n) (par (idDiag n) (gDiscard n)))
              (seq (gSpider 1 2 1) (par (idDiag 1) (gSpider 1 0 1))) := interchange _ _ _ _
        _ ≋ par (castDiag rfl (by omega : n = n + 0) (idDiag n))
              (castDiag rfl (by omega : 1 = 1 + 0) (idDiag 1)) := par_cong hleft hright
        _ = castDiag rfl (by omega : n + 1 = (n + 0) + (1 + 0)) (par (idDiag n) (idDiag 1)) :=
            hpar_c
        _ ≋ castDiag rfl (by omega : n + 1 = (n + 0) + (1 + 0)) (idDiag (n + 1)) :=
            castDiag_cong rfl _ (idDiag_add n 1)
    have hfin : seq (castDiag rfl (by omega : n + 1 = (n + 0) + (1 + 0)) (idDiag (n + 1)))
          (castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1) (midSwapBlock n 0 1 0)) ≋
        idDiag (n + 1) := by
      have hms := castDiag_cong rfl (by omega : (n + 1) + (0 + 0) = n + 1)
        (midSwapBlock_zero_b n 1 0)
      rw [castDiag_comp] at hms
      have hid := castDiag_idDiag (a := (n + 0) + (1 + 0)) (d := n + 1)
        (rfl : (n + 0) + (1 + 0) = (n + 0) + (1 + 0))
        (by omega : (n + 0) + (1 + 0) = n + 1) (by omega : n + 1 = (n + 0) + (1 + 0))
      rw [hid] at hms
      have hseq := seq_cong (refl (castDiag rfl (by omega : n + 1 = (n + 0) + (1 + 0))
        (idDiag (n + 1)))) hms
      rw [← castDiag_seq rfl (by omega : n + 1 = (n + 0) + (1 + 0)) rfl] at hseq
      exact trans hseq (seq_id_left (idDiag (n + 1)))
    have hsw_c := castDiag_cong rfl (by omega : (n + 1) + (0 + 0) = n + 1) hsw
    rw [castDiag_seq rfl rfl (by omega : (n + 1) + (0 + 0) = n + 1),
      castDiag_seq rfl rfl (by omega : (n + 1) + (0 + 0) = n + 1)] at hsw_c
    calc seq (gCopy (n + 1))
            (castDiag rfl (by omega : (n + 1) + 0 = n + 1)
              (par (idDiag (n + 1)) (gDiscard (n + 1))))
        ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
            (castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1)
              (par (par (idDiag n) (idDiag 1)) (par (gDiscard n) (gSpider 1 0 1)))) :=
          seq_cong (gCopy_succ_eq n) hpar_eq
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (midSwapBlock n n 1 1)
              (castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1)
                (par (par (idDiag n) (idDiag 1)) (par (gDiscard n) (gSpider 1 0 1))))) :=
          seq_assoc _ _ _
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (par (par (idDiag n) (gDiscard n)) (par (idDiag 1) (gSpider 1 0 1)))
              (castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1) (midSwapBlock n 0 1 0))) :=
          seq_cong (refl _) hsw_c
      _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
              (par (par (idDiag n) (gDiscard n)) (par (idDiag 1) (gSpider 1 0 1))))
            (castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1) (midSwapBlock n 0 1 0)) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (castDiag rfl (by omega : n + 1 = (n + 0) + (1 + 0)) (idDiag (n + 1)))
            (castDiag rfl (by omega : (n + 1) + (0 + 0) = n + 1) (midSwapBlock n 0 1 0)) :=
          seq_cong hstep (refl _)
      _ ≋ idDiag (n + 1) := hfin

theorem gCopy_gDiscard_left (n : ℕ) :
    seq (gCopy n) (castDiag rfl (by omega : 0 + n = n) (par (gDiscard n) (idDiag n))) ≋
      idDiag n := by
  induction n with
  | zero => exact trans (seq_id_left _) (par_empty_left empty)
  | succ n ih =>
    have hpar_eq :
        castDiag rfl (by omega : 0 + (n + 1) = n + 1) (par (gDiscard (n + 1)) (idDiag (n + 1))) ≋
        castDiag rfl (by omega : (0 + 0) + (n + 1) = n + 1)
          (par (par (gDiscard n) (gSpider 1 0 1)) (par (idDiag n) (idDiag 1))) := by
      have h1 : par (gDiscard (n + 1)) (idDiag (n + 1)) ≋
          par (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1)))
            (par (idDiag n) (idDiag 1)) :=
        par_cong (refl _) (symm (idDiag_add n 1))
      have hcast : par (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1)))
            (par (idDiag n) (idDiag 1)) =
          castDiag rfl (by omega : (0 + 0) + (n + 1) = 0 + (n + 1))
            (par (par (gDiscard n) (gSpider 1 0 1)) (par (idDiag n) (idDiag 1))) := by
        have h := castDiag_par (rfl : n + 1 = n + 1) (by omega : 0 + 0 = 0)
          (rfl : n + 1 = n + 1) (rfl : n + 1 = n + 1)
          (par (gDiscard n) (gSpider 1 0 1)) (par (idDiag n) (idDiag 1))
        exact h.symm
      rw [hcast] at h1
      have hc := castDiag_cong rfl (by omega : 0 + (n + 1) = n + 1) h1
      rw [castDiag_comp] at hc; exact hc
    have hsw : seq (midSwapBlock n n 1 1)
          (par (par (gDiscard n) (gSpider 1 0 1)) (par (idDiag n) (idDiag 1))) ≋
        seq (par (par (gDiscard n) (idDiag n)) (par (gSpider 1 0 1) (idDiag 1)))
          (midSwapBlock 0 n 0 1) :=
      symm (midSwapBlock_nat (gDiscard n) (idDiag n) (gSpider 1 0 1) (idDiag 1))
    have hstep :
        seq (par (gCopy n) (gSpider 1 2 1))
          (par (par (gDiscard n) (idDiag n)) (par (gSpider 1 0 1) (idDiag 1))) ≋
        castDiag rfl (by omega : n + 1 = (0 + n) + (0 + 1)) (idDiag (n + 1)) := by
      have hleft : seq (gCopy n) (par (gDiscard n) (idDiag n)) ≋
          castDiag rfl (by omega : n = 0 + n) (idDiag n) := by
        have hc := castDiag_cong rfl (by omega : n = 0 + n) ih
        rw [castDiag_seq rfl rfl (by omega : n = 0 + n), castDiag_comp] at hc; exact hc
      have hright : seq (gSpider 1 2 1) (par (gSpider 1 0 1) (idDiag 1)) ≋
          castDiag rfl (by omega : 1 = 0 + 1) (idDiag 1) := by
        have h1 : seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) (idDiag 1))) ≋ idDiag 1 :=
          trans (seq_cong (refl _) (castDiag_cong rfl _ (par_cong (refl _) idDiag_one)))
            (trans gSpider_copy_erase_left (symm idDiag_one))
        have hc := castDiag_cong rfl (by omega : 1 = 0 + 1) h1
        rw [castDiag_seq rfl rfl (by omega : 1 = 0 + 1), castDiag_comp] at hc; exact hc
      have hpar_c : par (castDiag rfl (by omega : n = 0 + n) (idDiag n))
            (castDiag rfl (by omega : 1 = 0 + 1) (idDiag 1)) =
          castDiag rfl (by omega : n + 1 = (0 + n) + (0 + 1)) (par (idDiag n) (idDiag 1)) :=
        (castDiag_par rfl (by omega : n = 0 + n) rfl (by omega : 1 = 0 + 1)
          (idDiag n) (idDiag 1)).symm
      calc seq (par (gCopy n) (gSpider 1 2 1))
              (par (par (gDiscard n) (idDiag n)) (par (gSpider 1 0 1) (idDiag 1)))
          ≋ par (seq (gCopy n) (par (gDiscard n) (idDiag n)))
              (seq (gSpider 1 2 1) (par (gSpider 1 0 1) (idDiag 1))) := interchange _ _ _ _
        _ ≋ par (castDiag rfl (by omega : n = 0 + n) (idDiag n))
              (castDiag rfl (by omega : 1 = 0 + 1) (idDiag 1)) := par_cong hleft hright
        _ = castDiag rfl (by omega : n + 1 = (0 + n) + (0 + 1)) (par (idDiag n) (idDiag 1)) :=
            hpar_c
        _ ≋ castDiag rfl (by omega : n + 1 = (0 + n) + (0 + 1)) (idDiag (n + 1)) :=
            castDiag_cong rfl _ (idDiag_add n 1)
    have hfin : seq (castDiag rfl (by omega : n + 1 = (0 + n) + (0 + 1)) (idDiag (n + 1)))
          (castDiag rfl (by omega : (0 + 0) + (n + 1) = n + 1) (midSwapBlock 0 n 0 1)) ≋
        idDiag (n + 1) := by
      have hms := castDiag_cong rfl (by omega : (0 + 0) + (n + 1) = n + 1)
        (midSwapBlock_zero_c 0 n 1)
      rw [castDiag_comp] at hms
      have hid := castDiag_idDiag (a := (0 + n) + (0 + 1)) (d := n + 1)
        (rfl : (0 + n) + (0 + 1) = (0 + n) + (0 + 1))
        (by omega : (0 + n) + (0 + 1) = n + 1) (by omega : n + 1 = (0 + n) + (0 + 1))
      rw [hid] at hms
      have hseq := seq_cong (refl (castDiag rfl (by omega : n + 1 = (0 + n) + (0 + 1))
        (idDiag (n + 1)))) hms
      rw [← castDiag_seq rfl (by omega : n + 1 = (0 + n) + (0 + 1)) rfl] at hseq
      exact trans hseq (seq_id_left (idDiag (n + 1)))
    have hsw_c := castDiag_cong rfl (by omega : (0 + 0) + (n + 1) = n + 1) hsw
    rw [castDiag_seq rfl rfl (by omega : (0 + 0) + (n + 1) = n + 1),
      castDiag_seq rfl rfl (by omega : (0 + 0) + (n + 1) = n + 1)] at hsw_c
    calc seq (gCopy (n + 1))
            (castDiag rfl (by omega : 0 + (n + 1) = n + 1)
              (par (gDiscard (n + 1)) (idDiag (n + 1))))
        ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
            (castDiag rfl (by omega : (0 + 0) + (n + 1) = n + 1)
              (par (par (gDiscard n) (gSpider 1 0 1)) (par (idDiag n) (idDiag 1)))) :=
          seq_cong (gCopy_succ_eq n) hpar_eq
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (midSwapBlock n n 1 1)
              (castDiag rfl (by omega : (0 + 0) + (n + 1) = n + 1)
                (par (par (gDiscard n) (gSpider 1 0 1)) (par (idDiag n) (idDiag 1))))) :=
          seq_assoc _ _ _
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (par (par (gDiscard n) (idDiag n)) (par (gSpider 1 0 1) (idDiag 1)))
              (castDiag rfl (by omega : (0 + 0) + (n + 1) = n + 1) (midSwapBlock 0 n 0 1))) :=
          seq_cong (refl _) hsw_c
      _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
              (par (par (gDiscard n) (idDiag n)) (par (gSpider 1 0 1) (idDiag 1))))
            (castDiag rfl (by omega : (0 + 0) + (n + 1) = n + 1) (midSwapBlock 0 n 0 1)) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (castDiag rfl (by omega : n + 1 = (0 + n) + (0 + 1)) (idDiag (n + 1)))
            (castDiag rfl (by omega : (0 + 0) + (n + 1) = n + 1) (midSwapBlock 0 n 0 1)) :=
          seq_cong hstep (refl _)
      _ ≋ idDiag (n + 1) := hfin

/-- Four-copy middle swap for `n`-qubit `gCopy n`. -/
theorem gCopy_four_midSwap (n : ℕ) :
    seq (gCopy n) (seq (par (gCopy n) (gCopy n)) (midSwapBlock n n n n)) ≋
      seq (gCopy n) (par (gCopy n) (gCopy n)) := by
  induction n with
  | zero =>
    have hms := midSwapBlock_zero_b 0 0 0
    exact trans (seq_id_left _) (trans (seq_cong (refl _) hms)
      (trans (seq_id_right _) (symm (seq_id_left _))))
  | succ n ih =>
    let P : DecZX (((n + n) + (n + n)) + ((1 + 1) + (1 + 1)))
        (((n + 1) + (n + 1)) + ((n + 1) + (n + 1))) :=
      seq (midSwapBlock (n + n) (n + n) 2 2)
        (par (midSwapBlock n n 1 1) (midSwapBlock n n 1 1))
    have hfact :
        seq (gCopy (n + 1)) (par (gCopy (n + 1)) (gCopy (n + 1))) ≋
        seq (par (seq (gCopy n) (par (gCopy n) (gCopy n)))
            (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1)))) P := by
      have hmid :
          seq (midSwapBlock n n 1 1)
            (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1))) ≋
          seq (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1)))
            (midSwapBlock (n + n) (n + n) 2 2) :=
        symm (midSwapBlock_nat (gCopy n) (gCopy n) (gSpider 1 2 1) (gSpider 1 2 1))
      calc seq (gCopy (n + 1)) (par (gCopy (n + 1)) (gCopy (n + 1)))
          ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (par (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
                (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))) :=
            seq_cong (gCopy_succ_eq n) (par_cong (gCopy_succ_eq n) (gCopy_succ_eq n))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (midSwapBlock n n 1 1)
                  (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1))))
                (par (midSwapBlock n n 1 1) (midSwapBlock n n 1 1))) :=
            trans (seq_cong (refl _) (symm (interchange _ _ _ _)))
              (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _))))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1)))
                  (midSwapBlock (n + n) (n + n) 2 2))
                (par (midSwapBlock n n 1 1) (midSwapBlock n n 1 1))) :=
            seq_cong (refl _) (seq_cong hmid (refl _))
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
                (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1)))) P :=
            trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _))
        _ ≋ seq (par (seq (gCopy n) (par (gCopy n) (gCopy n)))
                (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1)))) P :=
            seq_cong (interchange _ _ _ _) (refl P)
    have hP_comm : seq P (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1)) ≋
        seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1)) P := by
      let h12 : ((n + n) + (n + n)) + (2 + 2) = ((n + n) + 2) + ((n + n) + 2) := by omega
      let h23 : ((n + n) + 2) + ((n + n) + 2) = ((n + 1) + (n + 1)) + ((n + 1) + (n + 1)) := by
        omega
      let σP : Equiv.Perm (Fin (((n + n) + (n + n)) + (2 + 2))) :=
        ((finCongr h12).trans
          ((sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1)).trans (finCongr h12).symm)) *
          midSwapPerm (n + n) (n + n) 2 2
      have hP_perm : P ≋ castDiag rfl (h12.trans h23) (permDiag σP) :=
        trans (seq_cong (midSwapBlock_eq_permDiag (n + n) (n + n) 2 2)
          (trans (par_cong (midSwapBlock_eq_permDiag n n 1 1) (midSwapBlock_eq_permDiag n n 1 1))
            (permDiag_par_cast (by omega : (n + n) + 2 = (n + 1) + (n + 1))
              (by omega : (n + n) + 2 = (n + 1) + (n + 1)) _ _)))
          (permDiag_seq_cast h12 h23 _ _)
      have hLHS := trans
        (seq_cong hP_perm (midSwapBlock_eq_permDiag (n + 1) (n + 1) (n + 1) (n + 1)))
        (permDiag_seq_cast (h12.trans h23) rfl σP (midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)))
      have hRHS := trans (seq_cong
          (trans (par_cong (midSwapBlock_eq_permDiag n n n n) (midSwapBlock_eq_permDiag 1 1 1 1))
            (permDiag_par_cast rfl rfl _ _)) hP_perm)
        (permDiag_seq_cast rfl (h12.trans h23)
          (sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1)) σP)
      have hperm_eq :
          ((finCongr (h12.trans h23)).trans
            ((midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)).trans
              (finCongr (h12.trans h23)).symm)) * σP =
          ((finCongr rfl).trans (σP.trans (finCongr rfl).symm)) *
            sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1) := by
        have hsum_val : ∀ {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
            (k : Fin (a + b)),
            (sumPerm σ τ k).val =
              if hk : k.val < a then (σ ⟨k.val, hk⟩).val
              else a + (τ ⟨k.val - a, by omega⟩).val := by
          intro a b σ τ k
          by_cases hk : k.val < a
          · have hk' : k = Fin.castAdd b ⟨k.val, hk⟩ := Fin.ext rfl
            conv_lhs => rw [hk', sumPerm_castAdd]
            simp [hk]
          · have hk' : k = Fin.natAdd a ⟨k.val - a, by omega⟩ := Fin.ext (by simp; omega)
            conv_lhs => rw [hk', sumPerm_natAdd]
            simp [hk]
        have hσP_val : ∀ k : Fin (((n + n) + (n + n)) + (2 + 2)),
            (σP k).val =
              if k.val < n then k.val
              else if k.val < 2 * n then k.val + 1
              else if k.val < 3 * n then k.val + 2
              else if k.val < 4 * n then k.val + 3
              else if k.val = 4 * n then n
              else if k.val = 4 * n + 1 then 2 * n + 1
              else if k.val = 4 * n + 2 then 3 * n + 2
              else 4 * n + 3 := by
          intro k
          have hk : k.val < 4 * n + 4 := by have := k.isLt; omega
          change ((finCongr h12).symm
            (sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1)
              (finCongr h12 (midSwapPerm (n + n) (n + n) 2 2 k)))).val = _
          rw [finCongr_symm, finCongr_apply, Fin.val_cast, hsum_val]
          have h1 : (finCongr h12 (midSwapPerm (n + n) (n + n) 2 2 k)).val =
              (midSwapPerm (n + n) (n + n) 2 2 k).val := by rw [finCongr_apply, Fin.val_cast]
          have h2 := midSwapPerm_apply (n + n) (n + n) 2 2 k
          by_cases hlt : (finCongr h12 (midSwapPerm (n + n) (n + n) 2 2 k)).val < (n + n) + (1 + 1)
          · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; clear hsum_val; grind (splits := 20)
          · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; clear hsum_val; grind (splits := 20)
        ext i
        have hi : i.val < 4 * n + 4 := by have := i.isLt; omega
        change ((finCongr (h12.trans h23)).symm
          (midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1) (finCongr (h12.trans h23) (σP i)))).val =
          ((finCongr rfl).symm (σP (finCongr rfl
            (sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1) i)))).val
        rw [finCongr_symm, finCongr_apply, Fin.val_cast, midSwapPerm_apply,
          finCongr_apply, Fin.val_cast, hσP_val i]
        rw [finCongr_symm, finCongr_apply, Fin.val_cast, hσP_val,
          finCongr_apply, Fin.val_cast, hsum_val]
        clear hσP_val hsum_val
        by_cases hlt : i.val < (n + n) + (n + n)
        · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; grind (splits := 20)
        · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; grind (splits := 20)
      rw [hperm_eq] at hLHS
      exact trans hLHS (symm hRHS)
    calc seq (gCopy (n + 1))
            (seq (par (gCopy (n + 1)) (gCopy (n + 1)))
              (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1)))
        ≋ seq (seq (gCopy (n + 1)) (par (gCopy (n + 1)) (gCopy (n + 1))))
            (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1)) := symm (seq_assoc _ _ _)
      _ ≋ seq (seq (par (seq (gCopy n) (par (gCopy n) (gCopy n)))
              (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1)))) P)
            (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1)) := seq_cong hfact (refl _)
      _ ≋ seq (par (seq (gCopy n) (par (gCopy n) (gCopy n)))
              (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1))))
            (seq P (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1))) := seq_assoc _ _ _
      _ ≋ seq (par (seq (gCopy n) (par (gCopy n) (gCopy n)))
              (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1))))
            (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1)) P) :=
          seq_cong (refl _) hP_comm
      _ ≋ seq (seq (par (seq (gCopy n) (par (gCopy n) (gCopy n)))
                (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1))))
              (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))) P := symm (seq_assoc _ _ _)
      _ ≋ seq (par (seq (gCopy n) (seq (par (gCopy n) (gCopy n)) (midSwapBlock n n n n)))
              (seq (gSpider 1 2 1) (seq (par (gSpider 1 2 1) (gSpider 1 2 1))
                (midSwapBlock 1 1 1 1)))) P :=
          seq_cong (trans (interchange _ _ _ _) (par_cong (seq_assoc _ _ _) (seq_assoc _ _ _)))
            (refl P)
      _ ≋ seq (par (seq (gCopy n) (par (gCopy n) (gCopy n)))
              (seq (gSpider 1 2 1) (par (gSpider 1 2 1) (gSpider 1 2 1)))) P :=
          seq_cong (par_cong ih gSpider_copy_four_interchange) (refl P)
      _ ≋ seq (gCopy (n + 1)) (par (gCopy (n + 1)) (gCopy (n + 1))) := symm hfact

theorem rShift_zero (n : ℕ) : rShift (0 : QubitBasis n) ≋ idDiag n := by
  induction n with
  | zero => exact refl empty
  | succ n ih =>
    have hsplit : splitBasis n 1 (0 : QubitBasis (n + 1)) = (0, 0) :=
      Prod.ext (by funext i; simp [splitBasis_apply_fst]) (by funext i; simp [splitBasis_apply_snd])
    change par (rShift (splitBasis n 1 0).1)
        (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 0).2 0))) ≋ idDiag (n + 1)
    rw [hsplit]
    simp only [Pi.zero_apply, Prob.ofBit_zero]
    exact trans (par_cong ih (trans v2 (symm idDiag_one))) (idDiag_add n 1)

theorem rShift_add {n : ℕ} (x y : QubitBasis n) :
    seq (rShift x) (rShift y) ≋ rShift (x + y) := by
  induction n with
  | zero => exact seq_id_left empty
  | succ n ih =>
    have hsplit : splitBasis n 1 (x + y) =
        ((splitBasis n 1 x).1 + (splitBasis n 1 y).1,
         (splitBasis n 1 x).2 + (splitBasis n 1 y).2) :=
      Prod.ext (by funext i; simp [splitBasis_apply_fst]) (by funext i; simp [splitBasis_apply_snd])
    change seq (par (rShift (splitBasis n 1 x).1)
          (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))))
        (par (rShift (splitBasis n 1 y).1)
          (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 y).2 0)))) ≋
      par (rShift (splitBasis n 1 (x + y)).1)
        (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 (x + y)).2 0)))
    rw [hsplit]
    exact trans (interchange _ _ _ _)
      (par_cong (ih _ _) (by
        dsimp only
        rw [Pi.add_apply, Prob.ofBit_add]
        exact rSpider_fuse_11 _ _))

theorem rShift_gDiscard {n : ℕ} (x : QubitBasis n) :
    seq (rShift x) (gDiscard n) ≋ gDiscard n := by
  induction n with
  | zero => exact seq_id_left empty
  | succ n ih =>
    have h1 : seq (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))) (gSpider 1 0 1) ≋
        gSpider 1 0 1 := by
      rcases zmod2_eq_zero_or_one ((splitBasis n 1 x).2 0) with hb | hb
      · rw [hb, Prob.ofBit_zero]; exact trans (seq_cong v2 (refl _)) (seq_wire_left _)
      · rw [hb, Prob.ofBit_one]; exact pi_gSpider_one_zero_one
    have hi : seq (par (rShift (splitBasis n 1 x).1)
          (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))))
        (par (gDiscard n) (gSpider 1 0 1)) ≋ par (gDiscard n) (gSpider 1 0 1) :=
      trans (interchange _ _ _ _) (par_cong (ih _) h1)
    have hc := castDiag_cong (rfl : n + 1 = n + 1) (by omega : 0 + 0 = 0) hi
    rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hc
    exact hc

theorem rShift_gCopy {n : ℕ} (x : QubitBasis n) :
    seq (rShift x) (gCopy n) ≋ seq (gCopy n) (par (rShift x) (rShift x)) := by
  induction n with
  | zero =>
    exact trans (seq_id_left empty) (symm (trans (seq_id_left _) (par_empty_left empty)))
  | succ n ih =>
    have h1 : seq (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))) (gSpider 1 2 1) ≋
        seq (gSpider 1 2 1)
          (par (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0)))
            (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0)))) := by
      rcases zmod2_eq_zero_or_one ((splitBasis n 1 x).2 0) with hb | hb
      · rw [hb, Prob.ofBit_zero]
        exact trans (seq_cong v2 (refl _))
          (trans (seq_wire_left _) (symm (trans (seq_cong (refl _)
            (trans (par_cong v2 v2) par_wire_wire)) (seq_id_right _))))
      · rw [hb, Prob.ofBit_one]; exact pi_gSpider_copy
    have hstep :
        seq (par (rShift (splitBasis n 1 x).1)
            (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))))
          (par (gCopy n) (gSpider 1 2 1)) ≋
        seq (par (gCopy n) (gSpider 1 2 1))
          (par (par (rShift (splitBasis n 1 x).1) (rShift (splitBasis n 1 x).1))
            (par (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0)))
              (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))))) :=
      trans (interchange _ _ _ _)
        (trans (par_cong (ih _) h1) (symm (interchange _ _ _ _)))
    calc seq (rShift x) (gCopy (n + 1))
        ≋ seq (rShift x) (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1)) :=
          seq_cong (refl _) (gCopy_succ_eq n)
      _ ≋ seq (seq (rShift x) (par (gCopy n) (gSpider 1 2 1))) (midSwapBlock n n 1 1) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
            (par (par (rShift (splitBasis n 1 x).1) (rShift (splitBasis n 1 x).1))
              (par (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0)))
                (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))))))
            (midSwapBlock n n 1 1) := seq_cong hstep (refl _)
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (par (par (rShift (splitBasis n 1 x).1) (rShift (splitBasis n 1 x).1))
                (par (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0)))
                  (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0)))))
              (midSwapBlock n n 1 1)) := seq_assoc _ _ _
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (midSwapBlock n n 1 1) (par (rShift x) (rShift x))) :=
          seq_cong (refl _) (midSwapBlock_nat _ _ _ _)
      _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
            (par (rShift x) (rShift x)) := symm (seq_assoc _ _ _)
      _ ≋ seq (gCopy (n + 1)) (par (rShift x) (rShift x)) :=
          seq_cong (symm (gCopy_succ_eq n)) (refl _)

theorem rShift_gUniform {n : ℕ} (x : QubitBasis n) :
    seq (gUniform n) (rShift x) ≋ gUniform n := by
  have hst : ∀ {k : ℕ} (y : QubitBasis k), seq (gStateOne k) (rShift y) ≋ gStateOne k := by
    intro k
    induction k with
    | zero => intro _; exact seq_id_left empty
    | succ k ih =>
      intro y
      have h1 : seq (gSpider 0 1 1) (rSpider 1 1 (Prob.ofBit ((splitBasis k 1 y).2 0))) ≋
          gSpider 0 1 1 := by
        rcases zmod2_eq_zero_or_one ((splitBasis k 1 y).2 0) with hb | hb
        · rw [hb, Prob.ofBit_zero]; exact trans (seq_cong (refl _) v2) (seq_wire_right _)
        · rw [hb, Prob.ofBit_one]
          have hp := pi_gSpider_state (μ := 1) one_ne_zero
          rw [inv_one] at hp; exact trans hp (scaleDiag_one _)
      have hi : seq (par (gStateOne k) (gSpider 0 1 1)) (rShift y) ≋
          par (gStateOne k) (gSpider 0 1 1) :=
        trans (interchange _ _ _ _) (par_cong (ih _) h1)
      have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl hi
      rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at hc
      exact hc
  rw [gUniform_eq_scaleDiag]
  exact trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong _ (hst x))

theorem gUniform_zero_eq : gUniform 0 ≋ empty := by
  rw [gUniform_zero]
  exact scaleDiag_one empty

theorem gUniform_one_eq : gUniform 1 ≋ scaleDiag 2 (gSpider 0 1 1) := by
  rw [gUniform_one]
  exact scaleDiag_cong 2 (par_empty_left (gSpider 0 1 1))

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
