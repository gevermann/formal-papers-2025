/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.MonoidAction

/-!
# Weyl Monoid Actions and Intertwining with $i$-Shareshian Pairs

Section 5.3 (`\label{eq:Wmonoidact}`--`\label{eq:theyintersect}`) of Colarusso--Evens
(`arXiv:2502.10912`), formalizing the left and right Weyl monoid actions, the twisted Coxeter
order on $(W, T^i)$, the restricted diagonal monoid action of
$\mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$ on $(W, T) \times (W, T^i)$, and the intertwining
theorem over any infinite field $K$.

## Main declarations

* `Papers.arxiv_2502_10912.simpleSwap`, `weylLeftMonoid`, `weylRightMonoid`: left and right
  Richardson--Springer monoid actions of $W = \mathfrak{S}_n$ on itself.
* `Papers.arxiv_2502_10912.shiftedSimpleSwap`, `shiftedLength`, `shiftedWeylLeftMonoid`,
  `shiftedWeylRightMonoid`: twisted simple reflections $T^i = \sigma_i T \sigma_i^{-1}$, twisted
  length $\ell_i$, and twisted monoid actions on $(W, T^i)$.
* `Papers.arxiv_2502_10912.extraRootToShiftedIdx`, `shiftedSimpleSwap_extraRootToShiftedIdx`,
  `diagExtendedMonoidOp`: embedding $\mathfrak{S}_i \hookrightarrow \Pi_{\mathfrak{g}}^i$ and the
  restricted diagonal monoid action on $(W, T) \times (W, T^i)$.
* `Papers.arxiv_2502_10912.shareshianMap_stabRightMonoidOp`,
  `Papers.arxiv_2502_10912.shareshianMap_stabLeftMonoidOp`,
  `Papers.arxiv_2502_10912.shareshianMap_extendedMonoidOp`,
  `Papers.arxiv_2502_10912.isShareshianPair_diagExtendedMonoidOp`: $\mathrm{Sh}_i$-intertwining
  and $\mathcal{S}p_i$-invariance.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`):

* `\label{eq:Wmonoidact}`: `weylLeftMonoid`, `weylRightMonoid`, `weylRightMonoid_of_lt`,
  `weylRightMonoid_of_gt`, `weylLeftMonoid_of_lt`, `weylLeftMonoid_of_gt`.
* `\label{n:Worders}`: `shiftedSimpleSwap`, `shiftedLength`, `shiftedWeylLeftMonoid`,
  `shiftedWeylRightMonoid`.
* `\label{d:diagonal}`, `\label{eq:diagonalmonoid}`: `extraRootToShiftedIdx`,
  `shiftedSimpleSwap_extraRootToShiftedIdx`, `diagExtendedMonoidOp`.
* `\label{thm:intromonoid}`,
  `\label{eq:leftmsainter}`--`\label{eq:theyintersect}`: `shareshianMap_stabRightMonoidOp`,
  `shareshianMap_stabLeftMonoidOp`, `shareshianMap_extendedMonoidOp`,
  `isShareshianPair_diagExtendedMonoidOp`.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Matrix.GeneralLinearGroup Module Module.CompleteFlag

/-! ### Section 5.3: Weyl monoid actions, twisted order, and restricted diagonal action -/

section WeylMonoidAndDiagonal

variable {n : ℕ}

/-- Simple transposition $s_k \in \mathfrak{S}_n$ swapping $k$ and $k + 1$. -/
@[expose] def simpleSwap (k : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩

/-- Definitional unfolding of `simpleSwap`. -/
theorem simpleSwap_def (k : Fin (n - 1)) :
    simpleSwap k = Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩ :=
  rfl

/-- Evaluating `simpleSwap k` at `k` yields `k + 1`. -/
@[simp, grind =]
theorem simpleSwap_apply_left (k : Fin (n - 1)) :
    simpleSwap k ⟨k.val, by omega⟩ = ⟨k.val + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

/-- Evaluating `simpleSwap k` at `k + 1` yields `k`. -/
@[simp, grind =]
theorem simpleSwap_apply_right (k : Fin (n - 1)) :
    simpleSwap k ⟨k.val + 1, by omega⟩ = ⟨k.val, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- Equation `\label{eq:Wmonoidact}` (left action): $m(s_k) *_L w$. -/
@[expose] noncomputable def weylLeftMonoid (k : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if (TauCeti.permCoxeterSystem n).length (simpleSwap k * w) <
      (TauCeti.permCoxeterSystem n).length w
  then w else simpleSwap k * w

/-- Equation `\label{eq:Wmonoidact}` (right action): $m(s_k) *_R w$. -/
@[expose] noncomputable def weylRightMonoid (k : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if (TauCeti.permCoxeterSystem n).length (w * simpleSwap k) <
      (TauCeti.permCoxeterSystem n).length w
  then w else w * simpleSwap k

/-- Left Coxeter length increase criterion: $\ell(s_k w) > \ell(w) \iff w^{-1}(k) < w^{-1}(k + 1)$.
-/
theorem permCoxeterSystem_length_lt_swap_mul_iff (w : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    (TauCeti.permCoxeterSystem n).length w <
      (TauCeti.permCoxeterSystem n).length (simpleSwap k * w) ↔
      w⁻¹ ⟨k.val, by omega⟩ < w⁻¹ ⟨k.val + 1, by omega⟩ := by
  have h1 : (TauCeti.permCoxeterSystem n).length (simpleSwap k * w) =
      (TauCeti.permCoxeterSystem n).length (w⁻¹ * simpleSwap k) := by
    rw [← (TauCeti.permCoxeterSystem n).length_inv (simpleSwap k * w), _root_.mul_inv_rev,
      simpleSwap, Equiv.swap_inv]
  rw [h1, ← (TauCeti.permCoxeterSystem n).length_inv w]
  exact PaperLib.GroupTheory.Perm.permCoxeterSystem_length_lt_mul_swap_iff w⁻¹
    (Fin.lt_def.2 (Nat.lt_succ_self k.val))

/-- Left Coxeter length decrease criterion: $\ell(s_k w) < \ell(w) \iff w^{-1}(k + 1) < w^{-1}(k)$.
-/
theorem permCoxeterSystem_length_swap_mul_lt_iff (w : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    (TauCeti.permCoxeterSystem n).length (simpleSwap k * w) <
      (TauCeti.permCoxeterSystem n).length w ↔
      w⁻¹ ⟨k.val + 1, by omega⟩ < w⁻¹ ⟨k.val, by omega⟩ := by
  have h1 : (TauCeti.permCoxeterSystem n).length (simpleSwap k * w) =
      (TauCeti.permCoxeterSystem n).length (w⁻¹ * simpleSwap k) := by
    rw [← (TauCeti.permCoxeterSystem n).length_inv (simpleSwap k * w), _root_.mul_inv_rev,
      simpleSwap, Equiv.swap_inv]
  rw [h1, ← (TauCeti.permCoxeterSystem n).length_inv w]
  exact PaperLib.GroupTheory.Perm.permCoxeterSystem_length_mul_swap_lt_iff w⁻¹
    (Fin.lt_def.2 (Nat.lt_succ_self k.val))

/-- Evaluation of `weylRightMonoid k w` when $w(k) < w(k + 1)$. -/
theorem weylRightMonoid_of_lt {w : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (hlt : w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩) :
    weylRightMonoid k w = w * simpleSwap k := by
  have hlen : (TauCeti.permCoxeterSystem n).length w <
      (TauCeti.permCoxeterSystem n).length (w * simpleSwap k) :=
    (PaperLib.GroupTheory.Perm.permCoxeterSystem_length_lt_mul_swap_iff w
      (Fin.lt_def.2 (Nat.lt_succ_self k.val))).2 hlt
  simp [weylRightMonoid, not_lt.2 hlen.le]

/-- Evaluation of `weylRightMonoid k w` when $w(k + 1) < w(k)$. -/
theorem weylRightMonoid_of_gt {w : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (hgt : w ⟨k.val + 1, by omega⟩ < w ⟨k.val, by omega⟩) :
    weylRightMonoid k w = w := by
  have hlen : (TauCeti.permCoxeterSystem n).length (w * simpleSwap k) <
      (TauCeti.permCoxeterSystem n).length w :=
    (PaperLib.GroupTheory.Perm.permCoxeterSystem_length_mul_swap_lt_iff w
      (Fin.lt_def.2 (Nat.lt_succ_self k.val))).2 hgt
  simp [weylRightMonoid, hlen]

/-- Evaluation of `weylLeftMonoid k w` when $w^{-1}(k) < w^{-1}(k + 1)$. -/
theorem weylLeftMonoid_of_lt {w : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (hlt : w⁻¹ ⟨k.val, by omega⟩ < w⁻¹ ⟨k.val + 1, by omega⟩) :
    weylLeftMonoid k w = simpleSwap k * w := by
  have hlen := (permCoxeterSystem_length_lt_swap_mul_iff w k).2 hlt
  simp [weylLeftMonoid, not_lt.2 hlen.le]

/-- Evaluation of `weylLeftMonoid k w` when $w^{-1}(k + 1) < w^{-1}(k)$. -/
theorem weylLeftMonoid_of_gt {w : Equiv.Perm (Fin n)} {k : Fin (n - 1)}
    (hgt : w⁻¹ ⟨k.val + 1, by omega⟩ < w⁻¹ ⟨k.val, by omega⟩) :
    weylLeftMonoid k w = w := by
  have hlen := (permCoxeterSystem_length_swap_mul_lt_iff w k).2 hgt
  simp [weylLeftMonoid, hlen]

/-- Notation `\label{n:Worders}`: the twisted simple reflection
$s_k^i = \sigma_i s_k \sigma_i^{-1} \in T^i$. -/
@[expose] def shiftedSimpleSwap (i : Fin n) (k : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  iCycle i * simpleSwap k * (iCycle i)⁻¹

/-- Notation `\label{n:Worders}`: twisted Coxeter length $\ell_i(u^i) =
\ell(\sigma_i^{-1} u^i \sigma_i)$ on $(W, T^i)$. -/
noncomputable def shiftedLength (i : Fin n) (u : Equiv.Perm (Fin n)) : ℕ :=
  (TauCeti.permCoxeterSystem n).length ((iCycle i)⁻¹ * u * iCycle i)

/-- Twisted left monoid action $m(s_k^i) *_L u^i$ on $(W, T^i)$. -/
noncomputable def shiftedWeylLeftMonoid (i : Fin n) (k : Fin (n - 1)) (u : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if shiftedLength i (shiftedSimpleSwap i k * u) < shiftedLength i u then u
  else shiftedSimpleSwap i k * u

/-- Twisted right monoid action $m(s_k^i) *_R u^i$ on $(W, T^i)$. -/
noncomputable def shiftedWeylRightMonoid (i : Fin n) (k : Fin (n - 1)) (u : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if shiftedLength i (u * shiftedSimpleSwap i k) < shiftedLength i u then u
  else u * shiftedSimpleSwap i k

/-- Conjugation formula for `shiftedWeylRightMonoid`. -/
theorem shiftedWeylRightMonoid_eq_conj (i : Fin n) (k : Fin (n - 1)) (u : Equiv.Perm (Fin n)) :
    shiftedWeylRightMonoid i k u =
      iCycle i * weylRightMonoid k ((iCycle i)⁻¹ * u * iCycle i) * (iCycle i)⁻¹ := by
  have hconj : (iCycle i)⁻¹ * (u * shiftedSimpleSwap i k) * iCycle i =
      ((iCycle i)⁻¹ * u * iCycle i) * simpleSwap k := by
    simp only [shiftedSimpleSwap]; group
  simp only [shiftedWeylRightMonoid, shiftedLength, weylRightMonoid, hconj]
  split_ifs
  · group
  · simp only [shiftedSimpleSwap]; group

/-- Conjugation formula for `shiftedWeylLeftMonoid`. -/
theorem shiftedWeylLeftMonoid_eq_conj (i : Fin n) (k : Fin (n - 1)) (u : Equiv.Perm (Fin n)) :
    shiftedWeylLeftMonoid i k u =
      iCycle i * weylLeftMonoid k ((iCycle i)⁻¹ * u * iCycle i) * (iCycle i)⁻¹ := by
  have hconj : (iCycle i)⁻¹ * (shiftedSimpleSwap i k * u) * iCycle i =
      simpleSwap k * ((iCycle i)⁻¹ * u * iCycle i) := by
    simp only [shiftedSimpleSwap]; group
  simp only [shiftedWeylLeftMonoid, shiftedLength, weylLeftMonoid, hconj]
  split_ifs
  · group
  · simp only [shiftedSimpleSwap]; group

/-- Index map embedding $\mathfrak{S}_i \hookrightarrow \Pi_{\mathfrak{g}}^i$:
$k \mapsto k + 1$ for $k + 1 < i$ and $k \mapsto k$ for $i < k$. -/
@[expose] def extraRootToShiftedIdx {i : Fin n} (k : Fin (n - 1)) (_hk : IsLeftExtraRoot i k) :
    Fin (n - 1) :=
  if h : k.val + 1 < i.val then ⟨k.val + 1, by have := i.isLt; omega⟩ else k

/-- Definitional unfolding of `extraRootToShiftedIdx`. -/
theorem extraRootToShiftedIdx_def {i : Fin n} (k : Fin (n - 1)) (hk : IsLeftExtraRoot i k) :
    extraRootToShiftedIdx k hk =
      if h : k.val + 1 < i.val then ⟨k.val + 1, by have := i.isLt; omega⟩ else k := rfl

/-- Key root identification $\alpha_k = \alpha_{k'}^i \in \Pi_{\mathfrak{g}}^i$ for
$k \in \mathfrak{S}_i$: $s_k = \sigma_i s_{k'} \sigma_i^{-1}$. -/
theorem shiftedSimpleSwap_extraRootToShiftedIdx {i : Fin n} (k : Fin (n - 1))
    (hk : IsLeftExtraRoot i k) :
    shiftedSimpleSwap i (extraRootToShiftedIdx k hk) = simpleSwap k := by
  rw [shiftedSimpleSwap, simpleSwap, simpleSwap, Equiv.mul_swap_eq_swap_mul, mul_assoc,
    mul_inv_cancel, mul_one]
  by_cases h : k.val + 1 < i.val
  · have hidx : extraRootToShiftedIdx k hk = ⟨k.val + 1, by have := i.isLt; omega⟩ := by
      simp [extraRootToShiftedIdx, h]
    rw [hidx]
    have h1 : iCycle i ⟨k.val + 1, by omega⟩ = ⟨k.val, by omega⟩ := by
      rw [iCycle_apply_of_pos_le (by simp) (Fin.le_def.2 (by dsimp; omega))]; simp
    have h2 : iCycle i ⟨k.val + 1 + 1, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
      rw [iCycle_apply_of_pos_le (by simp) (Fin.le_def.2 (by dsimp; omega))]; simp
    rw [h1, h2]
  · have hgt : i.val < k.val := hk.resolve_left h
    have hidx : extraRootToShiftedIdx k hk = k := by simp [extraRootToShiftedIdx, h]
    rw [hidx, iCycle_apply_of_gt (Fin.lt_def.2 hgt),
      iCycle_apply_of_gt (Fin.lt_def.2 (show i.val < k.val + 1 by omega))]

/-- Definition `\label{d:diagonal}` / Equation `\label{eq:diagonalmonoid}`:
restricted diagonal monoid action of $\mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$ on
$(W, T) \times (W, T^i)$. -/
noncomputable def diagExtendedMonoidOp (i : Fin n) :
    ExtendedRoot n i → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) →
      Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
  | .inl k, (w, u) =>
      (weylLeftMonoid k.1 w, shiftedWeylLeftMonoid i (extraRootToShiftedIdx k.1 k.2) u)
  | .inr k, (w, u) => (weylRightMonoid k w, shiftedWeylRightMonoid i k u)

/-- Evaluating `diagExtendedMonoidOp` on a left extra root `.inl k`. -/
@[simp, grind =]
theorem diagExtendedMonoidOp_inl (i : Fin n) (k : {k : Fin (n - 1) // IsLeftExtraRoot i k})
    (w u : Equiv.Perm (Fin n)) :
    diagExtendedMonoidOp i (.inl k) (w, u) =
      (weylLeftMonoid k.1 w, shiftedWeylLeftMonoid i (extraRootToShiftedIdx k.1 k.2) u) := by
  simp only [diagExtendedMonoidOp]

/-- Evaluating `diagExtendedMonoidOp` on a right root `.inr k`. -/
@[simp, grind =]
theorem diagExtendedMonoidOp_inr (i : Fin n) (k : Fin (n - 1)) (w u : Equiv.Perm (Fin n)) :
    diagExtendedMonoidOp i (.inr k) (w, u) =
      (weylRightMonoid k w, shiftedWeylRightMonoid i k u) := by
  simp only [diagExtendedMonoidOp]

end WeylMonoidAndDiagonal

/-! ### Left and right monoid intertwining -/

section IntertwiningTheorem

variable {K : Type*} [Field K] {n : ℕ}

private def block2Mat (k : Fin (n - 1)) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n) (Fin n) K :=
  fun r c ↦
    if r.val = k.val then if c.val = k.val then A 0 0 else if c.val = k.val + 1 then A 0 1 else 0
    else if r.val = k.val + 1 then
      if c.val = k.val then A 1 0 else if c.val = k.val + 1 then A 1 1 else 0
    else if r = c then 1 else 0

private lemma block2Mat_mul (k : Fin (n - 1)) (A B : Matrix (Fin 2) (Fin 2) K) :
    block2Mat k A * block2Mat k B = block2Mat k (A * B) := by
  let k₀ : Fin n := ⟨k.val, by omega⟩; let k₁ : Fin n := ⟨k.val + 1, by omega⟩
  have hk01 : k₀ ≠ k₁ := Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val))
  ext r c; rw [Matrix.mul_apply]
  have hsum_pair (f : Fin n → K) (hf : ∀ m, m ≠ k₀ → m ≠ k₁ → f m = 0) :
      ∑ m : Fin n, f m = f k₀ + f k₁ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k₀, k₁} : Finset (Fin n))) (fun m _ hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hf m hm.1 hm.2), Finset.sum_pair hk01]
  by_cases hr0 : r.val = k.val
  · rw [hsum_pair]
    · simp only [block2Mat, hr0, ↓reduceIte, k₀, k₁, Nat.add_eq_left,
        one_ne_zero, Matrix.mul_apply, Fin.sum_univ_two]
      by_cases hc0 : c.val = k.val
      · simp [hc0]
      · by_cases hc1 : c.val = k.val + 1 <;> simp [hc0, hc1]
    · intro m hm0 hm1
      have hm0' : m.val ≠ k.val := fun h ↦ hm0 (Fin.ext h)
      have hm1' : m.val ≠ k.val + 1 := fun h ↦ hm1 (Fin.ext h)
      simp [block2Mat, hr0, hm0', hm1']
  · by_cases hr1 : r.val = k.val + 1
    · rw [hsum_pair]
      · simp only [block2Mat, hr1, ↓reduceIte, k₀, k₁, Nat.add_eq_left,
          one_ne_zero, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hc0 : c.val = k.val
        · simp [hc0]
        · by_cases hc1 : c.val = k.val + 1 <;> simp [hc0, hc1]
      · intro m hm0 hm1
        have hm0' : m.val ≠ k.val := fun h ↦ hm0 (Fin.ext h)
        have hm1' : m.val ≠ k.val + 1 := fun h ↦ hm1 (Fin.ext h)
        simp [block2Mat, hr1, hm0', hm1']
    · rw [Finset.sum_eq_single r]
      · by_cases hrc : r = c
        · subst hrc; simp [block2Mat, hr0, hr1]
        · simp only [block2Mat, hr0, hr1, ↓reduceIte, one_mul, hrc]
      · intro m _ hmr; simp [block2Mat, hr0, hr1, Ne.symm hmr]
      · intro h; exact absurd (Finset.mem_univ r) h

private lemma block2Mat_one (k : Fin (n - 1)) :
    block2Mat (K := K) k (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext r c; rw [Matrix.one_apply]
  by_cases hr0 : r.val = k.val
  · by_cases hc0 : c.val = k.val
    · have hrc : r = c := Fin.ext (hr0.trans hc0.symm); simp [block2Mat, hc0, hrc]
    · have hrc : r ≠ c := fun h ↦ hc0 (h ▸ hr0)
      by_cases hc1 : c.val = k.val + 1 <;> simp [block2Mat, hr0, hc0, hc1, hrc]
  · by_cases hr1 : r.val = k.val + 1
    · by_cases hc1 : c.val = k.val + 1
      · have hrc : r = c := Fin.ext (hr1.trans hc1.symm); simp [block2Mat, hc1, hrc]
      · have hrc : r ≠ c := fun h ↦ hc1 (h ▸ hr1)
        by_cases hc0 : c.val = k.val <;> simp [block2Mat, hr1, hc0, hc1, hrc]
    · simp [block2Mat, hr0, hr1]

/-- Block-diagonal Levi embedding $\mathrm{GL}_2(K) \hookrightarrow \mathrm{GL}_n(K)$ into the
$(k, k + 1)$ coordinate block. -/
def gl2BlockEmbedding (k : Fin (n - 1)) (A : GL (Fin 2) K) : GL (Fin n) K where
  val := block2Mat k A.1
  inv := block2Mat k (A⁻¹ : GL (Fin 2) K).1
  val_inv := by rw [block2Mat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, block2Mat_one]
  inv_val := by rw [block2Mat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, block2Mat_one]

/-- Entrywise evaluation of `gl2BlockEmbedding`. -/
@[simp, grind =]
theorem coe_gl2BlockEmbedding (k : Fin (n - 1)) (A : GL (Fin 2) K) (r c : Fin n) :
    ((gl2BlockEmbedding k A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r c =
      if r.val = k.val then
        if c.val = k.val then A.1 0 0 else if c.val = k.val + 1 then A.1 0 1 else 0
      else if r.val = k.val + 1 then
        if c.val = k.val then A.1 1 0 else if c.val = k.val + 1 then A.1 1 1 else 0
      else if r = c then 1 else 0 := by
  rfl

/-- Multiplicativity of `gl2BlockEmbedding`. -/
@[simp]
theorem gl2BlockEmbedding_mul (k : Fin (n - 1)) (A B : GL (Fin 2) K) :
    gl2BlockEmbedding k (A * B) = gl2BlockEmbedding k A * gl2BlockEmbedding k B := by
  exact Units.ext (block2Mat_mul k A.1 B.1).symm

/-- `gl2BlockEmbedding` lands in `minimalParabolic n K k`. -/
theorem gl2BlockEmbedding_mem_minimalParabolic (k : Fin (n - 1)) (A : GL (Fin 2) K) :
    gl2BlockEmbedding k A ∈ minimalParabolic n K k := by
  rw [mem_minimalParabolic_iff]; intro r c hcr hnot
  change block2Mat k A.1 r c = 0; have hrc : r ≠ c := ne_of_gt hcr
  by_cases hr0 : r.val = k.val
  · have hc0 : c.val ≠ k.val := fun h ↦ hrc (Fin.ext (hr0.trans h.symm))
    have hc1 : c.val ≠ k.val + 1 := by have : c.val < r.val := hcr; omega
    simp [block2Mat, hr0, hc0, hc1]
  · by_cases hr1 : r.val = k.val + 1
    · have hc0 : c.val ≠ k.val := fun h ↦ hnot ⟨hr1, h⟩
      have hc1 : c.val ≠ k.val + 1 := fun h ↦ hrc (Fin.ext (hr1.trans h.symm))
      simp [block2Mat, hr1, hc0, hc1]
    · simp [block2Mat, hr0, hr1, hrc]

/-- `minimalParabolicToGL2` is a left inverse to `gl2BlockEmbedding`. -/
@[simp, grind =]
theorem minimalParabolicToGL2_gl2BlockEmbedding (k : Fin (n - 1)) (A : GL (Fin 2) K) :
    minimalParabolicToGL2 n K k ⟨gl2BlockEmbedding k A,
      gl2BlockEmbedding_mem_minimalParabolic k A⟩ =
      A := by
  refine Units.ext (Matrix.ext fun a b ↦ ?_)
  rw [minimalParabolicToGL2_apply]; change block2Mat k A.1 _ _ = _
  fin_cases a <;> fin_cases b <;> simp [block2Mat]

private abbrev block2GL := @gl2BlockEmbedding

private lemma block2GL_mem_minimalParabolic (k : Fin (n - 1)) (A : GL (Fin 2) K) :
    block2GL k A ∈ minimalParabolic n K k :=
  gl2BlockEmbedding_mem_minimalParabolic k A

private lemma minimalParabolicToGL2_block2GL (k : Fin (n - 1)) (A : GL (Fin 2) K) :
    minimalParabolicToGL2 n K k ⟨block2GL k A, block2GL_mem_minimalParabolic k A⟩ = A :=
  minimalParabolicToGL2_gl2BlockEmbedding k A

private lemma exists_perm_borel_orbit (F : CompleteFlag K n (Fin n → K)) :
    ∃ w : Equiv.Perm (Fin n),
      F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := by
  have hmem : F ∈ ⋃ w : Equiv.Perm (Fin n), bruhatCell K w :=
    iUnion_bruhatCell_eq_univ K n ▸ Set.mem_univ F
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hmem
  exact ⟨w, bruhatCell_eq_borel_orbit (K := K) w ▸ hw⟩

private lemma borel_open_meets_stab_right_sat [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let _ := completeFlagZariskiTopology n K
    let SB := parabolicSaturation K k (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F)
    let SSi := parabolicSaturation K k (MulAction.orbit (borelLineStab K i) F)
    ∃ U : Set (CompleteFlag K n (Fin n → K)), IsOpen U ∧
      SB ∩ U = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (Quotient.out (rightMonoidOp isIrreducible_upperTriangularGroup
          finite_borel_completeFlag_quotient isLocallyClosed_borel_orbit k (Quotient.mk'' F))) ∧
      (SSi ∩ U).Nonempty := by
  let _ := completeFlagZariskiTopology n K
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  obtain ⟨F', -, hF'eq, ⟨U, hU, hSU⟩, _⟩ := rightMonoidOp_mk_spec
    isIrreducible_upperTriangularGroup finite_borel_completeFlag_quotient
    isLocallyClosed_borel_orbit k (v • stdCompleteFlag K n)
  have hQeq : MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (Quotient.out (rightMonoidOp isIrreducible_upperTriangularGroup
        finite_borel_completeFlag_quotient isLocallyClosed_borel_orbit k
        (Quotient.mk'' (v • stdCompleteFlag K n)))) =
      MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F' :=
    MulAction.orbit_eq_iff.2 (Quotient.exact' ((Quotient.out_eq' _).trans hF'eq))
  refine ⟨U, hU, hQeq.symm ▸ hSU, ?_⟩
  obtain ⟨w, hw⟩ := exists_perm_borel_orbit (K := K) (v • stdCompleteFlag K n)
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1 hw)
  have hqv : (Quotient.mk'' (v • stdCompleteFlag K n) :
      MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) :=
    Quotient.sound' hw
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (w.injective.ne hklt.ne) with hlt | hgt
  · have hact : rightMonoidOp isIrreducible_upperTriangularGroup finite_borel_completeFlag_quotient
        isLocallyClosed_borel_orbit k (Quotient.mk'' (v • stdCompleteFlag K n)) =
        Quotient.mk'' ((v * swapGL K k) • stdCompleteFlag K n) := by
      have hcs : HasRootType (TauCeti.upperTriangularGroup (Fin n) K) k
          (v • stdCompleteFlag K n) .complexStable := by
        have hcs_w := (borel_hasRootType_complexStable_iff (K := K) w k).2 hlt
        rwa [← hb, Subgroup.smul_def, hasRootType_orbit_invariant b.2] at hcs_w
      exact prop_stableandnc_complexStable _ _ _ hcs
    have hmemU : (v * swapGL K k) • stdCompleteFlag K n ∈ U := by
      have h1 : (v * swapGL K k) • stdCompleteFlag K n ∈
          MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F' :=
        MulAction.mem_orbit_symm.1 (Quotient.exact' (hF'eq.symm.trans hact))
      exact (hSU.symm ▸ h1).2
    refine ⟨(v * swapGL K k) • stdCompleteFlag K n, ?_, hmemU⟩
    rw [parabolicSaturation_orbit]
    exact ⟨1, one_mem _, swapGL K k, swapGL_mem_minimalParabolic K k, by simp⟩
  · have hact : rightMonoidOp isIrreducible_upperTriangularGroup finite_borel_completeFlag_quotient
        isLocallyClosed_borel_orbit k (Quotient.mk'' (v • stdCompleteFlag K n)) =
        Quotient.mk'' (v • stdCompleteFlag K n) := by
      rw [hqv, borel_rightMonoidOp_of_gt w k hgt, ← hqv]
    have hmemU : v • stdCompleteFlag K n ∈ U := by
      have h1 : v • stdCompleteFlag K n ∈
          MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F' :=
        MulAction.mem_orbit_symm.1 (Quotient.exact' (hF'eq.symm.trans hact))
      exact (hSU.symm ▸ h1).2
    refine ⟨v • stdCompleteFlag K n, ?_, hmemU⟩
    rw [parabolicSaturation_orbit]; exact ⟨1, one_mem _, 1, one_mem _, by simp⟩

private lemma shiftedBorel_open_meets_stab_right_sat [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let _ := completeFlagZariskiTopology n K
    let SBi := parabolicSaturation K k (MulAction.orbit (shiftedBorel K i) F)
    let SSi := parabolicSaturation K k (MulAction.orbit (borelLineStab K i) F)
    ∃ U : Set (CompleteFlag K n (Fin n → K)), IsOpen U ∧
      SBi ∩ U = MulAction.orbit (shiftedBorel K i)
        (Quotient.out (rightMonoidOp (isIrreducible_shiftedBorel i)
          (finite_shiftedBorel_completeFlag_quotient i) (isLocallyClosed_shiftedBorel_orbit i) k
          (Quotient.mk'' F))) ∧
      (SSi ∩ U).Nonempty := by
  let _ := completeFlagZariskiTopology n K
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  obtain ⟨F', -, hF'eq, ⟨U, hU, hSU⟩, _⟩ := rightMonoidOp_mk_spec
    (isIrreducible_shiftedBorel i) (finite_shiftedBorel_completeFlag_quotient i)
    (isLocallyClosed_shiftedBorel_orbit i) k (v • stdCompleteFlag K n)
  have hQeq : MulAction.orbit (shiftedBorel K i)
      (Quotient.out (rightMonoidOp (isIrreducible_shiftedBorel i)
        (finite_shiftedBorel_completeFlag_quotient i) (isLocallyClosed_shiftedBorel_orbit i) k
        (Quotient.mk'' (v • stdCompleteFlag K n)))) =
      MulAction.orbit (shiftedBorel K i) F' :=
    MulAction.orbit_eq_iff.2 (Quotient.exact' ((Quotient.out_eq' _).trans hF'eq))
  refine ⟨U, hU, hQeq.symm ▸ hSU, ?_⟩
  let q := (Quotient.mk'' (v • stdCompleteFlag K n) :
    MulAction.orbitRel.Quotient (borelLineStab K i) _)
  let u := (shareshianMap K i q).2
  let y := (iCycle i)⁻¹ * u * iCycle i
  have hmemBi : v • stdCompleteFlag K n ∈ MulAction.orbit (shiftedBorel K i)
      (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) := by
    have h1 := shareshianMap_mem_shiftedBorelOrbit K i (v • stdCompleteFlag K n)
    rw [shiftedStdFlag_def, ← mul_smul, ← map_mul] at h1
    simpa only [y, u, q, show iCycle i * ((iCycle i)⁻¹ * u * iCycle i) = u * iCycle i by group]
      using h1
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1 hmemBi)
  have hqv : (Quotient.mk'' (v • stdCompleteFlag K n) :
      MulAction.orbitRel.Quotient (shiftedBorel K i) _) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) :=
    Quotient.sound' hmemBi
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (y.injective.ne hklt.ne) with hlt | hgt
  · have hact : rightMonoidOp (isIrreducible_shiftedBorel i)
        (finite_shiftedBorel_completeFlag_quotient i) (isLocallyClosed_shiftedBorel_orbit i) k
        (Quotient.mk'' (v • stdCompleteFlag K n)) =
        Quotient.mk'' ((v * swapGL K k) • stdCompleteFlag K n) := by
      have hcs : HasRootType (shiftedBorel K i) k (v • stdCompleteFlag K n) .complexStable := by
        have hcs_y := (shiftedBorel_hasRootType_complexStable_iff (K := K) i y k).2 hlt
        rwa [← hb, Subgroup.smul_def, hasRootType_orbit_invariant b.2] at hcs_y
      exact prop_stableandnc_complexStable _ _ _ hcs
    have hmemU : (v * swapGL K k) • stdCompleteFlag K n ∈ U := by
      have h1 : (v * swapGL K k) • stdCompleteFlag K n ∈ MulAction.orbit (shiftedBorel K i) F' :=
        MulAction.mem_orbit_symm.1 (Quotient.exact' (hF'eq.symm.trans hact))
      exact (hSU.symm ▸ h1).2
    refine ⟨(v * swapGL K k) • stdCompleteFlag K n, ?_, hmemU⟩
    rw [parabolicSaturation_orbit]
    exact ⟨1, one_mem _, swapGL K k, swapGL_mem_minimalParabolic K k, by simp⟩
  · have hact : rightMonoidOp (isIrreducible_shiftedBorel i)
        (finite_shiftedBorel_completeFlag_quotient i) (isLocallyClosed_shiftedBorel_orbit i) k
        (Quotient.mk'' (v • stdCompleteFlag K n)) =
        Quotient.mk'' (v • stdCompleteFlag K n) := by
      rw [hqv, shiftedBorel_rightMonoidOp_of_gt i y k hgt, ← hqv]
    have hmemU : v • stdCompleteFlag K n ∈ U := by
      have h1 : v • stdCompleteFlag K n ∈ MulAction.orbit (shiftedBorel K i) F' :=
        MulAction.mem_orbit_symm.1 (Quotient.exact' (hF'eq.symm.trans hact))
      exact (hSU.symm ▸ h1).2
    refine ⟨v • stdCompleteFlag K n, ?_, hmemU⟩
    rw [parabolicSaturation_orbit]; exact ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- Theorem `\label{thm:intertwine}` (right action intertwining):
$\mathrm{Sh}_i(m(s_k) *_R Q) = (m(s_k) *_R w, m(s_k^i) *_R u^i)$. -/
theorem shareshianMap_stabRightMonoidOp [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    shareshianMap K i (stabRightMonoidOp K i k q) =
      (weylRightMonoid k (shareshianMap K i q).1,
        shiftedWeylRightMonoid i k (shareshianMap K i q).2) := by
  let _ := completeFlagZariskiTopology n K
  induction q using Quotient.inductionOn' with | h F =>
  set w := (shareshianMap K i (Quotient.mk'' F)).1
  set u := (shareshianMap K i (Quotient.mk'' F)).2
  set y := (iCycle i)⁻¹ * u * iCycle i
  have hFB : F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := shareshianMap_mem_borelOrbit K i F
  have hFBi : F ∈ MulAction.orbit (shiftedBorel K i)
      (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) := by
    have h1 := shareshianMap_mem_shiftedBorelOrbit K i F
    rw [shiftedStdFlag_def, ← mul_smul, ← map_mul] at h1
    simpa only [y, u, show iCycle i * ((iCycle i)⁻¹ * u * iCycle i) = u * iCycle i by group]
      using h1
  obtain ⟨F', -, hF'eq, ⟨U₀, hU₀, hSU₀⟩, _⟩ := rightMonoidOp_mk_spec
    (isIrreducible_borelLineStab K i) (finite_stab_completeFlag_quotient i)
    (isLocallyClosed_stab_orbit i) k F
  have hSSi_irred := isIrreducible_parabolicSaturation (isIrreducible_borelLineStab K i) k F
  obtain ⟨U₁, hU₁, hSU₁, hmeet₁⟩ := borel_open_meets_stab_right_sat i k F
  obtain ⟨U₂, hU₂, hSU₂, hmeet₂⟩ := shiftedBorel_open_meets_stab_right_sat i k F
  have hS_le_B : borelLineStab K i ≤ TauCeti.upperTriangularGroup (Fin n) K := by
    rw [borelLineStab_def]; exact inf_le_left
  have hS_le_Bi : borelLineStab K i ≤ shiftedBorel K i := by
    rw [← inter_shiftedBorel_eq_borelLineStab K i]; exact inf_le_right
  have hsubB : parabolicSaturation K k (MulAction.orbit (borelLineStab K i) F) ⊆
      parabolicSaturation K k (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F) := by
    rintro x hx; rw [parabolicSaturation_def] at hx ⊢
    obtain ⟨G, ⟨s, rfl⟩, hxG⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨s.1 • F, ⟨⟨s.1, hS_le_B s.2⟩, rfl⟩, hxG⟩
  have hsubBi : parabolicSaturation K k (MulAction.orbit (borelLineStab K i) F) ⊆
      parabolicSaturation K k (MulAction.orbit (shiftedBorel K i) F) := by
    rintro x hx; rw [parabolicSaturation_def] at hx ⊢
    obtain ⟨G, ⟨s, rfl⟩, hxG⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨s.1 • F, ⟨⟨s.1, hS_le_Bi s.2⟩, rfl⟩, hxG⟩
  obtain ⟨z₁, hz₁S, hz₁U₀, hz₁U₁⟩ := hSSi_irred.isPreirreducible U₀ U₁ hU₀ hU₁
    (hSU₀.symm ▸ ⟨F', MulAction.mem_orbit_self F'⟩) hmeet₁
  obtain ⟨z₂, hz₂S, hz₂U₀, hz₂U₂⟩ := hSSi_irred.isPreirreducible U₀ U₂ hU₀ hU₂
    (hSU₀.symm ▸ ⟨F', MulAction.mem_orbit_self F'⟩) hmeet₂
  have hz₁F' : z₁ ∈ MulAction.orbit (borelLineStab K i) F' := hSU₀ ▸ ⟨hz₁S, hz₁U₀⟩
  have hz₂F' : z₂ ∈ MulAction.orbit (borelLineStab K i) F' := hSU₀ ▸ ⟨hz₂S, hz₂U₀⟩
  have hF'B : (Quotient.mk'' F' :
      MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
      rightMonoidOp isIrreducible_upperTriangularGroup finite_borel_completeFlag_quotient
        isLocallyClosed_borel_orbit k (Quotient.mk'' F) := by
    have hz₁_in : z₁ ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (Quotient.out (rightMonoidOp isIrreducible_upperTriangularGroup
          finite_borel_completeFlag_quotient isLocallyClosed_borel_orbit k (Quotient.mk'' F))) :=
      hSU₁ ▸ ⟨hsubB hz₁S, hz₁U₁⟩
    have hz₁_B : z₁ ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F' :=
      let ⟨s, hs⟩ := hz₁F'; ⟨⟨s.1, hS_le_B s.2⟩, hs⟩
    exact (Quotient.sound' hz₁_B).symm.trans ((Quotient.sound' hz₁_in).trans (Quotient.out_eq' _))
  have hF'Bi : (Quotient.mk'' F' : MulAction.orbitRel.Quotient (shiftedBorel K i) _) =
      rightMonoidOp (isIrreducible_shiftedBorel i) (finite_shiftedBorel_completeFlag_quotient i)
        (isLocallyClosed_shiftedBorel_orbit i) k (Quotient.mk'' F) := by
    have hz₂_in : z₂ ∈ MulAction.orbit (shiftedBorel K i)
        (Quotient.out (rightMonoidOp (isIrreducible_shiftedBorel i)
          (finite_shiftedBorel_completeFlag_quotient i) (isLocallyClosed_shiftedBorel_orbit i) k
          (Quotient.mk'' F))) :=
      hSU₂ ▸ ⟨hsubBi hz₂S, hz₂U₂⟩
    have hz₂_Bi : z₂ ∈ MulAction.orbit (shiftedBorel K i) F' :=
      let ⟨s, hs⟩ := hz₂F'; ⟨⟨s.1, hS_le_Bi s.2⟩, hs⟩
    exact (Quotient.sound' hz₂_Bi).symm.trans ((Quotient.sound' hz₂_in).trans (Quotient.out_eq' _))
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  have hF'w : (Quotient.mk'' F' :
      MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) (weylRightMonoid k w) •
        stdCompleteFlag K n) := by
    rw [hF'B, Quotient.sound' hFB]
    rcases lt_or_gt_of_ne (w.injective.ne hklt.ne) with hlt | hgt
    · rw [weylRightMonoid_of_lt hlt, borel_rightMonoidOp_of_lt w k hlt]; rfl
    · rw [weylRightMonoid_of_gt hgt, borel_rightMonoidOp_of_gt w k hgt]
  have hF'u : (Quotient.mk'' F' : MulAction.orbitRel.Quotient (shiftedBorel K i) _) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) (shiftedWeylRightMonoid i k u) •
        shiftedStdFlag K i) := by
    rw [hF'Bi, Quotient.sound' hFBi, shiftedWeylRightMonoid_eq_conj, shiftedStdFlag_def,
      ← mul_smul, ← map_mul, show iCycle i * weylRightMonoid k y * (iCycle i)⁻¹ * iCycle i =
        iCycle i * weylRightMonoid k y by group]
    rcases lt_or_gt_of_ne (y.injective.ne hklt.ne) with hlt | hgt
    · rw [weylRightMonoid_of_lt hlt, shiftedBorel_rightMonoidOp_of_lt i y k hlt]; rfl
    · rw [weylRightMonoid_of_gt hgt, shiftedBorel_rightMonoidOp_of_gt i y k hgt]
  rw [stabRightMonoidOp_def, hF'eq]
  have hB_in := shareshianMap_mem_borelOrbit K i F'
  have hBi_in := shareshianMap_mem_shiftedBorelOrbit K i F'
  refine Prod.ext ?_ ?_
  · have hsame : TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F')).1 •
        stdCompleteFlag K n ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylRightMonoid k w) • stdCompleteFlag K n) :=
      MulAction.orbit_eq_iff.2 (Quotient.exact' hF'w) ▸ MulAction.mem_orbit_symm.1 hB_in
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne)
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ MulAction.mem_orbit_self _)
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ hsame)
  · have hsame : TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F')).2 •
        shiftedStdFlag K i ∈ MulAction.orbit (shiftedBorel K i)
        (TauCeti.permutationGL (k := K) (shiftedWeylRightMonoid i k u) • shiftedStdFlag K i) :=
      MulAction.orbit_eq_iff.2 (Quotient.exact' hF'u) ▸ MulAction.mem_orbit_symm.1 hBi_in
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hsame
    have hb_mem : (b : GL (Fin n) K) ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
      rw [← shiftedBorel_eq_map_conj]; exact b.2
    obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb_mem
    have h1 : (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * (b : GL (Fin n) K) *
        TauCeti.permutationGL (k := K) (iCycle i) = b₀ := by
      rw [← hconj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
    have hact : b₀ • (TauCeti.permutationGL (k := K)
          ((iCycle i)⁻¹ * shiftedWeylRightMonoid i k u * iCycle i) • stdCompleteFlag K n) =
        TauCeti.permutationGL (k := K)
          ((iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' F')).2 * iCycle i) •
          stdCompleteFlag K n := by
      rw [← h1, mul_assoc, mul_smul, mul_smul, map_mul, map_mul, mul_smul, mul_smul,
        ← mul_smul (TauCeti.permutationGL (k := K) (iCycle i)), ← map_mul, mul_inv_cancel,
        map_one, one_smul, ← shiftedStdFlag_def, ← Subgroup.smul_def, hb, shiftedStdFlag_def,
        ← mul_smul, ← mul_smul, map_mul, map_mul, map_inv]
    by_contra hne
    have hne' : (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' F')).2 * iCycle i ≠
        (iCycle i)⁻¹ * shiftedWeylRightMonoid i k u * iCycle i := fun h ↦
      hne (mul_left_cancel (mul_right_cancel h))
    exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne')
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ MulAction.mem_orbit_self _)
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ ⟨⟨b₀, hb₀⟩, hact⟩)

/-- Open dense $B$-orbit $B \cdot (P_{m(s_k) *_L w} \cdot \mathcal{E})$ inside
$P_k \cdot (P_w \cdot \mathcal{E})$. -/
theorem borel_left_open_orbit [Infinite K] (k : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    let _ := completeFlagZariskiTopology n K
    let Y := MulAction.orbit (minimalParabolic n K k)
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n)
    ∃ U : Set (CompleteFlag K n (Fin n → K)), IsOpen U ∧
      Y ∩ U = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) := by
  let _ := glZariskiTopology n K
  let _ := completeFlagZariskiTopology n K
  let π : GL (Fin n) K → CompleteFlag K n (Fin n → K) := fun g ↦ g • stdCompleteFlag K n
  have hπ_cont : Continuous π := continuous_smul_stdCompleteFlag
  have hπ_open : IsOpenMap π := isOpenMap_smul_stdCompleteFlag
  have hB_inv_cell (u : Equiv.Perm (Fin n)) (g : GL (Fin n) K) :
      π g⁻¹ ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) u⁻¹ • stdCompleteFlag K n) ↔
        π g ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) u • stdCompleteFlag K n) := by
    have hiff (x : Equiv.Perm (Fin n)) (h : GL (Fin n) K) :
        π h ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
            (TauCeti.permutationGL (k := K) x • stdCompleteFlag K n) ↔
          ∃ b₁ ∈ TauCeti.upperTriangularGroup (Fin n) K,
            ∃ b₂ ∈ TauCeti.upperTriangularGroup (Fin n) K,
              h = b₁ * TauCeti.permutationGL (k := K) x * b₂ := by
      constructor
      · rintro ⟨⟨b₁, hb₁mem⟩, hb₁⟩
        change b₁ • (TauCeti.permutationGL (k := K) x • stdCompleteFlag K n) =
          h • stdCompleteFlag K n at hb₁
        have hb₂ : (b₁ * TauCeti.permutationGL (k := K) x)⁻¹ * h ∈
            TauCeti.upperTriangularGroup (Fin n) K := by
          rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, ← hb₁,
            ← mul_smul b₁, inv_smul_smul]
        exact ⟨b₁, hb₁mem, _, hb₂, by group⟩
      · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        have hb₂fix : b₂ • stdCompleteFlag K n = stdCompleteFlag K n :=
          MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hb₂)
        refine ⟨⟨b₁, hb₁⟩, ?_⟩
        change b₁ • (TauCeti.permutationGL (k := K) x • stdCompleteFlag K n) =
          (b₁ * TauCeti.permutationGL (k := K) x * b₂) • stdCompleteFlag K n
        rw [mul_smul, mul_smul, hb₂fix]
    rw [hiff, hiff]
    exact ⟨fun ⟨b₁, hb₁, b₂, hb₂, hg⟩ ↦ ⟨b₂⁻¹, inv_mem hb₂, b₁⁻¹, inv_mem hb₁, by
        rw [← inv_inv g, hg, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, inv_inv]; group⟩,
      fun ⟨b₁, hb₁, b₂, hb₂, hg⟩ ↦ ⟨b₂⁻¹, inv_mem hb₂, b₁⁻¹, inv_mem hb₁, by
        rw [hg, _root_.mul_inv_rev, _root_.mul_inv_rev, map_inv]; group⟩⟩
  have hsat_inv (g : GL (Fin n) K) :
      π g⁻¹ ∈ parabolicSaturation K k (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) w⁻¹ • stdCompleteFlag K n)) ↔
        π g ∈ MulAction.orbit (minimalParabolic n K k)
          (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := by
    rw [parabolicSaturation_orbit]
    constructor
    · rintro ⟨b, hb, p, hp, hgp⟩
      have hb₂ : (b * TauCeti.permutationGL (k := K) w⁻¹ * p)⁻¹ * g⁻¹ ∈
          TauCeti.upperTriangularGroup (Fin n) K := by
        rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul]
        change (b * TauCeti.permutationGL (k := K) w⁻¹ * p)⁻¹ • π g⁻¹ = stdCompleteFlag K n
        rw [← hgp, inv_smul_smul]
      set c := (b * TauCeti.permutationGL (k := K) w⁻¹ * p)⁻¹ * g⁻¹
      have hg_eq : g = c⁻¹ * p⁻¹ * TauCeti.permutationGL (k := K) w * b⁻¹ := by
        have h1 : g⁻¹ = b * TauCeti.permutationGL (k := K) w⁻¹ * p * c := by dsimp only [c]; group
        rw [← inv_inv g, h1]; simp only [_root_.mul_inv_rev, map_inv, inv_inv, mul_assoc]
      have hb_fix : b⁻¹ • stdCompleteFlag K n = stdCompleteFlag K n :=
        MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ inv_mem hb)
      refine ⟨⟨c⁻¹ * p⁻¹, mul_mem (upperTriangularGroup_le_minimalParabolic n K k (inv_mem hb₂))
        (inv_mem hp)⟩, ?_⟩
      change (c⁻¹ * p⁻¹) • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) =
        g • stdCompleteFlag K n
      rw [hg_eq, mul_smul (c⁻¹ * p⁻¹ * TauCeti.permutationGL (k := K) w) b⁻¹, hb_fix,
        mul_smul (c⁻¹ * p⁻¹)]
    · rintro ⟨⟨p, hp_mem⟩, hp⟩
      change p • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) =
        g • stdCompleteFlag K n at hp
      have hb : (p * TauCeti.permutationGL (k := K) w)⁻¹ * g ∈
          TauCeti.upperTriangularGroup (Fin n) K := by
        rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, ← hp,
          ← mul_smul p, inv_smul_smul]
      set c := (p * TauCeti.permutationGL (k := K) w)⁻¹ * g
      have hginv : g⁻¹ = c⁻¹ * TauCeti.permutationGL (k := K) w⁻¹ * p⁻¹ := by
        have h1 : g = p * TauCeti.permutationGL (k := K) w * c := by dsimp only [c]; group
        rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev, map_inv]; group
      exact ⟨c⁻¹, inv_mem hb, p⁻¹, inv_mem hp_mem, by rw [← hginv]⟩
  obtain ⟨F', -, hF'eq, ⟨V, hV, hSV⟩, _⟩ := rightMonoidOp_mk_spec
    isIrreducible_upperTriangularGroup finite_borel_completeFlag_quotient
    isLocallyClosed_borel_orbit k (TauCeti.permutationGL (k := K) w⁻¹ • stdCompleteFlag K n)
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  have hright_eq : rightMonoidOp isIrreducible_upperTriangularGroup
      finite_borel_completeFlag_quotient isLocallyClosed_borel_orbit k
      (Quotient.mk'' (TauCeti.permutationGL (k := K) w⁻¹ • stdCompleteFlag K n)) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) (weylLeftMonoid k w)⁻¹ •
        stdCompleteFlag K n) := by
    rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hlt | hgt
    · rw [weylLeftMonoid_of_lt hlt, _root_.mul_inv_rev, simpleSwap, Equiv.swap_inv,
        borel_rightMonoidOp_of_lt w⁻¹ k hlt]
    · rw [weylLeftMonoid_of_gt hgt, borel_rightMonoidOp_of_gt w⁻¹ k hgt]
  have hQ_eq : MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F' =
      MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylLeftMonoid k w)⁻¹ • stdCompleteFlag K n) :=
    MulAction.orbit_eq_iff.2 (Quotient.exact' (hF'eq.symm.trans hright_eq))
  rw [hQ_eq] at hSV
  let W : Set (GL (Fin n) K) := (glInvHomeomorph n K) ⁻¹' (π ⁻¹' V)
  have hW_open : IsOpen W := (hV.preimage hπ_cont).preimage (glInvHomeomorph n K).continuous
  have hW_mem (g : GL (Fin n) K) : g ∈ W ↔ π g⁻¹ ∈ V := by
    simp only [W, Set.mem_preimage, glInvHomeomorph_apply]
  refine ⟨π '' W, hπ_open W hW_open, ?_⟩
  ext F; obtain ⟨g, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  simp only [Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨hgY, g', hg'W, hg'eq⟩
    have hg'_in_sat : π g'⁻¹ ∈ parabolicSaturation K k
        (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) w⁻¹ • stdCompleteFlag K n)) :=
      (hsat_inv g').2 (hg'eq.symm ▸ hgY)
    have hg'_in_orb : π g'⁻¹ ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylLeftMonoid k w)⁻¹ • stdCompleteFlag K n) :=
      hSV ▸ ⟨hg'_in_sat, (hW_mem g').1 hg'W⟩
    exact hg'eq ▸ (hB_inv_cell (weylLeftMonoid k w) g').1 hg'_in_orb
  · intro hg_in
    have hg_inv_in := (hB_inv_cell (weylLeftMonoid k w) g).2 hg_in
    have hg_sv : π g⁻¹ ∈ parabolicSaturation K k
        (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) w⁻¹ • stdCompleteFlag K n)) ∩ V :=
      hSV.symm ▸ hg_inv_in
    exact ⟨(hsat_inv g).1 hg_sv.1, ⟨g, (hW_mem g).2 hg_sv.2, rfl⟩⟩

/-- For $k \in \mathfrak{S}_i$, $\mathrm{Stab}_{P_k}([e_i])$ is contained in the shifted minimal
parabolic subgroup $P_{k'}^i = \sigma_i P_{k'} \sigma_i^{-1}$ where
$k' = \mathrm{extraRootToShiftedIdx}\,k\,h_k$. -/
theorem leftParabolicLineStab_le_shiftedParabolic {i : Fin n} {k : Fin (n - 1)}
    (hk : IsLeftExtraRoot i k) {s : GL (Fin n) K} (hs : s ∈ leftParabolicLineStab K i k) :
    (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * s *
        TauCeti.permutationGL (k := K) (iCycle i) ∈
      minimalParabolic n K (extraRootToShiftedIdx k hk) := by
  let k' := extraRootToShiftedIdx k hk
  obtain ⟨hsP, hscol⟩ := (mem_leftParabolicLineStab_iff i k).1 hs
  rw [mem_minimalParabolic_iff]
  intro r c hcr hnot
  have hconj := TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K) (iCycle i) s r c
  rw [hconj]
  by_cases hc0 : c.val = 0
  · have hci : iCycle i c = i := by
      have : c = ⟨0, Nat.zero_lt_of_lt c.isLt⟩ := Fin.ext hc0
      rw [this]; cases n with
      | zero => exact c.elim0
      | succ m => exact iCycle_apply_zero i
    rw [hci]
    exact hscol (iCycle i r) fun h ↦ (ne_of_gt hcr) ((iCycle i).injective (h.trans hci.symm))
  · have hri_ne0 : r.val ≠ 0 := by have : c.val < r.val := hcr; omega
    have hlt_ord : iCycle i c < iCycle i r := by
      rcases le_or_gt c i with hci | hci <;> rcases le_or_gt r i with hri | hri
      · rw [iCycle_apply_of_pos_le (Nat.pos_of_ne_zero hc0) hci,
          iCycle_apply_of_pos_le (Nat.pos_of_ne_zero hri_ne0) hri]
        exact Fin.lt_def.2 (by dsimp; have : c.val < r.val := hcr; omega)
      · rw [iCycle_apply_of_pos_le (Nat.pos_of_ne_zero hc0) hci, iCycle_apply_of_gt hri]
        exact Fin.lt_def.2 (by
          dsimp; have : c.val ≤ i.val := hci; have : i.val < r.val := hri; omega)
      · exact absurd (lt_of_le_of_lt hri hci) (not_lt_of_gt hcr)
      · rw [iCycle_apply_of_gt hci, iCycle_apply_of_gt hri]; exact hcr
    refine mem_minimalParabolic_iff.1 hsP (iCycle i r) (iCycle i c) hlt_ord fun ⟨hrk, hck⟩ ↦
      hnot ?_
    by_cases hlti : k.val + 1 < i.val
    · have hk' : k'.val = k.val + 1 := by simp [k', extraRootToShiftedIdx, hlti]
      have hc_le : c ≤ i := by
        by_contra hgt; push Not at hgt
        rw [iCycle_apply_of_gt hgt] at hck; have : i.val < c.val := hgt; omega
      have hr_le : r ≤ i := by
        by_contra hgt; push Not at hgt
        rw [iCycle_apply_of_gt hgt] at hrk; have : i.val < r.val := hgt; omega
      rw [iCycle_apply_of_pos_le (Nat.pos_of_ne_zero hc0) hc_le] at hck
      rw [iCycle_apply_of_pos_le (Nat.pos_of_ne_zero hri_ne0) hr_le] at hrk
      dsimp at hck hrk; omega
    · have hgti : i.val < k.val := hk.resolve_left hlti
      have hk' : k'.val = k.val := by simp [k', extraRootToShiftedIdx, hlti]
      have hc_gt : i < c := by
        by_contra hle; push Not at hle
        rw [iCycle_apply_of_pos_le (Nat.pos_of_ne_zero hc0) hle] at hck
        have : c.val ≤ i.val := hle; dsimp at hck; omega
      have hr_gt : i < r := lt_trans hc_gt hcr
      rw [iCycle_apply_of_gt hc_gt] at hck; rw [iCycle_apply_of_gt hr_gt] at hrk
      omega

/-- Left Bruhat-cell advance $(s_k b) \cdot (P_w \cdot \mathcal{E}) \in
B \cdot (P_{s_k w} \cdot \mathcal{E})$ when $w^{-1}(k) < w^{-1}(k + 1)$. -/
theorem swapGL_mul_borel_permFlag_mem_borelOrbit (k : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (hlt : w⁻¹ ⟨k.val, by omega⟩ < w⁻¹ ⟨k.val + 1, by omega⟩)
    {b : GL (Fin n) K} (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) K) :
    (swapGL K k * b) • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) ∈
      MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (simpleSwap k * w) • stdCompleteFlag K n) := by
  let k₀ : Fin n := ⟨k.val, by omega⟩; let k₁ : Fin n := ⟨k.val + 1, by omega⟩
  have hkk : k₀ < k₁ := Fin.lt_def.2 (Nat.lt_succ_self k.val)
  have hdiag : (b : Matrix (Fin n) (Fin n) K) k₀ k₀ ≠ 0 := by
    have hval := TauCeti.UpperTriangularGroup.diag_apply_val
      (⟨b, hb⟩ : TauCeti.upperTriangularGroup (Fin n) K) k₀
    change ((TauCeti.UpperTriangularGroup.diag
      (⟨b, hb⟩ : TauCeti.upperTriangularGroup (Fin n) K) k₀ : Kˣ) : K) = _ at hval
    rw [← hval]
    exact (TauCeti.UpperTriangularGroup.diag
      (⟨b, hb⟩ : TauCeti.upperTriangularGroup (Fin n) K) k₀).ne_zero
  set t : K := ((b : Matrix (Fin n) (Fin n) K) k₀ k₀)⁻¹ * (b : Matrix (Fin n) (Fin n) K) k₀ k₁
  let u : GL (Fin n) K := block2GL k (upperRightHom t)
  have hu_apply (r c : Fin n) : (u : Matrix (Fin n) (Fin n) K) r c =
      if r = c then 1 else if r = k₀ ∧ c = k₁ then t else 0 := by
    change block2Mat k (upperRightHom t).1 r c = _
    by_cases hr0 : r = k₀
    · subst hr0
      by_cases hc0 : c = k₀
      · subst hc0; simp [block2Mat, k₀, upperRightHom]
      · by_cases hc1 : c = k₁
        · subst hc1; simp [block2Mat, k₀, k₁, hkk.ne, upperRightHom]
        · have hc0' : c.val ≠ k.val := fun h ↦ hc0 (Fin.ext h)
          have hc1' : c.val ≠ k.val + 1 := fun h ↦ hc1 (Fin.ext h)
          simp [block2Mat, k₀, hc0', hc1', Ne.symm hc0, hc1]
    · by_cases hr1 : r = k₁
      · subst hr1
        by_cases hc0 : c = k₀
        · subst hc0; simp [block2Mat, k₀, k₁, hkk.ne', upperRightHom]
        · by_cases hc1 : c = k₁
          · subst hc1; simp [block2Mat, k₁, upperRightHom]
          · have hc0' : c.val ≠ k.val := fun h ↦ hc0 (Fin.ext h)
            have hc1' : c.val ≠ k.val + 1 := fun h ↦ hc1 (Fin.ext h)
            simp [block2Mat, k₁, hc0', hc1', Ne.symm hc1, hkk.ne']
      · have hr0' : r.val ≠ k.val := fun h ↦ hr0 (Fin.ext h)
        have hr1' : r.val ≠ k.val + 1 := fun h ↦ hr1 (Fin.ext h)
        by_cases hrc : r = c
        · subst hrc; simp [block2Mat, hr0', hr1']
        · simp [block2Mat, hr0', hr1', hrc, hr0]
  have hu_mem : u ∈ TauCeti.upperTriangularGroup (Fin n) K := by
    rw [TauCeti.UpperTriangularGroup.mem_iff]; intro r c hcr; rw [hu_apply]
    have hne : r ≠ c := ne_of_gt hcr
    have hnot : ¬ (r = k₀ ∧ c = k₁) := fun ⟨hr, hc⟩ ↦ not_lt_of_gt hcr (hr ▸ hc ▸ hkk)
    simp [hne, hnot]
  have hu_conj_B : (TauCeti.permutationGL (k := K) w)⁻¹ * u * TauCeti.permutationGL (k := K) w ∈
      TauCeti.upperTriangularGroup (Fin n) K := by
    rw [TauCeti.UpperTriangularGroup.mem_iff]; intro r c hcr
    rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K) w u r c, hu_apply]
    have hne : w r ≠ w c := fun h ↦ ne_of_gt hcr (w.injective h)
    simp only [hne, ↓reduceIte, ite_eq_right_iff]; rintro ⟨hr, hc⟩
    have hr' : r = w⁻¹ k₀ := by rw [← hr]; exact (w.symm_apply_apply r).symm
    have hc' : c = w⁻¹ k₁ := by rw [← hc]; exact (w.symm_apply_apply c).symm
    exact absurd (hr' ▸ hc' ▸ hcr) (not_lt_of_gt hlt)
  let b' : GL (Fin n) K := b * u⁻¹
  have hb'B : b' ∈ TauCeti.upperTriangularGroup (Fin n) K := mul_mem hb (inv_mem hu_mem)
  have hb'01 : (b' : Matrix (Fin n) (Fin n) K) k₀ k₁ = 0 := by
    have hproj : minimalParabolicToGL2 n K k
        ⟨b', upperTriangularGroup_le_minimalParabolic n K k hb'B⟩ =
        minimalParabolicToGL2 n K k ⟨b, upperTriangularGroup_le_minimalParabolic n K k hb⟩ *
        (upperRightHom t)⁻¹ := by
      have heq : (⟨b', upperTriangularGroup_le_minimalParabolic n K k hb'B⟩ :
          minimalParabolic n K k) =
          ⟨b, upperTriangularGroup_le_minimalParabolic n K k hb⟩ *
          (⟨u, block2GL_mem_minimalParabolic k (upperRightHom t)⟩ : minimalParabolic n K k)⁻¹ :=
        Subtype.ext rfl
      rw [heq, map_mul, map_inv, minimalParabolicToGL2_block2GL]
    have h01 := congrArg (fun A : GL (Fin 2) K ↦ (A : Matrix (Fin 2) (Fin 2) K) 0 1) hproj
    have hinv : (upperRightHom t)⁻¹ = upperRightHom (-t) :=
      inv_eq_of_mul_eq_one_right (by rw [← (upperRightHom (R := K)).map_add_eq_mul, add_neg_cancel,
        (upperRightHom (R := K)).map_zero_eq_one])
    rw [hinv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, minimalParabolicToGL2_apply,
      minimalParabolicToGL2_apply, minimalParabolicToGL2_apply] at h01
    have hu01 : ((upperRightHom (-t) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 = -t := rfl
    have hu11 : ((upperRightHom (-t) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := rfl
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hu01, hu11] at h01
    change (b' : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ = 0
    rw [h01]; dsimp only [t, k₀, k₁]
    have hmul := mul_inv_cancel₀ hdiag
    calc (b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ *
            -(((b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩)⁻¹ *
              (b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) +
          (b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ * 1
        = -(((b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ *
            ((b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩)⁻¹) *
            (b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) +
          (b : Matrix (Fin n) (Fin n) K) ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by ring
      _ = 0 := by rw [hmul, one_mul, neg_add_cancel]
  have hsw_eq : swapGL K k = TauCeti.permutationGL (k := K) (simpleSwap k) := swapGL_def K k
  have hsb's_B : swapGL K k * b' * swapGL K k ∈ TauCeti.upperTriangularGroup (Fin n) K := by
    rw [TauCeti.UpperTriangularGroup.mem_iff]; intro r c hcr
    have hsw_inv : (TauCeti.permutationGL (k := K) (simpleSwap k))⁻¹ = swapGL K k :=
      inv_eq_of_mul_eq_one_right (by rw [swapGL_def, ← map_mul, simpleSwap, Equiv.swap_mul_self,
        map_one])
    have hconj : ((swapGL K k * b' * swapGL K k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r c =
        (b' : Matrix (Fin n) (Fin n) K) (simpleSwap k r) (simpleSwap k c) := by
      have h1 := TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K)
        (simpleSwap k) b' r c
      rwa [hsw_inv, ← hsw_eq] at h1
    rw [hconj]
    by_cases hrc : r = k₁ ∧ c = k₀
    · rw [hrc.1, hrc.2, simpleSwap, Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hb'01
    · refine TauCeti.UpperTriangularGroup.mem_iff.1 hb'B ?_
      have hcrv : c.val < r.val := hcr
      by_cases hr0 : r = k₀
      · subst hr0; have hc0 : c ≠ k₀ := ne_of_lt hcr
        have hc1 : c ≠ k₁ := fun h ↦ by subst h; omega
        rw [simpleSwap, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc0 hc1]
        exact Fin.lt_def.2 (by dsimp [k₀, k₁] at *; omega)
      · by_cases hr1 : r = k₁
        · subst hr1; have hc0 : c ≠ k₀ := fun h ↦ hrc ⟨rfl, h⟩
          have hc1 : c ≠ k₁ := ne_of_lt hcr
          rw [simpleSwap, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hc0 hc1]
          have hc0v : c.val ≠ k.val := fun h ↦ hc0 (Fin.ext h)
          exact Fin.lt_def.2 (by dsimp [k₀, k₁] at *; omega)
        · by_cases hc0 : c = k₀
          · subst hc0; rw [simpleSwap, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
            have hr1v : r.val ≠ k.val + 1 := fun h ↦ hr1 (Fin.ext h)
            exact Fin.lt_def.2 (by dsimp [k₀, k₁] at *; omega)
          · by_cases hc1 : c = k₁
            · subst hc1
              rw [simpleSwap, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
              exact Fin.lt_def.2 (by dsimp [k₀, k₁] at *; omega)
            · rw [simpleSwap, Equiv.swap_apply_of_ne_of_ne hr0 hr1,
                Equiv.swap_apply_of_ne_of_ne hc0 hc1]; exact hcr
  refine ⟨⟨swapGL K k * b' * swapGL K k, hsb's_B⟩, ?_⟩
  have hufix : ((TauCeti.permutationGL (k := K) w)⁻¹ * u * TauCeti.permutationGL (k := K) w) •
      stdCompleteFlag K n = stdCompleteFlag K n :=
    MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hu_conj_B)
  have hsw2 : swapGL K k * swapGL K k = 1 := by
    rw [swapGL_def, ← map_mul, Equiv.swap_mul_self, map_one]
  change (swapGL K k * b' * swapGL K k) • (TauCeti.permutationGL (k := K) (simpleSwap k * w) •
    stdCompleteFlag K n) = _
  conv_lhs => rw [← hufix]
  rw [map_mul, ← hsw_eq, ← mul_smul, ← mul_smul, ← mul_smul]
  congr 1; calc
    swapGL K k * b' * swapGL K k * (swapGL K k * TauCeti.permutationGL (k := K) w) *
        ((TauCeti.permutationGL (k := K) w)⁻¹ * u * TauCeti.permutationGL (k := K) w)
      = swapGL K k * b' * (swapGL K k * swapGL K k) *
          (TauCeti.permutationGL (k := K) w * (TauCeti.permutationGL (k := K) w)⁻¹) * u *
          TauCeti.permutationGL (k := K) w := by group
    _ = swapGL K k * b * TauCeti.permutationGL (k := K) w := by
        rw [hsw2, mul_inv_cancel, mul_one, mul_one]; dsimp only [b']; group

/-- Theorem `\label{thm:intertwine}` (left action intertwining, `\label{eq:leftmsainter}`--
`\label{eq:firstinc}`): for $k \in \mathfrak{S}_i$,
$\mathrm{Sh}_i(m(s_k) *_L Q) = (m(s_k) *_L w, m(s_k) *_L u^i)$. -/
theorem shareshianMap_stabLeftMonoidOp [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (hk : IsLeftExtraRoot i k)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    shareshianMap K i (stabLeftMonoidOp K i k hk q) =
      (weylLeftMonoid k (shareshianMap K i q).1,
        shiftedWeylLeftMonoid i (extraRootToShiftedIdx k hk) (shareshianMap K i q).2) := by
  let _ := completeFlagZariskiTopology n K
  induction q using Quotient.inductionOn' with | h F =>
  set w := (shareshianMap K i (Quotient.mk'' F)).1
  set u := (shareshianMap K i (Quotient.mk'' F)).2
  set y := (iCycle i)⁻¹ * u * iCycle i
  set k' := extraRootToShiftedIdx k hk
  have hFB : F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := shareshianMap_mem_borelOrbit K i F
  have hFBi : F ∈ MulAction.orbit (shiftedBorel K i)
      (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) := by
    have h1 := shareshianMap_mem_shiftedBorelOrbit K i F
    rw [shiftedStdFlag_def, ← mul_smul, ← map_mul] at h1
    simpa only [y, u, show iCycle i * ((iCycle i)⁻¹ * u * iCycle i) = u * iCycle i by group]
      using h1
  obtain ⟨F', -, hF'eq, ⟨U₀, hU₀, hYU₀⟩, _⟩ := stabLeftMonoidOp_mk_spec i k hk F
  have hY_irred := isIrreducible_leftParabolicLineStab_orbit i k F
  have hS_le_B : borelLineStab K i ≤ TauCeti.upperTriangularGroup (Fin n) K := by
    rw [borelLineStab_def]; exact inf_le_left
  have hS_le_Bi : borelLineStab K i ≤ shiftedBorel K i := by
    rw [← inter_shiftedBorel_eq_borelLineStab K i]; exact inf_le_right
  obtain ⟨U₁, hU₁, hPU₁⟩ := borel_left_open_orbit (K := K) k w
  have hY_sub_PB : MulAction.orbit (leftParabolicLineStab K i k) F ⊆
      MulAction.orbit (minimalParabolic n K k)
        (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFB
    have hsP : s.1 ∈ minimalParabolic n K k := ((mem_leftParabolicLineStab_iff i k).1 s.2).1
    refine ⟨⟨s.1 * b.1, mul_mem hsP (upperTriangularGroup_le_minimalParabolic n K k b.2)⟩, ?_⟩
    change (s.1 * b.1) • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) = s.1 • F
    rw [mul_smul, ← Subgroup.smul_def b, hb]
  have hklt : (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  have hmeet₁ : (MulAction.orbit (leftParabolicLineStab K i k) F ∩ U₁).Nonempty := by
    rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hlt | hgt
    · obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFB
      have hsF_in_B : swapGL K k • F ∈
          MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
            (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) := by
        rw [weylLeftMonoid_of_lt hlt, ← hb, Subgroup.smul_def, ← mul_smul]
        exact swapGL_mul_borel_permFlag_mem_borelOrbit k w hlt b.2
      refine ⟨swapGL K k • F, ⟨⟨swapGL K k, swapGL_mem_leftParabolicLineStab hk⟩, rfl⟩,
        (hPU₁.symm ▸ hsF_in_B).2⟩
    · rw [weylLeftMonoid_of_gt hgt] at hPU₁
      exact ⟨F, MulAction.mem_orbit_self F, (hPU₁.symm ▸ hFB).2⟩
  obtain ⟨U₂', hU₂', hPU₂'⟩ := borel_left_open_orbit (K := K) k' y
  let φ := completeFlagLeftMulHomeomorph (K := K) (TauCeti.permutationGL (k := K) (iCycle i))
  let U₂ : Set (CompleteFlag K n (Fin n → K)) := φ '' U₂'
  have hU₂ : IsOpen U₂ := φ.isOpenMap U₂' hU₂'
  have hY_sub_PBi : MulAction.orbit (leftParabolicLineStab K i k) F ⊆
      φ '' MulAction.orbit (minimalParabolic n K k')
        (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFBi
    have hs' := leftParabolicLineStab_le_shiftedParabolic hk s.2
    have hb_mem : b.1 ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
      rw [← shiftedBorel_eq_map_conj]; exact b.2
    obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb_mem
    have hb_eq : (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * b.1 *
        TauCeti.permutationGL (k := K) (iCycle i) = b₀ := by
      rw [← hconj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
    have hb' : (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * b.1 *
        TauCeti.permutationGL (k := K) (iCycle i) ∈ TauCeti.upperTriangularGroup (Fin n) K :=
      hb_eq ▸ hb₀
    refine ⟨_, ⟨⟨_, mul_mem hs' (upperTriangularGroup_le_minimalParabolic n K k' hb')⟩, rfl⟩, ?_⟩
    rw [completeFlagLeftMulHomeomorph_apply]
    change TauCeti.permutationGL (k := K) (iCycle i) • (((TauCeti.permutationGL (k := K)
      (iCycle i))⁻¹ * s.1 * TauCeti.permutationGL (k := K) (iCycle i) *
      ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * b.1 *
        TauCeti.permutationGL (k := K) (iCycle i))) •
      (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n)) = s.1 • F
    rw [← hb, Subgroup.smul_def, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    congr 1; rw [map_mul (TauCeti.permutationGL (k := K)) (iCycle i) y]; group
  have hmeet₂ : (MulAction.orbit (leftParabolicLineStab K i k) F ∩ U₂).Nonempty := by
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFBi
    have hb_mem : b.1 ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
      rw [← shiftedBorel_eq_map_conj]; exact b.2
    obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb_mem
    have hF_pull : φ.symm F = b₀ • (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n) := by
      rw [completeFlagLeftMulHomeomorph_symm_apply]
      rw [← hb, Subgroup.smul_def, ← hconj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
        ← mul_smul, ← mul_smul, ← mul_smul]
      congr 1; group
    have hk'lt : (⟨k'.val, by omega⟩ : Fin n) < ⟨k'.val + 1, by omega⟩ :=
      Fin.lt_def.2 (Nat.lt_succ_self k'.val)
    rcases lt_or_gt_of_ne (y⁻¹.injective.ne hk'lt.ne) with hlt | hgt
    · have hs_conj : (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * swapGL K k *
          TauCeti.permutationGL (k := K) (iCycle i) = swapGL K k' := by
        rw [swapGL_def, swapGL_def, ← map_inv, ← map_mul, ← map_mul]
        congr 1
        have hss := shiftedSimpleSwap_extraRootToShiftedIdx k hk
        rw [shiftedSimpleSwap] at hss
        change (iCycle i)⁻¹ * simpleSwap k * iCycle i = simpleSwap k'
        rw [← hss]; dsimp only [k']; group
      have hsF_pull : φ.symm (swapGL K k • F) ∈
          MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
            (TauCeti.permutationGL (k := K) (weylLeftMonoid k' y) • stdCompleteFlag K n) := by
        rw [weylLeftMonoid_of_lt hlt]
        have heq : φ.symm (swapGL K k • F) =
            (swapGL K k' * b₀) • (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n) := by
          rw [mul_smul, ← hF_pull, ← hs_conj, completeFlagLeftMulHomeomorph_symm_apply,
            completeFlagLeftMulHomeomorph_symm_apply, ← mul_smul, ← mul_smul]
          congr 1; group
        rw [heq]; exact swapGL_mul_borel_permFlag_mem_borelOrbit k' y hlt hb₀
      refine ⟨swapGL K k • F, ⟨⟨swapGL K k, swapGL_mem_leftParabolicLineStab hk⟩, rfl⟩,
        ⟨φ.symm (swapGL K k • F), (hPU₂'.symm ▸ hsF_pull).2, φ.apply_symm_apply _⟩⟩
    · rw [weylLeftMonoid_of_gt hgt] at hPU₂'
      have hF_in : φ.symm F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n) := ⟨⟨b₀, hb₀⟩, hF_pull.symm⟩
      exact ⟨F, MulAction.mem_orbit_self F,
        ⟨φ.symm F, (hPU₂'.symm ▸ hF_in).2, φ.apply_symm_apply F⟩⟩
  obtain ⟨z₁, hz₁Y, hz₁U₀, hz₁U₁⟩ := hY_irred.isPreirreducible U₀ U₁ hU₀ hU₁
    (hYU₀.symm ▸ ⟨F', MulAction.mem_orbit_self F'⟩) hmeet₁
  obtain ⟨z₂, hz₂Y, hz₂U₀, hz₂U₂⟩ := hY_irred.isPreirreducible U₀ U₂ hU₀ hU₂
    (hYU₀.symm ▸ ⟨F', MulAction.mem_orbit_self F'⟩) hmeet₂
  have hF'w : F' ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) := by
    have hz₁_B : z₁ ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) :=
      hPU₁ ▸ ⟨hY_sub_PB hz₁Y, hz₁U₁⟩
    have hz₁_F' : z₁ ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F' := by
      have hz₁S : z₁ ∈ MulAction.orbit (borelLineStab K i) F' := hYU₀ ▸ ⟨hz₁Y, hz₁U₀⟩
      obtain ⟨s, hs⟩ := hz₁S
      exact ⟨⟨s.1, hS_le_B s.2⟩, hs⟩
    exact MulAction.orbit_eq_iff.2 hz₁_B ▸ MulAction.mem_orbit_symm.1 hz₁_F'
  have hF'u : F' ∈ MulAction.orbit (shiftedBorel K i)
      (TauCeti.permutationGL (k := K) (shiftedWeylLeftMonoid i k' u) • shiftedStdFlag K i) := by
    obtain ⟨z₂', hz₂'U₂', rfl⟩ := hz₂U₂
    have hz₂'_P : z₂' ∈ MulAction.orbit (minimalParabolic n K k')
        (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n) := by
      obtain ⟨z'', hz'', heq⟩ := hY_sub_PBi hz₂Y
      rwa [← φ.injective heq]
    have hz₂'_B : z₂' ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylLeftMonoid k' y) • stdCompleteFlag K n) :=
      hPU₂' ▸ ⟨hz₂'_P, hz₂'U₂'⟩
    have hz₂_Bi : φ z₂' ∈ MulAction.orbit (shiftedBorel K i)
        (TauCeti.permutationGL (k := K) (shiftedWeylLeftMonoid i k' u) • shiftedStdFlag K i) := by
      obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hz₂'_B
      have hb_conj_mem : TauCeti.permutationGL (k := K) (iCycle i) * b.1 *
          (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ ∈ shiftedBorel K i := by
        rw [shiftedBorel_eq_map_conj]
        exact Subgroup.mem_map.2 ⟨b.1, b.2, rfl⟩
      refine ⟨⟨TauCeti.permutationGL (k := K) (iCycle i) * b.1 *
          (TauCeti.permutationGL (k := K) (iCycle i))⁻¹, hb_conj_mem⟩, ?_⟩
      rw [completeFlagLeftMulHomeomorph_apply]
      change (TauCeti.permutationGL (k := K) (iCycle i) * b.1 *
          (TauCeti.permutationGL (k := K) (iCycle i))⁻¹) •
        (TauCeti.permutationGL (k := K) (shiftedWeylLeftMonoid i k' u) • shiftedStdFlag K i) =
        TauCeti.permutationGL (k := K) (iCycle i) • z₂'
      rw [← hb, Subgroup.smul_def, shiftedWeylLeftMonoid_eq_conj, shiftedStdFlag_def,
        ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, map_mul, map_mul, map_inv]
      congr 1; dsimp only [y]; group
    have hz₂_F' : φ z₂' ∈ MulAction.orbit (shiftedBorel K i) F' := by
      have hz₂S : φ z₂' ∈ MulAction.orbit (borelLineStab K i) F' := hYU₀ ▸ ⟨hz₂Y, hz₂U₀⟩
      obtain ⟨s, hs⟩ := hz₂S
      exact ⟨⟨s.1, hS_le_Bi s.2⟩, hs⟩
    exact MulAction.orbit_eq_iff.2 hz₂_Bi ▸ MulAction.mem_orbit_symm.1 hz₂_F'
  rw [hF'eq]
  have hB_in := shareshianMap_mem_borelOrbit K i F'
  have hBi_in := shareshianMap_mem_shiftedBorelOrbit K i F'
  refine Prod.ext ?_ ?_
  · have hsame : TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F')).1 •
        stdCompleteFlag K n ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) :=
      MulAction.orbit_eq_iff.2 hF'w ▸ MulAction.mem_orbit_symm.1 hB_in
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne)
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ MulAction.mem_orbit_self _)
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ hsame)
  · have hsame : TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F')).2 •
        shiftedStdFlag K i ∈ MulAction.orbit (shiftedBorel K i)
        (TauCeti.permutationGL (k := K) (shiftedWeylLeftMonoid i k' u) • shiftedStdFlag K i) :=
      MulAction.orbit_eq_iff.2 hF'u ▸ MulAction.mem_orbit_symm.1 hBi_in
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hsame
    have hb_mem : (b : GL (Fin n) K) ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
      rw [← shiftedBorel_eq_map_conj]; exact b.2
    obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb_mem
    have h1 : (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * (b : GL (Fin n) K) *
        TauCeti.permutationGL (k := K) (iCycle i) = b₀ := by
      rw [← hconj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
    have hact : b₀ • (TauCeti.permutationGL (k := K)
          ((iCycle i)⁻¹ * shiftedWeylLeftMonoid i k' u * iCycle i) • stdCompleteFlag K n) =
        TauCeti.permutationGL (k := K)
          ((iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' F')).2 * iCycle i) •
          stdCompleteFlag K n := by
      rw [← h1, mul_assoc, mul_smul, mul_smul, map_mul, map_mul, mul_smul, mul_smul,
        ← mul_smul (TauCeti.permutationGL (k := K) (iCycle i)), ← map_mul, mul_inv_cancel,
        map_one, one_smul, ← shiftedStdFlag_def, ← Subgroup.smul_def, hb, shiftedStdFlag_def,
        ← mul_smul, ← mul_smul, map_mul, map_mul, map_inv]
    by_contra hne
    have hne' : (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' F')).2 * iCycle i ≠
        (iCycle i)⁻¹ * shiftedWeylLeftMonoid i k' u * iCycle i := fun h ↦
      hne (mul_left_cancel (mul_right_cancel h))
    exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne')
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ MulAction.mem_orbit_self _)
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ ⟨⟨b₀, hb₀⟩, hact⟩)

/-- Theorem `\label{thm:intertwine}` (and Theorem `\label{thm:intromonoid}`), Equation
`\label{eq:Shinter}`: $\mathrm{Sh}_i$ intertwines the extended monoid action by
$\mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$ with the restricted diagonal monoid action. -/
theorem shareshianMap_extendedMonoidOp [Infinite K] (i : Fin n) (α : ExtendedRoot n i)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    shareshianMap K i (stabExtendedMonoidOp K i α q) =
      diagExtendedMonoidOp i α (shareshianMap K i q) := by
  cases α with
  | inl k =>
    rw [stabExtendedMonoidOp_inl]
    exact shareshianMap_stabLeftMonoidOp i k.1 k.2 q
  | inr k =>
    rw [stabExtendedMonoidOp_inr]
    exact shareshianMap_stabRightMonoidOp i k q

/-- Theorem `\label{thm:intertwine}` (invariance of $\mathcal{S}p_i$): the restricted diagonal
monoid action preserves the set of $i$-Shareshian pairs. -/
theorem isShareshianPair_diagExtendedMonoidOp (i : Fin n) (α : ExtendedRoot n i)
    {w u : Equiv.Perm (Fin n)} (h : IsShareshianPair i w u) :
    IsShareshianPair i (diagExtendedMonoidOp i α (w, u)).1
      (diagExtendedMonoidOp i α (w, u)).2 := by
  obtain ⟨q, hq⟩ := (mem_range_shareshianMap_iff ℚ i w u).2 h
  refine (mem_range_shareshianMap_iff ℚ i _ _).1 ⟨stabExtendedMonoidOp ℚ i α q, ?_⟩
  rw [shareshianMap_extendedMonoidOp, hq]

end IntertwiningTheorem

end Papers.arxiv_2502_10912
