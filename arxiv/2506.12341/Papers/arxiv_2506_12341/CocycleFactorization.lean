module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.CocycleConstruction

import Mathlib.Tactic.Abel

/-!
# Factorization of Constructed Cocycles and Central $2$-Cocycle Theorem

Necessary and sufficient conditions `[2.22]`–`[2.23]` for the recursive cocycle candidate
$f : \mathcal{S}_Y \times H \to I$ (and $\mathcal{M}_Y \times H \to I$) to factor through
$H \times H$, the induced normalized $2$-cochain `fConstructed`, and the central $2$-cocycle
theorem.

## Main declarations

- `fConstructed`, `fConstructed_zero_left`, `fConstructed_zero_right`, `fConstructed_piY`,
  `fConstructed_mulBasis_addBasis`: induced normalized $2$-cochain on $H \times H$.
- `fMagma_factors_iff`, `fSemigroup_factors_iff`: necessary and sufficient factorization criteria
  `[2.22]`–`[2.23]`.
- `stdSymmCocycleOn_pair_neg_fConstructed_mem_twoCocycles`: central $2$-cocycle theorem.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Section 2.2.2
(`Construction of cocycles`, lines 1069–1112):
- Proposition (`\label{factorizacion}`, `[2.22]`–`[2.23]`): `fMagma_factors_iff`,
  `fSemigroup_factors_iff`.
- Theorem: `fConstructed`, `fConstructed_piY`,
  `fConstructed_mulBasis_addBasis`, `stdSymmCocycleOn_pair_neg_fConstructed_mem_twoCocycles`.

## Formalization Notes

None.
-/

public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

section Helpers

private lemma sigma_zero_left {A : Type*} [LeftBrace A] (b : A) : sigma (0 : A) b = b := by
  rw [LeftBrace.sigma_apply, ← LeftBrace.one_eq_zero, inv_one, LeftBrace.lambda_one_apply]

private lemma sigma_zero_right {A : Type*} [LeftBrace A] (a : A) : sigma a (0 : A) = 0 := by
  rw [LeftBrace.sigma_apply, map_zero]

private lemma sigma_symm_zero {A : Type*} [LeftBrace A] (h : A) : (sigma h).symm 0 = 0 :=
  (sigma h).injective (by rw [Equiv.apply_symm_apply, sigma_zero_right])

private lemma mul_comm_of_eMul {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (x y : H) : x * y = y * x := by
  apply eMul.symm.injective; rw [map_mul, map_mul, mul_comm]

private lemma nsmul_addBasis_eq {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (k : ℕ) (i : Fin n) :
    k • addBasis eAdd i = eAdd (Pi.single i (k : ZMod (d i))) := by
  apply eAdd.symm.injective
  rw [addBasis_apply, map_nsmul, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma d_nsmul_addBasis {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) : d i • addBasis eAdd i = 0 := by
  rw [nsmul_addBasis_eq, ZMod.natCast_self, Pi.single_zero, map_zero]

private lemma stdSymmCocycleOn_zero_left {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x : H) : (stdSymmCocycleOn eAdd hd γ).1.1 (0, x) = 0 :=
  ((AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).1 x).1

private lemma stdSymmCocycleOn_zero_right {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x : H) : (stdSymmCocycleOn eAdd hd γ).1.1 (x, 0) = 0 :=
  ((AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).1 x).2

private def countsToList {m : ℕ} (c : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun i ↦ List.replicate (c i) i)

private lemma flatMap_replicate_count {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    ∀ l : List (Fin m),
      (l.flatMap (fun k ↦ List.replicate (c k) k)).count i =
        (l.map (fun k ↦ if k = i then c k else 0)).sum
  | [] => rfl
  | k :: l => by
    rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons,
      flatMap_replicate_count c i l]
    congr 1; by_cases hki : k = i
    · subst hki; simp
    · rw [List.count_replicate]; simp [hki]

private lemma countsToList_count {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    (countsToList c).count i = c i := by
  rw [countsToList, flatMap_replicate_count, ← Fin.sum_univ_def]; simp

private lemma countsToList_zero {m : ℕ} : countsToList (0 : Fin m → ℕ) = [] := by
  simp [countsToList]

private lemma flatMap_replicate_map_prod {M : Type*} [CommMonoid M] {m : ℕ} (g : Fin m → M)
    (c : Fin m → ℕ) :
    ∀ l : List (Fin m),
      ((l.flatMap (fun k ↦ List.replicate (c k) k)).map g).prod =
        (l.map (fun k ↦ g k ^ c k)).prod
  | [] => rfl
  | k :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      flatMap_replicate_map_prod g c l]; simp

private lemma countsToList_map_prod {M : Type*} [CommMonoid M] {m : ℕ} (g : Fin m → M)
    (c : Fin m → ℕ) : ((countsToList c).map g).prod = ∏ i : Fin m, g i ^ c i := by
  rw [countsToList, flatMap_replicate_map_prod, ← Fin.prod_univ_def]

private lemma map_list_prod_mulEquiv {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    ∀ l : List M, (l.map e).prod = e l.prod
  | [] => (map_one e).symm
  | x :: xs => by rw [List.map_cons, List.prod_cons, List.prod_cons, map_mul,
      map_list_prod_mulEquiv e xs]

private lemma countsToList_eMul_prod_symm {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (c : Fin s → ℕ) (k : Fin s) :
    eMul.symm (((countsToList c).map (mulBasis eMul)).prod) k =
      Multiplicative.ofAdd (c k : ZMod (r k)) := by
  let g : Fin s → ∀ j : Fin s, Multiplicative (ZMod (r j)) :=
    fun j ↦ Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (r j)))
  have hmap : (countsToList c).map (mulBasis eMul) = ((countsToList c).map g).map eMul := by
    rw [List.map_map]; rfl
  rw [hmap, map_list_prod_mulEquiv eMul, eMul.symm_apply_apply, countsToList_map_prod,
    Finset.prod_apply, Finset.prod_eq_single k]
  · simp [g, ← ofAdd_nsmul]
  · intro j _ hjk
    dsimp only [g]; rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hjk.symm, one_pow]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma countsToList_zmod_val_prod {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (hr : ∀ j, 1 ≤ r j) (h : H) :
    ((countsToList (fun j ↦ ((eMul.symm h j).toAdd).val)).map (mulBasis eMul)).prod = h := by
  apply eMul.symm.injective; ext k
  have : NeZero (r k) := ⟨by have := hr k; omega⟩
  rw [countsToList_eMul_prod_symm eMul, ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma reduceCountsMod {m : ℕ} {Q : Type*} (p : Fin m → ℕ) {F : (Fin m → ℕ) → Q}
    (hstep : ∀ (i : Fin m) (c' : Fin m → ℕ), F (Pi.single i (p i) + c') = F c')
    (c : Fin m → ℕ) : F c = F (fun i ↦ c i % p i) := by
  have hmul : ∀ (i : Fin m) (q : ℕ) (c' : Fin m → ℕ),
      F (Pi.single i (q * p i) + c') = F c' := fun i q ↦ by
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro c'
      have hsp : Pi.single (M := fun _ : Fin m ↦ ℕ) i ((q + 1) * p i) + c' =
          Pi.single i (p i) + (Pi.single i (q * p i) + c') := by
        rw [← add_assoc, ← Pi.single_add, add_mul, one_mul, add_comm (p i)]
      rw [hsp, hstep, ih]
  have hred : ∀ k ≤ m, ∀ c' : Fin m → ℕ,
      F ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
        Pi.single i ((c i / p i) * p i)) + c') = F c' := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk c'
      let i₀ : Fin m := ⟨k, hk⟩
      have hsplit : Finset.univ.filter (fun i : Fin m ↦ i.1 < k + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i₀]; omega
      have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < k) := by simp [i₀]
      rw [hsplit, Finset.sum_insert hnotmem, add_assoc, hmul, ih (by omega)]
  have hcdecomp : c = (∑ i : Fin m, Pi.single i ((c i / p i) * p i)) + fun i ↦ c i % p i := by
    ext i; simp [mul_comm (c i / p i) (p i), Nat.div_add_mod]
  have huniv : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
  have h1 := hred m le_rfl (fun i ↦ c i % p i)
  rwa [huniv, ← hcdecomp] at h1

private def toListY {α : Type*} : FreeMagma α → List α
  | .of x => [x]
  | .mul x y => toListY x ++ toListY y

private def repeatMulOf {α : Type*} (x : α) : ℕ → FreeMagma α
  | 0 => .of x
  | 1 => .of x
  | k + 2 => .of x * repeatMulOf x (k + 1)

private lemma toListY_repeatMulOf {α : Type*} (x : α) :
    ∀ {k : ℕ}, 1 ≤ k → toListY (repeatMulOf x k) = List.replicate k x
  | 1, _ => rfl
  | k + 2, _ => by
    change [x] ++ toListY (repeatMulOf x (k + 1)) = x :: List.replicate (k + 1) x
    rw [toListY_repeatMulOf x (by omega)]; rfl

private lemma toFreeSemigroup_toList {α : Type*} (w : FreeMagma α) :
    (FreeMagma.toFreeSemigroup w).head :: (FreeMagma.toFreeSemigroup w).tail = toListY w := by
  induction w with
  | ih1 _ => rfl
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change (FreeMagma.toFreeSemigroup w₁ * FreeMagma.toFreeSemigroup w₂).head ::
      (FreeMagma.toFreeSemigroup w₁ * FreeMagma.toFreeSemigroup w₂).tail =
      toListY w₁ ++ toListY w₂
    rw [FreeSemigroup.head_mul, FreeSemigroup.tail_mul, ← List.cons_append, ih₁, ih₂]

private lemma toListY_map_prod_eq_piY {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (w : FreeMagma (Fin s)) :
    ((toListY w).map (mulBasis eMul)).prod = piY eMul w := by
  induction w with
  | ih1 j => change mulBasis eMul j * 1 = piY eMul (.of j); rw [piY_of, mul_one]
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change ((toListY w₁ ++ toListY w₂).map (mulBasis eMul)).prod = piY eMul (w₁ * w₂)
    rw [List.map_append, List.prod_append, ih₁, ih₂, map_mul]

private lemma piYSemigroup_eq_map_prod {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (w : FreeSemigroup (Fin s)) :
    piYSemigroup eMul w = ((w.head :: w.tail).map (mulBasis eMul)).prod := by
  rcases w with ⟨hd_w, tl_w⟩
  induction tl_w generalizing hd_w with
  | nil =>
    change piYSemigroup eMul (FreeSemigroup.of hd_w) = mulBasis eMul hd_w * 1
    rw [piYSemigroup_of, mul_one]
  | cons x xs ih =>
    have hm : (⟨hd_w, x :: xs⟩ : FreeSemigroup (Fin s)) = FreeSemigroup.of hd_w * ⟨x, xs⟩ := rfl
    rw [hm, map_mul, piYSemigroup_of, ih x]; rfl

private lemma list_map_prod_perm {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) {l₁ l₂ : List (Fin s)}
    (hp : l₁.Perm l₂) :
    (l₁.map (mulBasis eMul)).prod = (l₂.map (mulBasis eMul)).prod := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap x y _ =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc,
      mul_comm_of_eMul eMul (mulBasis eMul y) (mulBasis eMul x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Helpers

section FactorizationAndCentralTheorem

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
variable {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ}

private def fWordList (bd : H → I → I) (yl : I → H → I)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) : List (Fin s) → H → I
  | [], _ => 0
  | j :: l, m => fSemigroup bd yl eAdd hd eMul γ f11 ⟨j, l⟩ m

variable (hAct : LeftBrace.IsExtensionAction H I bd yl)
include hAct

private lemma fWordList_zero_right (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) :
    ∀ l : List (Fin s), fWordList bd yl eAdd hd eMul γ f11 l 0 = 0
  | [] => rfl
  | j :: l => fSemigroup_zero_right hAct eAdd hd eMul γ f11 ⟨j, l⟩

private lemma fWordList_singleton (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (m : H) :
    fWordList bd yl eAdd hd eMul γ f11 [j] m = f1Induced eAdd hd eMul γ f11 j m :=
  fSemigroup_of hAct eAdd hd eMul γ f11 j m

/-- Normalized $2$-cochain $f_{(\mathfrak{f}_{ji}), (\gamma_i)} \in \widehat{C}_N^{11}(H, I)$
induced on $H \times H$ by the canonical multiplicative generator decomposition along `eMul`. -/
def fConstructed (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) : AddGroup.pointedTwoCochains H I :=
  ⟨fun p ↦ fWordList bd yl eAdd hd eMul γ f11
      (countsToList (fun j ↦ ((eMul.symm p.1 j).toAdd).val)) p.2,
    AddGroup.mem_pointedTwoCochains_iff.mpr fun _ ↦ ⟨by
      have h0 : (fun j : Fin s ↦ ((eMul.symm (0 : H) j).toAdd).val) = 0 := by
        ext j; rw [← LeftBrace.one_eq_zero, map_one, Pi.one_apply, toAdd_one, ZMod.val_zero,
          Pi.zero_apply]
      rw [h0, countsToList_zero]; rfl,
      fWordList_zero_right hAct eAdd hd eMul γ f11 _⟩⟩

@[simp]
theorem fConstructed_zero_left (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (m : H) :
    (fConstructed hAct eAdd hd eMul γ f11).1 (0, m) = 0 :=
  ((AddGroup.mem_pointedTwoCochains_iff.mp (fConstructed hAct eAdd hd eMul γ f11).2) m).1

@[simp]
theorem fConstructed_zero_right (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (h : H) :
    (fConstructed hAct eAdd hd eMul γ f11).1 (h, 0) = 0 :=
  ((AddGroup.mem_pointedTwoCochains_iff.mp (fConstructed hAct eAdd hd eMul γ f11).2) h).2

section UnderPeriodCond

variable (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
variable (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
variable {γ : Fin n → I} {f11 : Fin s → Fin n → I}
variable (hT1 : ∀ (j : Fin s) (i : Fin n),
  d i • f11 j i + ∑ k ∈ Finset.Ico 1 (d i),
    (stdSymmCocycleOn eAdd hd γ).1.1
      (sigma (mulBasis eMul j) (addBasis eAdd i),
        k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
    bd (mulBasis eMul j) (γ i) = 0)
include hT1

private lemma fWordList_quasiLinear (L : List (Fin s)) (l m : H) :
    fWordList bd yl eAdd hd eMul γ f11 L (l + m) =
      fWordList bd yl eAdd hd eMul γ f11 L l + fWordList bd yl eAdd hd eMul γ f11 L m +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma ((L.map (mulBasis eMul)).prod) l, sigma ((L.map (mulBasis eMul)).prod) m) -
        bd ((L.map (mulBasis eMul)).prod) ((stdSymmCocycleOn eAdd hd γ).1.1 (l, m)) := by
  cases L with
  | nil =>
    rw [List.map_nil, List.prod_nil, LeftBrace.one_eq_zero, sigma_zero_left, sigma_zero_left,
      hAct.bd_zero_left]
    dsimp only [fWordList]; abel
  | cons j xs =>
    have hql := isAlphaQuasiLinear_fSemigroup hAct eAdd hd eMul hT1 ⟨j, xs⟩ l m
    rwa [piYSemigroup_eq_map_prod] at hql

private lemma fWordList_append (l₁ l₂ : List (Fin s)) (m : H) :
    fWordList bd yl eAdd hd eMul γ f11 (l₁ ++ l₂) m =
      fWordList bd yl eAdd hd eMul γ f11 l₂ (sigma ((l₁.map (mulBasis eMul)).prod) m) +
        bd ((l₂.map (mulBasis eMul)).prod) (fWordList bd yl eAdd hd eMul γ f11 l₁ m) +
        yl (bd ((l₂.map (mulBasis eMul)).prod)
            (fWordList bd yl eAdd hd eMul γ f11 l₁
              ((sigma ((l₁.map (mulBasis eMul)).prod)).symm ((l₂.map (mulBasis eMul)).prod))))
          (sigma (((l₁.map (mulBasis eMul)).prod) * ((l₂.map (mulBasis eMul)).prod)) m) -
        yl (bd (((l₁.map (mulBasis eMul)).prod) * ((l₂.map (mulBasis eMul)).prod))
            ((stdSymmCocycleOn eAdd hd γ).1.1
              ((l₁.map (mulBasis eMul)).prod,
                (sigma ((l₁.map (mulBasis eMul)).prod)).symm ((l₂.map (mulBasis eMul)).prod))))
          (sigma (((l₁.map (mulBasis eMul)).prod) * ((l₂.map (mulBasis eMul)).prod)) m) := by
  cases l₁ with
  | nil =>
    dsimp only [List.nil_append, fWordList]
    rw [List.map_nil, List.prod_nil, one_mul, LeftBrace.one_eq_zero, sigma_zero_left,
      stdSymmCocycleOn_zero_left, hAct.bd_zero_right, hAct.yl_zero_left]
    abel
  | cons j₁ xs₁ =>
    cases l₂ with
    | nil =>
      rw [List.append_nil, List.map_nil, List.prod_nil, mul_one, LeftBrace.one_eq_zero,
        sigma_symm_zero, fWordList_zero_right hAct, stdSymmCocycleOn_zero_right,
        hAct.bd_zero_left, hAct.bd_zero_right, hAct.bd_zero_right, hAct.yl_zero_left]
      dsimp only [fWordList]; abel
    | cons j₂ xs₂ =>
      have hm := fSemigroup_mul hAct eAdd hd eMul hT1 ⟨j₁, xs₁⟩ ⟨j₂, xs₂⟩ m
      rw [piYSemigroup_eq_map_prod, piYSemigroup_eq_map_prod] at hm
      exact hm

private lemma fMagma_eq_fWordList (w : FreeMagma (Fin s)) (m : H) :
    fMagma bd yl eAdd hd eMul γ f11 w m = fWordList bd yl eAdd hd eMul γ f11 (toListY w) m := by
  rw [← fSemigroup_toFreeSemigroup hAct eAdd hd eMul hT1 w m, ← toFreeSemigroup_toList]; rfl

private lemma fWordList_replicate (k : ℕ) (j : Fin s) (m : H) :
    fWordList bd yl eAdd hd eMul γ f11 (List.replicate k j) m =
      ∑ ℓ ∈ Finset.range k,
        bd (mulBasis eMul j ^ (k - ℓ - 1))
          (f1Induced eAdd hd eMul γ f11 j (sigma (mulBasis eMul j ^ ℓ) m)) +
      ∑ ℓ ∈ Finset.Ico 1 k,
        yl (bd (mulBasis eMul j ^ ℓ)
            (f1Induced eAdd hd eMul γ f11 j (mulShift (mulBasis eMul j) ℓ)))
          (sigma (mulBasis eMul j ^ k) m) -
      ∑ ℓ ∈ Finset.Ico 1 k,
        yl (bd (mulBasis eMul j ^ (ℓ + 1))
            ((stdSymmCocycleOn eAdd hd γ).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
          (sigma (mulBasis eMul j ^ k) m) := by
  let a := mulBasis eMul j
  induction k generalizing m with
  | zero => simp [fWordList]
  | succ k ih =>
    have hprod : ((List.replicate k j).map (mulBasis eMul)).prod = a ^ k := by
      rw [List.map_replicate, List.prod_replicate]
    have hsym : (sigma a).symm (a ^ k) = mulShift a k :=
      (sigma a).injective (by rw [Equiv.apply_symm_apply, sigma_mulShift])
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [List.replicate_one, zero_add, pow_one, Finset.range_one, Finset.sum_singleton,
        tsub_self, pow_zero, Finset.Ico_self, Finset.sum_empty, add_zero, sub_zero]
      rw [fWordList_singleton hAct, LeftBrace.one_eq_zero, hAct.bd_zero_left, sigma_zero_left]
    · have h1k : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hrep : List.replicate (k + 1) j = [j] ++ List.replicate k j := rfl
      rw [hrep, fWordList_append hAct eAdd hd eMul hT1]
      simp only [List.map_singleton, List.prod_singleton]
      rw [fWordList_singleton hAct, fWordList_singleton hAct, hprod, ← pow_succ' a k, hsym,
        ih (sigma a m)]
      have hs1 : ∑ ℓ ∈ Finset.range (k + 1),
            bd (a ^ (k + 1 - ℓ - 1)) (f1Induced eAdd hd eMul γ f11 j (sigma (a ^ ℓ) m)) =
          (∑ ℓ ∈ Finset.range k,
              bd (a ^ (k - ℓ - 1)) (f1Induced eAdd hd eMul γ f11 j (sigma (a ^ ℓ) (sigma a m)))) +
            bd (a ^ k) (f1Induced eAdd hd eMul γ f11 j m) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero]
        rw [LeftBrace.one_eq_zero, sigma_zero_left]
        congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by
          rw [(sigma_pow_succ a m ℓ).1, (sigma_pow_succ a m ℓ).2]
      have hs2 : ∑ ℓ ∈ Finset.Ico 1 (k + 1),
            yl (bd (a ^ ℓ) (f1Induced eAdd hd eMul γ f11 j (mulShift a ℓ)))
              (sigma (a ^ (k + 1)) m) =
          (∑ ℓ ∈ Finset.Ico 1 k,
              yl (bd (a ^ ℓ) (f1Induced eAdd hd eMul γ f11 j (mulShift a ℓ)))
                (sigma (a ^ k) (sigma a m))) +
            yl (bd (a ^ k) (f1Induced eAdd hd eMul γ f11 j (mulShift a k)))
              (sigma (a ^ k) (sigma a m)) := by
        rw [Finset.sum_Ico_succ_top h1k, (sigma_pow_succ a m k).1, (sigma_pow_succ a m k).2]
      have hs3 : ∑ ℓ ∈ Finset.Ico 1 (k + 1),
            yl (bd (a ^ (ℓ + 1)) ((stdSymmCocycleOn eAdd hd γ).1.1 (a, mulShift a ℓ)))
              (sigma (a ^ (k + 1)) m) =
          (∑ ℓ ∈ Finset.Ico 1 k,
              yl (bd (a ^ (ℓ + 1)) ((stdSymmCocycleOn eAdd hd γ).1.1 (a, mulShift a ℓ)))
                (sigma (a ^ k) (sigma a m))) +
            yl (bd (a ^ (k + 1)) ((stdSymmCocycleOn eAdd hd γ).1.1 (a, mulShift a k)))
              (sigma (a ^ k) (sigma a m)) := by
        rw [Finset.sum_Ico_succ_top h1k, (sigma_pow_succ a m k).1, (sigma_pow_succ a m k).2]
      rw [hs1, hs2, hs3, (sigma_pow_succ a m k).1, (sigma_pow_succ a m k).2]; abel

section UnderAllConds

variable (hr : ∀ j, 1 ≤ r j)
variable (hcomm : ∀ (i : Fin n) (j k : Fin s),
  fMagmaF bd yl eAdd hd eMul γ f11 (.of j) (.of k) (addBasis eAdd i) =
    fMagmaF bd yl eAdd hd eMul γ f11 (.of k) (.of j) (addBasis eAdd i))
variable (hord : ∀ (i : Fin n) (j : Fin s),
  ∑ ℓ ∈ Finset.range (r j),
    bd (mulBasis eMul j ^ (r j - 1 - ℓ))
      (f1Induced eAdd hd eMul γ f11 j (sigma (mulBasis eMul j ^ ℓ) (addBasis eAdd i))) +
  ∑ ℓ ∈ Finset.Ico 1 (r j),
    yl (bd (mulBasis eMul j ^ ℓ)
        (f1Induced eAdd hd eMul γ f11 j (mulShift (mulBasis eMul j) ℓ)))
      (addBasis eAdd i) -
  ∑ ℓ ∈ Finset.Ico 1 (r j),
    yl (bd (mulBasis eMul j ^ (ℓ + 1))
        ((stdSymmCocycleOn eAdd hd γ).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
      (addBasis eAdd i) = 0)
include hr hcomm hord

private lemma fWordList_eq_fConstructed (L : List (Fin s)) (m : H) :
    fWordList bd yl eAdd hd eMul γ f11 L m =
      (fConstructed hAct eAdd hd eMul γ f11).1 (((L.map (mulBasis eMul)).prod), m) := by
  have hpair : ∀ (j k : Fin s) (x : H),
      fWordList bd yl eAdd hd eMul γ f11 [j, k] x =
        fWordList bd yl eAdd hd eMul γ f11 [k, j] x := by
    intro j k x
    have hjk : ([j, k].map (mulBasis eMul)).prod = ([k, j].map (mulBasis eMul)).prod :=
      list_map_prod_perm eMul (List.Perm.swap k j [])
    have hql₁ := fWordList_quasiLinear hAct eAdd hd eMul hT1 [j, k]
    have hql₂ := fWordList_quasiLinear hAct eAdd hd eMul hT1 [k, j]
    rw [← hjk] at hql₂
    rw [quasiLinearAt_eq_quasiLinearEval hAct eAdd hd hql₁ x,
      quasiLinearAt_eq_quasiLinearEval hAct eAdd hd hql₂ x]
    congr 1; congr 1; ext i
    have he₁ := fMagma_eq_fWordList hAct eAdd hd eMul hT1 (.of j * .of k) (addBasis eAdd i)
    have he₂ := fMagma_eq_fWordList hAct eAdd hd eMul hT1 (.of k * .of j) (addBasis eAdd i)
    have hc : fMagma bd yl eAdd hd eMul γ f11 (.of j * .of k) (addBasis eAdd i) =
        fMagma bd yl eAdd hd eMul γ f11 (.of k * .of j) (addBasis eAdd i) := by
      simpa only [fMagmaF_apply, fMagma_mul] using hcomm i j k
    exact he₁.symm.trans (hc.trans he₂)
  have hperm : ∀ {l₁ l₂ : List (Fin s)}, l₁.Perm l₂ → ∀ x : H,
      fWordList bd yl eAdd hd eMul γ f11 l₁ x = fWordList bd yl eAdd hd eMul γ f11 l₂ x := by
    intro l₁ l₂ hp
    induction hp with
    | nil => intro _; rfl
    | cons j hp' ih =>
      intro x
      change fWordList bd yl eAdd hd eMul γ f11 ([j] ++ _) x =
        fWordList bd yl eAdd hd eMul γ f11 ([j] ++ _) x
      rw [fWordList_append hAct eAdd hd eMul hT1, fWordList_append hAct eAdd hd eMul hT1,
        list_map_prod_perm eMul hp', ih]
    | swap k j l =>
      intro x
      change fWordList bd yl eAdd hd eMul γ f11 ([j, k] ++ l) x =
        fWordList bd yl eAdd hd eMul γ f11 ([k, j] ++ l) x
      rw [fWordList_append hAct eAdd hd eMul hT1, fWordList_append hAct eAdd hd eMul hT1,
        list_map_prod_perm eMul (List.Perm.swap k j []), hpair j k, hpair j k]
    | trans _ _ ih₁ ih₂ => intro x; exact (ih₁ x).trans (ih₂ x)
  have hrep_zero : ∀ (j : Fin s) (x : H),
      fWordList bd yl eAdd hd eMul γ f11 (List.replicate (r j) j) x = 0 := by
    intro j x
    have hp0 : ((List.replicate (r j) j).map (mulBasis eMul)).prod = 0 := by
      rw [List.map_replicate, List.prod_replicate, mulBasis_pow_eq_one, LeftBrace.one_eq_zero]
    have hql₁ := fWordList_quasiLinear hAct eAdd hd eMul hT1 (List.replicate (r j) j)
    rw [hp0] at hql₁
    have hql₂ : ∀ l m : H, (fun _ : H ↦ (0 : I)) (l + m) =
        (fun _ : H ↦ (0 : I)) l + (fun _ : H ↦ (0 : I)) m +
        (stdSymmCocycleOn eAdd hd γ).1.1 (sigma (0 : H) l, sigma (0 : H) m) -
        bd 0 ((stdSymmCocycleOn eAdd hd γ).1.1 (l, m)) := fun l m ↦ by
      rw [sigma_zero_left, sigma_zero_left, hAct.bd_zero_left, zero_add, zero_add, sub_self]
    have h0eq : 0 = quasiLinearEval eAdd hd 0 x (γ, fun _ ↦ 0) :=
      quasiLinearAt_eq_quasiLinearEval hAct eAdd hd (g := fun _ ↦ 0) hql₂ x
    rw [quasiLinearAt_eq_quasiLinearEval hAct eAdd hd hql₁ x]
    conv_rhs => rw [h0eq]
    congr 1; congr 1; ext i
    rw [fWordList_replicate hAct eAdd hd eMul hT1 (r j) j (addBasis eAdd i),
      mulBasis_pow_eq_one, LeftBrace.one_eq_zero, sigma_zero_left]
    simp_rw [Nat.sub_right_comm (r j) _ 1]; exact hord i j
  let F : (Fin s → ℕ) → I := fun c ↦ fWordList bd yl eAdd hd eMul γ f11 (countsToList c) m
  have hstep : ∀ (j : Fin s) (c' : Fin s → ℕ), F (Pi.single j (r j) + c') = F c' := fun j c' ↦ by
    dsimp only [F]
    have hp : (countsToList (Pi.single j (r j) + c')).Perm
        (List.replicate (r j) j ++ countsToList c') :=
      List.perm_iff_count.mpr fun k ↦ by
        rw [countsToList_count, List.count_append, countsToList_count, Pi.add_apply,
          List.count_replicate]
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [Pi.single_eq_of_ne (Ne.symm hjk)]; simp [hjk]
    have hp0 : ((List.replicate (r j) j).map (mulBasis eMul)).prod = 0 := by
      rw [List.map_replicate, List.prod_replicate, mulBasis_pow_eq_one, LeftBrace.one_eq_zero]
    rw [hperm hp, fWordList_append hAct eAdd hd eMul hT1, hp0,
      show (0 : H) * ((countsToList c').map (mulBasis eMul)).prod =
        ((countsToList c').map (mulBasis eMul)).prod by rw [← LeftBrace.one_eq_zero, one_mul],
      sigma_zero_left, hrep_zero j, hrep_zero j, stdSymmCocycleOn_zero_left,
      hAct.bd_zero_right, hAct.yl_zero_left]
    abel
  let c : Fin s → ℕ := fun j ↦ L.count j
  have hpL : L.Perm (countsToList c) :=
    List.perm_iff_count.mpr fun j ↦ (countsToList_count c j).symm
  have hred := reduceCountsMod r hstep c
  dsimp only [F] at hred
  rw [hperm hpL, hred]
  have hprod_eq : (L.map (mulBasis eMul)).prod = ((countsToList c).map (mulBasis eMul)).prod :=
    list_map_prod_perm eMul hpL
  have hmod_eq : (fun j : Fin s ↦ c j % r j) =
      fun j ↦ ((eMul.symm ((L.map (mulBasis eMul)).prod) j).toAdd).val := by
    ext j; have : NeZero (r j) := ⟨by have := hr j; omega⟩
    rw [hprod_eq, countsToList_eMul_prod_symm eMul, toAdd_ofAdd, ZMod.val_natCast]
  rw [hmod_eq]; rfl

/-- Under `[2.19]`, `[2.22]`, `[2.23]`, `fConstructed` evaluates on `(piY eMul w, m)` to
`fMagma ... w m`. -/
theorem fConstructed_piY (w : FreeMagma (Fin s)) (m : H) :
    (fConstructed hAct eAdd hd eMul γ f11).1 (piY eMul w, m) =
      fMagma bd yl eAdd hd eMul γ f11 w m := by
  rw [fMagma_eq_fWordList hAct eAdd hd eMul hT1,
    fWordList_eq_fConstructed hAct eAdd hd eMul hT1 hr hcomm hord,
    toListY_map_prod_eq_piY]

/-- Under `[2.19]`, `[2.22]`, `[2.23]`, `fConstructed` recovers `f11 j i` at `(a_j, e_i)`. -/
theorem fConstructed_mulBasis_addBasis (j : Fin s) (i : Fin n) :
    (fConstructed hAct eAdd hd eMul γ f11).1 (mulBasis eMul j, addBasis eAdd i) = f11 j i := by
  simpa only [piY_of, fMagma_of, f1Induced_addBasis] using
    fConstructed_piY hAct eAdd hd eMul hT1 hr hcomm hord (.of j) (addBasis eAdd i)

/-- Theorem `\label{teorema central}`: under `[2.19]`, `[2.22]`, and `[2.23]`, the pair
$(\alpha_{\gamma_1, \dots, \gamma_n}, -f_{(\mathfrak{f}_{ji}), (\gamma_i)})$ is a normalized total
$2$-cocycle in `twoCocycles hAct`. -/
theorem stdSymmCocycleOn_pair_neg_fConstructed_mem_twoCocycles :
    ((stdSymmCocycleOn eAdd hd γ).1, -fConstructed hAct eAdd hd eMul γ f11) ∈ twoCocycles hAct := by
  rw [stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff]
  refine ⟨fun h l m ↦ ?_, isHorizontalCocycleCond_iff_mul.mpr fun h l m ↦ ?_⟩
  · let Lh := countsToList (fun j ↦ ((eMul.symm h j).toAdd).val)
    have hql := fWordList_quasiLinear hAct eAdd hd eMul hT1 Lh l m
    rw [countsToList_zmod_val_prod eMul hr h] at hql; exact hql
  · let Lh := countsToList (fun j ↦ ((eMul.symm h j).toAdd).val)
    let Ll := countsToList (fun j ↦ ((eMul.symm l j).toAdd).val)
    have hph : (Lh.map (mulBasis eMul)).prod = h := countsToList_zmod_val_prod eMul hr h
    have hpl : (Ll.map (mulBasis eMul)).prod = l := countsToList_zmod_val_prod eMul hr l
    have hprod : ((Lh ++ Ll).map (mulBasis eMul)).prod = h * l := by
      rw [List.map_append, List.prod_append, hph, hpl]
    have happ := fWordList_append hAct eAdd hd eMul hT1 Lh Ll m
    rw [fWordList_eq_fConstructed hAct eAdd hd eMul hT1 hr hcomm hord (Lh ++ Ll) m,
      hprod] at happ
    rw [happ, hph, hpl]; rfl

end UnderAllConds

/-- Proposition `\label{factorizacion}` (`[2.22]`–`[2.23]`) in free-magma form: under `[2.19]`,
`fMagma` factors through $H \times H$ along `piY eMul` if and only if the commutativity condition
`[2.22]` and cyclic-order condition `[2.23]` hold. -/
theorem fMagma_factors_iff (hr : ∀ j, 1 ≤ r j) :
    (∀ (w₁ w₂ : FreeMagma (Fin s)) (m : H),
      piY eMul w₁ = piY eMul w₂ →
        fMagma bd yl eAdd hd eMul γ f11 w₁ m = fMagma bd yl eAdd hd eMul γ f11 w₂ m) ↔
    ((∀ (i : Fin n) (j k : Fin s),
        fMagmaF bd yl eAdd hd eMul γ f11 (.of j) (.of k) (addBasis eAdd i) =
          fMagmaF bd yl eAdd hd eMul γ f11 (.of k) (.of j) (addBasis eAdd i)) ∧
      (∀ (i : Fin n) (j : Fin s),
        ∑ ℓ ∈ Finset.range (r j),
          bd (mulBasis eMul j ^ (r j - 1 - ℓ))
            (f1Induced eAdd hd eMul γ f11 j (sigma (mulBasis eMul j ^ ℓ) (addBasis eAdd i))) +
        ∑ ℓ ∈ Finset.Ico 1 (r j),
          yl (bd (mulBasis eMul j ^ ℓ)
              (f1Induced eAdd hd eMul γ f11 j (mulShift (mulBasis eMul j) ℓ)))
            (addBasis eAdd i) -
        ∑ ℓ ∈ Finset.Ico 1 (r j),
          yl (bd (mulBasis eMul j ^ (ℓ + 1))
              ((stdSymmCocycleOn eAdd hd γ).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
            (addBasis eAdd i) = 0)) := by
  refine ⟨fun hfac ↦ ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩, fun ⟨hcomm, hord⟩ w₁ w₂ m hw ↦ ?_⟩
  · have hpi : piY eMul (.of j * .of k) = piY eMul (.of k * .of j) := by
      rw [map_mul, map_mul, piY_of, piY_of, mul_comm_of_eMul eMul]
    simpa only [fMagmaF_apply, fMagma_mul] using
      hfac (.of j * .of k) (.of k * .of j) (addBasis eAdd i) hpi
  · let u := repeatMulOf j (r j)
    have hlist : toListY u = List.replicate (r j) j := toListY_repeatMulOf j (hr j)
    have hpiu : piY eMul u = 1 := by
      rw [← toListY_map_prod_eq_piY, hlist, List.map_replicate, List.prod_replicate,
        mulBasis_pow_eq_one]
    have hpi2 : piY eMul (u * u) = piY eMul u := by rw [map_mul, hpiu, one_mul]
    have heq := hfac (u * u) u (addBasis eAdd i) hpi2
    have hu0_arg : fMagma bd yl eAdd hd eMul γ f11 u 0 = 0 := by
      rw [fMagma_eq_fWordList hAct eAdd hd eMul hT1, fWordList_zero_right hAct]
    rw [fMagma_mul, hpiu, one_mul, LeftBrace.one_eq_zero, sigma_zero_left, sigma_symm_zero,
      hu0_arg, stdSymmCocycleOn_zero_left, hAct.bd_zero_left, hAct.bd_zero_right,
      hAct.yl_zero_left, add_zero, sub_zero] at heq
    have hu0 : fMagma bd yl eAdd hd eMul γ f11 u (addBasis eAdd i) = 0 :=
      (add_right_inj (fMagma bd yl eAdd hd eMul γ f11 u (addBasis eAdd i))).mp (by simpa using heq)
    rw [fMagma_eq_fWordList hAct eAdd hd eMul hT1, hlist, fWordList_replicate hAct eAdd hd eMul hT1,
      mulBasis_pow_eq_one, LeftBrace.one_eq_zero, sigma_zero_left] at hu0
    simp_rw [Nat.sub_right_comm (r j) _ 1] at hu0; exact hu0
  · rw [← fConstructed_piY hAct eAdd hd eMul hT1 hr hcomm hord w₁ m,
      ← fConstructed_piY hAct eAdd hd eMul hT1 hr hcomm hord w₂ m, hw]

/-- Proposition `\label{factorizacion}` (`[2.22]`–`[2.23]`) in free-semigroup form: under `[2.19]`,
`fSemigroup` factors through $H \times H$ along `piYSemigroup eMul` iff `[2.22]` and `[2.23]` hold.
-/
theorem fSemigroup_factors_iff (hr : ∀ j, 1 ≤ r j) :
    (∀ (w₁ w₂ : FreeSemigroup (Fin s)) (m : H),
      piYSemigroup eMul w₁ = piYSemigroup eMul w₂ →
        fSemigroup bd yl eAdd hd eMul γ f11 w₁ m = fSemigroup bd yl eAdd hd eMul γ f11 w₂ m) ↔
    ((∀ (i : Fin n) (j k : Fin s),
        fMagmaF bd yl eAdd hd eMul γ f11 (.of j) (.of k) (addBasis eAdd i) =
          fMagmaF bd yl eAdd hd eMul γ f11 (.of k) (.of j) (addBasis eAdd i)) ∧
      (∀ (i : Fin n) (j : Fin s),
        ∑ ℓ ∈ Finset.range (r j),
          bd (mulBasis eMul j ^ (r j - 1 - ℓ))
            (f1Induced eAdd hd eMul γ f11 j (sigma (mulBasis eMul j ^ ℓ) (addBasis eAdd i))) +
        ∑ ℓ ∈ Finset.Ico 1 (r j),
          yl (bd (mulBasis eMul j ^ ℓ)
              (f1Induced eAdd hd eMul γ f11 j (mulShift (mulBasis eMul j) ℓ)))
            (addBasis eAdd i) -
        ∑ ℓ ∈ Finset.Ico 1 (r j),
          yl (bd (mulBasis eMul j ^ (ℓ + 1))
              ((stdSymmCocycleOn eAdd hd γ).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
            (addBasis eAdd i) = 0)) := by
  rw [← fMagma_factors_iff hAct eAdd hd eMul hT1 hr]
  refine ⟨fun hfac w₁ w₂ m hw ↦ ?_, fun hfac w₁ w₂ m hw ↦ ?_⟩
  · rw [← fSemigroup_toFreeSemigroup hAct eAdd hd eMul hT1 w₁ m,
      ← fSemigroup_toFreeSemigroup hAct eAdd hd eMul hT1 w₂ m]
    exact hfac _ _ m (by rw [piYSemigroup_toFreeSemigroup, piYSemigroup_toFreeSemigroup, hw])
  · obtain ⟨hcomm, hord⟩ := (fMagma_factors_iff hAct eAdd hd eMul hT1 hr).mp hfac
    change fWordList bd yl eAdd hd eMul γ f11 (w₁.head :: w₁.tail) m =
      fWordList bd yl eAdd hd eMul γ f11 (w₂.head :: w₂.tail) m
    rw [fWordList_eq_fConstructed hAct eAdd hd eMul hT1 hr hcomm hord,
      fWordList_eq_fConstructed hAct eAdd hd eMul hT1 hr hcomm hord,
      ← piYSemigroup_eq_map_prod, ← piYSemigroup_eq_map_prod, hw]

end UnderPeriodCond

end FactorizationAndCentralTheorem

end Papers.arxiv_2506_12341
