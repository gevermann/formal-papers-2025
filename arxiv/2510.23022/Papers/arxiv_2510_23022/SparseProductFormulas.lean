module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic
public import Papers.arxiv_2510_23022.HypercubeAndGenFunc
public import Papers.arxiv_2510_23022.ComponentGenFuncs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Disjoint-Union Structure and Generating-Function Formulas

Exact algebraic formulas for Section 4.3.4 (`\ref{sssection: finish}`) of Isaac Rajagopal,
*Possible Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026):

* Iterated `disjointUnion` construction assembling `sparseSetC` and `abSet = B_{j, b} ⊔ C` inside
  a fixed ambient space `ℤ^(compADim h)`.
* Generating-function factorization of `sparseSetC`, truncation equivalence modulo `X^(h + 1)`
  (`prodP_T h t_h ≡ 1` and the base-`2` specialization `genFunc_sparseSetC_trunc_twos`).
* Exact truncated generating-function difference formulas under incrementing `s_μ` or `t_μ` while
  compensating `t_h`.

## Main declarations

* `Papers.arxiv_2510_23022.liftFin1`, `Papers.arxiv_2510_23022.sparseSetC`,
  `Papers.arxiv_2510_23022.abSet`
* `Papers.arxiv_2510_23022.prodP_S`, `Papers.arxiv_2510_23022.prodP_T`
* `Papers.arxiv_2510_23022.genFunc_sparseSetC_trunc`,
  `Papers.arxiv_2510_23022.card_nsmul_sparseSetC_twos`
* `Papers.arxiv_2510_23022.genFunc_sparseSetC_diff_s`,
  `Papers.arxiv_2510_23022.genFunc_sparseSetC_diff_t`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 4.3.4:
* Construction `A = B_j ⊔ C` (L544–546, L698–701): `sparseSetC`, `abSet`.
* Product formula `\eqref{eq201}` and `t_h`-truncation (L706–715): `genFunc_sparseSetC_trunc`.
* Base-`2` evaluation `F_C(z) ≡ (1 - z)^{-c}` (L744–747): `genFunc_sparseSetC_trunc_twos`.
* Stepwise difference setup for `(\star)` and `(\star\star)` (L712–717):
  `genFunc_sparseSetC_diff_s`, `genFunc_sparseSetC_diff_t`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section MultiDisjointUnion

/-- Embed a finite subset of `ℤ` into `Fin 1 → ℤ` via the constant vector map. -/
def liftFin1 (S : Finset ℤ) : Finset (Fin 1 → ℤ) :=
  S.image fun z _ ↦ z

theorem liftFin1_def (S : Finset ℤ) : liftFin1 S = S.image fun z _ ↦ z := by
  rfl

private def intFin1Equiv : ℤ ≃+ (Fin 1 → ℤ) where
  toFun z _ := z
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by rw [Fin.eq_zero i]
  map_add' _ _ := rfl

@[simp]
theorem liftFin1_card (S : Finset ℤ) : (liftFin1 S).card = S.card :=
  Finset.card_image_of_injective S intFin1Equiv.injective

theorem card_nsmul_liftFin1 (η : ℕ) (S : Finset ℤ) : (η • liftFin1 S).card = (η • S).card := by
  have h := congrArg (PowerSeries.coeff η) (genFunc_image_addEquiv intFin1Equiv S)
  have heq : S.image intFin1Equiv = liftFin1 S := rfl
  rw [heq, coeff_genFunc, coeff_genFunc] at h
  exact Nat.cast_injective h

theorem genFunc_liftFin1 (S : Finset ℤ) : genFunc (liftFin1 S) = genFunc S :=
  genFunc_image_addEquiv intFin1Equiv S

/-- Ambient Euclidean dimension of an iterated `(n + 1)`-fold disjoint union of `1`-D sets. -/
@[expose] def multiDisjointDim : ℕ → ℕ
  | 0 => 1
  | n + 1 => multiDisjointDim n + 1 + 2

theorem one_le_multiDisjointDim (n : ℕ) : 1 ≤ multiDisjointDim n := by
  induction n with
  | zero => simp [multiDisjointDim]
  | succ n _ => simp only [multiDisjointDim]; omega

/-- Iterated `disjointUnion` of `n + 1` subsets of `Fin 1 → ℤ`. -/
def multiDisjointUnion : (n : ℕ) → (Fin (n + 1) → Finset (Fin 1 → ℤ)) →
    Finset (Fin (multiDisjointDim n) → ℤ)
  | 0, f => f 0
  | n + 1, f => disjointUnion (multiDisjointUnion n fun i ↦ f i.castSucc) (f (Fin.last (n + 1)))

theorem multiDisjointUnion_card (n : ℕ) (f : Fin (n + 1) → Finset (Fin 1 → ℤ)) :
    (multiDisjointUnion n f).card = ∑ i : Fin (n + 1), (f i).card := by
  induction n with
  | zero =>
    change (f 0).card = ∑ i : Fin 1, (f i).card
    rw [Fin.sum_univ_one]
  | succ n ih =>
    change (disjointUnion (multiDisjointUnion n fun i ↦ f i.castSucc)
        (f (Fin.last (n + 1)))).card = _
    rw [disjointUnion_card, ih]
    symm
    exact Fin.sum_univ_castSucc (fun i ↦ (f i).card)

theorem genFunc_multiDisjointUnion (n : ℕ) (f : Fin (n + 1) → Finset (Fin 1 → ℤ)) :
    genFunc (multiDisjointUnion n f) = ∏ i : Fin (n + 1), genFunc (f i) := by
  induction n with
  | zero =>
    change genFunc (f 0) = ∏ i : Fin 1, genFunc (f i)
    rw [Fin.prod_univ_one]
  | succ n ih =>
    change genFunc (disjointUnion (multiDisjointUnion n fun i ↦ f i.castSucc)
        (f (Fin.last (n + 1)))) = _
    rw [lemmagenfunc, ih]
    symm
    exact Fin.prod_univ_castSucc (fun i ↦ genFunc (f i))

/-- Ambient dimension of `sparseSetC h s t th`. -/
@[expose] def compCDim (h : ℕ) : ℕ :=
  multiDisjointDim (h - 3) + multiDisjointDim (h - 2) + 2

/-- Ambient dimension of `abSet h j b s t th`. -/
@[expose] def compADim (h : ℕ) : ℕ :=
  1 + compCDim h + 2

theorem one_le_compCDim (h : ℕ) : 1 ≤ compCDim h := by
  dsimp [compCDim]; omega

theorem one_le_compADim (h : ℕ) : 1 ≤ compADim h := by
  dsimp [compADim]; omega

/-- Sparse component disjoint union
`C = (⊔_{m=3}^h S_{m, s_m}) ⊔ (⊔_{m=2}^{h-1} T_{m, t_m}) ⊔ T_{h, t_h}` inside `ℤ^(compCDim h)`. -/
def sparseSetC (h : ℕ) (s t : ℕ → ℕ) (th : ℕ) : Finset (Fin (compCDim h) → ℤ) :=
  let sPart := multiDisjointUnion (h - 3) fun i : Fin (h - 3 + 1) ↦
    liftFin1 (sparseSetS (i.1 + 3) (s (i.1 + 3)))
  let tPart := multiDisjointUnion (h - 2) fun i : Fin (h - 2 + 1) ↦
    if i.1 < h - 2 then liftFin1 (sparseSetT (i.1 + 2) (t (i.1 + 2)))
    else liftFin1 (sparseSetT h th)
  disjointUnion sPart tPart

/-- Combined construction `A = B_{j, b} ⊔ C` inside `ℤ^(compADim h)`. -/
def abSet (h j b : ℕ) (s t : ℕ → ℕ) (th : ℕ) : Finset (Fin (compADim h) → ℤ) :=
  disjointUnion (liftFin1 (denseSetB h j b)) (sparseSetC h s t th)

/-- Congruence for `sparseSetC` on the active parameter ranges `3 ≤ m ≤ h` and
`2 ≤ m ≤ h - 1`. -/
theorem sparseSetC_congr {h : ℕ} (hh : 4 ≤ h) {s₁ s₂ t₁ t₂ : ℕ → ℕ} {th₁ th₂ : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, s₁ m = s₂ m)
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), t₁ m = t₂ m) (hth : th₁ = th₂) :
    sparseSetC h s₁ t₁ th₁ = sparseSetC h s₂ t₂ th₂ := by
  subst hth
  have hs_eq : (fun i : Fin (h - 3 + 1) ↦ liftFin1 (sparseSetS (i.1 + 3) (s₁ (i.1 + 3)))) =
      fun i : Fin (h - 3 + 1) ↦ liftFin1 (sparseSetS (i.1 + 3) (s₂ (i.1 + 3))) := by
    funext i
    rw [hs (i.1 + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have ht_eq : (fun i : Fin (h - 2 + 1) ↦
        if i.1 < h - 2 then liftFin1 (sparseSetT (i.1 + 2) (t₁ (i.1 + 2)))
        else liftFin1 (sparseSetT h th₁)) =
      fun i : Fin (h - 2 + 1) ↦
        if i.1 < h - 2 then liftFin1 (sparseSetT (i.1 + 2) (t₂ (i.1 + 2)))
        else liftFin1 (sparseSetT h th₁) := by
    funext i
    split_ifs with hi
    · rw [ht (i.1 + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    · rfl
  dsimp only [sparseSetC]
  rw [hs_eq, ht_eq]

/-- Congruence for `abSet` on the active parameter ranges. -/
theorem abSet_congr {h j₁ j₂ b : ℕ} (hh : 4 ≤ h) {s₁ s₂ t₁ t₂ : ℕ → ℕ} {th₁ th₂ : ℕ}
    (hj : j₁ = j₂) (hs : ∀ m ∈ Finset.Icc 3 h, s₁ m = s₂ m)
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), t₁ m = t₂ m) (hth : th₁ = th₂) :
    abSet h j₁ b s₁ t₁ th₁ = abSet h j₂ b s₂ t₂ th₂ := by
  subst hj
  dsimp only [abSet]
  rw [sparseSetC_congr hh hs ht hth]

/-- Generating function factorization `F_{abSet} = F_{B_{j, b}} * F_C`. -/
theorem genFunc_abSet (h j b : ℕ) (s t : ℕ → ℕ) (th : ℕ) :
    genFunc (abSet h j b s t th) = genFunc (denseSetB h j b) * genFunc (sparseSetC h s t th) := by
  change genFunc (disjointUnion (liftFin1 (denseSetB h j b)) (sparseSetC h s t th)) = _
  rw [lemmagenfunc, genFunc_liftFin1]

private lemma sum_fin_shift {M : Type*} [AddCommMonoid M] (n k : ℕ) (hk : 1 ≤ k) (g : ℕ → M) :
    ∑ i : Fin n, g (i.1 + k) = ∑ m ∈ Finset.Icc k (k + n - 1), g m := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · rw [Fin.sum_univ_eq_sum_range (fun j ↦ g (j + k)) n]
    have himg : Finset.Icc k (k + n - 1) = (Finset.range n).image (· + k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - k, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
    rw [himg, Finset.sum_image fun a _ b _ h ↦ by omega]

private lemma prod_fin_shift {M : Type*} [CommMonoid M] (n k : ℕ) (hk : 1 ≤ k) (g : ℕ → M) :
    ∏ i : Fin n, g (i.1 + k) = ∏ m ∈ Finset.Icc k (k + n - 1), g m := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · rw [Finset.univ_eq_empty, Finset.prod_empty, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  · rw [Fin.prod_univ_eq_prod_range (fun j ↦ g (j + k)) n]
    have himg : Finset.Icc k (k + n - 1) = (Finset.range n).image (· + k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - k, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
    rw [himg, Finset.prod_image fun a _ b _ h ↦ by omega]

theorem sparseSetC_card {h : ℕ} (hh : 4 ≤ h) {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, 2 ≤ s m) (ht : ∀ m ∈ Finset.Icc 2 (h - 1), 2 ≤ t m)
    (hth : 2 ≤ th) :
    (sparseSetC h s t th).card =
      (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th := by
  change (disjointUnion
    (multiDisjointUnion (h - 3) fun i : Fin (h - 3 + 1) ↦
      liftFin1 (sparseSetS (i.1 + 3) (s (i.1 + 3))))
    (multiDisjointUnion (h - 2) fun i : Fin (h - 2 + 1) ↦
      if i.1 < h - 2 then liftFin1 (sparseSetT (i.1 + 2) (t (i.1 + 2)))
      else liftFin1 (sparseSetT h th))).card = _
  rw [disjointUnion_card, multiDisjointUnion_card, multiDisjointUnion_card]
  have hs_sum : ∑ i : Fin (h - 3 + 1), (liftFin1 (sparseSetS (i.1 + 3) (s (i.1 + 3)))).card =
      ∑ m ∈ Finset.Icc 3 h, s m := by
    have hcongr : ∀ i : Fin (h - 3 + 1),
        (liftFin1 (sparseSetS (i.1 + 3) (s (i.1 + 3)))).card = s (i.1 + 3) := fun i ↦ by
      rw [liftFin1_card]
      exact sparseSetS_card (by omega)
        (hs (i.1 + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    simp_rw [hcongr]
    simpa [show 3 + (h - 3 + 1) - 1 = h by omega] using
      sum_fin_shift (h - 3 + 1) 3 (by omega) s
  have ht_sum : ∑ i : Fin (h - 2 + 1),
      (if i.1 < h - 2 then liftFin1 (sparseSetT (i.1 + 2) (t (i.1 + 2)))
        else liftFin1 (sparseSetT h th)).card =
      (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th := by
    rw [Fin.sum_univ_castSucc]
    have hpref : ∑ i : Fin (h - 2),
        (if (i.castSucc : Fin (h - 2 + 1)).1 < h - 2 then
          liftFin1 (sparseSetT ((i.castSucc : Fin (h - 2 + 1)).1 + 2)
            (t ((i.castSucc : Fin (h - 2 + 1)).1 + 2)))
        else liftFin1 (sparseSetT h th)).card =
        ∑ m ∈ Finset.Icc 2 (h - 1), t m := by
      have hcongr : ∀ i : Fin (h - 2),
          (if (i.castSucc : Fin (h - 2 + 1)).1 < h - 2 then
            liftFin1 (sparseSetT ((i.castSucc : Fin (h - 2 + 1)).1 + 2)
              (t ((i.castSucc : Fin (h - 2 + 1)).1 + 2)))
          else liftFin1 (sparseSetT h th)).card = t (i.1 + 2) := fun i ↦ by
        rw [ite_eq_left_iff.mpr (fun hlt ↦ absurd (by simp [i.2]) hlt), liftFin1_card]
        exact sparseSetT_card (by omega)
          (ht (i.1 + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      simp_rw [hcongr]
      simpa [show 2 + (h - 2) - 1 = h - 1 by omega] using sum_fin_shift (h - 2) 2 (by omega) t
    have hlast : (if (Fin.last (h - 2)).1 < h - 2 then
        liftFin1 (sparseSetT ((Fin.last (h - 2)).1 + 2)
          (t ((Fin.last (h - 2)).1 + 2)))
        else liftFin1 (sparseSetT h th)).card = th := by
      rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (by simp)), liftFin1_card]
      exact sparseSetT_card (by omega) hth
    rw [hpref, hlast]
  rw [hs_sum, ht_sum, add_assoc]

theorem genFunc_sparseSetC {h : ℕ} (hh : 4 ≤ h) (s t : ℕ → ℕ) (th : ℕ) :
    genFunc (sparseSetC h s t th) =
      (∏ m ∈ Finset.Icc 3 h, genFunc (sparseSetS m (s m))) *
        (∏ m ∈ Finset.Icc 2 (h - 1), genFunc (sparseSetT m (t m))) *
          genFunc (sparseSetT h th) := by
  change genFunc (disjointUnion
    (multiDisjointUnion (h - 3) fun i : Fin (h - 3 + 1) ↦
      liftFin1 (sparseSetS (i.1 + 3) (s (i.1 + 3))))
    (multiDisjointUnion (h - 2) fun i : Fin (h - 2 + 1) ↦
      if i.1 < h - 2 then liftFin1 (sparseSetT (i.1 + 2) (t (i.1 + 2)))
      else liftFin1 (sparseSetT h th))) = _
  rw [lemmagenfunc, genFunc_multiDisjointUnion, genFunc_multiDisjointUnion]
  have hs_prod : ∏ i : Fin (h - 3 + 1), genFunc (liftFin1 (sparseSetS (i.1 + 3) (s (i.1 + 3)))) =
      ∏ m ∈ Finset.Icc 3 h, genFunc (sparseSetS m (s m)) := by
    simp_rw [genFunc_liftFin1]
    simpa [show 3 + (h - 3 + 1) - 1 = h by omega] using
      prod_fin_shift (h - 3 + 1) 3 (by omega) (fun m ↦ genFunc (sparseSetS m (s m)))
  have ht_prod : ∏ i : Fin (h - 2 + 1),
      genFunc (if i.1 < h - 2 then liftFin1 (sparseSetT (i.1 + 2) (t (i.1 + 2)))
        else liftFin1 (sparseSetT h th)) =
      (∏ m ∈ Finset.Icc 2 (h - 1), genFunc (sparseSetT m (t m))) * genFunc (sparseSetT h th) := by
    rw [Fin.prod_univ_castSucc]
    have hpref : ∏ i : Fin (h - 2),
        genFunc (if (i.castSucc : Fin (h - 2 + 1)).1 < h - 2 then
          liftFin1 (sparseSetT ((i.castSucc : Fin (h - 2 + 1)).1 + 2)
            (t ((i.castSucc : Fin (h - 2 + 1)).1 + 2)))
        else liftFin1 (sparseSetT h th)) =
        ∏ m ∈ Finset.Icc 2 (h - 1), genFunc (sparseSetT m (t m)) := by
      have hcongr : ∀ i : Fin (h - 2),
          genFunc (if (i.castSucc : Fin (h - 2 + 1)).1 < h - 2 then
            liftFin1 (sparseSetT ((i.castSucc : Fin (h - 2 + 1)).1 + 2)
              (t ((i.castSucc : Fin (h - 2 + 1)).1 + 2)))
          else liftFin1 (sparseSetT h th)) = genFunc (sparseSetT (i.1 + 2) (t (i.1 + 2))) :=
        fun i ↦ by
          rw [ite_eq_left_iff.mpr (fun hlt ↦ absurd (by simp [i.2]) hlt), genFunc_liftFin1]; rfl
      simp_rw [hcongr]
      simpa [show 2 + (h - 2) - 1 = h - 1 by omega] using
        prod_fin_shift (h - 2) 2 (by omega) (fun m ↦ genFunc (sparseSetT m (t m)))
    have hlast : genFunc (if (Fin.last (h - 2)).1 < h - 2 then
        liftFin1 (sparseSetT ((Fin.last (h - 2)).1 + 2)
          (t ((Fin.last (h - 2)).1 + 2)))
        else liftFin1 (sparseSetT h th)) = genFunc (sparseSetT h th) := by
      rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (by simp)), genFunc_liftFin1]
    rw [hpref, hlast]
  rw [hs_prod, ht_prod, mul_assoc]

theorem abSet_card {h j b : ℕ} (hh : 4 ≤ h) (hb : 3 ≤ b) (hj : j ≤ (h - 1) * (b - 2) + 1)
    {s t : ℕ → ℕ} {th : ℕ} (hs : ∀ m ∈ Finset.Icc 3 h, 2 ≤ s m)
    (ht : ∀ m ∈ Finset.Icc 2 (h - 1), 2 ≤ t m) (hth : 2 ≤ th) :
    (abSet h j b s t th).card =
      b + (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th := by
  change (disjointUnion (liftFin1 (denseSetB h j b)) (sparseSetC h s t th)).card = _
  rw [disjointUnion_card, liftFin1_card, denseSetB_card (by omega) hb hj,
    sparseSetC_card hh hs ht hth]
  ring

theorem card_nsmul_abSet (h j b : ℕ) (s t : ℕ → ℕ) (th : ℕ) :
    (h • abSet h j b s t th).card =
      ∑ η ∈ Finset.range (h + 1),
        (η • sparseSetC h s t th).card * ((h - η) • denseSetB h j b).card := by
  change (h • disjointUnion (liftFin1 (denseSetB h j b)) (sparseSetC h s t th)).card = _
  rw [card_nsmul_disjointUnion,
    ← Finset.sum_range_reflect (fun i ↦ (i • liftFin1 (denseSetB h j b)).card *
      ((h - i) • sparseSetC h s t th).card) (h + 1)]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  rw [Finset.mem_range] at hη
  rw [show h + 1 - 1 - η = h - η by omega, show h - (h - η) = η by omega,
    card_nsmul_liftFin1, mul_comm]

end MultiDisjointUnion

section TruncAndDiffFormulas

/-- Rescaled generating-function factor `(1 - X) ^ ℓ * F_{S_{m, ℓ}}(X)`. -/
noncomputable def prodP_S (m ℓ : ℕ) : PowerSeries ℝ :=
  (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetS m ℓ)

/-- Rescaled generating-function factor `(1 - X) ^ ℓ * F_{T_{m, ℓ}}(X)`. -/
noncomputable def prodP_T (m ℓ : ℕ) : PowerSeries ℝ :=
  (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetT m ℓ)

theorem prodP_S_def (m ℓ : ℕ) :
    prodP_S m ℓ = (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetS m ℓ) := by
  rfl

theorem prodP_T_def (m ℓ : ℕ) :
    prodP_T m ℓ = (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetT m ℓ) := by
  rfl

private lemma inv_one_sub_X_pow_mul_self (c : ℕ) :
    ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ * (1 - PowerSeries.X) ^ c = 1 := by
  have h1 : (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ * (1 - PowerSeries.X) = 1 := by
    ext η
    rw [mul_sub, mul_one, map_sub]
    cases η with
    | zero =>
      rw [mul_comm _ PowerSeries.X, ← pow_one (PowerSeries.X : PowerSeries ℝ),
        PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), sub_zero,
        PowerSeries.coeff_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp
    | succ k =>
      rw [mul_comm _ PowerSeries.X, ← pow_one (PowerSeries.X : PowerSeries ℝ),
        PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
        show k + 1 - 1 = k by omega, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun hk0 ↦ absurd hk0 (Nat.succ_ne_zero k))]
      have hkp : PowerSeries.coeff (k + 1) ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) = 1 := by
        simpa using inv_one_sub_X_coeff 1 (k + 1)
      have hk : PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) = 1 := by
        simpa using inv_one_sub_X_coeff 1 k
      simp only [pow_one]
      rw [hkp, hk, sub_self]
  rw [← PowerSeries.inv_pow, ← mul_pow, h1, one_pow]

theorem seriesTruncEq_prodP_T_top {h th : ℕ} (hh : 2 ≤ h) (hth : 2 ≤ th) :
    SeriesTruncEq h (prodP_T h th) 1 := by
  obtain ⟨Q, _, _, hQ⟩ := lemmaHTML_factor (m := h) (ℓ := th) hh hth
  rw [prodP_T_def, hQ, seriesTruncEq_iff]
  intro i hi
  rw [map_sub, PowerSeries.smul_eq_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun hlt ↦ absurd hi (by omega)),
    mul_zero, sub_zero]

private lemma prod_pow_eq_pow_sum {R : Type*} [CommMonoid R] (s : Finset ℕ) (a : R) (f : ℕ → ℕ) :
    ∏ m ∈ s, a ^ f m = a ^ ∑ m ∈ s, f m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_add]

theorem genFunc_sparseSetC_eq {h c : ℕ} (hh : 4 ≤ h) (s t : ℕ → ℕ) (th : ℕ)
    (hc : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    genFunc (sparseSetC h s t th) =
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        ((∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
          (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m)) * prodP_T h th) := by
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ c =
      (∏ m ∈ Finset.Icc 3 h, (1 - PowerSeries.X : PowerSeries ℝ) ^ s m) *
        (∏ m ∈ Finset.Icc 2 (h - 1), (1 - PowerSeries.X : PowerSeries ℝ) ^ t m) *
          (1 - PowerSeries.X : PowerSeries ℝ) ^ th := by
    rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_add, ← pow_add, hc]
  have hprod : (∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
        (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m)) * prodP_T h th =
      (1 - PowerSeries.X : PowerSeries ℝ) ^ c * genFunc (sparseSetC h s t th) := by
    simp only [prodP_S_def, prodP_T_def, Finset.prod_mul_distrib]
    rw [genFunc_sparseSetC hh, hpow]
    ring
  rw [hprod, ← mul_assoc, inv_one_sub_X_pow_mul_self, one_mul]

theorem genFunc_sparseSetC_trunc {h c : ℕ} (hh : 4 ≤ h) {s t : ℕ → ℕ} {th : ℕ}
    (hth : 2 ≤ th)
    (hc : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    SeriesTruncEq h (genFunc (sparseSetC h s t th))
      (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        ((∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
          (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m)))) := by
  rw [genFunc_sparseSetC_eq hh s t th hc]
  have h1 := (SeriesTruncEq.refl h ((∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
    (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m)))).mul_congr
    (seriesTruncEq_prodP_T_top (by omega) hth)
  rw [mul_one] at h1
  exact (SeriesTruncEq.refl h (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹)).mul_congr h1

theorem genFunc_sparseSetC_trunc_twos {h c : ℕ} (hh : 4 ≤ h) {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, s m = 2) (ht : ∀ m ∈ Finset.Icc 2 (h - 1), t m = 2)
    (hth : 2 ≤ th)
    (hc : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    SeriesTruncEq h (genFunc (sparseSetC h s t th))
      (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹) := by
  have htr := genFunc_sparseSetC_trunc hh hth hc
  have hps : ∏ m ∈ Finset.Icc 3 h, prodP_S m (s m) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    rw [hs m hm, prodP_S_def, lemmaHSML_exact (by rw [Finset.mem_Icc] at hm; omega) le_rfl]
    simp
  have hpt : ∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    obtain ⟨Q, _, _, hQ⟩ :=
      lemmaHTML_factor (m := m) (ℓ := 2) (by rw [Finset.mem_Icc] at hm; omega) le_rfl
    rw [ht m hm, prodP_T_def, hQ]
    simp
  rw [hps, hpt, mul_one, mul_one] at htr
  exact htr

theorem card_nsmul_sparseSetC_twos {h c η : ℕ} (hh : 4 ≤ h) {s t : ℕ → ℕ} {th : ℕ}
    (hs : ∀ m ∈ Finset.Icc 3 h, s m = 2) (ht : ∀ m ∈ Finset.Icc 2 (h - 1), t m = 2)
    (hth : 2 ≤ th)
    (hc : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c)
    (hη : η ≤ h) :
    (η • sparseSetC h s t th).card = Nat.choose (η + c - 1) η := by
  have htr := (seriesTruncEq_iff.mp (genFunc_sparseSetC_trunc_twos hh hs ht hth hc)) η hη
  rw [coeff_genFunc, inv_one_sub_X_coeff] at htr
  exact Nat.cast_injective htr

private lemma seriesTruncEq_sub {h : ℕ} {P₁ Q₁ P₂ Q₂ : PowerSeries ℝ}
    (h₁ : SeriesTruncEq h P₁ Q₁) (h₂ : SeriesTruncEq h P₂ Q₂) :
    SeriesTruncEq h (P₁ - P₂) (Q₁ - Q₂) := by
  rw [seriesTruncEq_iff] at h₁ h₂ ⊢
  intro i hi
  rw [map_sub, map_sub, h₁ i hi, h₂ i hi]

private lemma sum_update_succ_add_pred {S : Finset ℕ} {μ : ℕ} (hμ : μ ∈ S) (f : ℕ → ℕ)
    {th : ℕ} (hth : 1 ≤ th) :
    (∑ m ∈ S, Function.update f μ (f μ + 1) m) + (th - 1) = (∑ m ∈ S, f m) + th := by
  have h1 := Finset.add_sum_erase S (Function.update f μ (f μ + 1)) hμ
  have h2 := Finset.add_sum_erase S f hμ
  have hrest : ∑ m ∈ S.erase μ, Function.update f μ (f μ + 1) m = ∑ m ∈ S.erase μ, f m :=
    Finset.sum_congr rfl fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
  rw [Function.update_self, hrest] at h1
  omega

theorem genFunc_sparseSetC_diff_s {h c μ : ℕ} (hh : 4 ≤ h) (hμ : μ ∈ Finset.Icc 3 h)
    {s t : ℕ → ℕ} {th : ℕ} (hsμ : 2 ≤ s μ) (hth : 3 ≤ th)
    (hc : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    SeriesTruncEq h
      (genFunc (sparseSetC h s t th) -
        genFunc (sparseSetC h (Function.update s μ (s μ + 1)) t (th - 1)))
      (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        (PowerSeries.X ^ μ *
          ((1 - PowerSeries.X ^ μ : PowerSeries ℝ) ^ (s μ - 2) *
            (∏ m ∈ (Finset.Icc 3 h).erase μ, prodP_S m (s m)) *
            (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m))))) := by
  have hc' : (∑ m ∈ Finset.Icc 3 h, Function.update s μ (s μ + 1) m) +
      (∑ m ∈ Finset.Icc 2 (h - 1), t m) + (th - 1) = c := by
    have := sum_update_succ_add_pred hμ s (by omega : 1 ≤ th)
    omega
  have h1 := genFunc_sparseSetC_trunc hh (by omega) hc
  have h2 := genFunc_sparseSetC_trunc hh (by omega : 2 ≤ th - 1) hc'
  have hsub := seriesTruncEq_sub h1 h2
  have hprod_S : ∏ m ∈ Finset.Icc 3 h, prodP_S m (Function.update s μ (s μ + 1) m) =
      prodP_S μ (s μ + 1) * ∏ m ∈ (Finset.Icc 3 h).erase μ, prodP_S m (s m) := by
    rw [← Finset.mul_prod_erase (Finset.Icc 3 h) _ hμ, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hprod_S0 : ∏ m ∈ Finset.Icc 3 h, prodP_S m (s m) =
      prodP_S μ (s μ) * ∏ m ∈ (Finset.Icc 3 h).erase μ, prodP_S m (s m) :=
    (Finset.mul_prod_erase (Finset.Icc 3 h) (fun m ↦ prodP_S m (s m)) hμ).symm
  have hdiff_S : prodP_S μ (s μ) - prodP_S μ (s μ + 1) =
      PowerSeries.X ^ μ * (1 - PowerSeries.X ^ μ : PowerSeries ℝ) ^ (s μ - 2) := by
    rw [prodP_S_def, prodP_S_def]
    exact lemmaHSML_diff (by rw [Finset.mem_Icc] at hμ; omega) hsμ
  have heq : ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        ((∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
          (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m))) -
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        ((∏ m ∈ Finset.Icc 3 h, prodP_S m (Function.update s μ (s μ + 1) m)) *
          (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m))) =
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        (PowerSeries.X ^ μ *
          ((1 - PowerSeries.X ^ μ : PowerSeries ℝ) ^ (s μ - 2) *
            (∏ m ∈ (Finset.Icc 3 h).erase μ, prodP_S m (s m)) *
            (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m)))) := by
    rw [hprod_S, hprod_S0]
    calc _ = ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
          ((prodP_S μ (s μ) - prodP_S μ (s μ + 1)) *
            (∏ m ∈ (Finset.Icc 3 h).erase μ, prodP_S m (s m)) *
            (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m))) := by ring
      _ = _ := by rw [hdiff_S]; ring
  rwa [← heq]

theorem genFunc_sparseSetC_diff_t {h c μ : ℕ} (hh : 4 ≤ h) (hμ : μ ∈ Finset.Icc 2 (h - 1))
    {s t : ℕ → ℕ} {th : ℕ} (htμ : 2 ≤ t μ) (hth : 3 ≤ th)
    (hc : (∑ m ∈ Finset.Icc 3 h, s m) + (∑ m ∈ Finset.Icc 2 (h - 1), t m) + th = c) :
    ∃ Q : PowerSeries ℝ, PowerSeries.coeff 0 Q = 1 ∧
      (∀ i, |PowerSeries.coeff i Q| ≤ 2 * ((t μ + 1 : ℕ) : ℝ) ^ i) ∧
      SeriesTruncEq h
        (genFunc (sparseSetC h s t th) -
          genFunc (sparseSetC h s (Function.update t μ (t μ + 1)) (th - 1)))
        (((t μ - 1 : ℕ) : ℝ) • (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
          (PowerSeries.X ^ (μ + 1) *
            (Q * (∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
              (∏ m ∈ (Finset.Icc 2 (h - 1)).erase μ, prodP_T m (t m)))))) := by
  obtain ⟨Q, hQ0, hQbd, hQeq⟩ :=
    lemmaHTML_diff (m := μ) (ℓ := t μ) (by rw [Finset.mem_Icc] at hμ; omega) htμ
  refine ⟨Q, hQ0, hQbd, ?_⟩
  have hc' : (∑ m ∈ Finset.Icc 3 h, s m) +
      (∑ m ∈ Finset.Icc 2 (h - 1), Function.update t μ (t μ + 1) m) + (th - 1) = c := by
    have := sum_update_succ_add_pred hμ t (by omega : 1 ≤ th)
    omega
  have h1 := genFunc_sparseSetC_trunc hh (by omega) hc
  have h2 := genFunc_sparseSetC_trunc hh (by omega : 2 ≤ th - 1) hc'
  have hsub := seriesTruncEq_sub h1 h2
  have hprod_T : ∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (Function.update t μ (t μ + 1) m) =
      prodP_T μ (t μ + 1) * ∏ m ∈ (Finset.Icc 2 (h - 1)).erase μ, prodP_T m (t m) := by
    rw [← Finset.mul_prod_erase (Finset.Icc 2 (h - 1)) _ hμ, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hprod_T0 : ∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m) =
      prodP_T μ (t μ) * ∏ m ∈ (Finset.Icc 2 (h - 1)).erase μ, prodP_T m (t m) :=
    (Finset.mul_prod_erase (Finset.Icc 2 (h - 1)) (fun m ↦ prodP_T m (t m)) hμ).symm
  have hdiff_T : prodP_T μ (t μ) - prodP_T μ (t μ + 1) =
      ((t μ - 1 : ℕ) : ℝ) • PowerSeries.X ^ (μ + 1) * Q := by
    rw [prodP_T_def, prodP_T_def]
    exact hQeq
  have heq : ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        ((∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
          (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (t m))) -
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        ((∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
          (∏ m ∈ Finset.Icc 2 (h - 1), prodP_T m (Function.update t μ (t μ + 1) m))) =
      ((t μ - 1 : ℕ) : ℝ) • (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
        (PowerSeries.X ^ (μ + 1) *
          (Q * (∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
            (∏ m ∈ (Finset.Icc 2 (h - 1)).erase μ, prodP_T m (t m))))) := by
    rw [hprod_T, hprod_T0]
    calc _ = ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
          ((prodP_T μ (t μ) - prodP_T μ (t μ + 1)) *
            (∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
            (∏ m ∈ (Finset.Icc 2 (h - 1)).erase μ, prodP_T m (t m))) := by ring
      _ = ((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹ *
          ((((t μ - 1 : ℕ) : ℝ) • PowerSeries.X ^ (μ + 1) * Q) *
            (∏ m ∈ Finset.Icc 3 h, prodP_S m (s m)) *
            (∏ m ∈ (Finset.Icc 2 (h - 1)).erase μ, prodP_T m (t m))) := by rw [hdiff_T]
      _ = _ := by
        rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
        ring
  rwa [← heq]

end TruncAndDiffFormulas

end Papers.arxiv_2510_23022
