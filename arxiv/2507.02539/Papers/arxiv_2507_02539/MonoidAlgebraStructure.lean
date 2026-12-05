module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Semisimple algebras
   related to immaculate tableaux", arXiv:2507.02539, https://arxiv.org/abs/2507.02539v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2507_02539.Immacutations

/-!
# Monoid Algebra Structure on Immaculate Algebras and Order-$n$ Immacutations

This module formalizes the monoid algebra structure on the immaculate algebra
$\mathbb{C}\mathcal{I}_n$, the induced monoid and linear-order structures on order-$n$
immacutations, and the complete $7$-element worked example at $n = 3$:

1. **Shifted basis $\{h_{T_1, T_2}^\alpha\}$ and explicit inverse transition**: defines the
   multiplicative basis elements `hBasisElt`, the identity `immaculateId`, and the
   quasi-identity `immaculateQid`, together with the explicit inverse coordinate map
   `eToHCoords`, basis `hBasis`, and linear equivalence `hReprEquiv`.
2. **Product rules, monoid on `Immacutation n`, and $\mathbb{C}\mathcal{I}_n \cong
   \mathbb{C}\mathcal{C}_n$**: proves the closed multiplication laws for `hBasisElt`, installs
   monoid structures `instMonoidSITPair` and `instMonoidImmacutation`, constructs `hImmacBasis`,
   and proves the algebra isomorphism `immaculateAlgebraEquivMonoidAlgebra`.
3. **Triangle linear order $\triangleleft$ and linear order on `Immacutation n`**: orders
   compositions with $(1^n) \triangleleft (n) \triangleleft \alpha$ (lexicographic otherwise) and
   induces `instLinearOrderImmacutation` on `Immacutation n`.
4. **Worked $n = 3$ example**: enumerates `immacThree₁`–`immacThree₇`, proves `immacThree_chain`,
   `card_immacutation_three`, `immacThree_classification`, and verifies all $49$ entries of the
   $7 \times 7$ multiplication table.

## Main declarations

- `Papers.arxiv_2507_02539.sitPairOne`, `Papers.arxiv_2507_02539.sitPairQid`,
  `Papers.arxiv_2507_02539.hBasisElt`, `Papers.arxiv_2507_02539.immaculateId`,
  `Papers.arxiv_2507_02539.immaculateQid`, `Papers.arxiv_2507_02539.eToHCoords`,
  `Papers.arxiv_2507_02539.hReprEquiv`, `Papers.arxiv_2507_02539.hBasis`,
  `Papers.arxiv_2507_02539.hBasisElt_injective`.
- `Papers.arxiv_2507_02539.sitPairMul`, `Papers.arxiv_2507_02539.instMonoidSITPair`,
  `Papers.arxiv_2507_02539.instMonoidImmacutation`, `Papers.arxiv_2507_02539.immacutationId`,
  `Papers.arxiv_2507_02539.immacutationQid`, `Papers.arxiv_2507_02539.hImmacBasis`,
  `Papers.arxiv_2507_02539.immaculateAlgebraEquivMonoidAlgebra`,
  `Papers.arxiv_2507_02539.immaculateAlgebra_is_monoidAlgebra`,
  `Papers.arxiv_2507_02539.immaculateAlgebra_is_monoidAlgebra_pos`.
- `Papers.arxiv_2507_02539.compTriangleKey`,
  `Papers.arxiv_2507_02539.compTriangleLinearOrder`,
  `Papers.arxiv_2507_02539.compTriangleLt`, `Papers.arxiv_2507_02539.immacutationWord`,
  `Papers.arxiv_2507_02539.immacutationShape`, `Papers.arxiv_2507_02539.immacutationKey`,
  `Papers.arxiv_2507_02539.instLinearOrderImmacutation`,
  `Papers.arxiv_2507_02539.immacutation_lt_iff`.
- `Papers.arxiv_2507_02539.immacThree₁`–`Papers.arxiv_2507_02539.immacThree₇`,
  `Papers.arxiv_2507_02539.immacThree_chain`,
  `Papers.arxiv_2507_02539.card_immacutation_three`,
  `Papers.arxiv_2507_02539.immacThree_classification`,
  `Papers.arxiv_2507_02539.immacThree_row₁`–`Papers.arxiv_2507_02539.immacThree_row₇`,
  `Papers.arxiv_2507_02539.immacThree_mul_table`.

## Source correspondence

- Source file: `ImmaculateV617.tex` (Section 3.1, `qid`, product rules, linear order
  $\triangleleft$, and $n = 3$ example).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_02539

open Finset Module

/-! ### Shifted basis $h_{T_1, T_2}^\alpha$ and inverse transition -/

section ShiftedBasis

private instance instDecidableExistsSingle (n : ℕ) (α : Composition n) :
    Decidable (∃ hn : 0 < n, α = Composition.single n hn) :=
  if hn : 0 < n then
    decidable_of_iff (α = Composition.single n hn) ⟨fun h ↦ ⟨hn, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨hn', _⟩ ↦ hn hn'

private lemma ones_ne_single_of_two_le {n : ℕ} (h2 : 2 ≤ n) (hn : 0 < n) :
    Composition.ones n ≠ Composition.single n hn := fun h ↦ by
  have hl := congrArg Composition.length h
  simp only [Composition.ones_length, Composition.single_length] at hl; omega

private lemma composition_unique_of_le_one {n : ℕ} (hn : n ≤ 1) (α : Composition n) :
    α = Composition.ones n := by
  rcases n with _ | _ | n
  · exact Composition.ext (by simp)
  · rcases hblocks : α.blocks with _ | ⟨a, as⟩
    · have hsum := α.blocks_sum; simp [hblocks] at hsum
    · have ha : 0 < a := α.blocks_pos (by simp [hblocks])
      have hsum : a + as.sum = 1 := by simpa [hblocks] using α.blocks_sum
      have hnil : as = [] := by
        rcases as with _ | ⟨b, bs⟩
        · rfl
        · have hb : 0 < b := α.blocks_pos (by simp [hblocks])
          simp only [List.sum_cons] at hsum; omega
      exact Composition.ext (by simp [hblocks, show a = 1 by omega, hnil])
  · omega

private lemma sitPair_eq_of_ones {n : ℕ} (p : SITPair n) (hp : p.1 = Composition.ones n) :
    p = ⟨Composition.ones n, default, default⟩ := by
  rcases p with ⟨α, T₁, T₂⟩; dsimp only at hp; subst hp
  exact congrArg (fun x ↦ (⟨Composition.ones n, x⟩ : SITPair n))
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private lemma sitPair_eq_of_single {n : ℕ} {hn : 0 < n} (p : SITPair n)
    (hp : p.1 = Composition.single n hn) : p = ⟨Composition.single n hn, default, default⟩ := by
  rcases p with ⟨α, T₁, T₂⟩; dsimp only at hp; subst hp
  exact congrArg (fun x ↦ (⟨Composition.single n hn, x⟩ : SITPair n))
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private lemma sitPair_subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (SITPair n) :=
  ⟨fun p q ↦ by
    rw [sitPair_eq_of_ones p (composition_unique_of_le_one hn p.1),
      sitPair_eq_of_ones q (composition_unique_of_le_one hn q.1)]⟩

/-- The canonical identity index in `SITPair n`. -/
noncomputable def sitPairOne (n : ℕ) : SITPair n :=
  if hn : 0 < n then ⟨Composition.single n hn, default, default⟩
  else ⟨Composition.ones n, default, default⟩

/-- At order $0$, `sitPairOne 0` is the unique pair of shape $(1^0)$. -/
theorem sitPairOne_zero : sitPairOne 0 = ⟨Composition.ones 0, default, default⟩ := by
  simp [sitPairOne]

/-- For $n > 0$, `sitPairOne n` is the unique pair of horizontal shape $(n)$. -/
theorem sitPairOne_pos {n : ℕ} (hn : 0 < n) :
    sitPairOne n = ⟨Composition.single n hn, default, default⟩ := by simp [sitPairOne, hn]

/-- The quasi-identity index `qid` in `SITPair n`, of vertical shape $(1^n)$. -/
noncomputable def sitPairQid (n : ℕ) : SITPair n := ⟨Composition.ones n, default, default⟩

/-- Definitional unfolding of `sitPairQid`. -/
theorem sitPairQid_def (n : ℕ) : sitPairQid n = ⟨Composition.ones n, default, default⟩ := rfl

private lemma sitPair_eq_sitPairOne_of_single {n : ℕ} {hn : 0 < n} (p : SITPair n)
    (hp : p.1 = Composition.single n hn) : p = sitPairOne n := by
  rw [sitPair_eq_of_single p hp, sitPairOne_pos hn]

private lemma sitPair_eq_sitPairQid_of_ones {n : ℕ} (p : SITPair n)
    (hp : p.1 = Composition.ones n) : p = sitPairQid n := sitPair_eq_of_ones p hp

/-- The shifted basis element $h_{T_1, T_2}^\alpha \in \mathbb{C}\mathcal{I}_n$: $1$ when
$\alpha = (n)$ ($n > 0$), $e_{T_1, T_2}^{(1^n)}$ when $\alpha = (1^n)$ ($\alpha \ne (n)$),
and $e^{(1^n)} + e_{T_1, T_2}^\alpha$ otherwise. -/
noncomputable def hBasisElt {n : ℕ} (p : SITPair n) : ImmaculateAlgebra n :=
  if ∃ hn : 0 < n, p.1 = Composition.single n hn then (1 : ImmaculateAlgebra n)
  else if p.1 = Composition.ones n then immaculateMatrixUnit p
  else immaculateMatrixUnit (sitPairQid n) + immaculateMatrixUnit p

/-- Definitional unfolding of `hBasisElt`. -/
theorem hBasisElt_def {n : ℕ} (p : SITPair n) :
    hBasisElt p =
      if ∃ hn : 0 < n, p.1 = Composition.single n hn then (1 : ImmaculateAlgebra n)
      else if p.1 = Composition.ones n then immaculateMatrixUnit p
      else immaculateMatrixUnit (sitPairQid n) + immaculateMatrixUnit p := rfl

/-- On the horizontal single-row composition $(n)$ ($n > 0$), `hBasisElt` equals $1$. -/
@[simp]
theorem hBasisElt_single {n : ℕ} (hn : 0 < n)
    (T₁ T₂ : StandardImmaculateTableau (Composition.single n hn)) :
    hBasisElt ⟨Composition.single n hn, T₁, T₂⟩ = 1 := by
  rw [hBasisElt_def, ite_eq_left]; exact ⟨hn, rfl⟩

private lemma one_eq_matrixUnit_of_le_one {n : ℕ} (hn : n ≤ 1) (p : SITPair n) :
    (1 : ImmaculateAlgebra n) = immaculateMatrixUnit p := by
  have hsub := sitPair_subsingleton_of_le_one hn
  rw [one_immaculateAlgebra_eq_sum,
    Finset.sum_eq_single (Composition.ones n)
      (fun α _ hα ↦ False.elim (hα (composition_unique_of_le_one hn α)))
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single (default : StandardImmaculateTableau (Composition.ones n))
      (fun T _ hT ↦ False.elim (hT (Subsingleton.elim T default)))
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Subsingleton.elim p (sitPairQid n), sitPairQid_def]

/-- On the vertical composition $(1^n)$, `hBasisElt` equals $e_{T_1, T_2}^{(1^n)}$. -/
@[simp]
theorem hBasisElt_ones {n : ℕ} (T₁ T₂ : StandardImmaculateTableau (Composition.ones n)) :
    hBasisElt ⟨Composition.ones n, T₁, T₂⟩ = immaculateMatrixUnit ⟨Composition.ones n, T₁, T₂⟩ := by
  by_cases hn1 : n = 1
  · subst hn1; rw [hBasisElt_def, ite_eq_left ⟨Nat.one_pos, Composition.ext rfl⟩]
    exact one_eq_matrixUnit_of_le_one le_rfl _
  · rw [hBasisElt_def, ite_eq_right, ite_eq_left rfl]; rintro ⟨hn0, h⟩
    have hl := congrArg Composition.length h
    simp only [Composition.ones_length, Composition.single_length] at hl; exact hn1 hl

/-- On any composition $\alpha$ other than $(n)$ ($n > 0$) and $(1^n)$, `hBasisElt` equals
$e^{(1^n)} + e_{T_1, T_2}^\alpha$. -/
theorem hBasisElt_other {n : ℕ} {p : SITPair n}
    (h1 : ¬ ∃ hn : 0 < n, p.1 = Composition.single n hn) (h2 : p.1 ≠ Composition.ones n) :
    hBasisElt p = immaculateMatrixUnit (sitPairQid n) + immaculateMatrixUnit p := by
  rw [hBasisElt_def, ite_eq_right h1, ite_eq_right h2]

private lemma hBasisElt_eq_matrixUnit_of_le_one {n : ℕ} (hn : n ≤ 1) (p : SITPair n) :
    hBasisElt p = immaculateMatrixUnit p := by
  have hsub := sitPair_subsingleton_of_le_one hn
  rw [Subsingleton.elim p (sitPairQid n)]; exact hBasisElt_ones _ _

/-- The monoid identity basis element $\mathrm{id} \in \mathbb{C}\mathcal{I}_n$. -/
noncomputable def immaculateId (n : ℕ) : ImmaculateAlgebra n := hBasisElt (sitPairOne n)

/-- Definitional unfolding of `immaculateId`. -/
theorem immaculateId_def (n : ℕ) : immaculateId n = hBasisElt (sitPairOne n) := rfl

/-- `immaculateId n` equals the multiplicative identity $1$ of $\mathbb{C}\mathcal{I}_n$. -/
@[simp]
theorem immaculateId_eq_one (n : ℕ) : immaculateId n = 1 := by
  by_cases hn : 0 < n
  · rw [immaculateId_def, sitPairOne_pos hn, hBasisElt_single]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [immaculateId_def, sitPairOne_zero, hBasisElt_ones]
    exact (one_eq_matrixUnit_of_le_one (Nat.zero_le 1) _).symm

/-- Expansion of `immaculateId n` as the sum of all diagonal matrix units. -/
theorem immaculateId_eq_sum (n : ℕ) :
    immaculateId n = ∑ α : Composition n, ∑ T : StandardImmaculateTableau α,
      immaculateMatrixUnit ⟨α, T, T⟩ := by rw [immaculateId_eq_one, one_immaculateAlgebra_eq_sum]

/-- The quasi-identity basis element $\mathrm{qid} = h^{(1^n)} \in \mathbb{C}\mathcal{I}_n$. -/
noncomputable def immaculateQid (n : ℕ) : ImmaculateAlgebra n := hBasisElt (sitPairQid n)

/-- Definitional unfolding of `immaculateQid`. -/
theorem immaculateQid_def (n : ℕ) : immaculateQid n = hBasisElt (sitPairQid n) := rfl

/-- `immaculateQid n` equals the single matrix unit $e^{(1^n)}$ for every $n \in \mathbb{N}$. -/
theorem immaculateQid_eq_matrixUnit (n : ℕ) :
    immaculateQid n = immaculateMatrixUnit (sitPairQid n) := hBasisElt_ones _ _

/-- Residual diagonal coordinate sum over compositions $\beta \notin \{(1^n), (n)\}$ appearing
in the expansion of $e^{(n)}$ in the shifted basis $\{h_{T_1, T_2}^\alpha\}$. -/
noncomputable def eToHExtraSum (n : ℕ) : SITPair n →₀ ℂ :=
  ∑ β : Composition n,
    if β = Composition.ones n ∨ (∃ hn : 0 < n, β = Composition.single n hn) then 0
    else ∑ T : StandardImmaculateTableau β,
      (Finsupp.single ⟨β, T, T⟩ 1 - Finsupp.single (sitPairQid n) 1)

/-- Explicit coordinate expansion of each matrix unit $e_{T_1, T_2}^\alpha$ in `{h}`. -/
noncomputable def eToHCoords {n : ℕ} (p : SITPair n) : SITPair n →₀ ℂ :=
  if n ≤ 1 then Finsupp.single p 1
  else if p.1 = Composition.ones n then Finsupp.single (sitPairQid n) 1
  else if ∃ hn : 0 < n, p.1 = Composition.single n hn then
    Finsupp.single (sitPairOne n) 1 - Finsupp.single (sitPairQid n) 1 - eToHExtraSum n
  else Finsupp.single p 1 - Finsupp.single (sitPairQid n) 1

/-- Linear map sending each matrix unit basis vector to its `eToHCoords` vector. -/
noncomputable def eToHLin (n : ℕ) : ImmaculateAlgebra n →ₗ[ℂ] (SITPair n →₀ ℂ) :=
  (immaculateMatrixUnitBasis n).constr ℂ eToHCoords

/-- Linear map evaluating a finitely supported linear combination against `hBasisElt`. -/
noncomputable def hLin (n : ℕ) : (SITPair n →₀ ℂ) →ₗ[ℂ] ImmaculateAlgebra n :=
  Finsupp.linearCombination ℂ hBasisElt

private lemma eToHLin_matrixUnit (n : ℕ) (p : SITPair n) :
    eToHLin n (immaculateMatrixUnit p) = eToHCoords p := by
  rw [eToHLin, ← immaculateMatrixUnitBasis_apply n p, Module.Basis.constr_basis]

private lemma sum_sit_ones {n : ℕ} {M : Type*} [AddCommMonoid M] (f : SITPair n → M) :
    (∑ T : StandardImmaculateTableau (Composition.ones n),
      f ⟨Composition.ones n, T, T⟩) = f (sitPairQid n) := by
  rw [Finset.sum_eq_single (default : StandardImmaculateTableau (Composition.ones n))
    (fun T _ hT ↦ False.elim (hT (Subsingleton.elim T default)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; rfl

private lemma sum_sit_single {n : ℕ} (hn : 0 < n) {M : Type*} [AddCommMonoid M]
    (f : SITPair n → M) :
    (∑ T : StandardImmaculateTableau (Composition.single n hn),
      f ⟨Composition.single n hn, T, T⟩) = f (sitPairOne n) := by
  rw [Finset.sum_eq_single (default : StandardImmaculateTableau (Composition.single n hn))
    (fun T _ hT ↦ False.elim (hT (Subsingleton.elim T default)))
    (fun h ↦ False.elim (h (Finset.mem_univ _))), sitPairOne_pos hn]

private lemma sum_composition_split {n : ℕ} (h2 : 2 ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Composition n → M) :
    ∑ α : Composition n, f α = f (Composition.ones n) + f (Composition.single n (by omega)) +
      ∑ α : Composition n,
        if α = Composition.ones n ∨ (∃ hn : 0 < n, α = Composition.single n hn) then 0
        else f α := by
  have hn0 : 0 < n := by omega
  have hne := ones_ne_single_of_two_le h2 hn0
  let s := (Finset.univ.erase (Composition.ones n)).erase (Composition.single n hn0)
  have hL : ∑ α : Composition n, f α =
      f (Composition.ones n) + f (Composition.single n hn0) + ∑ α ∈ s, f α := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ _),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩), ← add_assoc]
  have hR : (∑ α : Composition n,
      if α = Composition.ones n ∨ (∃ hn : 0 < n, α = Composition.single n hn) then 0 else f α) =
      ∑ α ∈ s, f α := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Composition.ones n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨hne.symm, Finset.mem_univ (Composition.single n hn0)⟩)]
    simp only [true_or, ↓reduceIte, zero_add, hn0, exists_true_left, or_true]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hα
    exact ite_eq_right fun h ↦ by
      rcases h with rfl | ⟨_, rfl⟩ <;> [exact hα.2.1 rfl; exact hα.1 rfl]
  rw [hL, hR]

/-- Applying `eToHLin n` to `hBasisElt p` recovers `Finsupp.single p 1`. -/
theorem eToHLin_hBasisElt (n : ℕ) (p : SITPair n) :
    eToHLin n (hBasisElt p) = Finsupp.single p 1 := by
  by_cases hn1 : n ≤ 1
  · rw [hBasisElt_eq_matrixUnit_of_le_one hn1 p, eToHLin_matrixUnit, eToHCoords, ite_eq_left hn1]
  · have h2 : 2 ≤ n := by omega
    by_cases hsing : ∃ hn : 0 < n, p.1 = Composition.single n hn
    · rcases hsing with ⟨hn, hp1⟩
      have hp_eq : p = sitPairOne n := sitPair_eq_sitPairOne_of_single p hp1
      have h1 : hBasisElt p = ∑ α : Composition n, ∑ T : StandardImmaculateTableau α,
          immaculateMatrixUnit ⟨α, T, T⟩ := by rw [hp_eq, ← immaculateId_def, immaculateId_eq_sum]
      rw [h1, map_sum]; simp_rw [map_sum, eToHLin_matrixUnit]
      rw [sum_composition_split h2, sum_sit_ones eToHCoords, sum_sit_single (by omega) eToHCoords]
      have hones : eToHCoords (sitPairQid n) = Finsupp.single (sitPairQid n) 1 := by
        rw [eToHCoords, ite_eq_right hn1, ite_eq_left (sitPairQid_def n ▸ rfl)]
      have hsingEq : eToHCoords (sitPairOne n) =
          Finsupp.single (sitPairOne n) 1 - Finsupp.single (sitPairQid n) 1 - eToHExtraSum n := by
        have hns := (ones_ne_single_of_two_le h2 (by omega : 0 < n)).symm
        have hs_eq : (sitPairOne n).1 = Composition.single n (by omega) := by rw [sitPairOne_pos]
        rw [eToHCoords, ite_eq_right hn1, ite_eq_right (hs_eq ▸ hns),
          ite_eq_left ⟨by omega, hs_eq⟩]
      have hrest : (∑ α : Composition n,
          if α = Composition.ones n ∨ (∃ hn : 0 < n, α = Composition.single n hn) then 0
          else ∑ T : StandardImmaculateTableau α, eToHCoords ⟨α, T, T⟩) = eToHExtraSum n := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        split_ifs with hα
        · rfl
        · push Not at hα
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [eToHCoords, ite_eq_right hn1, ite_eq_right hα.1,
            ite_eq_right (fun ⟨hn', h⟩ ↦ hα.2 hn' h)]
      rw [hones, hsingEq, hrest, hp_eq]; abel
    · by_cases hones : p.1 = Composition.ones n
      · have hp_eq := sitPair_eq_sitPairQid_of_ones p hones
        rw [hp_eq, ← immaculateQid_def, immaculateQid_eq_matrixUnit, eToHLin_matrixUnit,
          eToHCoords, ite_eq_right hn1, ite_eq_left (sitPairQid_def n ▸ rfl)]
      · rw [hBasisElt_other hsing hones, map_add, eToHLin_matrixUnit, eToHLin_matrixUnit,
          eToHCoords, ite_eq_right hn1, ite_eq_left (sitPairQid_def n ▸ rfl),
          eToHCoords, ite_eq_right hn1, ite_eq_right hones, ite_eq_right hsing]; abel

/-- Applying `hLin n` to `eToHCoords p` recovers the matrix unit `immaculateMatrixUnit p`. -/
theorem hLin_eToHCoords (n : ℕ) (p : SITPair n) :
    hLin n (eToHCoords p) = immaculateMatrixUnit p := by
  by_cases hn1 : n ≤ 1
  · rw [eToHCoords, ite_eq_left hn1, hLin, Finsupp.linearCombination_single, one_smul,
      hBasisElt_eq_matrixUnit_of_le_one hn1 p]
  · have h2 : 2 ≤ n := by omega
    by_cases hones : p.1 = Composition.ones n
    · have hp_eq := sitPair_eq_sitPairQid_of_ones p hones
      rw [eToHCoords, ite_eq_right hn1, ite_eq_left hones, hLin, Finsupp.linearCombination_single,
        one_smul, ← immaculateQid_def, immaculateQid_eq_matrixUnit, hp_eq]
    · by_cases hsing : ∃ hn : 0 < n, p.1 = Composition.single n hn
      · rcases hsing with ⟨hn, hp1⟩
        have hp_eq := sitPair_eq_sitPairOne_of_single p hp1
        rw [eToHCoords, ite_eq_right hn1, ite_eq_right hones, ite_eq_left ⟨hn, hp1⟩]
        simp only [map_sub]
        have hsingle : ∀ q : SITPair n, hLin n (Finsupp.single q 1) = hBasisElt q := fun q ↦ by
          rw [hLin, Finsupp.linearCombination_single, one_smul]
        rw [hsingle (sitPairOne n), hsingle (sitPairQid n), ← immaculateId_def,
          immaculateId_eq_sum, ← immaculateQid_def, immaculateQid_eq_matrixUnit]
        have hrest : hLin n (eToHExtraSum n) = ∑ β : Composition n,
            if β = Composition.ones n ∨ (∃ hn : 0 < n, β = Composition.single n hn) then 0
            else ∑ T : StandardImmaculateTableau β, immaculateMatrixUnit ⟨β, T, T⟩ := by
          rw [eToHExtraSum, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          split_ifs with hβ
          · exact map_zero (hLin n)
          · push Not at hβ; simp only [map_sum, map_sub, hsingle]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [hBasisElt_other (fun ⟨hn', h⟩ ↦ hβ.2 hn' h) hβ.1,
              ← immaculateQid_def, immaculateQid_eq_matrixUnit]; abel
        rw [hrest, sum_composition_split h2, sum_sit_ones (fun q ↦ immaculateMatrixUnit q),
          sum_sit_single (by omega) (fun q ↦ immaculateMatrixUnit q), hp_eq]; abel
      · rw [eToHCoords, ite_eq_right hn1, ite_eq_right hones, ite_eq_right hsing,
          map_sub, hLin, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul, hBasisElt_other hsing hones, ← immaculateQid_def,
          immaculateQid_eq_matrixUnit]; abel

/-- Explicit linear equivalence between $\mathbb{C}\mathcal{I}_n$ and $\mathrm{SITPair}(n)
\to_0 \mathbb{C}$ realizing the shifted basis $\{h_{T_1, T_2}^\alpha\}$. -/
noncomputable def hReprEquiv (n : ℕ) : ImmaculateAlgebra n ≃ₗ[ℂ] (SITPair n →₀ ℂ) :=
  LinearEquiv.ofLinearMap (eToHLin n) (hLin n)
    (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring <| by
      change eToHLin n (hLin n (Finsupp.single p 1)) = Finsupp.single p 1
      rw [hLin, Finsupp.linearCombination_single, one_smul, eToHLin_hBasisElt])
    ((immaculateMatrixUnitBasis n).ext fun p ↦ by
      change hLin n (eToHLin n (immaculateMatrixUnitBasis n p)) = immaculateMatrixUnitBasis n p
      rw [immaculateMatrixUnitBasis_apply, eToHLin_matrixUnit, hLin_eToHCoords])

/-- The shifted basis $\{h_{T_1, T_2}^\alpha\}$ of $\mathbb{C}\mathcal{I}_n$. -/
noncomputable def hBasis (n : ℕ) : Module.Basis (SITPair n) ℂ (ImmaculateAlgebra n) :=
  Module.Basis.ofRepr (hReprEquiv n)

/-- Evaluating `hBasis n` at `p : SITPair n` returns `hBasisElt p`. -/
@[simp]
theorem hBasis_apply (n : ℕ) (p : SITPair n) : hBasis n p = hBasisElt p := by
  change hLin n (Finsupp.single p 1) = hBasisElt p
  rw [hLin, Finsupp.linearCombination_single, one_smul]

/-- Distinct pairs in `SITPair n` yield distinct shifted basis elements `hBasisElt`. -/
theorem hBasisElt_injective {n : ℕ} : Function.Injective (hBasisElt (n := n)) := fun _ _ h ↦
  (hBasis n).injective (by simpa only [hBasis_apply] using h)

end ShiftedBasis

/-! ### Product laws and monoid structures on `SITPair n` and `Immacutation n` -/

section MonoidAlgebraIso

private lemma immaculateMatrixUnit_qid_mul {n : ℕ} (p : SITPair n) :
    immaculateMatrixUnit (sitPairQid n) * immaculateMatrixUnit p =
      if p.1 = Composition.ones n then immaculateMatrixUnit (sitPairQid n) else 0 := by
  have hrules := satisfiesMatrixUnitRules_immaculateMatrixUnit n
  by_cases hp : p.1 = Composition.ones n
  · rw [ite_eq_left hp, sitPair_eq_sitPairQid_of_ones p hp, sitPairQid_def]
    exact hrules.1 (Composition.ones n) default default default
  · rw [ite_eq_right hp]
    exact hrules.2.2 (Composition.ones n) p.1 default default p.2.1 p.2.2 (Ne.symm hp)

private lemma immaculateMatrixUnit_mul_qid {n : ℕ} (p : SITPair n) :
    immaculateMatrixUnit p * immaculateMatrixUnit (sitPairQid n) =
      if p.1 = Composition.ones n then immaculateMatrixUnit (sitPairQid n) else 0 := by
  have hrules := satisfiesMatrixUnitRules_immaculateMatrixUnit n
  by_cases hp : p.1 = Composition.ones n
  · rw [ite_eq_left hp, sitPair_eq_sitPairQid_of_ones p hp, sitPairQid_def]
    exact hrules.1 (Composition.ones n) default default default
  · rw [ite_eq_right hp]
    exact hrules.2.2 p.1 (Composition.ones n) p.2.1 p.2.2 default default hp

private lemma immaculateMatrixUnit_mul_split {n : ℕ} {p q : SITPair n} :
    immaculateMatrixUnit p * immaculateMatrixUnit q =
      if h : p.1 = q.1 then
        if p.2.2 = h ▸ q.2.1 then immaculateMatrixUnit ⟨p.1, p.2.1, h ▸ q.2.2⟩ else 0
      else 0 := by
  have hrules := satisfiesMatrixUnitRules_immaculateMatrixUnit n
  by_cases hpq : p.1 = q.1
  · rcases p with ⟨α, T₁, T₂⟩; rcases q with ⟨β, T₃, T₄⟩; dsimp only at hpq; subst hpq
    rw [dite_eq_left rfl]
    by_cases hT : T₂ = T₃
    · subst hT; rw [ite_eq_left rfl]; exact hrules.1 α T₁ T₂ T₄
    · rw [ite_eq_right hT]; exact hrules.2.1 α T₁ T₂ T₃ T₄ hT
  · rw [dite_eq_right hpq]; exact hrules.2.2 p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2 hpq

/-- Right multiplication by a horizontal single-row basis element leaves `hBasisElt p` unchanged. -/
theorem hBasisElt_mul_right_single {n : ℕ} (hn : 0 < n) (p : SITPair n)
    {q : SITPair n} (hq : q.1 = Composition.single n hn) :
    hBasisElt p * hBasisElt q = hBasisElt p := by
  rw [sitPair_eq_of_single q hq, hBasisElt_single, mul_one]

/-- Left multiplication by a horizontal single-row basis element leaves `hBasisElt q` unchanged. -/
theorem hBasisElt_mul_left_single {n : ℕ} (hn : 0 < n) {p : SITPair n}
    (hp : p.1 = Composition.single n hn) (q : SITPair n) :
    hBasisElt p * hBasisElt q = hBasisElt q := by
  rw [sitPair_eq_of_single p hp, hBasisElt_single, one_mul]

/-- Multiplication rule for `hBasisElt p * hBasisElt q` when neither factor has horizontal
single-row shape $(n)$. -/
theorem hBasisElt_mul_ne_single {n : ℕ} {p q : SITPair n}
    (hp : ¬ ∃ hn : 0 < n, p.1 = Composition.single n hn)
    (hq : ¬ ∃ hn : 0 < n, q.1 = Composition.single n hn) :
    hBasisElt p * hBasisElt q =
      if h : p.1 = q.1 then
        if p.2.2 = h ▸ q.2.1 then hBasisElt ⟨p.1, p.2.1, h ▸ q.2.2⟩
        else immaculateQid n
      else immaculateQid n := by
  have hqid_ones : (sitPairQid n).1 = Composition.ones n := rfl
  by_cases hp1 : p.1 = Composition.ones n <;> by_cases hq1 : q.1 = Composition.ones n
  · have hp_eq := sitPair_eq_sitPairQid_of_ones p hp1
    have hq_eq := sitPair_eq_sitPairQid_of_ones q hq1
    subst hp_eq hq_eq
    have hmul : immaculateMatrixUnit (sitPairQid n) * immaculateMatrixUnit (sitPairQid n) =
        immaculateMatrixUnit (sitPairQid n) := by
      rw [immaculateMatrixUnit_qid_mul, ite_eq_left hqid_ones]
    simp only [sitPairQid_def, ↓reduceDIte, ↓reduceIte, hBasisElt_ones]
    simpa [sitPairQid_def, ← immaculateQid_eq_matrixUnit] using hmul
  · have hp_eq := sitPair_eq_sitPairQid_of_ones p hp1
    rw [dite_eq_right (fun h ↦ hq1 (hp1 ▸ h.symm)), hp_eq, hBasisElt_other hq hq1,
      ← immaculateQid_def, immaculateQid_eq_matrixUnit, mul_add,
      immaculateMatrixUnit_qid_mul, immaculateMatrixUnit_qid_mul,
      ite_eq_left hqid_ones, ite_eq_right hq1, add_zero]
  · have hq_eq := sitPair_eq_sitPairQid_of_ones q hq1
    rw [dite_eq_right (fun h ↦ hp1 (h.trans hq1)), hq_eq, hBasisElt_other hp hp1,
      ← immaculateQid_def, immaculateQid_eq_matrixUnit, add_mul,
      immaculateMatrixUnit_mul_qid, immaculateMatrixUnit_mul_qid,
      ite_eq_left hqid_ones, ite_eq_right hp1, add_zero]
  · rw [hBasisElt_other hp hp1, hBasisElt_other hq hq1, add_mul, mul_add, mul_add,
      immaculateMatrixUnit_qid_mul, immaculateMatrixUnit_qid_mul, immaculateMatrixUnit_mul_qid,
      ite_eq_left hqid_ones, ite_eq_right hp1, ite_eq_right hq1,
      add_zero, zero_add, immaculateMatrixUnit_mul_split]
    split_ifs with h₁ h₂
    · exact (hBasisElt_other (p := ⟨p.1, p.2.1, h₁ ▸ q.2.2⟩) hp hp1).symm
    · rw [add_zero, immaculateQid_eq_matrixUnit]
    · rw [add_zero, immaculateQid_eq_matrixUnit]

/-- Unified multiplication law for the shifted basis elements `hBasisElt`. -/
theorem hBasisElt_mul {n : ℕ} (p q : SITPair n) :
    hBasisElt p * hBasisElt q =
      if ∃ hn : 0 < n, q.1 = Composition.single n hn then hBasisElt p
      else if ∃ hn : 0 < n, p.1 = Composition.single n hn then hBasisElt q
      else if h : p.1 = q.1 then
        if p.2.2 = h ▸ q.2.1 then hBasisElt ⟨p.1, p.2.1, h ▸ q.2.2⟩ else immaculateQid n
      else immaculateQid n := by
  by_cases hq : ∃ hn : 0 < n, q.1 = Composition.single n hn
  · rcases hq with ⟨hn, hq'⟩; rw [ite_eq_left ⟨hn, hq'⟩]; exact hBasisElt_mul_right_single hn p hq'
  · rw [ite_eq_right hq]
    by_cases hp : ∃ hn : 0 < n, p.1 = Composition.single n hn
    · rcases hp with ⟨hn, hp'⟩
      rw [ite_eq_left ⟨hn, hp'⟩]; exact hBasisElt_mul_left_single hn hp' q
    · rw [ite_eq_right hp]; exact hBasisElt_mul_ne_single hp hq

/-- Monoid multiplication on `SITPair n` matching the product of `hBasisElt` elements. -/
noncomputable def sitPairMul {n : ℕ} (p q : SITPair n) : SITPair n :=
  if ∃ hn : 0 < n, q.1 = Composition.single n hn then p
  else if ∃ hn : 0 < n, p.1 = Composition.single n hn then q
  else if h : p.1 = q.1 then
    if p.2.2 = h ▸ q.2.1 then ⟨p.1, p.2.1, h ▸ q.2.2⟩ else sitPairQid n
  else sitPairQid n

/-- Definitional unfolding of `sitPairMul`. -/
theorem sitPairMul_def {n : ℕ} (p q : SITPair n) :
    sitPairMul p q =
      if ∃ hn : 0 < n, q.1 = Composition.single n hn then p
      else if ∃ hn : 0 < n, p.1 = Composition.single n hn then q
      else if h : p.1 = q.1 then
        if p.2.2 = h ▸ q.2.1 then ⟨p.1, p.2.1, h ▸ q.2.2⟩ else sitPairQid n
      else sitPairQid n := rfl

/-- `hBasisElt` sends `sitPairMul p q` to `hBasisElt p * hBasisElt q`. -/
theorem hBasisElt_sitPairMul {n : ℕ} (p q : SITPair n) :
    hBasisElt (sitPairMul p q) = hBasisElt p * hBasisElt q := by
  rw [sitPairMul_def, hBasisElt_mul]
  by_cases hq : ∃ hn : 0 < n, q.1 = Composition.single n hn
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    by_cases hp : ∃ hn : 0 < n, p.1 = Composition.single n hn
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      by_cases h₁ : p.1 = q.1
      · by_cases h₂ : p.2.2 = h₁ ▸ q.2.1 <;> simp [h₁, h₂, immaculateQid_def]
      · simp [h₁, immaculateQid_def]

/-- Monoid structure on `SITPair n` induced by `{h_{T_1, T_2}^\alpha}` in
$\mathbb{C}\mathcal{I}_n$. -/
noncomputable scoped instance instMonoidSITPair (n : ℕ) : Monoid (SITPair n) where
  mul := sitPairMul
  one := sitPairOne n
  mul_assoc p q r := hBasisElt_injective (by
    change hBasisElt (sitPairMul (sitPairMul p q) r) = hBasisElt (sitPairMul p (sitPairMul q r))
    simp only [hBasisElt_sitPairMul, mul_assoc])
  one_mul p := hBasisElt_injective (by
    change hBasisElt (sitPairMul (sitPairOne n) p) = hBasisElt p
    rw [hBasisElt_sitPairMul, ← immaculateId_def, immaculateId_eq_one, one_mul])
  mul_one p := hBasisElt_injective (by
    change hBasisElt (sitPairMul p (sitPairOne n)) = hBasisElt p
    rw [hBasisElt_sitPairMul, ← immaculateId_def, immaculateId_eq_one, mul_one])

/-- Definitional unfolding of `(1 : SITPair n)`. -/
theorem sitPair_one_def (n : ℕ) : (1 : SITPair n) = sitPairOne n := rfl

/-- Definitional unfolding of multiplication on `SITPair n`. -/
theorem sitPair_mul_def {n : ℕ} (p q : SITPair n) : p * q = sitPairMul p q := rfl

/-- `hBasisElt` maps `(1 : SITPair n)` to `1`. -/
@[simp]
theorem hBasisElt_one (n : ℕ) : hBasisElt (1 : SITPair n) = 1 := by
  rw [sitPair_one_def, ← immaculateId_def, immaculateId_eq_one]

/-- `hBasisElt` preserves multiplication from `SITPair n` to `ImmaculateAlgebra n`. -/
@[simp]
theorem hBasisElt_map_mul {n : ℕ} (p q : SITPair n) :
    hBasisElt (p * q) = hBasisElt p * hBasisElt q := hBasisElt_sitPairMul p q

private lemma sitPairQid_not_single {n : ℕ} {p : SITPair n}
    (hp : ¬ ∃ hn : 0 < n, p.1 = Composition.single n hn) :
    ¬ ∃ hn : 0 < n, (sitPairQid n).1 = Composition.single n hn := by
  by_cases hn1 : n ≤ 1
  · rintro ⟨hn, _⟩; obtain rfl : n = 1 := by omega
    exact hp ⟨Nat.one_pos, composition_unique_of_le_one le_rfl p.1⟩
  · rintro ⟨hn, h⟩; exact ones_ne_single_of_two_le (by omega) hn h

/-- `sitPairQid n` is a left absorbing element in `SITPair n`. -/
theorem sitPairQid_mul (n : ℕ) (p : SITPair n) : sitPairQid n * p = sitPairQid n := by
  apply hBasisElt_injective; rw [hBasisElt_map_mul]
  by_cases hp : ∃ hn : 0 < n, p.1 = Composition.single n hn
  · rcases hp with ⟨hn, hp'⟩; exact hBasisElt_mul_right_single hn (sitPairQid n) hp'
  · rw [hBasisElt_mul_ne_single (sitPairQid_not_single hp) hp]
    split_ifs with h₁ h₂
    · have hp_eq := sitPair_eq_sitPairQid_of_ones p h₁.symm; subst hp_eq; rfl
    · exact immaculateQid_def n
    · exact immaculateQid_def n

/-- `sitPairQid n` is a right absorbing element in `SITPair n`. -/
theorem mul_sitPairQid (n : ℕ) (p : SITPair n) : p * sitPairQid n = sitPairQid n := by
  apply hBasisElt_injective; rw [hBasisElt_map_mul]
  by_cases hp : ∃ hn : 0 < n, p.1 = Composition.single n hn
  · rcases hp with ⟨hn, hp'⟩; exact hBasisElt_mul_left_single hn hp' (sitPairQid n)
  · rw [hBasisElt_mul_ne_single hp (sitPairQid_not_single hp)]
    split_ifs with h₁ h₂
    · have hp_eq := sitPair_eq_sitPairQid_of_ones p h₁; subst hp_eq; rfl
    · exact immaculateQid_def n
    · exact immaculateQid_def n

/-- Monoid structure on `Immacutation n` transferred from `SITPair n` along
`tableauPairEquivImmacutation n`. -/
noncomputable instance instMonoidImmacutation (n : ℕ) : Monoid (Immacutation n) where
  one := tableauPairEquivImmacutation n 1
  mul t₁ t₂ :=
    tableauPairEquivImmacutation n
      ((tableauPairEquivImmacutation n).symm t₁ * (tableauPairEquivImmacutation n).symm t₂)
  mul_assoc t₁ t₂ t₃ := by
    change tableauPairEquivImmacutation n
        ((tableauPairEquivImmacutation n).symm (tableauPairEquivImmacutation n
          ((tableauPairEquivImmacutation n).symm t₁ * (tableauPairEquivImmacutation n).symm t₂)) *
          (tableauPairEquivImmacutation n).symm t₃) =
      tableauPairEquivImmacutation n
        ((tableauPairEquivImmacutation n).symm t₁ * (tableauPairEquivImmacutation n).symm
          (tableauPairEquivImmacutation n
            ((tableauPairEquivImmacutation n).symm t₂ * (tableauPairEquivImmacutation n).symm t₃)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_assoc]
  one_mul t := by
    change tableauPairEquivImmacutation n ((tableauPairEquivImmacutation n).symm
      (tableauPairEquivImmacutation n 1) * (tableauPairEquivImmacutation n).symm t) = t
    rw [Equiv.symm_apply_apply, one_mul, Equiv.apply_symm_apply]
  mul_one t := by
    change tableauPairEquivImmacutation n ((tableauPairEquivImmacutation n).symm t *
      (tableauPairEquivImmacutation n).symm (tableauPairEquivImmacutation n 1)) = t
    rw [Equiv.symm_apply_apply, mul_one, Equiv.apply_symm_apply]

/-- Definitional unfolding of `(1 : Immacutation n)`. -/
theorem immacutation_one_def (n : ℕ) :
    (1 : Immacutation n) = tableauPairEquivImmacutation n 1 := rfl

/-- Definitional unfolding of multiplication on `Immacutation n`. -/
theorem immacutation_mul_def {n : ℕ} (t₁ t₂ : Immacutation n) :
    t₁ * t₂ = tableauPairEquivImmacutation n
      ((tableauPairEquivImmacutation n).symm t₁ * (tableauPairEquivImmacutation n).symm t₂) := rfl

/-- `tableauPairEquivImmacutation n` sends `1` to `1`. -/
@[simp]
theorem tableauPairEquivImmacutation_one (n : ℕ) : tableauPairEquivImmacutation n 1 = 1 := rfl

/-- `tableauPairEquivImmacutation n` preserves multiplication. -/
@[simp]
theorem tableauPairEquivImmacutation_mul {n : ℕ} (p q : SITPair n) :
    tableauPairEquivImmacutation n (p * q) =
      tableauPairEquivImmacutation n p * tableauPairEquivImmacutation n q := by
  rw [immacutation_mul_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- `(tableauPairEquivImmacutation n).symm` sends `1` to `1`. -/
@[simp]
theorem tableauPairEquivImmacutation_symm_one (n : ℕ) :
    (tableauPairEquivImmacutation n).symm 1 = 1 := by
  rw [immacutation_one_def, Equiv.symm_apply_apply]

/-- `(tableauPairEquivImmacutation n).symm` preserves multiplication. -/
@[simp]
theorem tableauPairEquivImmacutation_symm_mul {n : ℕ} (t₁ t₂ : Immacutation n) :
    (tableauPairEquivImmacutation n).symm (t₁ * t₂) =
      (tableauPairEquivImmacutation n).symm t₁ * (tableauPairEquivImmacutation n).symm t₂ := by
  rw [immacutation_mul_def, Equiv.symm_apply_apply]

/-- The identity element of `Immacutation n`. -/
noncomputable def immacutationId (n : ℕ) : Immacutation n := 1

/-- `immacutationId n` equals `1`. -/
@[simp]
theorem immacutationId_eq_one (n : ℕ) : immacutationId n = 1 := rfl

/-- The quasi-identity element of `Immacutation n`, corresponding to `sitPairQid n`. -/
noncomputable def immacutationQid (n : ℕ) : Immacutation n :=
  tableauPairEquivImmacutation n (sitPairQid n)

/-- Definitional unfolding of `immacutationQid`. -/
theorem immacutationQid_def (n : ℕ) :
    immacutationQid n = tableauPairEquivImmacutation n (sitPairQid n) := rfl

/-- `immacutationQid n` is a left absorbing element in `Immacutation n`. -/
theorem immacutationQid_mul (n : ℕ) (t : Immacutation n) :
    immacutationQid n * t = immacutationQid n := by
  rw [immacutationQid_def, immacutation_mul_def, Equiv.symm_apply_apply, sitPairQid_mul]

/-- `immacutationQid n` is a right absorbing element in `Immacutation n`. -/
theorem mul_immacutationQid (n : ℕ) (t : Immacutation n) :
    t * immacutationQid n = immacutationQid n := by
  rw [immacutationQid_def, immacutation_mul_def, Equiv.symm_apply_apply, mul_sitPairQid]

/-- The matrix unit basis $\{e_{f(T_1, T_2)}^\alpha\}$ of $\mathbb{C}\mathcal{I}_n$ indexed by
order-$n$ immacutations. -/
noncomputable def immaculateMatrixUnitImmacBasis (n : ℕ) :
    Module.Basis (Immacutation n) ℂ (ImmaculateAlgebra n) :=
  (immaculateMatrixUnitBasis n).reindex (tableauPairEquivImmacutation n)

/-- The shifted basis of $\mathbb{C}\mathcal{I}_n$ indexed by `Immacutation n`. -/
noncomputable def hImmacBasis (n : ℕ) : Module.Basis (Immacutation n) ℂ (ImmaculateAlgebra n) :=
  (hBasis n).reindex (tableauPairEquivImmacutation n)

/-- Evaluating `hImmacBasis n` at `t` returns
`hBasisElt ((tableauPairEquivImmacutation n).symm t)`. -/
@[simp]
theorem hImmacBasis_apply (n : ℕ) (t : Immacutation n) :
    hImmacBasis n t = hBasisElt ((tableauPairEquivImmacutation n).symm t) := by
  simp [hImmacBasis]

/-- Evaluating `hImmacBasis n` at `1` returns `1`. -/
theorem hImmacBasis_one (n : ℕ) : hImmacBasis n 1 = 1 := by simp

/-- `hImmacBasis n` preserves multiplication. -/
theorem hImmacBasis_mul (n : ℕ) (t₁ t₂ : Immacutation n) :
    hImmacBasis n (t₁ * t₂) = hImmacBasis n t₁ * hImmacBasis n t₂ := by simp

/-- Explicit $\mathbb{C}$-algebra isomorphism $\mathbb{C}\mathcal{I}_n \simeq_{\mathbb{C}}
\mathbb{C}[\mathcal{C}_n]$ identifying `hImmacBasis n` with the monoid algebra basis. -/
noncomputable def immaculateAlgebraEquivMonoidAlgebra (n : ℕ) :
    ImmaculateAlgebra n ≃ₐ[ℂ] MonoidAlgebra ℂ (Immacutation n) := by
  let eLin : ImmaculateAlgebra n ≃ₗ[ℂ] MonoidAlgebra ℂ (Immacutation n) :=
    (hImmacBasis n).repr.trans (MonoidAlgebra.coeffLinearEquiv ℂ).symm
  have heLin_basis : ∀ t : Immacutation n,
      eLin (hImmacBasis n t) = MonoidAlgebra.single t 1 := fun t ↦ by
    dsimp only [eLin, LinearEquiv.trans_apply]; rw [Module.Basis.repr_self]; rfl
  refine AlgEquiv.ofLinearEquiv eLin ?_ ?_
  · rw [← hImmacBasis_one n, heLin_basis, MonoidAlgebra.one_def]
  · intro x y
    have hx := ((hImmacBasis n).sum_repr x).symm
    have hy := ((hImmacBasis n).sum_repr y).symm
    conv_lhs => rw [hx, hy, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul,
      ← hImmacBasis_mul, heLin_basis]
    conv_rhs => rw [hx, hy, map_sum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_smul, heLin_basis, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      MonoidAlgebra.single_mul_single, mul_one]

/-- Evaluating `immaculateAlgebraEquivMonoidAlgebra n` on `hImmacBasis n t` returns
`MonoidAlgebra.single t 1`. -/
theorem immaculateAlgebraEquivMonoidAlgebra_apply_hImmacBasis (n : ℕ) (t : Immacutation n) :
    immaculateAlgebraEquivMonoidAlgebra n (hImmacBasis n t) = MonoidAlgebra.single t 1 := by
  change ((hImmacBasis n).repr.trans (MonoidAlgebra.coeffLinearEquiv ℂ).symm)
    (hImmacBasis n t) = MonoidAlgebra.single t 1
  dsimp only [LinearEquiv.trans_apply]; rw [Module.Basis.repr_self]; rfl

/-- Evaluating `immaculateAlgebraEquivMonoidAlgebra n` on `hBasisElt p` returns
`MonoidAlgebra.single (tableauPairEquivImmacutation n p) 1`. -/
@[simp]
theorem immaculateAlgebraEquivMonoidAlgebra_apply_hBasisElt (n : ℕ) (p : SITPair n) :
    immaculateAlgebraEquivMonoidAlgebra n (hBasisElt p) =
      MonoidAlgebra.single (tableauPairEquivImmacutation n p) 1 := by
  have hp : hBasisElt p = hImmacBasis n (tableauPairEquivImmacutation n p) := by simp
  rw [hp, immaculateAlgebraEquivMonoidAlgebra_apply_hImmacBasis]

/-- Applying the inverse of `immaculateAlgebraEquivMonoidAlgebra n` to `c • t` returns
`c • hImmacBasis n t`. -/
@[simp]
theorem immaculateAlgebraEquivMonoidAlgebra_symm_single (n : ℕ) (t : Immacutation n) (c : ℂ) :
    (immaculateAlgebraEquivMonoidAlgebra n).symm (MonoidAlgebra.single t c) =
      c • hImmacBasis n t := by
  rw [AlgEquiv.symm_apply_eq, map_smul, immaculateAlgebraEquivMonoidAlgebra_apply_hImmacBasis,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- For every $n \in \mathbb{N}$, $\mathbb{C}\mathcal{I}_n$ is isomorphic to
$\mathbb{C}[\mathcal{C}_n]$. -/
theorem immaculateAlgebra_is_monoidAlgebra (n : ℕ) :
    Nonempty (ImmaculateAlgebra n ≃ₐ[ℂ] MonoidAlgebra ℂ (Immacutation n)) :=
  ⟨immaculateAlgebraEquivMonoidAlgebra n⟩

/-- For all positive integers $n$, $\mathbb{C}\mathcal{I}_n$ has the structure of a finite
monoid algebra over $\mathbb{C}$. -/
theorem immaculateAlgebra_is_monoidAlgebra_pos {n : ℕ} (hn : 0 < n) :
    ∃ (M : Type) (_ : Fintype M) (_ : Monoid M),
      Nonempty (ImmaculateAlgebra n ≃ₐ[ℂ] MonoidAlgebra ℂ M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨Immacutation (m + 1), inferInstance, inferInstance,
    immaculateAlgebra_is_monoidAlgebra (m + 1)⟩

end MonoidAlgebraIso

/-! ### Triangle linear order on compositions and linear order on `Immacutation n` -/

section LinearOrders

/-- Order key for the triangle ordering $\triangleleft$ on compositions of $n$: $(1^n)$ gets rank
$0$, $(n)$ (when distinct) gets rank $1$, and all others get rank $2$ with their block list. -/
def compTriangleKey {n : ℕ} (α : Composition n) : ℕ ×ₗ List ℕ :=
  if α = Composition.ones n then toLex (0, α.blocks)
  else if ∃ hn : 0 < n, α = Composition.single n hn then toLex (1, α.blocks)
  else toLex (2, α.blocks)

private lemma compTriangleKey_snd {n : ℕ} (α : Composition n) :
    (ofLex (compTriangleKey α)).2 = α.blocks := by
  rw [compTriangleKey]; split_ifs <;> rfl

/-- Injectivity of `compTriangleKey`. -/
theorem compTriangleKey_injective {n : ℕ} :
    Function.Injective (compTriangleKey (n := n)) := by
  intro α β h
  exact Composition.ext
    ((compTriangleKey_snd α).symm.trans
      ((congrArg (fun x ↦ (ofLex x).2) h).trans (compTriangleKey_snd β)))

/-- The triangle linear order $\triangleleft$ on `Composition n` (kept as a non-instance). -/
@[instance_reducible]
noncomputable def compTriangleLinearOrder (n : ℕ) : LinearOrder (Composition n) :=
  LinearOrder.lift' compTriangleKey compTriangleKey_injective

/-- Strict comparison predicate $\alpha \triangleleft \beta$ on `Composition n`. -/
def compTriangleLt (n : ℕ) (α β : Composition n) : Prop :=
  compTriangleKey α < compTriangleKey β

/-- Definitional unfolding of `compTriangleLt`. -/
theorem compTriangleLt_def (n : ℕ) (α β : Composition n) :
    compTriangleLt n α β ↔ compTriangleKey α < compTriangleKey β := Iff.rfl

/-- Agreement between `compTriangleLt` and `compTriangleLinearOrder`. -/
theorem compTriangleLinearOrder_lt_iff (n : ℕ) (α β : Composition n) :
    @LT.lt (Composition n) (compTriangleLinearOrder n).toLT α β ↔ compTriangleLt n α β :=
  Iff.rfl

private lemma compTriangleKey_ones (n : ℕ) :
    compTriangleKey (Composition.ones n) = toLex (0, (Composition.ones n).blocks) := by
  rw [compTriangleKey, ite_eq_left rfl]

private lemma compTriangleKey_single {n : ℕ} (h2 : 2 ≤ n) :
    compTriangleKey (Composition.single n (by omega)) =
      toLex (1, (Composition.single n (by omega)).blocks) := by
  have hne := (ones_ne_single_of_two_le h2 (by omega : 0 < n)).symm
  rw [compTriangleKey, ite_eq_right hne, ite_eq_left ⟨by omega, rfl⟩]

private lemma compTriangleKey_other {n : ℕ} {α : Composition n}
    (h1 : α ≠ Composition.ones n) (h2 : ¬ ∃ hn : 0 < n, α = Composition.single n hn) :
    compTriangleKey α = toLex (2, α.blocks) := by
  rw [compTriangleKey, ite_eq_right h1, ite_eq_right h2]

/-- For $n \ge 2$, $(1^n) \triangleleft (n)$. -/
theorem compTriangleLt_ones_single {n : ℕ} (h2 : 2 ≤ n) :
    compTriangleLt n (Composition.ones n) (Composition.single n (by omega)) := by
  rw [compTriangleLt_def, compTriangleKey_ones, compTriangleKey_single h2, Prod.Lex.toLex_lt_toLex]
  exact Or.inl Nat.zero_lt_one

/-- For any positive $n$ and $\alpha \notin \{(1^n), (n)\}$, $(n) \triangleleft \alpha$. -/
theorem compTriangleLt_single_of_ne {n : ℕ} (hn : 0 < n) {α : Composition n}
    (h1 : α ≠ Composition.ones n) (h2 : α ≠ Composition.single n hn) :
    compTriangleLt n (Composition.single n hn) α := by
  have h2le : 2 ≤ n := by
    by_contra hlt; push Not at hlt
    exact h1 (composition_unique_of_le_one (by omega) α)
  rw [compTriangleLt_def, compTriangleKey_single h2le,
    compTriangleKey_other h1 (fun ⟨_, h⟩ ↦ h2 h), Prod.Lex.toLex_lt_toLex]
  exact Or.inl Nat.one_lt_two

/-- For $\alpha, \beta \notin \{(1^n), (n)\}$, $\alpha \triangleleft \beta$ holds iff
$\alpha.\mathrm{blocks} < \beta.\mathrm{blocks}$ lexicographically. -/
theorem compTriangleLt_of_ne_iff {n : ℕ} {α β : Composition n}
    (hα1 : α ≠ Composition.ones n) (hα2 : ¬ ∃ hn : 0 < n, α = Composition.single n hn)
    (hβ1 : β ≠ Composition.ones n) (hβ2 : ¬ ∃ hn : 0 < n, β = Composition.single n hn) :
    compTriangleLt n α β ↔ α.blocks < β.blocks := by
  rw [compTriangleLt_def, compTriangleKey_other hα1 hα2, compTriangleKey_other hβ1 hβ2,
    Prod.Lex.toLex_lt_toLex]
  simp

/-- Complete characterization of $\alpha \triangleleft \beta$ for $n \ge 2$. -/
theorem compTriangleLt_iff {n : ℕ} (h2 : 2 ≤ n) (α β : Composition n) :
    compTriangleLt n α β ↔
      (α = Composition.ones n ∧ β ≠ Composition.ones n) ∨
      ((∃ hn : 0 < n, α = Composition.single n hn) ∧
        β ≠ Composition.ones n ∧ ¬ ∃ hn : 0 < n, β = Composition.single n hn) ∨
      (α ≠ Composition.ones n ∧ (¬ ∃ hn : 0 < n, α = Composition.single n hn) ∧
        β ≠ Composition.ones n ∧ (¬ ∃ hn : 0 < n, β = Composition.single n hn) ∧
        α.blocks < β.blocks) := by
  by_cases hα1 : α = Composition.ones n <;> by_cases hβ1 : β = Composition.ones n
  · subst hα1 hβ1; simp [compTriangleLt_def]
  · subst hα1
    have hlt : compTriangleLt n (Composition.ones n) β := by
      rw [compTriangleLt_def, compTriangleKey_ones]
      by_cases hβ2 : ∃ hn : 0 < n, β = Composition.single n hn
      · rcases hβ2 with ⟨_, rfl⟩
        rw [compTriangleKey_single h2, Prod.Lex.toLex_lt_toLex]; exact Or.inl Nat.zero_lt_one
      · rw [compTriangleKey_other hβ1 hβ2, Prod.Lex.toLex_lt_toLex]; exact Or.inl Nat.zero_lt_two
    exact ⟨fun _ ↦ Or.inl ⟨rfl, hβ1⟩, fun _ ↦ hlt⟩
  · subst hβ1
    have hnlt : ¬ compTriangleLt n α (Composition.ones n) := by
      rw [compTriangleLt_def, compTriangleKey_ones]
      by_cases hα2 : ∃ hn : 0 < n, α = Composition.single n hn
      · rcases hα2 with ⟨_, rfl⟩
        rw [compTriangleKey_single h2, Prod.Lex.toLex_lt_toLex]; rintro (h | ⟨h, _⟩) <;> omega
      · rw [compTriangleKey_other hα1 hα2, Prod.Lex.toLex_lt_toLex]; rintro (h | ⟨h, _⟩) <;> omega
    exact ⟨fun h ↦ False.elim (hnlt h),
      by rintro (⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩) <;> exact absurd rfl h⟩
  · by_cases hα2 : ∃ hn : 0 < n, α = Composition.single n hn <;>
      by_cases hβ2 : ∃ hn : 0 < n, β = Composition.single n hn
    · rcases hα2 with ⟨hn₁, rfl⟩; rcases hβ2 with ⟨hn₂, rfl⟩
      cases Subsingleton.elim hn₁ hn₂
      have hnlt : ¬ compTriangleLt n (Composition.single n hn₁) (Composition.single n hn₁) := by
        rw [compTriangleLt_def]; exact lt_irrefl _
      exact ⟨fun h ↦ False.elim (hnlt h), by
        rintro (⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩)
        · exact False.elim (hα1 h)
        · exact False.elim (h ⟨hn₁, rfl⟩)
        · exact False.elim (h ⟨hn₁, rfl⟩)⟩
    · rcases hα2 with ⟨hn₁, rfl⟩
      exact ⟨fun _ ↦ Or.inr (Or.inl ⟨⟨hn₁, rfl⟩, hβ1, hβ2⟩),
        fun _ ↦ compTriangleLt_single_of_ne hn₁ hβ1 (fun h ↦ hβ2 ⟨hn₁, h⟩)⟩
    · rcases hβ2 with ⟨hn₂, rfl⟩
      have hnlt : ¬ compTriangleLt n α (Composition.single n hn₂) := by
        rw [compTriangleLt_def, compTriangleKey_other hα1 hα2, compTriangleKey_single h2,
          Prod.Lex.toLex_lt_toLex]; rintro (h | ⟨h, _⟩) <;> omega
      exact ⟨fun h ↦ False.elim (hnlt h), by
        rintro (⟨h, _⟩ | ⟨⟨hn', h⟩, _⟩ | ⟨_, _, _, h, _⟩)
        · exact False.elim (hα1 h)
        · exact False.elim (hα2 ⟨hn', h⟩)
        · exact False.elim (h ⟨hn₂, rfl⟩)⟩
    · have hiff := compTriangleLt_of_ne_iff hα1 hα2 hβ1 hβ2
      exact ⟨fun h ↦ Or.inr (Or.inr ⟨hα1, hα2, hβ1, hβ2, hiff.mp h⟩), by
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h⟩)
        · exact False.elim (hα1 h)
        · exact False.elim (hα2 h)
        · exact hiff.mpr h⟩

private def entryWord (s : Finset ℕ) : List ℕ := if s = ∅ then [0] else s.sort (· ≤ ·)

private lemma entryWord_injective_on_pos {n : ℕ} {s₁ s₂ : Finset ℕ}
    (hs₁ : s₁ ⊆ Finset.Icc 1 (n - 1)) (hs₂ : s₂ ⊆ Finset.Icc 1 (n - 1))
    (h : entryWord s₁ = entryWord s₂) : s₁ = s₂ := by
  have h0₁ : 0 ∉ s₁ := fun h0 ↦ absurd (Finset.mem_Icc.mp (hs₁ h0)).1 (by decide)
  have h0₂ : 0 ∉ s₂ := fun h0 ↦ absurd (Finset.mem_Icc.mp (hs₂ h0)).1 (by decide)
  by_cases he1 : s₁ = ∅ <;> by_cases he2 : s₂ = ∅
  · exact he1.trans he2.symm
  · rw [entryWord, ite_eq_left he1, entryWord, ite_eq_right he2] at h
    exact False.elim (h0₂ ((Finset.mem_sort (· ≤ ·)).mp (by rw [← h]; simp)))
  · rw [entryWord, ite_eq_right he1, entryWord, ite_eq_left he2] at h
    exact False.elim (h0₁ ((Finset.mem_sort (· ≤ ·)).mp (by rw [h]; simp)))
  · rw [entryWord, ite_eq_right he1, entryWord, ite_eq_right he2] at h
    ext x; rw [← Finset.mem_sort (r := (· ≤ ·)), h, Finset.mem_sort]

/-- Word representation of an order-$n$ immacutation, replacing $\varnothing$ by `[0]` and each
nonempty entry set by its ascending sorted list. -/
def immacutationWord {n : ℕ} (t : Immacutation n) : List (List ℕ) :=
  t.entries.map (fun s ↦ if s = ∅ then [0] else s.sort (· ≤ ·))

/-- Definitional unfolding of `immacutationWord`. -/
theorem immacutationWord_def {n : ℕ} (t : Immacutation n) :
    immacutationWord t = t.entries.map (fun s ↦ if s = ∅ then [0] else s.sort (· ≤ ·)) := rfl

/-- Distinct immacutations of order $n$ have distinct `immacutationWord` encodings. -/
theorem immacutationWord_injective {n : ℕ} :
    Function.Injective (immacutationWord (n := n)) := by
  intro t₁ t₂ h
  have hlen : t₁.entries.length = t₂.entries.length := by
    have hl := congrArg List.length h; simpa [immacutationWord_def] using hl
  refine Immacutation.ext (List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_)
  have heq : entryWord t₁.entries[i] = entryWord t₂.entries[i] := by
    have hg := congrArg (fun l ↦ l.getD i []) h
    simpa [immacutationWord_def, entryWord, List.getD_eq_getElem?_getD, hi₁, hi₂] using hg
  exact entryWord_injective_on_pos
    (t₁.mem_entries_subset_Icc_pred (List.getElem_mem hi₁))
    (t₂.mem_entries_subset_Icc_pred (List.getElem_mem hi₂)) heq

/-- The composition shape associated with an order-$n$ immacutation via $f^{-1}$. -/
noncomputable def immacutationShape {n : ℕ} (t : Immacutation n) : Composition n :=
  ((tableauPairEquivImmacutation n).symm t).1

/-- Definitional unfolding of `immacutationShape`. -/
theorem immacutationShape_def {n : ℕ} (t : Immacutation n) :
    immacutationShape t = ((tableauPairEquivImmacutation n).symm t).1 := rfl

/-- The shape of `tableauPairEquivImmacutation n p` is `p.1`. -/
@[simp]
theorem immacutationShape_tableauPairEquivImmacutation {n : ℕ} (p : SITPair n) :
    immacutationShape (tableauPairEquivImmacutation n p) = p.1 := by
  rw [immacutationShape_def, Equiv.symm_apply_apply]

/-- Lexicographic order key `(compTriangleKey (immacutationShape t), immacutationWord t)` on
`Immacutation n`. -/
noncomputable def immacutationKey {n : ℕ} (t : Immacutation n) :
    (ℕ ×ₗ List ℕ) ×ₗ List (List ℕ) :=
  toLex (compTriangleKey (immacutationShape t), immacutationWord t)

/-- Injectivity of `immacutationKey`. -/
theorem immacutationKey_injective {n : ℕ} :
    Function.Injective (immacutationKey (n := n)) := fun _ _ h ↦
  immacutationWord_injective (congrArg (fun x ↦ (ofLex x).2) h)

/-- Total linear order on order-$n$ immacutations. -/
noncomputable instance instLinearOrderImmacutation (n : ℕ) : LinearOrder (Immacutation n) :=
  LinearOrder.lift' immacutationKey immacutationKey_injective

/-- Characterization of `t₁ < t₂` on `Immacutation n`. -/
theorem immacutation_lt_iff {n : ℕ} (t₁ t₂ : Immacutation n) :
    t₁ < t₂ ↔
      compTriangleLt n (immacutationShape t₁) (immacutationShape t₂) ∨
        (immacutationShape t₁ = immacutationShape t₂ ∧
          immacutationWord t₁ < immacutationWord t₂) := by
  change immacutationKey t₁ < immacutationKey t₂ ↔ _
  rw [immacutationKey, immacutationKey, Prod.Lex.toLex_lt_toLex, compTriangleLt_def,
    compTriangleKey_injective.eq_iff]

end LinearOrders

/-! ### Worked $n = 3$ example: the $7$-element monoid and $49$-entry multiplication table -/

section OrderThreeExample

/-- The vertical composition $(1, 1, 1) \vDash 3$. -/
def compThree111 : Composition 3 := Composition.ones 3

/-- The horizontal composition $(3) \vDash 3$. -/
def compThree3 : Composition 3 := Composition.single 3 (by decide)

/-- The composition $(1, 2) \vDash 3$. -/
def compThree12 : Composition 3 := ⟨[1, 2], by decide, rfl⟩

/-- The composition $(2, 1) \vDash 3$. -/
def compThree21 : Composition 3 := ⟨[2, 1], by decide, rfl⟩

/-- First standard immaculate tableau of shape $(2, 1) \vDash 3$ (`[0, 1]` / `[2]`). -/
def sitTwoOneA : StandardImmaculateTableau compThree21 where
  toFun p := match p.1 with | (0, 0) => 0 | (0, 1) => 1 | _ => 2
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

/-- Second standard immaculate tableau of shape $(2, 1) \vDash 3$ (`[0, 2]` / `[1]`). -/
def sitTwoOneB : StandardImmaculateTableau compThree21 where
  toFun p := match p.1 with | (0, 0) => 0 | (0, 1) => 2 | _ => 1
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

private lemma sitTwoOneA_ne_sitTwoOneB : sitTwoOneA ≠ sitTwoOneB := fun h ↦
  absurd (congrArg (fun T : StandardImmaculateTableau compThree21 ↦ T ⟨(0, 1), by decide⟩) h)
    (by decide)

/-- Order-$3$ immacutation $t_1 = (\varnothing, \varnothing, \varnothing, \varnothing,
\varnothing, \varnothing)$ of class $(2, 1, 0)$. -/
def immacThree₁ : Immacutation 3 :=
  ⟨[∅, ∅, ∅, ∅, ∅, ∅], [2, 1, 0], by decide, by decide⟩

/-- Order-$3$ immacutation $t_2 = (\{1, 2\}, \{1, 2\})$ of class $(0)$. -/
def immacThree₂ : Immacutation 3 := ⟨[{1, 2}, {1, 2}], [0], by decide, by decide⟩

/-- Order-$3$ immacutation $t_3 = (\varnothing, \varnothing, \{1\}, \{1\})$ of class $(2, 0)$. -/
def immacThree₃ : Immacutation 3 := ⟨[∅, ∅, {1}, {1}], [2, 0], by decide, by decide⟩

/-- Order-$3$ immacutation $t_4 = (\{1\}, \{1\}, \varnothing, \varnothing)$ of class $(1, 0)$. -/
def immacThree₄ : Immacutation 3 := ⟨[{1}, {1}, ∅, ∅], [1, 0], by decide, by decide⟩

/-- Order-$3$ immacutation $t_5 = (\{1\}, \{2\}, \varnothing, \varnothing)$ of class $(1, 0)$. -/
def immacThree₅ : Immacutation 3 := ⟨[{1}, {2}, ∅, ∅], [1, 0], by decide, by decide⟩

/-- Order-$3$ immacutation $t_6 = (\{2\}, \{1\}, \varnothing, \varnothing)$ of class $(1, 0)$. -/
def immacThree₆ : Immacutation 3 := ⟨[{2}, {1}, ∅, ∅], [1, 0], by decide, by decide⟩

/-- Order-$3$ immacutation $t_7 = (\{2\}, \{2\}, \varnothing, \varnothing)$ of class $(1, 0)$. -/
def immacThree₇ : Immacutation 3 := ⟨[{2}, {2}, ∅, ∅], [1, 0], by decide, by decide⟩

private noncomputable def sitPairThree₁ : SITPair 3 :=
  ⟨compThree111, StandardImmaculateTableau.source compThree111,
    StandardImmaculateTableau.source compThree111⟩
private noncomputable def sitPairThree₂ : SITPair 3 :=
  ⟨compThree3, StandardImmaculateTableau.source compThree3,
    StandardImmaculateTableau.source compThree3⟩
private noncomputable def sitPairThree₃ : SITPair 3 :=
  ⟨compThree12, StandardImmaculateTableau.source compThree12,
    StandardImmaculateTableau.source compThree12⟩
private def sitPairThree₄ : SITPair 3 := ⟨compThree21, sitTwoOneA, sitTwoOneA⟩
private def sitPairThree₅ : SITPair 3 := ⟨compThree21, sitTwoOneA, sitTwoOneB⟩
private def sitPairThree₆ : SITPair 3 := ⟨compThree21, sitTwoOneB, sitTwoOneA⟩
private def sitPairThree₇ : SITPair 3 := ⟨compThree21, sitTwoOneB, sitTwoOneB⟩

private lemma compThree_ne_single {α : Composition 3} (h : α.blocks ≠ [3]) :
    ¬ ∃ hn : 0 < 3, α = Composition.single 3 hn :=
  fun ⟨hn, heq⟩ ↦ h ((congrArg Composition.blocks heq).trans (Composition.single_blocks hn))

private lemma tableauPairToImmacutation_entries_of_zero {m : ℕ} (hm : m = 0) (p : SITPair m) :
    (tableauPairToImmacutation p).entries = [] := by
  subst hm
  have hc := (isImmacutationClass_zero_iff _).mp (tableauPairToImmacutation p).class_valid
  have he := (tableauPairToImmacutation p).entries_valid
  rwa [hc, isImmacutationEntries_nil_iff] at he

private lemma firstRowRightSubset_eq_empty_of_one {n : ℕ} {α : Composition (n + 1)}
    (hrow0 : α.blocks.getD 0 0 = 1) (T : StandardImmaculateTableau α) :
    firstRowRightSubset T = ∅ := by
  ext x; rw [mem_firstRowRightSubset_iff]
  refine ⟨?_, fun h ↦ False.elim (Finset.notMem_empty x h)⟩
  rintro ⟨j, hj, _⟩
  have hj' := ((α.mem_compDiagram_iff (0, j + 1)).mp hj).2; dsimp only at hj'; omega

private lemma firstRowRightSubset_single {n : ℕ}
    (T : StandardImmaculateTableau (Composition.single (n + 1) (Nat.succ_pos n))) :
    firstRowRightSubset T = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_; rw [card_firstRowRightSubset, Fintype.card_fin]; rfl

private lemma firstRowRightSubset_compThree21 (T : StandardImmaculateTableau compThree21)
    {v : Fin 2} (hv : T ⟨(0, 1), by decide⟩ = v.succ) :
    firstRowRightSubset T = {v} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_firstRowRightSubset_iff T v).mpr
    ⟨0, by decide, hv⟩, fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hx'⟩ := (mem_firstRowRightSubset_iff T x).mp hx
  have hj2 : j + 1 < 2 := ((compThree21.mem_compDiagram_iff (0, j + 1)).mp hj).2
  obtain rfl : j = 0 := by omega
  exact Fin.succ_inj.mp (hx'.symm.trans hv)

private lemma tableauPairToImmacutation_ones_entries :
    ∀ (k : ℕ) (p : SITPair k), p.1 = Composition.ones k →
      (tableauPairToImmacutation p).entries = List.replicate (2 * k) ∅
  | 0, p, _ => tableauPairToImmacutation_entries_of_zero rfl p
  | k + 1, ⟨α, T₁, T₂⟩, hα => by
    dsimp only at hα; subst hα
    have htail : tailComposition (Composition.ones (k + 1)) = Composition.ones k :=
      Composition.ext (by simp [tailComposition_blocks])
    have hsub := tableauPairToImmacutation_ones_entries k
      ⟨tailComposition (Composition.ones (k + 1)), truncateFirstRow T₁, truncateFirstRow T₂⟩
      htail
    rw [tableauPairToImmacutation_succ_entries, firstRowRightSubset_eq_empty_of_one rfl T₁,
      firstRowRightSubset_eq_empty_of_one rfl T₂, shiftUpFinset_empty]
    change ∅ :: ∅ :: (tableauPairToImmacutation (⟨tailComposition (Composition.ones (k + 1)),
      truncateFirstRow T₁, truncateFirstRow T₂⟩ : SITPair k)).entries =
      List.replicate (2 * (k + 1)) ∅
    rw [hsub]; simp [List.replicate_succ, Nat.mul_add]

private lemma tableauPairToImmacutation_single_entries {n : ℕ}
    (T₁ T₂ : StandardImmaculateTableau (Composition.single (n + 1) (Nat.succ_pos n))) :
    (tableauPairToImmacutation ⟨Composition.single (n + 1) (Nat.succ_pos n), T₁, T₂⟩).entries =
      [shiftUpFinset (Finset.univ : Finset (Fin n)),
       shiftUpFinset (Finset.univ : Finset (Fin n))] := by
  rw [tableauPairToImmacutation_succ_entries, firstRowRightSubset_single T₁,
    firstRowRightSubset_single T₂, tableauPairToImmacutation_entries_of_zero (by simp)]

private lemma tableauPairToImmacutation_compThree21_of
    {T₁ T₂ : StandardImmaculateTableau compThree21} {s₁ s₂ : Finset (Fin 2)}
    (hs₁ : firstRowRightSubset T₁ = s₁) (hs₂ : firstRowRightSubset T₂ = s₂)
    {t : Immacutation 3} (ht : [shiftUpFinset s₁, shiftUpFinset s₂, ∅, ∅] = t.entries) :
    tableauPairToImmacutation ⟨compThree21, T₁, T₂⟩ = t := by
  apply Immacutation.ext
  have hsub := tableauPairToImmacutation_ones_entries 1
    ⟨tailComposition compThree21, truncateFirstRow T₁, truncateFirstRow T₂⟩
    (Composition.ext (by simp [tailComposition_blocks, compThree21]))
  rw [tableauPairToImmacutation_succ_entries, hs₁, hs₂]
  change shiftUpFinset s₁ :: shiftUpFinset s₂ :: (tableauPairToImmacutation
    (⟨tailComposition compThree21, truncateFirstRow T₁, truncateFirstRow T₂⟩ :
      SITPair 1)).entries = t.entries
  rw [hsub]; exact ht

private lemma ti₁ : tableauPairToImmacutation sitPairThree₁ = immacThree₁ :=
  Immacutation.ext (tableauPairToImmacutation_ones_entries 3 sitPairThree₁ rfl)

private lemma ti₂ : tableauPairToImmacutation sitPairThree₂ = immacThree₂ := by
  apply Immacutation.ext
  rw [sitPairThree₂, compThree3, tableauPairToImmacutation_single_entries, shiftUpFinset_def]
  decide

private lemma ti₃ : tableauPairToImmacutation sitPairThree₃ = immacThree₃ := by
  apply Immacutation.ext
  have htail : tailComposition compThree12 = Composition.single 2 (Nat.succ_pos 1) :=
    Composition.ext (by simp [tailComposition_blocks, compThree12])
  have htail_eq :
      (tableauPairToImmacutation ⟨tailComposition compThree12,
        truncateFirstRow (StandardImmaculateTableau.source compThree12),
        truncateFirstRow (StandardImmaculateTableau.source compThree12)⟩).entries =
        [shiftUpFinset (Finset.univ : Finset (Fin 1)),
         shiftUpFinset (Finset.univ : Finset (Fin 1))] := by
    have aux : ∀ (β : Composition 2) (hβ : tailComposition compThree12 = β)
        (U₁ U₂ : StandardImmaculateTableau (tailComposition compThree12)),
        (tableauPairToImmacutation ⟨tailComposition compThree12, U₁, U₂⟩).entries =
          (tableauPairToImmacutation ⟨β, hβ ▸ U₁, hβ ▸ U₂⟩).entries := by
      intro β hβ U₁ U₂; subst hβ; rfl
    rw [aux (Composition.single 2 (Nat.succ_pos 1)) htail]
    exact tableauPairToImmacutation_single_entries _ _
  rw [sitPairThree₃, tableauPairToImmacutation_succ_entries,
    firstRowRightSubset_eq_empty_of_one rfl, shiftUpFinset_empty, htail_eq, shiftUpFinset_def]
  decide

private lemma ti₄ : tableauPairToImmacutation sitPairThree₄ = immacThree₄ :=
  tableauPairToImmacutation_compThree21_of (firstRowRightSubset_compThree21 sitTwoOneA (v := 0) rfl)
    (firstRowRightSubset_compThree21 sitTwoOneA (v := 0) rfl) (by rw [shiftUpFinset_def]; decide)

private lemma ti₅ : tableauPairToImmacutation sitPairThree₅ = immacThree₅ :=
  tableauPairToImmacutation_compThree21_of (firstRowRightSubset_compThree21 sitTwoOneA (v := 0) rfl)
    (firstRowRightSubset_compThree21 sitTwoOneB (v := 1) rfl) (by rw [shiftUpFinset_def]; decide)

private lemma ti₆ : tableauPairToImmacutation sitPairThree₆ = immacThree₆ :=
  tableauPairToImmacutation_compThree21_of (firstRowRightSubset_compThree21 sitTwoOneB (v := 1) rfl)
    (firstRowRightSubset_compThree21 sitTwoOneA (v := 0) rfl) (by rw [shiftUpFinset_def]; decide)

private lemma ti₇ : tableauPairToImmacutation sitPairThree₇ = immacThree₇ :=
  tableauPairToImmacutation_compThree21_of (firstRowRightSubset_compThree21 sitTwoOneB (v := 1) rfl)
    (firstRowRightSubset_compThree21 sitTwoOneB (v := 1) rfl) (by rw [shiftUpFinset_def]; decide)

private lemma shape_of_toImmac {n : ℕ} {p : SITPair n} {t : Immacutation n}
    (h : tableauPairToImmacutation p = t) : immacutationShape t = p.1 := by
  rw [← h, ← tableauPairEquivImmacutation_apply, immacutationShape_tableauPairEquivImmacutation]

private lemma immacThree_21_word_eq (t : Immacutation 3) {a b : ℕ}
    (he : t.entries = [{a}, {b}, ∅, ∅]) : immacutationWord t = [[a], [b], [0], [0]] := by
  rw [immacutationWord_def, he]; simp [Finset.singleton_ne_empty]

/-- Strict chain ordering of the $7$ order-$3$ immacutations:
$t_1 < t_2 < t_3 < t_4 < t_5 < t_6 < t_7$. -/
theorem immacThree_chain :
    immacThree₁ < immacThree₂ ∧ immacThree₂ < immacThree₃ ∧ immacThree₃ < immacThree₄ ∧
      immacThree₄ < immacThree₅ ∧ immacThree₅ < immacThree₆ ∧ immacThree₆ < immacThree₇ := by
  have h12 : compTriangleLt 3 compThree111 compThree3 := compTriangleLt_ones_single (by decide)
  have h23 : compTriangleLt 3 compThree3 compThree12 :=
    compTriangleLt_single_of_ne (by decide) (by decide) (by decide)
  have h34 : compTriangleLt 3 compThree12 compThree21 := by
    rw [compTriangleLt_of_ne_iff (by decide) (compThree_ne_single (by decide))
      (by decide) (compThree_ne_single (by decide))]
    exact List.Lex.rel (by decide : (1 : ℕ) < 2)
  have hw4 := immacThree_21_word_eq immacThree₄ rfl
  have hw5 := immacThree_21_word_eq immacThree₅ rfl
  have hw6 := immacThree_21_word_eq immacThree₆ rfl
  have hw7 := immacThree_21_word_eq immacThree₇ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [immacutation_lt_iff, shape_of_toImmac ti₁, shape_of_toImmac ti₂]; exact Or.inl h12
  · rw [immacutation_lt_iff, shape_of_toImmac ti₂, shape_of_toImmac ti₃]; exact Or.inl h23
  · rw [immacutation_lt_iff, shape_of_toImmac ti₃, shape_of_toImmac ti₄]; exact Or.inl h34
  · rw [immacutation_lt_iff, shape_of_toImmac ti₄, shape_of_toImmac ti₅, hw4, hw5]
    exact Or.inr ⟨rfl, List.Lex.cons (List.Lex.rel (List.Lex.rel (by decide : (1 : ℕ) < 2)))⟩
  · rw [immacutation_lt_iff, shape_of_toImmac ti₅, shape_of_toImmac ti₆, hw5, hw6]
    exact Or.inr ⟨rfl, List.Lex.rel (List.Lex.rel (by decide : (1 : ℕ) < 2))⟩
  · rw [immacutation_lt_iff, shape_of_toImmac ti₆, shape_of_toImmac ti₇, hw6, hw7]
    exact Or.inr ⟨rfl, List.Lex.cons (List.Lex.rel (List.Lex.rel (by decide : (1 : ℕ) < 2)))⟩

/-- Total count of order-$3$ immacutations: $\lvert \mathcal{C}_3 \rvert = a(3) = 7$. -/
theorem card_immacutation_three : Fintype.card (Immacutation 3) = 7 := by
  rw [card_immacutation 3]; simpa using congrArg (fun l : List ℕ ↦ l.getD 3 0) aSeq_values

private lemma subset_Icc_one_two_of_card_two {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 2) (hc : s.card = 2) : s = {1, 2} := by
  rw [Finset.eq_of_subset_of_card_le hs (by rw [hc]; decide)]; decide

private lemma subset_Icc_one_one_of_card_one {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 1) (hc : s.card = 1) : s = {1} := by
  rw [Finset.eq_of_subset_of_card_le hs (by rw [hc]; decide)]; decide

private lemma subset_Icc_one_two_of_card_one {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 2) (hc : s.card = 1) : s = {1} ∨ s = {2} := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
  have ha := Finset.mem_Icc.mp (hs (Finset.mem_singleton_self a))
  rcases show a = 1 ∨ a = 2 by omega with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma immacThree_class_cases (lam : List ℕ) (hc : IsImmacutationClass 3 lam) :
    lam = [2, 1, 0] ∨ lam = [0] ∨ lam = [2, 0] ∨ lam = [1, 0] := by
  rcases lam with _ | ⟨k₀, r₀⟩
  · exact False.elim (((isImmacutationClass_pos_iff (by decide) []).mp hc).1 rfl)
  · rw [isImmacutationClass_succ_cons_iff] at hc; rcases hc with ⟨hk₀, hr₀⟩
    rcases k₀ with _ | _ | _ | k₀
    · rw [isImmacutationClass_zero_iff] at hr₀; subst hr₀; exact Or.inr (Or.inl rfl)
    · rcases r₀ with _ | ⟨k₁, r₁⟩
      · exact False.elim (((isImmacutationClass_pos_iff Nat.one_pos []).mp hr₀).1 rfl)
      · rw [isImmacutationClass_succ_cons_iff] at hr₀; rcases hr₀ with ⟨hk₁, hr₁⟩
        obtain rfl : k₁ = 0 := by omega
        rw [isImmacutationClass_zero_iff] at hr₁; subst hr₁; exact Or.inr (Or.inr (Or.inr rfl))
    · rcases r₀ with _ | ⟨k₁, r₁⟩
      · exact False.elim (((isImmacutationClass_pos_iff (by decide) []).mp hr₀).1 rfl)
      · rw [isImmacutationClass_succ_cons_iff] at hr₀; rcases hr₀ with ⟨hk₁, hr₁⟩
        rcases k₁ with _ | _ | k₁
        · rw [isImmacutationClass_zero_iff] at hr₁; subst hr₁; exact Or.inr (Or.inr (Or.inl rfl))
        · rcases r₁ with _ | ⟨k₂, r₂⟩
          · exact False.elim (((isImmacutationClass_pos_iff Nat.one_pos []).mp hr₁).1 rfl)
          · rw [isImmacutationClass_succ_cons_iff] at hr₁; rcases hr₁ with ⟨hk₂, hr₂⟩
            obtain rfl : k₂ = 0 := by omega
            rw [isImmacutationClass_zero_iff] at hr₂; subst hr₂; exact Or.inl rfl
        · omega
    · omega

/-- Complete classification of order-$3$ immacutations: every `t : Immacutation 3` equals one of
`immacThree₁, ..., immacThree₇`. -/
theorem immacThree_classification (t : Immacutation 3) :
    t = immacThree₁ ∨ t = immacThree₂ ∨ t = immacThree₃ ∨
      t = immacThree₄ ∨ t = immacThree₅ ∨ t = immacThree₆ ∨ t = immacThree₇ := by
  have he := t.entries_valid
  rcases immacThree_class_cases t.immacutationClass t.class_valid with h | h | h | h
  · rw [h, isImmacutationEntries_cons_iff] at he
    rcases he with ⟨_, _, _, heq₁, _, _, _, hc₁, _, hc₂, _, he₁⟩
    rw [isImmacutationEntries_cons_iff] at he₁
    rcases he₁ with ⟨_, _, _, heq₂, _, _, _, hc₃, _, hc₄, _, he₂⟩
    rw [isImmacutationEntries_cons_iff] at he₂
    rcases he₂ with ⟨_, _, _, heq₃, _, _, _, hc₅, _, hc₆, _, he₃⟩
    rw [isImmacutationEntries_nil_iff] at he₃; subst he₃
    rw [Finset.card_eq_zero.mp hc₁, Finset.card_eq_zero.mp hc₂] at heq₁
    rw [Finset.card_eq_zero.mp hc₃, Finset.card_eq_zero.mp hc₄] at heq₂
    rw [Finset.card_eq_zero.mp hc₅, Finset.card_eq_zero.mp hc₆] at heq₃
    subst heq₃ heq₂; exact Or.inl (Immacutation.ext heq₁)
  · rw [h, isImmacutationEntries_cons_iff] at he
    rcases he with ⟨_, _, _, heq₁, _, _, hs₁, hc₁, hs₂, hc₂, _, he₁⟩
    rw [isImmacutationEntries_nil_iff] at he₁; subst he₁
    rw [subset_Icc_one_two_of_card_two hs₁ hc₁, subset_Icc_one_two_of_card_two hs₂ hc₂] at heq₁
    exact Or.inr (Or.inl (Immacutation.ext heq₁))
  · rw [h, isImmacutationEntries_cons_iff] at he
    rcases he with ⟨_, _, _, heq₁, _, _, _, hc₁, _, hc₂, _, he₁⟩
    rw [isImmacutationEntries_cons_iff] at he₁
    rcases he₁ with ⟨_, _, _, heq₂, _, _, hs₃, hc₃, hs₄, hc₄, _, he₂⟩
    rw [isImmacutationEntries_nil_iff] at he₂; subst he₂
    rw [Finset.card_eq_zero.mp hc₁, Finset.card_eq_zero.mp hc₂] at heq₁
    rw [subset_Icc_one_one_of_card_one hs₃ hc₃, subset_Icc_one_one_of_card_one hs₄ hc₄] at heq₂
    subst heq₂; exact Or.inr (Or.inr (Or.inl (Immacutation.ext heq₁)))
  · rw [h, isImmacutationEntries_cons_iff] at he
    rcases he with ⟨_, _, _, heq₁, _, _, hs₁, hc₁, hs₂, hc₂, _, he₁⟩
    rw [isImmacutationEntries_cons_iff] at he₁
    rcases he₁ with ⟨_, _, _, heq₂, _, _, _, hc₃, _, hc₄, _, he₂⟩
    rw [isImmacutationEntries_nil_iff] at he₂; subst he₂
    rw [Finset.card_eq_zero.mp hc₃, Finset.card_eq_zero.mp hc₄] at heq₂; subst heq₂
    rcases subset_Icc_one_two_of_card_one hs₁ hc₁ with rfl | rfl <;>
      rcases subset_Icc_one_two_of_card_one hs₂ hc₂ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Immacutation.ext heq₁))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Immacutation.ext heq₁)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Immacutation.ext heq₁))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Immacutation.ext heq₁))))))

private theorem immacThree_mul_of_sit {t₁ t₂ t₃ : Immacutation 3} {p q r : SITPair 3}
    (hp : tableauPairToImmacutation p = t₁) (hq : tableauPairToImmacutation q = t₂)
    (hr : tableauPairToImmacutation r = t₃) (hmul : sitPairMul p q = r) : t₁ * t₂ = t₃ := by
  have hp' : (tableauPairEquivImmacutation 3).symm t₁ = p := by
    rw [← hp, ← tableauPairEquivImmacutation_apply, Equiv.symm_apply_apply]
  have hq' : (tableauPairEquivImmacutation 3).symm t₂ = q := by
    rw [← hq, ← tableauPairEquivImmacutation_apply, Equiv.symm_apply_apply]
  rw [immacutation_mul_def, hp', hq', sitPair_mul_def, hmul,
    tableauPairEquivImmacutation_apply, hr]

private lemma immacThree₁_eq_qid : immacThree₁ = immacutationQid 3 := by
  rw [immacutationQid_def, tableauPairEquivImmacutation_apply]; exact ti₁.symm

private lemma immacThree₂_eq_one : immacThree₂ = 1 := by
  rw [immacutation_one_def, sitPair_one_def, sitPairOne_pos (by decide),
    tableauPairEquivImmacutation_apply]
  have hp : (⟨Composition.single 3 (by decide), default, default⟩ : SITPair 3) = sitPairThree₂ :=
    congrArg (fun x ↦ (⟨compThree3, x⟩ : SITPair 3))
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [hp, ti₂]

private lemma mOneL (t : Immacutation 3) : immacThree₁ * t = immacThree₁ := by
  rw [immacThree₁_eq_qid, immacutationQid_mul]
private lemma mOneR (t : Immacutation 3) : t * immacThree₁ = immacThree₁ := by
  rw [immacThree₁_eq_qid, mul_immacutationQid]
private lemma mTwoL (t : Immacutation 3) : immacThree₂ * t = t := by
  rw [immacThree₂_eq_one, one_mul]
private lemma mTwoR (t : Immacutation 3) : t * immacThree₂ = t := by
  rw [immacThree₂_eq_one, mul_one]

private lemma mDiff {t₁ t₂ : Immacutation 3} {p q : SITPair 3}
    (hp : tableauPairToImmacutation p = t₁) (hq : tableauPairToImmacutation q = t₂)
    (hp3 : p.1 ≠ compThree3) (hq3 : q.1 ≠ compThree3) (hne : p.1 ≠ q.1) :
    t₁ * t₂ = immacThree₁ := by
  refine immacThree_mul_of_sit hp hq ti₁ ?_
  have hp' : ¬ ∃ hn : 0 < 3, p.1 = Composition.single 3 hn := fun ⟨_, h⟩ ↦ hp3 h
  have hq' : ¬ ∃ hn : 0 < 3, q.1 = Composition.single 3 hn := fun ⟨_, h⟩ ↦ hq3 h
  rw [sitPairMul_def, ite_eq_right hq', ite_eq_right hp', dite_eq_right hne]
  exact (sitPair_eq_sitPairQid_of_ones sitPairThree₁ rfl).symm

private lemma m21Eq {t₁ t₂ t₃ : Immacutation 3}
    {T₁ T₂ T₃ T₄ : StandardImmaculateTableau compThree21}
    (hp : tableauPairToImmacutation ⟨compThree21, T₁, T₂⟩ = t₁)
    (hq : tableauPairToImmacutation ⟨compThree21, T₃, T₄⟩ = t₂)
    (hr : tableauPairToImmacutation ⟨compThree21, T₁, T₄⟩ = t₃) (h : T₂ = T₃) :
    t₁ * t₂ = t₃ := by
  refine immacThree_mul_of_sit hp hq hr ?_
  have hne := compThree_ne_single (α := compThree21) (by decide)
  rw [sitPairMul_def, ite_eq_right hne, ite_eq_right hne, dite_eq_left rfl, ite_eq_left h]

private lemma m21Ne {t₁ t₂ : Immacutation 3}
    {T₁ T₂ T₃ T₄ : StandardImmaculateTableau compThree21}
    (hp : tableauPairToImmacutation ⟨compThree21, T₁, T₂⟩ = t₁)
    (hq : tableauPairToImmacutation ⟨compThree21, T₃, T₄⟩ = t₂) (h : T₂ ≠ T₃) :
    t₁ * t₂ = immacThree₁ := by
  refine immacThree_mul_of_sit hp hq ti₁ ?_
  have hne := compThree_ne_single (α := compThree21) (by decide)
  rw [sitPairMul_def, ite_eq_right hne, ite_eq_right hne, dite_eq_left rfl, ite_eq_right h]
  exact (sitPair_eq_sitPairQid_of_ones sitPairThree₁ rfl).symm

private lemma mThreeThree : immacThree₃ * immacThree₃ = immacThree₃ := by
  refine immacThree_mul_of_sit ti₃ ti₃ ti₃ ?_
  have hne := compThree_ne_single (α := compThree12) (by decide)
  rw [sitPairThree₃, sitPairMul_def, ite_eq_right hne, ite_eq_right hne,
    dite_eq_left rfl, ite_eq_left rfl]

/-- Row 1 of the $n = 3$ multiplication table ($t_1 \cdot t_j = t_1$). -/
theorem immacThree_row₁ :
    immacThree₁ * immacThree₁ = immacThree₁ ∧ immacThree₁ * immacThree₂ = immacThree₁ ∧
    immacThree₁ * immacThree₃ = immacThree₁ ∧ immacThree₁ * immacThree₄ = immacThree₁ ∧
    immacThree₁ * immacThree₅ = immacThree₁ ∧ immacThree₁ * immacThree₆ = immacThree₁ ∧
    immacThree₁ * immacThree₇ = immacThree₁ :=
  ⟨mOneL _, mOneL _, mOneL _, mOneL _, mOneL _, mOneL _, mOneL _⟩

/-- Row 2 of the $n = 3$ multiplication table ($t_2 \cdot t_j = t_j$). -/
theorem immacThree_row₂ :
    immacThree₂ * immacThree₁ = immacThree₁ ∧ immacThree₂ * immacThree₂ = immacThree₂ ∧
    immacThree₂ * immacThree₃ = immacThree₃ ∧ immacThree₂ * immacThree₄ = immacThree₄ ∧
    immacThree₂ * immacThree₅ = immacThree₅ ∧ immacThree₂ * immacThree₆ = immacThree₆ ∧
    immacThree₂ * immacThree₇ = immacThree₇ :=
  ⟨mTwoL _, mTwoL _, mTwoL _, mTwoL _, mTwoL _, mTwoL _, mTwoL _⟩

/-- Row 3 of the $n = 3$ multiplication table. -/
theorem immacThree_row₃ :
    immacThree₃ * immacThree₁ = immacThree₁ ∧ immacThree₃ * immacThree₂ = immacThree₃ ∧
    immacThree₃ * immacThree₃ = immacThree₃ ∧ immacThree₃ * immacThree₄ = immacThree₁ ∧
    immacThree₃ * immacThree₅ = immacThree₁ ∧ immacThree₃ * immacThree₆ = immacThree₁ ∧
    immacThree₃ * immacThree₇ = immacThree₁ :=
  ⟨mOneR _, mTwoR _, mThreeThree,
    mDiff ti₃ ti₄ (by decide) (by decide) (by decide),
    mDiff ti₃ ti₅ (by decide) (by decide) (by decide),
    mDiff ti₃ ti₆ (by decide) (by decide) (by decide),
    mDiff ti₃ ti₇ (by decide) (by decide) (by decide)⟩

/-- Row 4 of the $n = 3$ multiplication table. -/
theorem immacThree_row₄ :
    immacThree₄ * immacThree₁ = immacThree₁ ∧ immacThree₄ * immacThree₂ = immacThree₄ ∧
    immacThree₄ * immacThree₃ = immacThree₁ ∧ immacThree₄ * immacThree₄ = immacThree₄ ∧
    immacThree₄ * immacThree₅ = immacThree₅ ∧ immacThree₄ * immacThree₆ = immacThree₁ ∧
    immacThree₄ * immacThree₇ = immacThree₁ :=
  ⟨mOneR _, mTwoR _, mDiff ti₄ ti₃ (by decide) (by decide) (by decide),
    m21Eq ti₄ ti₄ ti₄ rfl, m21Eq ti₄ ti₅ ti₅ rfl,
    m21Ne ti₄ ti₆ sitTwoOneA_ne_sitTwoOneB, m21Ne ti₄ ti₇ sitTwoOneA_ne_sitTwoOneB⟩

/-- Row 5 of the $n = 3$ multiplication table. -/
theorem immacThree_row₅ :
    immacThree₅ * immacThree₁ = immacThree₁ ∧ immacThree₅ * immacThree₂ = immacThree₅ ∧
    immacThree₅ * immacThree₃ = immacThree₁ ∧ immacThree₅ * immacThree₄ = immacThree₁ ∧
    immacThree₅ * immacThree₅ = immacThree₁ ∧ immacThree₅ * immacThree₆ = immacThree₄ ∧
    immacThree₅ * immacThree₇ = immacThree₅ :=
  ⟨mOneR _, mTwoR _, mDiff ti₅ ti₃ (by decide) (by decide) (by decide),
    m21Ne ti₅ ti₄ sitTwoOneA_ne_sitTwoOneB.symm, m21Ne ti₅ ti₅ sitTwoOneA_ne_sitTwoOneB.symm,
    m21Eq ti₅ ti₆ ti₄ rfl, m21Eq ti₅ ti₇ ti₅ rfl⟩

/-- Row 6 of the $n = 3$ multiplication table. -/
theorem immacThree_row₆ :
    immacThree₆ * immacThree₁ = immacThree₁ ∧ immacThree₆ * immacThree₂ = immacThree₆ ∧
    immacThree₆ * immacThree₃ = immacThree₁ ∧ immacThree₆ * immacThree₄ = immacThree₆ ∧
    immacThree₆ * immacThree₅ = immacThree₇ ∧ immacThree₆ * immacThree₆ = immacThree₁ ∧
    immacThree₆ * immacThree₇ = immacThree₁ :=
  ⟨mOneR _, mTwoR _, mDiff ti₆ ti₃ (by decide) (by decide) (by decide),
    m21Eq ti₆ ti₄ ti₆ rfl, m21Eq ti₆ ti₅ ti₇ rfl,
    m21Ne ti₆ ti₆ sitTwoOneA_ne_sitTwoOneB, m21Ne ti₆ ti₇ sitTwoOneA_ne_sitTwoOneB⟩

/-- Row 7 of the $n = 3$ multiplication table. -/
theorem immacThree_row₇ :
    immacThree₇ * immacThree₁ = immacThree₁ ∧ immacThree₇ * immacThree₂ = immacThree₇ ∧
    immacThree₇ * immacThree₃ = immacThree₁ ∧ immacThree₇ * immacThree₄ = immacThree₁ ∧
    immacThree₇ * immacThree₅ = immacThree₁ ∧ immacThree₇ * immacThree₆ = immacThree₆ ∧
    immacThree₇ * immacThree₇ = immacThree₇ :=
  ⟨mOneR _, mTwoR _, mDiff ti₇ ti₃ (by decide) (by decide) (by decide),
    m21Ne ti₇ ti₄ sitTwoOneA_ne_sitTwoOneB.symm, m21Ne ti₇ ti₅ sitTwoOneA_ne_sitTwoOneB.symm,
    m21Eq ti₇ ti₆ ti₆ rfl, m21Eq ti₇ ti₇ ti₇ rfl⟩

/-- Complete $49$-entry multiplication table for the $7$-element monoid of order-$3$
immacutations. -/
theorem immacThree_mul_table :
    (immacThree₁ * immacThree₁ = immacThree₁ ∧ immacThree₁ * immacThree₂ = immacThree₁ ∧
     immacThree₁ * immacThree₃ = immacThree₁ ∧ immacThree₁ * immacThree₄ = immacThree₁ ∧
     immacThree₁ * immacThree₅ = immacThree₁ ∧ immacThree₁ * immacThree₆ = immacThree₁ ∧
     immacThree₁ * immacThree₇ = immacThree₁) ∧
    (immacThree₂ * immacThree₁ = immacThree₁ ∧ immacThree₂ * immacThree₂ = immacThree₂ ∧
     immacThree₂ * immacThree₃ = immacThree₃ ∧ immacThree₂ * immacThree₄ = immacThree₄ ∧
     immacThree₂ * immacThree₅ = immacThree₅ ∧ immacThree₂ * immacThree₆ = immacThree₆ ∧
     immacThree₂ * immacThree₇ = immacThree₇) ∧
    (immacThree₃ * immacThree₁ = immacThree₁ ∧ immacThree₃ * immacThree₂ = immacThree₃ ∧
     immacThree₃ * immacThree₃ = immacThree₃ ∧ immacThree₃ * immacThree₄ = immacThree₁ ∧
     immacThree₃ * immacThree₅ = immacThree₁ ∧ immacThree₃ * immacThree₆ = immacThree₁ ∧
     immacThree₃ * immacThree₇ = immacThree₁) ∧
    (immacThree₄ * immacThree₁ = immacThree₁ ∧ immacThree₄ * immacThree₂ = immacThree₄ ∧
     immacThree₄ * immacThree₃ = immacThree₁ ∧ immacThree₄ * immacThree₄ = immacThree₄ ∧
     immacThree₄ * immacThree₅ = immacThree₅ ∧ immacThree₄ * immacThree₆ = immacThree₁ ∧
     immacThree₄ * immacThree₇ = immacThree₁) ∧
    (immacThree₅ * immacThree₁ = immacThree₁ ∧ immacThree₅ * immacThree₂ = immacThree₅ ∧
     immacThree₅ * immacThree₃ = immacThree₁ ∧ immacThree₅ * immacThree₄ = immacThree₁ ∧
     immacThree₅ * immacThree₅ = immacThree₁ ∧ immacThree₅ * immacThree₆ = immacThree₄ ∧
     immacThree₅ * immacThree₇ = immacThree₅) ∧
    (immacThree₆ * immacThree₁ = immacThree₁ ∧ immacThree₆ * immacThree₂ = immacThree₆ ∧
     immacThree₆ * immacThree₃ = immacThree₁ ∧ immacThree₆ * immacThree₄ = immacThree₆ ∧
     immacThree₆ * immacThree₅ = immacThree₇ ∧ immacThree₆ * immacThree₆ = immacThree₁ ∧
     immacThree₆ * immacThree₇ = immacThree₁) ∧
    (immacThree₇ * immacThree₁ = immacThree₁ ∧ immacThree₇ * immacThree₂ = immacThree₇ ∧
     immacThree₇ * immacThree₃ = immacThree₁ ∧ immacThree₇ * immacThree₄ = immacThree₁ ∧
     immacThree₇ * immacThree₅ = immacThree₁ ∧ immacThree₇ * immacThree₆ = immacThree₆ ∧
     immacThree₇ * immacThree₇ = immacThree₇) :=
  ⟨immacThree_row₁, immacThree_row₂, immacThree_row₃, immacThree_row₄,
    immacThree_row₅, immacThree_row₆, immacThree_row₇⟩

end OrderThreeExample

end Papers.arxiv_2507_02539
