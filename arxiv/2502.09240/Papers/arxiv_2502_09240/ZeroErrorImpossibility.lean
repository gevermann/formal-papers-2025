module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacey Jeffery, "Composing Quantum
   Algorithms", arXiv:2502.09240, https://arxiv.org/abs/2502.09240, DOI:
   https://doi.org/10.1145/3710795.3710801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import Papers.arxiv_2502_09240.DeutschJozsaInner

import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impossibility of Zero-Error Quantum Composition (Section 3)

This module formalizes the Buhrman–de Wolf (2002) lower bound `Q₀(g ∘ h) ≥ m / 2 + 1` and the
`m = 4` early-stopping non-cancellation analysis from Section 3 of Stacey Jeffery,
*"Composing Quantum Algorithms"* (`arXiv:2502.09240`):

- **Composed promise problem `g ∘ h`** (`IsComposedOne`, `IsComposedZero`, `main.tex:316, 361-362`).
- **Multilinear polynomial vanishing lemma** (`lowDegree_vanish_composedOne_of_composedZero`):
  every complex polynomial of degree `≤ m / 2` vanishing on `IsComposedZero m` also vanishes on
  `IsComposedOne m`.
- **Fixed-query zero-error quantum lower bound** (`quantum_zeroError_composed_lower_bound`):
  any `T`-query quantum algorithm that never accepts `0`-inputs of `g ∘ h` and accepts some
  `1`-input with positive probability satisfies `T ≥ m / 2 + 1`.
- **Adaptive Las Vegas quantum lower bound** (`lasVegas_quantum_composed_lower_bound`):
  any zero-error Las Vegas quantum algorithm with intermediate projective measurements halts with
  probability `0` at every step `t ≤ m / 2` on every `1`-input, forcing expected query count
  `≥ m / 2 + 1`.
- **Concrete `m = 4` early-stopping non-cancellation witness** (`earlyStopExample`,
  `earlyStopExample_isComposedZero`, `earlyStop_nonCancellation`, `main.tex:366-385`).
-/

public section

namespace Papers.arxiv_2502_09240

open Complex Cslib Finset
open scoped BigOperators

/-! ### Composed promise problem `g ∘ h` (`main.tex:316, 361-362`) -/

/-- Canonical coordinate equivalence `Fin (m * (2 * m)) ≃ Fin m × Fin 2 × Fin m`. -/
def composedEquiv (m : ℕ) : Fin (m * (2 * m)) ≃ Fin m × Fin 2 × Fin m :=
  (finProdFinEquiv.symm).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- Extract block `i ∈ Fin m` (a `2m`-bit input to `h`) from an input to `g ∘ h`. -/
def composedBlock {m : ℕ} (x : Fin (m * (2 * m)) → Bool) (i : Fin m) : Fin 2 × Fin m → Bool :=
  fun p => x ((composedEquiv m).symm (i, p))

/-- The `1`-inputs of `g ∘ h`: every block `i ∈ Fin m` is in `h⁻¹(0)`, so `g(h(x)) = 1`. -/
def IsComposedOne (m : ℕ) (x : Fin (m * (2 * m)) → Bool) : Prop :=
  ∀ i : Fin m, IsInnerZero m (composedBlock x i)

/-- The `0`-inputs of `g ∘ h`: every block is valid for `h`, and exactly `m / 2` blocks lie in
`h⁻¹(1)`, so `g(h(x)) = 0`. -/
def IsComposedZero (m : ℕ) (x : Fin (m * (2 * m)) → Bool) : Prop :=
  (∀ i : Fin m, IsInnerOne m (composedBlock x i) ∨ IsInnerZero m (composedBlock x i)) ∧
  (Finset.univ.filter fun i : Fin m =>
    (∀ j : Fin m, composedBlock x i (0, j) = false) ∧
      m / 2 ≤ BitString.weight (fun j => composedBlock x i (1, j))).card = m / 2

/-! ### Buhrman–de Wolf multilinear polynomial vanishing lemma -/

/-- Pullback of a low-degree function along any coordinate-projection-or-constant substitution
preserves the degree bound. -/
private theorem comp_coordSubst_mem_lowDegree {ι κ R : Type*} [CommRing R]
    {d : ℕ} {f : (ι → Bool) → R} (hf : f ∈ BitString.lowDegree R ι d)
    (φ : (κ → Bool) → (ι → Bool))
    (hφ : ∀ i : ι, (∃ c : Bool, ∀ z, φ z i = c) ∨ (∃ j : κ, ∀ z, φ z i = z j)) :
    (fun z => f (φ z)) ∈ BitString.lowDegree R κ d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hprod : (fun z => BitString.monomial R S (φ z)) =
        ∏ i ∈ S, fun z => BitString.bitVal R (φ z i) := by
      funext z
      rw [BitString.monomial_apply, Finset.prod_apply]
      split_ifs with hall
      · exact (Finset.prod_eq_one fun i hi => by simp [hall i hi, BitString.bitVal]).symm
      · push Not at hall
        obtain ⟨i₀, hi₀, hne⟩ := hall
        have hfalse : φ z i₀ = false := by cases h : φ z i₀ <;> simp_all
        exact (Finset.prod_eq_zero hi₀ (by simp [hfalse, BitString.bitVal])).symm
    rw [hprod]
    have h1 : (∏ i ∈ S, fun z => BitString.bitVal R (φ z i)) ∈
        BitString.lowDegree R κ (S.card * 1) := by
      refine BitString.prod_mem_lowDegree S fun i _ => ?_
      rcases hφ i with ⟨c, hc⟩ | ⟨j, hj⟩
      · have : (fun z => BitString.bitVal R (φ z i)) = fun _ => BitString.bitVal R c := by
          funext z; rw [hc z]
        rw [this]
        exact BitString.const_mem_lowDegree 1 _
      · have : (fun z => BitString.bitVal R (φ z i)) = fun z => BitString.bitVal R (z j) := by
          funext z; rw [hj z]
        rw [this]
        exact BitString.bitVal_mem_lowDegree j
    rw [Nat.mul_one] at h1
    exact BitString.lowDegree_mono hS h1
  | zero => exact BitString.const_mem_lowDegree d 0
  | add g h _ _ hg hh => exact Submodule.add_mem _ hg hh
  | smul c g _ hg => exact Submodule.smul_mem _ c hg

/-- A complex function on `{0, 1}^m` (`m` even) of degree at most `m / 2` that vanishes on every
string of Hamming weight at least `m / 2` is identically zero. -/
private theorem lowDegree_eq_zero_of_highWeight {m d : ℕ} (heven : Even m) (hd : d ≤ m / 2)
    {g : (Fin m → Bool) → ℂ} (hg : g ∈ BitString.lowDegree ℂ (Fin m) d)
    (hvan : ∀ z : Fin m → Bool, m / 2 ≤ BitString.weight z → g z = 0) (z : Fin m → Bool) :
    g z = 0 := by
  let g' : (Fin m → Bool) → ℂ := fun y => g fun i => !y i
  have hg' : g' ∈ BitString.lowDegree ℂ (Fin m) d := BitString.comp_not_mem_lowDegree hg
  have hzero : g' (fun i => !z i) = 0 := by
    rw [BitString.lowDegree_reconstruction hg']
    refine Finset.sum_eq_zero fun E hE => ?_
    have hEcard : E.card ≤ d := (Finset.mem_filter.mp hE).2
    split_ifs
    · refine Finset.sum_eq_zero fun U hU => ?_
      have hUcard : U.card ≤ m / 2 :=
        ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hEcard).trans hd
      have hwt : m / 2 ≤ BitString.weight (fun i : Fin m => !decide (i ∈ U)) := by
        have hflt : (Finset.univ.filter fun i : Fin m => (!decide (i ∈ U)) = true) = Uᶜ := by
          ext i; simp
        change m / 2 ≤ (Finset.univ.filter fun i : Fin m => (!decide (i ∈ U)) = true).card
        rw [hflt, Finset.card_compl, Fintype.card_fin]
        obtain ⟨k, rfl⟩ := heven; omega
      have hgu : g' (fun i => decide (i ∈ U)) = 0 := hvan _ hwt
      rw [show (g' fun i => _) = 0 by convert hgu, mul_zero]
    · rfl
  simpa [g', Bool.not_not] using hzero

/-- **Buhrman–de Wolf multilinear polynomial vanishing lemma**: any degree-`≤ m / 2` function on
`{0, 1}^{m · 2m}` (`m` even) that vanishes on all `0`-inputs of `g ∘ h` also vanishes on all
`1`-inputs of `g ∘ h`. -/
theorem lowDegree_vanish_composedOne_of_composedZero {m d : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (hd : d ≤ m / 2) {q : (Fin (m * (2 * m)) → Bool) → ℂ}
    (hq : q ∈ BitString.lowDegree ℂ (Fin (m * (2 * m))) d)
    (hzero : ∀ x, IsComposedZero m x → q x = 0) :
    ∀ x, IsComposedOne m x → q x = 0 := by
  let Q : (Fin m × Fin 2 × Fin m → Bool) → ℂ := fun y => q (y ∘ composedEquiv m)
  have hQ_deg : Q ∈ BitString.lowDegree ℂ (Fin m × Fin 2 × Fin m) d :=
    comp_coordSubst_mem_lowDegree hq (fun y idx => y (composedEquiv m idx))
      (fun idx => Or.inr ⟨composedEquiv m idx, fun _ => rfl⟩)
  have hQ_zero : ∀ y : Fin m × Fin 2 × Fin m → Bool,
      ∀ S : Finset (Fin m), S.card = m / 2 →
        (∀ i ∈ S, (∀ j, y (i, 0, j) = false) ∧ m / 2 ≤ BitString.weight (fun j => y (i, 1, j))) →
        (∀ i ∉ S, (∀ j, y (i, 1, j) = false) ∧ m / 2 ≤ BitString.weight (fun j => y (i, 0, j))) →
        Q y = 0 := by
    intro y S hScard hS hSc
    apply hzero (y ∘ composedEquiv m)
    have hblk : ∀ i p, composedBlock (y ∘ composedEquiv m) i p = y (i, p) := fun i p => by
      simp [composedBlock]
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ S
      · left; rw [isInnerOne_iff]; simpa [hblk] using hS i hi
      · right; rw [isInnerZero_iff]; simpa [hblk] using hSc i hi
    · have hfilt : (Finset.univ.filter fun i : Fin m =>
          (∀ j : Fin m, composedBlock (y ∘ composedEquiv m) i (0, j) = false) ∧
            m / 2 ≤ BitString.weight (fun j => composedBlock (y ∘ composedEquiv m) i (1, j))) =
          S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblk]
        constructor
        · intro ⟨h0, h1⟩
          by_contra hi
          have hright0 := (hSc i hi).1
          have hwt0 : BitString.weight (fun j => y (i, 1, j)) = 0 := by
            simp [BitString.weight, hright0]
          omega
        · exact hS i
      rw [hfilt, hScard]
  -- Step 1: for any `S` of size `m / 2`, zero out the right halves of blocks in `S` one by one.
  have hstep1 : ∀ S : Finset (Fin m), S.card = m / 2 → ∀ A : Finset (Fin m), A ⊆ S →
      ∀ y : Fin m × Fin 2 × Fin m → Bool,
        (∀ i ∈ A, (∀ j, y (i, 0, j) = false) ∧ (∀ j, y (i, 1, j) = false)) →
        (∀ i ∈ S \ A, (∀ j, y (i, 0, j) = false) ∧
          m / 2 ≤ BitString.weight (fun j => y (i, 1, j))) →
        (∀ i ∉ S, (∀ j, y (i, 1, j) = false) ∧
          m / 2 ≤ BitString.weight (fun j => y (i, 0, j))) →
        Q y = 0 := by
    intro S hScard A
    induction A using Finset.induction_on with
    | empty =>
      intro _ y _ hS hSc
      exact hQ_zero y S hScard (fun i hi => hS i (by simpa using hi)) hSc
    | @insert a A ha ih =>
      intro hAS y hA hSA hSc
      have haS : a ∈ S := hAS (Finset.mem_insert_self a A)
      have hAsub : A ⊆ S := (Finset.subset_insert a A).trans hAS
      let φ : (Fin m → Bool) → (Fin m × Fin 2 × Fin m → Bool) := fun z p =>
        if p.1 = a ∧ p.2.1 = 1 then z p.2.2 else y p
      have hdeg : (fun z => Q (φ z)) ∈ BitString.lowDegree ℂ (Fin m) d :=
        comp_coordSubst_mem_lowDegree hQ_deg φ fun p => by
          by_cases hp : p.1 = a ∧ p.2.1 = 1
          · exact Or.inr ⟨p.2.2, fun z => by simp [φ, hp]⟩
          · exact Or.inl ⟨y p, fun z => by simp [φ, hp]⟩
      have hvan : ∀ z : Fin m → Bool, m / 2 ≤ BitString.weight z → Q (φ z) = 0 := fun z hz => by
        refine ih hAsub (φ z) ?_ ?_ ?_
        · intro i hi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simpa [φ, hia] using hA i (Finset.mem_insert_of_mem hi)
        · intro i hi
          obtain ⟨hiS, hiA⟩ := Finset.mem_sdiff.mp hi
          by_cases hia : i = a
          · subst hia
            refine ⟨fun j => ?_, ?_⟩
            · have := (hA i (Finset.mem_insert_self i A)).1 j
              simpa [φ] using this
            · simpa [φ] using hz
          · have hi' : i ∈ S \ insert a A := Finset.mem_sdiff.mpr ⟨hiS, by simp [hiA, hia]⟩
            simpa [φ, hia] using hSA i hi'
        · intro i hi
          have hia : i ≠ a := fun h => hi (h ▸ haS)
          simpa [φ, hia] using hSc i hi
      have hzero_z := lowDegree_eq_zero_of_highWeight heven hd hdeg hvan (fun j => y (a, 1, j))
      have heq : φ (fun j => y (a, 1, j)) = y := by
        funext ⟨i, s, j⟩
        simp only [φ]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · rfl
      rwa [heq] at hzero_z
  -- Step 2: for any `S` of size `m / 2`, relax the weight constraint on blocks outside `S`.
  have hstep2 : ∀ S : Finset (Fin m), S.card = m / 2 → ∀ B : Finset (Fin m), Disjoint B S →
      ∀ y : Fin m × Fin 2 × Fin m → Bool,
        (∀ i ∈ S, (∀ j, y (i, 0, j) = false) ∧ (∀ j, y (i, 1, j) = false)) →
        (∀ i ∈ B, ∀ j, y (i, 1, j) = false) →
        (∀ i, i ∉ S → i ∉ B → (∀ j, y (i, 1, j) = false) ∧
          m / 2 ≤ BitString.weight (fun j => y (i, 0, j))) →
        Q y = 0 := by
    intro S hScard B
    induction B using Finset.induction_on with
    | empty =>
      intro _ y hS _ hRest
      exact hstep1 S hScard S Finset.Subset.rfl y hS (fun _ h => by simp at h)
        (fun i hi => hRest i hi (by simp))
    | @insert b B hb ih =>
      intro hdisj y hS hB hRest
      have hbS : b ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self b B)
      have hdisjB : Disjoint B S := hdisj.mono_left (Finset.subset_insert b B)
      let φ : (Fin m → Bool) → (Fin m × Fin 2 × Fin m → Bool) := fun z p =>
        if p.1 = b ∧ p.2.1 = 0 then z p.2.2 else y p
      have hdeg : (fun z => Q (φ z)) ∈ BitString.lowDegree ℂ (Fin m) d :=
        comp_coordSubst_mem_lowDegree hQ_deg φ fun p => by
          by_cases hp : p.1 = b ∧ p.2.1 = 0
          · exact Or.inr ⟨p.2.2, fun z => by simp [φ, hp]⟩
          · exact Or.inl ⟨y p, fun z => by simp [φ, hp]⟩
      have hvan : ∀ z : Fin m → Bool, m / 2 ≤ BitString.weight z → Q (φ z) = 0 := fun z hz => by
        refine ih hdisjB (φ z) ?_ ?_ ?_
        · intro i hi
          have hib : i ≠ b := fun h => hbS (h ▸ hi)
          simpa [φ, hib] using hS i hi
        · intro i hi j
          have hib : i ≠ b := fun h => hb (h ▸ hi)
          simpa [φ, hib] using hB i (Finset.mem_insert_of_mem hi) j
        · intro i hiS hiB
          by_cases hib : i = b
          · subst hib
            refine ⟨fun j => ?_, ?_⟩
            · simpa [φ] using hB i (Finset.mem_insert_self i B) j
            · simpa [φ] using hz
          · simpa [φ, hib] using hRest i hiS (by simp [hiB, hib])
      have hzero_z := lowDegree_eq_zero_of_highWeight heven hd hdeg hvan (fun j => y (b, 0, j))
      have heq : φ (fun j => y (b, 0, j)) = y := by
        funext ⟨i, s, j⟩
        simp only [φ]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · rfl
      rwa [heq] at hzero_z
  -- Step 3: restrict to all-zero right halves and apply `lowDegree_reconstruction`.
  let R : (Fin m × Fin m → Bool) → ℂ :=
    fun u => Q (fun p => if p.2.1 = 0 then u (p.1, p.2.2) else false)
  have hR_deg : R ∈ BitString.lowDegree ℂ (Fin m × Fin m) d :=
    comp_coordSubst_mem_lowDegree hQ_deg
      (fun u p => if p.2.1 = 0 then u (p.1, p.2.2) else false)
      (fun p => by
        by_cases h0 : p.2.1 = 0
        · exact Or.inr ⟨(p.1, p.2.2), fun u => by simp [h0]⟩
        · exact Or.inl ⟨false, fun u => by simp [h0]⟩)
  have hR_zero : ∀ u : Fin m × Fin m → Bool, R u = 0 := fun u => by
    rw [BitString.lowDegree_reconstruction hR_deg]
    refine Finset.sum_eq_zero fun E hE => ?_
    have hEcard : E.card ≤ d := (Finset.mem_filter.mp hE).2
    split_ifs
    · refine Finset.sum_eq_zero fun U hU => ?_
      have hUcard : U.card ≤ m / 2 :=
        ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hEcard).trans hd
      have hcomp_card : m / 2 ≤ (U.image Prod.fst)ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        have himg : (U.image Prod.fst).card ≤ m / 2 := Finset.card_image_le.trans hUcard
        obtain ⟨k, rfl⟩ := heven; omega
      obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hcomp_card
      apply mul_eq_zero_of_right
      refine hstep2 S hScard Sᶜ disjoint_compl_left _ ?_ ?_ ?_
      · intro i hi
        refine ⟨fun j => ?_, fun j => by simp⟩
        have hi_not : (i, j) ∉ U := fun h =>
          (Finset.mem_compl.mp (hSU hi)) (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)
        simp [hi_not]
      · intro i _ j; simp
      · intro i hiS hiSc
        exact absurd (Finset.mem_compl.mpr hiS) hiSc
    · rfl
  intro x hx
  have hEq : x = (fun p : Fin m × Fin 2 × Fin m =>
      if p.2.1 = 0 then composedBlock x p.1 (0, p.2.2) else false) ∘ composedEquiv m := by
    funext idx
    have hidx : (composedEquiv m).symm (composedEquiv m idx) = idx :=
      (composedEquiv m).symm_apply_apply idx
    simp only [Function.comp_apply]
    rcases hp : composedEquiv m idx with ⟨i, s, j⟩
    rw [hp] at hidx
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte, composedBlock, hidx]
    · have hs1 : s = 1 := Fin.ext (by
        have hlt := s.isLt
        have hne : s.val ≠ 0 := fun h => hs (Fin.ext h)
        omega)
      subst hs1
      simp only [hs, ↓reduceIte]
      have hright := (isInnerZero_iff.mp (hx i)).1 j
      simpa [composedBlock, hidx] using hright.symm
  rw [hEq]
  exact hR_zero (fun p => composedBlock x p.1 (0, p.2))

/-! ### Quantum query lower bounds (`main.tex:316, 362`) -/

/-- **Buhrman–de Wolf (2002) zero-error quantum query lower bound** (`main.tex:316, 362`,
`Q₀(g ∘ h) ≥ m / 2 + 1`): any `T`-query quantum algorithm that never accepts a `0`-input of
`g ∘ h` and accepts at least one `1`-input with positive probability requires `T ≥ m / 2 + 1`. -/
theorem quantum_zeroError_composed_lower_bound {m T : ℕ} {W : Type*} [Fintype W]
    (hm : 2 ≤ m) (heven : Even m)
    (U : ℕ → Quantum.State (m * (2 * m)) W →ₗᵢ[ℂ] Quantum.State (m * (2 * m)) W)
    (ψ₀ : Quantum.State (m * (2 * m)) W)
    (Acc : Finset (Fin (m * (2 * m)) × Bool × W))
    (hzero : ∀ x, IsComposedZero m x → Quantum.measureProb (Quantum.run U ψ₀ x T) Acc = 0)
    (hone : ∃ x, IsComposedOne m x ∧ 0 < Quantum.measureProb (Quantum.run U ψ₀ x T) Acc) :
    m / 2 + 1 ≤ T := by
  by_contra hlt
  push Not at hlt
  have hTle : T ≤ m / 2 := by omega
  obtain ⟨x₁, hx₁, hpos⟩ := hone
  have hamp_zero : ∀ p ∈ Acc, (Quantum.run U ψ₀ x₁ T).ofLp p = 0 := fun p hp => by
    refine lowDegree_vanish_composedOne_of_composedZero hm heven hTle
      (Quantum.amplitude_mem_lowDegree U ψ₀ T p) (fun x hx => ?_) x₁ hx₁
    have hsum := hzero x hx
    rw [Quantum.measureProb] at hsum
    have hsq0 : ‖(Quantum.run U ψ₀ x T).ofLp p‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg _)).mp hsum p hp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hprob0 : Quantum.measureProb (Quantum.run U ψ₀ x₁ T) Acc = 0 := by
    rw [Quantum.measureProb]
    refine Finset.sum_eq_zero fun p hp => by simp [hamp_zero p hp]
  linarith

/-- An adaptive Las Vegas quantum query algorithm with intermediate projective measurements into
disjoint accepting (`acc t`), rejecting (`rej t`), and continuing basis sets at each step `t`. -/
@[ext]
structure LasVegasQuantumAlg (N : ℕ) (W : Type*) [Fintype W] where
  /-- Initial quantum state. -/
  init : Quantum.State N W
  /-- Unit-norm condition on the initial state. -/
  norm_init : ‖init‖ = 1
  /-- Unitary/isometric transition applied at step `t`. -/
  step : ℕ → Quantum.State N W →ₗᵢ[ℂ] Quantum.State N W
  /-- Basis outcomes that halt and accept at step `t`. -/
  acc : ℕ → Finset (Fin N × Bool × W)
  /-- Basis outcomes that halt and reject at step `t`. -/
  rej : ℕ → Finset (Fin N × Bool × W)
  /-- Accepting and rejecting outcome sets are disjoint at every step. -/
  disjoint_acc_rej : ∀ t, Disjoint (acc t) (rej t)

/-- Orthogonal projection onto the continuing basis states (outside `acc ∪ rej`). -/
private noncomputable def contProj {N : ℕ} {W : Type*}
    (A R : Finset (Fin N × Bool × W)) : Quantum.State N W →ₗ[ℂ] Quantum.State N W := by
  classical
  exact
    { toFun := fun ψ => WithLp.toLp 2 fun p => if p ∈ A ∨ p ∈ R then 0 else ψ.ofLp p
      map_add' := fun ψ φ => by
        ext p
        change (if p ∈ A ∨ p ∈ R then 0 else ψ.ofLp p + φ.ofLp p) =
          (if p ∈ A ∨ p ∈ R then 0 else ψ.ofLp p) + (if p ∈ A ∨ p ∈ R then 0 else φ.ofLp p)
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext p
        change (if p ∈ A ∨ p ∈ R then 0 else c * ψ.ofLp p) =
          c * (if p ∈ A ∨ p ∈ R then 0 else ψ.ofLp p)
        split_ifs <;> simp }

private theorem contProj_apply {N : ℕ} {W : Type*}
    (A R : Finset (Fin N × Bool × W)) [DecidablePred fun p => p ∈ A ∨ p ∈ R]
    (ψ : Quantum.State N W) (p : Fin N × Bool × W) :
    (contProj A R ψ).ofLp p = if p ∈ A ∨ p ∈ R then 0 else ψ.ofLp p := by
  unfold contProj
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  by_cases h : p ∈ A ∨ p ∈ R <;> simp [h]

/-- Unnormalized surviving quantum state at step `t` (prior to step-`t` measurement). -/
noncomputable def LasVegasQuantumAlg.survState {N : ℕ} {W : Type*} [Fintype W]
    (alg : LasVegasQuantumAlg N W) (x : Fin N → Bool) : ℕ → Quantum.State N W
  | 0 => alg.step 0 alg.init
  | t + 1 => alg.step (t + 1) (Quantum.phaseOracle x
      (contProj (alg.acc t) (alg.rej t) (alg.survState x t)))

/-- Probability of halting with output `1` (accept) at step `t`. -/
noncomputable def LasVegasQuantumAlg.accProb {N : ℕ} {W : Type*} [Fintype W]
    (alg : LasVegasQuantumAlg N W) (x : Fin N → Bool) (t : ℕ) : ℝ :=
  Quantum.measureProb (alg.survState x t) (alg.acc t)

/-- Probability of halting with output `0` (reject) at step `t`. -/
noncomputable def LasVegasQuantumAlg.rejProb {N : ℕ} {W : Type*} [Fintype W]
    (alg : LasVegasQuantumAlg N W) (x : Fin N → Bool) (t : ℕ) : ℝ :=
  Quantum.measureProb (alg.survState x t) (alg.rej t)

private theorem survState_amplitude_mem_lowDegree {N : ℕ} {W : Type*} [Fintype W]
    (alg : LasVegasQuantumAlg N W) (t : ℕ) (p : Fin N × Bool × W) :
    (fun x => (alg.survState x t).ofLp p) ∈ BitString.lowDegree ℂ (Fin N) t := by
  classical
  induction t generalizing p with
  | zero => exact BitString.const_mem_lowDegree 0 ((alg.step 0 alg.init).ofLp p)
  | succ t ih =>
    let L : Quantum.State N W →ₗ[ℂ] Quantum.State N W := (alg.step (t + 1)).toLinearMap
    have hlin : ∀ ψ : Quantum.State N W,
        (L ψ).ofLp p = ∑ q, (L (EuclideanSpace.single q 1)).ofLp p * ψ.ofLp q := fun ψ => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N × Bool × W) ℂ).sum_repr ψ]
      simp [map_sum, map_smul, mul_comm]
    have h : (fun x => (alg.survState x (t + 1)).ofLp p) = ∑ q, fun x =>
        (L (EuclideanSpace.single q 1)).ofLp p *
          ((if q.2.1 && x q.1 then (-1 : ℂ) else 1) *
            (if q ∈ alg.acc t ∨ q ∈ alg.rej t then (0 : ℂ) else (alg.survState x t).ofLp q)) := by
      funext x
      change (L (Quantum.phaseOracle x
        (contProj (alg.acc t) (alg.rej t) (alg.survState x t)))).ofLp p = _
      rw [hlin]
      simp only [Finset.sum_apply, Quantum.phaseOracle_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [contProj_apply]
    rw [h]
    refine BitString.sum_mem_lowDegree _ fun q _ => ?_
    obtain ⟨i, b, w⟩ := q
    have hfac : (fun x : Fin N → Bool => (if b && x i then (-1 : ℂ) else 1)) ∈
        BitString.lowDegree ℂ (Fin N) 1 := by
      cases b
      · simpa using BitString.const_mem_lowDegree (R := ℂ) (ι := Fin N) 1 1
      · convert Submodule.sub_mem _ (BitString.one_mem_lowDegree (R := ℂ) (ι := Fin N) 1)
          (Submodule.smul_mem _ (2 : ℂ) (BitString.bitVal_mem_lowDegree (R := ℂ) i)) using 1
        funext x
        cases hx : x i <;> norm_num [BitString.bitVal, hx]
    have hprev : (fun x => if (i, b, w) ∈ alg.acc t ∨ (i, b, w) ∈ alg.rej t then (0 : ℂ)
        else (alg.survState x t).ofLp (i, b, w)) ∈ BitString.lowDegree ℂ (Fin N) t := by
      by_cases hmem : (i, b, w) ∈ alg.acc t ∨ (i, b, w) ∈ alg.rej t
      · simp only [hmem, ↓reduceIte]
        exact BitString.const_mem_lowDegree t 0
      · simp only [hmem, ↓reduceIte]
        exact ih (i, b, w)
    have hmul := Submodule.smul_mem _ ((L (EuclideanSpace.single (i, b, w) 1)).ofLp p)
      (BitString.mul_mem_lowDegree hfac hprev)
    rw [Nat.add_comm 1 t] at hmul
    exact hmul

/-- **Adaptive Las Vegas quantum lower bound for `g ∘ h`** (`main.tex:316, 362`): any zero-error
Las Vegas quantum algorithm with intermediate measurements cannot halt on any `1`-input of `g ∘ h`
at any step `t ≤ m / 2`; consequently, its truncated expected query count up to any horizon `K` is
at least `(m / 2 + 1)` times its halting probability up to `K`. -/
theorem lasVegas_quantum_composed_lower_bound {m : ℕ} {W : Type*} [Fintype W]
    (hm : 2 ≤ m) (heven : Even m)
    (alg : LasVegasQuantumAlg (m * (2 * m)) W)
    (hno_false_acc : ∀ t x, IsComposedZero m x → alg.accProb x t = 0)
    (hno_false_rej : ∀ t x, IsComposedOne m x → alg.rejProb x t = 0)
    {x : Fin (m * (2 * m)) → Bool} (hx : IsComposedOne m x) :
    (∀ t ≤ m / 2, alg.accProb x t + alg.rejProb x t = 0) ∧
    ∀ K : ℕ, ((m : ℝ) / 2 + 1) * (∑ t ∈ Finset.range K, (alg.accProb x t + alg.rejProb x t)) ≤
      ∑ t ∈ Finset.range K, (t : ℝ) * (alg.accProb x t + alg.rejProb x t) := by
  have hcast_half : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := heven
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    push_cast
    ring
  have hvan : ∀ t ≤ m / 2, alg.accProb x t + alg.rejProb x t = 0 := fun t ht => by
    have hacc0 : alg.accProb x t = 0 := by
      rw [LasVegasQuantumAlg.accProb, Quantum.measureProb]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp0 : (alg.survState x t).ofLp p = 0 := by
        refine lowDegree_vanish_composedOne_of_composedZero hm heven ht
          (survState_amplitude_mem_lowDegree alg t p) (fun y hy => ?_) x hx
        have hsum := hno_false_acc t y hy
        rw [LasVegasQuantumAlg.accProb, Quantum.measureProb] at hsum
        have hsq0 : ‖(alg.survState y t).ofLp p‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg _)).mp hsum p hp
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      simp [hp0]
    rw [hacc0, hno_false_rej t x hx, add_zero]
  refine ⟨hvan, fun K => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases ht : t ≤ m / 2
  · rw [hvan t ht, mul_zero, mul_zero]
  · have hnat : m / 2 + 1 ≤ t := by omega
    have hge : ((m : ℝ) / 2 + 1) ≤ (t : ℝ) := by
      have hreal : ((m / 2 + 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hreal
      linarith
    have hnn : 0 ≤ alg.accProb x t + alg.rejProb x t :=
      add_nonneg (Quantum.measureProb_nonneg _ _) (Quantum.measureProb_nonneg _ _)
    exact mul_le_mul_of_nonneg_right hge hnn

/-! ### Concrete `m = 4` early-stopping non-cancellation example (`main.tex:366-385`) -/

/-- The explicit `m = 4` balanced input to `g ∘ h` from the table in `main.tex:369-372`, with block
weights `(0, 3), (4, 0), (0, 2), (3, 0)`. -/
def earlyStopExample : Fin (4 * (2 * 4)) → Bool := fun idx =>
  let p := composedEquiv 4 idx
  match p.1.val, p.2.1.val with
  | 0, 1 => decide (p.2.2.val < 3)
  | 1, 0 => true
  | 2, 1 => decide (p.2.2.val < 2)
  | 3, 0 => decide (p.2.2.val < 3)
  | _, _ => false

/-- The `m = 4` example satisfies the balanced promise `IsComposedZero 4` (`main.tex:374`). -/
theorem earlyStopExample_isComposedZero : IsComposedZero 4 earlyStopExample := by
  have hblk : ∀ (i : Fin 4) (s : Fin 2) (j : Fin 4),
      composedBlock earlyStopExample i (s, j) =
        match i.val, s.val with
        | 0, 1 => decide (j.val < 3)
        | 1, 0 => true
        | 2, 1 => decide (j.val < 2)
        | 3, 0 => decide (j.val < 3)
        | _, _ => false := fun i s j => by
    simp [composedBlock, earlyStopExample]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · left; refine isInnerOne_iff.mpr ⟨fun j => by simp [hblk], ?_⟩
      change 2 ≤ (Finset.univ.filter fun j : Fin 4 => decide (j.val < 3) = true).card
      decide
    · right; refine isInnerZero_iff.mpr ⟨fun j => by simp [hblk], ?_⟩
      change 2 ≤ (Finset.univ.filter fun j : Fin 4 => true = true).card
      decide
    · left; refine isInnerOne_iff.mpr ⟨fun j => by simp [hblk], ?_⟩
      change 2 ≤ (Finset.univ.filter fun j : Fin 4 => decide (j.val < 2) = true).card
      decide
    · right; refine isInnerZero_iff.mpr ⟨fun j => by simp [hblk], ?_⟩
      change 2 ≤ (Finset.univ.filter fun j : Fin 4 => decide (j.val < 3) = true).card
      decide
  · have hset : (Finset.univ.filter fun i : Fin 4 =>
        (∀ j : Fin 4, composedBlock earlyStopExample i (0, j) = false) ∧
          4 / 2 ≤ BitString.weight (fun j => composedBlock earlyStopExample i (1, j))) =
        {0, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases i
      · simp only [hblk, BitString.weight]; decide
      · simp [hblk]
      · simp only [hblk, BitString.weight]; decide
      · simp only [hblk]
        constructor
        · rintro ⟨h0, _⟩
          have := h0 0
          simp at this
        · intro h
          rcases h with h | h <;> exact absurd h (by decide)
    rw [hset]
    decide

/-- **Early-stopping non-cancellation (`main.tex:382-385`)**: after one step of the subroutine for
`h`, the four branches exit with probabilities `3/4, 1, 1/2, 3/4` and signs `-1, +1, -1, +1`, so
the accepting amplitude `(1 / 4) * (-√(3/4) + 1 - √(1/2) + √(3/4)) = (1 - √(1/2)) / 4` is strictly
positive, whereas full completion yields `(-1 + 1 - 1 + 1) / 4 = 0`. -/
theorem earlyStop_nonCancellation :
    (0 : ℝ) < (-(Real.sqrt (3 / 4)) + 1 - Real.sqrt (1 / 2) + Real.sqrt (3 / 4)) / 4 ∧
    ((-1 : ℝ) + 1 - 1 + 1) / 4 = 0 := by
  refine ⟨?_, by norm_num⟩
  have hlt : Real.sqrt (1 / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  linarith

/-! ### Non-degenerate joint witnesses for `IsComposedOne` and `LasVegasQuantumAlg` -/

/-- Non-degenerate witness inhabiting `IsComposedOne m` for every `m`: all-`true` on every left
half and all-`false` on every right half. -/
theorem composedOne_nonempty (m : ℕ) : ∃ x : Fin (m * (2 * m)) → Bool, IsComposedOne m x := by
  refine ⟨fun idx => decide ((composedEquiv m idx).2.1 = 0), fun i => ?_⟩
  refine isInnerZero_iff.mpr ⟨fun j => ?_, ?_⟩
  · simp [composedBlock]
  · have hwt : BitString.weight (fun j : Fin m =>
        composedBlock (fun idx => decide ((composedEquiv m idx).2.1 = 0)) i (0, j)) = m := by
      simp [composedBlock, BitString.weight]
    rw [hwt]
    exact Nat.div_le_self m 2

/-- Non-degenerate witness inhabiting `LasVegasQuantumAlg` via the exact 1-query Deutsch–Jozsa
QFT algorithm on every even `m ≥ 2`. -/
theorem lasVegasQuantumAlg_deutschJozsa_witness {m : ℕ} (hm : 0 < m) (heven : Even m) :
    ∃ alg : LasVegasQuantumAlg m Unit,
      alg.accProb (fun _ => false) 1 = 1 ∧
      ∀ x : Fin m → Bool, BitString.weight x = m / 2 → alg.accProb x 1 = 0 := by
  let alg : LasVegasQuantumAlg m Unit :=
    { init := deutschJozsaQFTInit m hm
      norm_init := (deutschJozsaQFT_exact hm heven).1
      step := deutschJozsaQFT m hm
      acc := fun t => if t = 1 then Finset.univ.filter (fun p => p.1 = ⟨0, hm⟩) else ∅
      rej := fun t => if t = 1 then Finset.univ.filter (fun p => p.1 ≠ ⟨0, hm⟩) else ∅
      disjoint_acc_rej := fun t => by
        split_ifs
        · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        · exact Finset.disjoint_empty_left _ }
  have hsurv : ∀ x : Fin m → Bool,
      alg.survState x 1 = Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 1 := by
    intro x
    have hcont : contProj (alg.acc 0) (alg.rej 0) (alg.survState x 0) = alg.survState x 0 := by
      ext p
      have h0 : alg.acc 0 = ∅ ∧ alg.rej 0 = ∅ := ⟨by simp [alg], by simp [alg]⟩
      rw [contProj_apply]
      simp [h0.1, h0.2]
    change alg.step 1 (Quantum.phaseOracle x
      (contProj (alg.acc 0) (alg.rej 0) (alg.survState x 0))) = _
    rw [hcont]
    rfl
  have hacc_eq : ∀ x : Fin m → Bool,
      alg.accProb x 1 =
        Quantum.regProb (Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 1)
          ⟨0, hm⟩ := fun x => by
    rw [LasVegasQuantumAlg.accProb, hsurv x, Quantum.regProb]
    have hacc1 : alg.acc 1 = Finset.univ.filter (fun p : Fin m × Bool × Unit => p.1 = ⟨0, hm⟩) := by
      simp [alg]
    rw [hacc1]
  refine ⟨alg, ?_, fun x hx => ?_⟩
  · rw [hacc_eq]
    exact (deutschJozsaQFT_exact hm heven).2.1 (fun _ => false) (by simp [BitString.weight])
  · rw [hacc_eq]
    exact (deutschJozsaQFT_exact hm heven).2.2 x hx

end Papers.arxiv_2502_09240
