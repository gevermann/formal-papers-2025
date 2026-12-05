module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.MPSContract
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Quasipolynomial Classical MPS Character Algorithm (`lemma:MNrule`)

This module proves that the lossless integer MPS contraction of `MPSContract` recovers
`TauCeti.spechtChar lam g` exactly and packages it into the quasipolynomial-time (`n^{O(log n)}`)
multi-tape Turing-machine algorithm `mpsCharAlgo` of Lemma 5 (`lemma:MNrule`, `main.tex:1025-1059`)
of Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`).

## Main definitions

* `psiMPSInt`: explicit integer-valued MPS whose entries are given by `psiMPSEntryInt`.
* `cycleThreshold`: cycle-count threshold `302 * (⌊log₂ n⌋ + 1)`.
* `mpsPadExp`: polynomial-time computable padding exponent
  `302 * (⌊log₂ n⌋ + 1) * (⌊log₂(n + 2)⌋ + 1)`.
* `mpsCharPadded`, `mpsCharAlgo`: padded polynomial-time and unpadded quasipolynomial-time
  character algorithms.

## Main results

* `mpsContractList_eq_spechtChar`: exact contraction recovers `TauCeti.spechtChar lam g`.
* `mpsCharAlgo_eq_spechtChar`: `mpsCharAlgo` computes `TauCeti.spechtChar lam g` exactly whenever
  `numCycles g ≤ cycleThreshold n`.
* `computableInPolyTime_mpsCharPadded`: `mpsCharPadded` runs in polynomial time in its padded
  input size.
* `mpsCharAlgo_computableInO_quasipoly`: `mpsCharAlgo` runs in quasipolynomial time and space
  `n^{O(log n)}` via `ComputableInPolyTime.exists_computableInO_pad`.
-/

public section

namespace Papers.arxiv_2501_12579

open Turing.MultiTapeTM
open scoped BigOperators Kronecker
open Matrix

/-! ### Part 1: Algebraic exactness of `psiMPSInt` and `mpsContractList` -/

/-- Explicit integer-valued MPS `psiMPSInt L ν x₀ pad` constructed from `psiMPSEntryInt` and
standard boundary vectors `e_0` and `e_{D-1}`. -/
def psiMPSInt (L : ℕ) (ν : List ℕ) (x₀ : Fin L → Bool) (pad : ℕ) :
    MPS L (listBondDim (· + 2) ν) where
  tensor := fun s y =>
    Matrix.of fun a b => (psiMPSEntryInt (x₀ s) (suffixBondDims pad ν).2 y a.val b.val : ℂ)
  leftVec := fun a => if a.val = 0 then 1 else 0
  rightVec := fun b => if b.val = listBondDim (· + 2) ν - 1 then 1 else 0

private theorem list_prod_sum_kronecker_int {α : Type*} {D₁ D₂ : ℕ}
    (f : α → Bool → Matrix (Fin D₁) (Fin D₁) ℂ)
    (g : α → Bool → Matrix (Fin D₂) (Fin D₂) ℂ) (l : List α) :
    (l.map fun a => ∑ b : Bool, f a b ⊗ₖ g a b).prod =
      ∑ bs : Fin l.length → Bool,
        ((List.ofFn fun i : Fin l.length => f (l.get i) (bs i)).prod) ⊗ₖ
        ((List.ofFn fun i : Fin l.length => g (l.get i) (bs i)).prod) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul]
    symm
    dsimp only [List.length_cons]
    rw [← (Fin.consEquiv (fun _ : Fin (tl.length + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun bs _ => ?_
    simp [List.ofFn_succ]

private theorem kronecker_mps_amp {L D₁ D₂ : ℕ} (M : MPO L D₁) (Ψ : MPS L D₂)
    (Φ : MPS L (D₁ * D₂))
    (htensor : ∀ s y, Φ.tensor s y =
      (∑ x : Bool, M.siteMatrix s y x ⊗ₖ Ψ.tensor s x).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm)
    (hL : ∀ p, Φ.leftVec p =
      M.leftVec (finProdFinEquiv.symm p).1 * Ψ.leftVec (finProdFinEquiv.symm p).2)
    (hR : ∀ p, Φ.rightVec p =
      M.rightVec (finProdFinEquiv.symm p).1 * Ψ.rightVec (finProdFinEquiv.symm p).2)
    (y : Fin L → Bool) :
    Φ.amp y = (M.toMatrix *ᵥ Ψ.amp) y := by
  have hsub :
      (List.ofFn fun s : Fin L => Φ.tensor s (y s)).prod =
        ((List.ofFn fun s : Fin L =>
          ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
    have haux : ∀ (l : List (Fin L)),
        (l.map fun s => Φ.tensor s (y s)).prod =
          ((l.map fun s => ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      intro l
      induction l with
      | nil => exact (Matrix.submatrix_one_equiv finProdFinEquiv.symm).symm
      | cons s tl ih =>
        rw [List.map_cons, List.prod_cons, htensor, ih, List.map_cons, List.prod_cons,
          ← Matrix.submatrix_mul_equiv
            (∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x)
            (tl.map fun s => ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod
            finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm]
    simpa [List.ofFn_eq_map] using haux (List.finRange L)
  have hlist :
      (List.ofFn fun s : Fin L => ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod =
        ∑ x : Fin L → Bool,
          (List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod ⊗ₖ
          (List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod := by
    rw [List.ofFn_eq_map, list_prod_sum_kronecker_int]
    let e : (Fin (List.finRange L).length → Bool) ≃ (Fin L → Bool) :=
      Equiv.arrowCongr (finCongr List.length_finRange) (Equiv.refl Bool)
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    · congr 1; ext s; simp [e]
    · congr 1; ext s; simp [e]
  have hbilin :
      ∀ (P : Matrix (Fin D₁) (Fin D₁) ℂ) (Q : Matrix (Fin D₂) (Fin D₂) ℂ),
        dotProduct Φ.leftVec
            (((P ⊗ₖ Q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ Φ.rightVec) =
          dotProduct M.leftVec (P *ᵥ M.rightVec) * dotProduct Ψ.leftVec (Q *ᵥ Ψ.rightVec) := by
    intro P Q
    simp only [dotProduct, mulVec, hL, hR, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp_rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [mul_mul_mul_comm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    ring
  rw [MPS.amp_eq_dotProduct, hsub, hlist]
  have hsub_sum :
      (∑ x : Fin L → Bool,
          (List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod ⊗ₖ
          (List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm =
      ∑ x : Fin L → Bool,
        ((List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod ⊗ₖ
          (List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext i j; simp
  rw [hsub_sum, Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [hbilin]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MPO.toMatrix_entry, MPS.amp_eq_dotProduct]

theorem psiMPSInt_amp (L : ℕ) (ν : List ℕ) (hν : ∀ ℓ ∈ ν, 0 < ℓ) (x₀ : Fin L → Bool)
    (pad : ℕ) (hle : listBondDim (· + 2) ν ≤ pad) (y : Fin L → Bool) :
    (psiMPSInt L ν x₀ pad).amp y =
      (finCurrentOpProd L ν *ᵥ (Cslib.Quantum.ket x₀).ofLp) y := by
  induction ν generalizing y with
  | nil =>
    rw [finCurrentOpProd_nil, Matrix.one_mulVec, Cslib.Quantum.ket_apply, MPS.amp_eq_dotProduct]
    have haux : ∀ (l : List (Fin L)),
        (l.map fun s => (psiMPSInt L [] x₀ pad).tensor s (y s)).prod =
          Matrix.of fun (_ _ : Fin 1) => if ∀ s ∈ l, y s = x₀ s then (1 : ℂ) else 0 := by
      intro l
      induction l with
      | nil =>
        rw [List.map_nil, List.prod_nil]
        ext a b
        have hab : a = b := Fin.ext (by
          have ha : a.val < 1 := a.isLt; have hb : b.val < 1 := b.isLt; omega)
        subst hab
        rw [Matrix.one_apply_eq]
        change (1 : ℂ) = if ∀ s ∈ ([] : List (Fin L)), y s = x₀ s then 1 else 0
        simp
      | cons s tl ih =>
        rw [List.map_cons, List.prod_cons, ih]
        ext a b; fin_cases a; fin_cases b
        change (((Matrix.of fun (_ _ : Fin 1) =>
            (psiMPSEntryInt (x₀ s) (suffixBondDims pad []).2 (y s) 0 0 : ℂ)) *
          Matrix.of fun (_ _ : Fin 1) => if ∀ s ∈ tl, y s = x₀ s then (1 : ℂ) else 0) 0 0) =
          (if ∀ t ∈ s :: tl, y t = x₀ t then (1 : ℂ) else 0)
        rw [Matrix.mul_apply, Fin.sum_univ_one, suffixBondDims_nil, psiMPSEntryInt_nil]
        simp only [Matrix.of_apply, List.mem_cons, forall_eq_or_imp]
        by_cases hs : y s = x₀ s <;> by_cases htl : ∀ t ∈ tl, y t = x₀ t <;> simp [hs, htl]
    have hprod :
        (List.ofFn fun s : Fin L => (psiMPSInt L [] x₀ pad).tensor s (y s)).prod =
          Matrix.of fun (_ _ : Fin 1) => if y = x₀ then (1 : ℂ) else 0 := by
      rw [List.ofFn_eq_map, haux (List.finRange L)]
      ext a b
      simp only [Matrix.of_apply, List.mem_finRange, forall_const, funext_iff]
    rw [hprod]
    change dotProduct (fun a : Fin 1 => if a.val = 0 then (1 : ℂ) else 0)
      ((Matrix.of fun (_ _ : Fin 1) => if y = x₀ then (1 : ℂ) else 0) *ᵥ
        fun b : Fin 1 => if b.val = 0 then (1 : ℂ) else 0) = _
    simp [dotProduct, mulVec]
  | cons ℓ tl ih =>
    have hℓ : 0 < ℓ := hν ℓ List.mem_cons_self
    have htl_pos : ∀ r ∈ tl, 0 < r := fun r hr => hν r (List.mem_cons_of_mem ℓ hr)
    have htl_le : listBondDim (· + 2) tl ≤ pad := by
      have h1 : listBondDim (· + 2) tl ≤ (ℓ + 2) * listBondDim (· + 2) tl :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [listBondDim_cons] at hle
      exact h1.trans hle
    have hDtl_eq : (suffixBondDims pad tl).1 = listBondDim (· + 2) tl :=
      suffixBondDims_fst_eq pad tl htl_le
    set Dtl := listBondDim (· + 2) tl
    have hDtl_pos : 0 < Dtl := listBondDim_add_two_pos tl
    have hamp : (psiMPSInt L (ℓ :: tl) x₀ pad).amp y =
        ((currentMPO L ℓ).toMatrix *ᵥ (psiMPSInt L tl x₀ pad).amp) y :=
      kronecker_mps_amp (currentMPO L ℓ) (psiMPSInt L tl x₀ pad)
        (psiMPSInt L (ℓ :: tl) x₀ pad)
        (fun s b => by
          ext a c
          change (psiMPSEntryInt (x₀ s) (suffixBondDims pad (ℓ :: tl)).2 b a.val c.val : ℂ) =
            ∑ x : Bool,
              (currentMPO L ℓ).siteMatrix s b x (finProdFinEquiv.symm a).1
                (finProdFinEquiv.symm c).1 *
              (psiMPSEntryInt (x₀ s) (suffixBondDims pad tl).2 x
                (finProdFinEquiv.symm a).2.val (finProdFinEquiv.symm c).2.val : ℂ)
          have hdiv_a : (finProdFinEquiv.symm a).1.val = a.val / Dtl := rfl
          have hmod_a : (finProdFinEquiv.symm a).2.val = a.val % Dtl := rfl
          have hdiv_c : (finProdFinEquiv.symm c).1.val = c.val / Dtl := rfl
          have hmod_c : (finProdFinEquiv.symm c).2.val = c.val % Dtl := rfl
          simp_rw [currentMPO_siteMatrix_eq_ite_mpoStep, hdiv_a, hdiv_c, hmod_a, hmod_c]
          rw [Finset.sum_eq_single (mpoStepBit ℓ (a.val / Dtl) (c.val / Dtl) b)]
          · rw [ite_eq_left rfl, suffixBondDims_cons]
            dsimp only
            rw [hDtl_eq, psiMPSEntryInt_cons, Int.cast_mul]
          · intro x _ hne
            rw [ite_eq_right hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h)
        (fun p => by
          change (if p.val = 0 then (1 : ℂ) else 0) =
            (currentMPO L ℓ).leftVec (finProdFinEquiv.symm p).1 *
              (if (finProdFinEquiv.symm p).2.val = 0 then 1 else 0)
          rw [currentMPO_leftVec_apply]
          have hdiv : (finProdFinEquiv.symm p).1.val = p.val / Dtl := rfl
          have hmod : (finProdFinEquiv.symm p).2.val = p.val % Dtl := rfl
          rw [hdiv, hmod]
          have hiff : (p.val / Dtl = 0 ∧ p.val % Dtl = 0) ↔ p.val = 0 := by
            have hdm := Nat.div_add_mod p.val Dtl
            constructor
            · rintro ⟨h1, h2⟩; rw [h1, h2] at hdm; omega
            · intro h0; simp [h0]
          by_cases h : p.val = 0
          · rcases hiff.mpr h with ⟨h1, h2⟩
            rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
          · rw [ite_eq_right h]
            by_cases h1 : p.val / Dtl = 0
            · have h2 : p.val % Dtl ≠ 0 := fun h2 => h (hiff.mp ⟨h1, h2⟩)
              rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul])
        (fun p => by
          change (if p.val = (ℓ + 2) * Dtl - 1 then (1 : ℂ) else 0) =
            (currentMPO L ℓ).rightVec (finProdFinEquiv.symm p).1 *
              (if (finProdFinEquiv.symm p).2.val = Dtl - 1 then 1 else 0)
          rw [currentMPO_rightVec_apply]
          have hdiv : (finProdFinEquiv.symm p).1.val = p.val / Dtl := rfl
          have hmod : (finProdFinEquiv.symm p).2.val = p.val % Dtl := rfl
          rw [hdiv, hmod]
          have hlt1 : p.val / Dtl < ℓ + 2 := (finProdFinEquiv.symm p).1.isLt
          have hlt2 : p.val % Dtl < Dtl := Nat.mod_lt p.val hDtl_pos
          have hdm := Nat.div_add_mod p.val Dtl
          have hiff : (p.val / Dtl = ℓ + 1 ∧ p.val % Dtl = Dtl - 1) ↔
              p.val = (ℓ + 2) * Dtl - 1 := by
            constructor
            · rintro ⟨h1, h2⟩
              rw [h1, h2] at hdm
              have hmul : Dtl * (ℓ + 1) + (Dtl - 1) = (ℓ + 2) * Dtl - 1 := by
                have : (ℓ + 2) * Dtl = Dtl * (ℓ + 1) + Dtl := by ring
                omega
              omega
            · intro hEq
              have hq : p.val / Dtl = ℓ + 1 := by
                by_contra hne
                have hq_le : p.val / Dtl ≤ ℓ := by omega
                have : Dtl * (p.val / Dtl) ≤ Dtl * ℓ := Nat.mul_le_mul_left Dtl hq_le
                have : (ℓ + 2) * Dtl = Dtl * ℓ + Dtl + Dtl := by ring
                omega
              rw [hq] at hdm
              have : (ℓ + 2) * Dtl = Dtl * (ℓ + 1) + Dtl := by ring
              exact ⟨hq, by omega⟩
          by_cases h : p.val = (ℓ + 2) * Dtl - 1
          · rcases hiff.mpr h with ⟨h1, h2⟩
            rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
          · rw [ite_eq_right h]
            by_cases h1 : p.val / Dtl = ℓ + 1
            · have h2 : p.val % Dtl ≠ Dtl - 1 := fun h2 => h (hiff.mp ⟨h1, h2⟩)
              rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul])
        y
    rw [hamp, currentMPO_toMatrix_eq_finCurrentOp L hℓ, finCurrentOpProd_cons,
      ← Matrix.mulVec_mulVec]
    congr 1
    funext z
    exact ih htl_pos htl_le z

private theorem finCurrentOpProd_betaBitString_of_multiset {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n)) {ν : List ℕ} (hν : (ν : Multiset ℕ) = g.partition.parts) :
    (finCurrentOpProd (2 * n) ν *ᵥ (Cslib.Quantum.ket (initBitString n)).ofLp)
      (betaBitString lam) = (TauCeti.spechtChar lam g : ℂ) := by
  have hν_pos : ∀ ℓ ∈ ν, 0 < ℓ := fun ℓ hℓ =>
    g.partition.parts_pos (hν ▸ Multiset.mem_coe.mpr hℓ)
  have hν_sum : ν.sum = n := by
    have h1 : (ν : Multiset ℕ).sum = n := by
      rw [hν]; simpa [Fintype.card_fin] using g.partition.parts_sum
    simpa using h1
  have hket (x : Fin (2 * n) → Bool) :
      (Cslib.Quantum.ket (initBitString n)).ofLp x = if x = initBitString n then 1 else 0 := by
    simp [Cslib.Quantum.ket_apply]
  rw [Matrix.mulVec, dotProduct]
  simp only [hket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hx : ∀ i : Fin (2 * n), initBitString n i = true → i.val + ν.sum < 2 * n := by
    intro i hi
    rw [initBitString_eq_true_iff] at hi
    omega
  rw [finCurrentOpProd_entry_eq_fockInner hν_pos hx,
    bitStringSupport_betaBitString, bitStringSupport_initBitString]
  have hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ n := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    have hcard : lam.parts.card ≤ lam.parts.sum := by
      simpa using Multiset.card_nsmul_le_sum (fun a ha => lam.parts_pos ha)
    have hsum := lam.parts_sum
    omega
  rw [← fockInner_currentOpProd_eq_spechtChar hcol g]
  rw [fockInner_ket_left, fockInner_ket_left]
  let ψ₁ := currentOpProd ν (fockKet (tauSupport n))
  let ψ₂ := currentOpProd (cycleLengths g) (fockKet (tauSupport n))
  have htau_card : (tauSupport n).card = n := tauSupport_card n
  have htau_nn : ∀ k ∈ tauSupport n, 0 ≤ k := fun k hk => (mem_tauSupport_iff n k).mp hk |>.1
  have hsupp_gen : ∀ (l : List ℕ), (∀ ℓ ∈ l, 0 < ℓ) →
      ∀ S ∈ (currentOpProd l (fockKet (tauSupport n))).support, S.card = n ∧ ∀ k ∈ S, 0 ≤ k := by
    have hstep : ∀ {ℓ : ℕ}, 0 < ℓ → ∀ {φ : FockSpace},
        (∀ S ∈ φ.support, S.card = n ∧ ∀ k ∈ S, 0 ≤ k) →
        ∀ T ∈ (currentOp ℓ φ).support, T.card = n ∧ ∀ k ∈ T, 0 ≤ k := by
      intro ℓ hℓ φ hφ T hT
      rw [fock_eq_sum_ket φ, map_sum] at hT
      obtain ⟨S, hS, hST⟩ := exists_mem_support_sum_fock hT
      rw [map_smul, currentOp_ket, Finset.smul_sum] at hST
      obtain ⟨k, _, hTk⟩ := exists_mem_support_sum_fock hST
      rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))] at hTk
      split_ifs at hTk with hcond
      · rw [smul_smul] at hTk
        have hTeq : T = insert (k + (ℓ : ℤ)) (S.erase k) := mem_support_smul_fockKet_eq hTk
        subst hTeq
        obtain ⟨hc, hnn⟩ := hφ S hS
        have hk' : k + (ℓ : ℤ) ∉ S.erase k := fun h => hcond.2 (Finset.mem_of_mem_erase h)
        refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hcond.1, hc]
          exact Nat.sub_add_cancel (hc ▸ Finset.card_pos.mpr ⟨k, hcond.1⟩)
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · have := hnn k hcond.1; omega
          · exact hnn z (Finset.mem_of_mem_erase hz')
      · simp at hTk
    intro l
    induction l with
    | nil =>
      intro _ S hS
      rw [currentOpProd_nil, LinearMap.id_apply] at hS
      rw [mem_support_fockKet_eq hS]
      exact ⟨htau_card, htau_nn⟩
    | cons ℓ tl ih =>
      intro hl S hS
      rw [currentOpProd_cons, LinearMap.comp_apply] at hS
      exact hstep (hl ℓ List.mem_cons_self)
        (ih fun r hr => hl r (List.mem_cons_of_mem ℓ hr)) S hS
  have hfock_eq : fockToSlater n ψ₁ = fockToSlater n ψ₂ := by
    rw [fockToSlater_currentOpProd hν_pos htau_card htau_nn,
      fockToSlater_currentOpProd (fun _ hℓ => cycleLengths_pos g hℓ) htau_card htau_nn]
    congr 1
    have h1 : (ν.map (MvPolynomial.psum (Fin n) ℂ)).prod =
        (g.partition.parts.map (MvPolynomial.psum (Fin n) ℂ)).prod := by
      rw [← hν, Multiset.map_coe, Multiset.prod_coe]
    rw [h1, map_cycleLengths_prod]
  have hinner_eq : ∀ (ψ : FockSpace),
      (∀ S ∈ ψ.support, S.card = n ∧ ∀ k ∈ S, 0 ≤ k) →
      torusInner (slaterDet (betaVec n lam)) (fockToSlater n ψ) =
        ψ (betaSupport n lam) * (n.factorial : ℂ) := by
    intro ψ hsupp
    conv_lhs => rw [fock_eq_sum_ket ψ]
    rw [map_sum, torusInner_sum_right]
    by_cases hmem : betaSupport n lam ∈ ψ.support
    · rw [Finset.sum_eq_single (betaSupport n lam)]
      · rw [map_smul, fockToSlater_ket, ite_eq_left (hsupp _ hmem), torusInner_smul_right,
          descEnum_betaSupport, torusInner_slaterDet (strictAnti_betaVec n lam)
            (strictAnti_betaVec n lam), ite_eq_left rfl]
      · intro S hS hSne
        rw [map_smul, fockToSlater_ket, ite_eq_left (hsupp S hS), torusInner_smul_right,
          torusInner_slaterDet (strictAnti_betaVec n lam)
            (descEnum_strictAnti (hsupp S hS).1 (hsupp S hS).2)]
        have hneq : betaVec n lam ≠ descEnum n S := by
          intro h
          have h1 := image_descEnum (hsupp S hS).1 (hsupp S hS).2
          have h2 : betaSupport n lam = S := by
            rw [← h1, ← h, betaSupport_eq_image]
            congr 1; ext j; exact congrArg (fun a : ℕ => (a : ℤ)) (betaVec_apply n lam j).symm
          exact hSne h2.symm
        rw [ite_eq_right hneq, mul_zero]
      · intro h; exact absurd hmem h
    · have hzero_psi : ψ (betaSupport n lam) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hzero_psi, zero_mul]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSne : S ≠ betaSupport n lam := fun h => hmem (h ▸ hS)
      rw [map_smul, fockToSlater_ket, ite_eq_left (hsupp S hS), torusInner_smul_right,
        torusInner_slaterDet (strictAnti_betaVec n lam)
          (descEnum_strictAnti (hsupp S hS).1 (hsupp S hS).2)]
      have hneq : betaVec n lam ≠ descEnum n S := by
        intro h
        have h1 := image_descEnum (hsupp S hS).1 (hsupp S hS).2
        have h2 : betaSupport n lam = S := by
          rw [← h1, ← h, betaSupport_eq_image]
          congr 1; ext j; exact congrArg (fun a : ℕ => (a : ℤ)) (betaVec_apply n lam j).symm
        exact hSne h2.symm
      rw [ite_eq_right hneq, mul_zero]
  have h1 := hinner_eq ψ₁ (hsupp_gen ν hν_pos)
  have h2 := hinner_eq ψ₂ (hsupp_gen (cycleLengths g) (fun _ hℓ => cycleLengths_pos g hℓ))
  have hmul_eq : ψ₁ (betaSupport n lam) * (n.factorial : ℂ) =
      ψ₂ (betaSupport n lam) * (n.factorial : ℂ) := by
    rw [← h1, hfock_eq, h2]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  exact mul_right_cancel₀ hfac hmul_eq

private theorem mpsPrefix_of_foldl {n pad : ℕ} (lam : n.Partition) (ν : List ℕ)
    (k : ℕ) (hk : k ≤ 2 * n) :
    ((List.range k).foldl
        (mpsSiteStep n (listBondDim (· + 2) ν) (suffixBondDims pad ν).2
          (betaBitsList n (partList lam)))
        (1 :: List.replicate (listBondDim (· + 2) ν - 1) 0)).length =
      listBondDim (· + 2) ν ∧
      ∀ b : Fin (listBondDim (· + 2) ν),
        (((List.range k).foldl
            (mpsSiteStep n (listBondDim (· + 2) ν) (suffixBondDims pad ν).2
              (betaBitsList n (partList lam)))
            (1 :: List.replicate (listBondDim (· + 2) ν - 1) 0)).getD b.val 0 : ℂ) =
          (((List.finRange k).map fun s =>
              (psiMPSInt (2 * n) ν (initBitString n) pad).tensor
                ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
                (betaBitString lam ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩)).prod)
            ⟨0, listBondDim_add_two_pos _⟩ b := by
  let D := listBondDim (· + 2) ν
  let pairs := (suffixBondDims pad ν).2
  let betaBits := betaBitsList n (partList lam)
  let initVec : List ℤ := 1 :: List.replicate (D - 1) 0
  have hD_pos : 0 < D := listBondDim_add_two_pos ν
  induction k with
  | zero =>
    refine ⟨by simp only [List.range_zero, List.foldl_nil, List.length_cons,
      List.length_replicate]; omega, fun b => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.finRange_zero, List.map_nil, List.prod_nil,
      Matrix.one_apply]
    by_cases hb0 : b.val = 0
    · have hbeq : (⟨0, hD_pos⟩ : Fin D) = b := Fin.ext hb0.symm
      rw [ite_eq_left hbeq, hb0]
      simp
    · have hbne : (⟨0, hD_pos⟩ : Fin D) ≠ b := fun h => hb0 (congrArg Fin.val h).symm
      rw [ite_eq_right hbne]
      have hget : initVec.getD b.val 0 = 0 := by
        cases hbv : b.val with
        | zero => omega
        | succ m =>
          simp only [initVec, List.getD_cons_succ]
          by_cases hm : m < D - 1
          · rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_replicate]
          · rw [List.getD_eq_default _ _ (by simp; omega)]
      rw [hget]
      simp
  | succ k ih =>
    obtain ⟨hlen_k, hval_k⟩ := ih (Nat.le_of_succ_le hk)
    let vec_k := (List.range k).foldl (mpsSiteStep n D pairs betaBits) initVec
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨mpsSiteStep_length n D pairs betaBits vec_k k, fun b => ?_⟩
    rw [mpsSiteStep_getD pairs betaBits vec_k k b.val b.isLt, Int.cast_list_sum, List.map_map]
    have hsum_fin :
        ((List.range D).map (Int.cast ∘ fun a =>
          vec_k.getD a 0 *
            psiMPSEntryInt (decide (k < n)) pairs (betaBits.getD k false) a b.val)).sum =
        ∑ a : Fin D,
          (vec_k.getD a.val 0 : ℂ) *
            (psiMPSEntryInt (decide (k < n)) pairs (betaBits.getD k false) a.val b.val : ℂ) := by
      have hlist_eq :
          (List.range D).map (Int.cast ∘ fun a =>
              vec_k.getD a 0 *
                psiMPSEntryInt (decide (k < n)) pairs (betaBits.getD k false) a b.val) =
            List.ofFn (fun a : Fin D =>
              (vec_k.getD a.val 0 : ℂ) *
                (psiMPSEntryInt (decide (k < n)) pairs
                  (betaBits.getD k false) a.val b.val : ℂ)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp
      rw [hlist_eq, List.sum_ofFn]
    rw [hsum_fin]
    have hfinRange_succ :
        ((List.finRange (k + 1)).map fun s =>
            (psiMPSInt (2 * n) ν (initBitString n) pad).tensor
              ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
              (betaBitString lam ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩)) =
          ((List.finRange k).map fun s =>
              (psiMPSInt (2 * n) ν (initBitString n) pad).tensor
                ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_succ_le hk)⟩
                (betaBitString lam ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_succ_le hk)⟩)) ++
            [(psiMPSInt (2 * n) ν (initBitString n) pad).tensor ⟨k, hk⟩
              (betaBitString lam ⟨k, hk⟩)] := by
      have hfr : ∀ (m : ℕ) (f : Fin (m + 1) → Matrix (Fin D) (Fin D) ℂ),
          (List.finRange (m + 1)).map f =
            ((List.finRange m).map (f ∘ Fin.castSucc)) ++ [f (Fin.last m)] := by
        intro m
        induction m with
        | zero => intro f; rfl
        | succ r ihr =>
          intro f
          rw [List.finRange_succ, List.map_cons, List.map_map, ihr (f ∘ Fin.succ),
            List.finRange_succ, List.map_cons, List.cons_append]
          congr 1
          simp only [List.map_map, Function.comp_def, Fin.succ_last]
          rfl
      exact hfr k _
    rw [hfinRange_succ, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hval_k a]
    congr 1
    have hbeta : betaBits.getD k false = betaBitString lam ⟨k, hk⟩ :=
      betaBitsList_getD lam ⟨k, hk⟩
    have hinit : initBitString n ⟨k, hk⟩ = decide (k < n) :=
      Bool.eq_iff_iff.mpr (by rw [initBitString_eq_true_iff]; simp)
    rw [hbeta]
    simp [psiMPSInt, hinit, pairs]

theorem mpsContractList_eq_spechtChar {n pad : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n))
    {ν : List ℕ} (hν : (ν : Multiset ℕ) = g.partition.parts)
    (hle : listBondDim (· + 2) ν ≤ pad) :
    mpsContractList n (listBondDim (· + 2) ν) (suffixBondDims pad ν).2
        (betaBitsList n (partList lam)) =
      TauCeti.spechtChar lam g := by
  apply Int.cast_injective (α := ℂ)
  let D := listBondDim (· + 2) ν
  have hD_pos : 0 < D := listBondDim_add_two_pos ν
  have hpref := (mpsPrefix_of_foldl (pad := pad) lam ν (2 * n) le_rfl).2 ⟨D - 1, by omega⟩
  have hν_pos : ∀ ℓ ∈ ν, 0 < ℓ := fun ℓ hℓ =>
    g.partition.parts_pos (hν ▸ Multiset.mem_coe.mpr hℓ)
  rw [mpsContractList_eq_foldl, hpref, ← finCurrentOpProd_betaBitString_of_multiset lam g hν,
    ← psiMPSInt_amp (2 * n) ν hν_pos (initBitString n) pad hle (betaBitString lam),
    MPS.amp_eq_dotProduct]
  have hlist :
      (List.ofFn fun s : Fin (2 * n) =>
          (psiMPSInt (2 * n) ν (initBitString n) pad).tensor s (betaBitString lam s)) =
        ((List.finRange (2 * n)).map fun s =>
          (psiMPSInt (2 * n) ν (initBitString n) pad).tensor ⟨s.val, s.isLt⟩
            (betaBitString lam ⟨s.val, s.isLt⟩)) := by
    rw [List.ofFn_eq_map]
  rw [hlist, dotProduct]
  simp only [psiMPSInt]
  rw [Finset.sum_eq_single ⟨0, hD_pos⟩]
  · simp only [ite_true, one_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨D - 1, by omega⟩]
    · rw [ite_eq_left rfl, mul_one]
    · intro b _ hne
      have : b.val ≠ D - 1 := fun h => hne (Fin.ext h)
      rw [ite_eq_right this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ hne
    have : a.val ≠ 0 := fun h => hne (Fin.ext h)
    rw [ite_eq_right this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2: The quasipolynomial algorithm `mpsCharAlgo` and exactness -/

/-- Cycle-count threshold `302 * (⌊log₂ n⌋ + 1)` governing Lemma 5 (`lemma:MNrule`). -/
def cycleThreshold (n : ℕ) : ℕ :=
  302 * (Nat.log 2 n + 1)

theorem cycleThreshold_eq (n : ℕ) : cycleThreshold n = 302 * (Nat.log 2 n + 1) := by rfl

/-- Padding exponent `ν(a) = 302 * (⌊log₂ n⌋ + 1) * (⌊log₂(n + 2)⌋ + 1)` so `2 ^ ν(a)`
upper-bounds `(n + 2) ^ cycleThreshold n`. -/
def mpsPadExp (inp : List ℕ × List ℕ) : ℕ :=
  let n := inp.2.length
  cycleThreshold n * (Nat.log 2 (n + 2) + 1)

theorem pow_cycleThreshold_le_two_pow_mpsPadExp {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n)) :
    (n + 2) ^ cycleThreshold n ≤ 2 ^ mpsPadExp (partList lam, permList g) := by
  have hlen : (permList g).length = n := permList_length g
  dsimp only [mpsPadExp]
  rw [hlen, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2))) _

/-- Padded character algorithm taking `((lamParts, gList), pad)` with `pad` in unary; executes the
lossless integer MPS contraction whenever `c(g) ≤ cycleThreshold n` and bond dimension `≤ pad`. -/
def mpsCharPadded (inp : (List ℕ × List ℕ) × ℕ) : ℤ :=
  let lamParts := inp.1.1
  let gList := inp.1.2
  let pad := inp.2
  let n := gList.length
  let ν := permCycleLengthsDesc n gList
  if ν.length ≤ cycleThreshold n then
    let sd := suffixBondDims pad ν
    if sd.1 ≤ pad then
      mpsContractList n sd.1 sd.2 (betaBitsList n lamParts)
    else 0
  else 0

/-- The classical quasipolynomial-time character algorithm of Lemma 5 (`lemma:MNrule`): runs
`mpsCharPadded` with padding `2 ^ mpsPadExp inp`. -/
def mpsCharAlgo (inp : List ℕ × List ℕ) : ℤ :=
  mpsCharPadded (inp, 2 ^ mpsPadExp inp)

theorem mpsCharAlgo_eq_spechtChar {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n))
    (hc : numCycles g ≤ cycleThreshold n) :
    mpsCharAlgo (partList lam, permList g) = TauCeti.spechtChar lam g := by
  unfold mpsCharAlgo mpsCharPadded
  dsimp only
  rw [permList_length g, permCycleLengthsDesc_length g, ite_eq_left hc]
  have hD_le :
      listBondDim (· + 2) (permCycleLengthsDesc n (permList g)) ≤
        2 ^ mpsPadExp (partList lam, permList g) := by
    rw [permCycleLengthsDesc_bondDim_eq g]
    calc listBondDim (· + 2) (cycleLengths g)
        ≤ (n + 2) ^ numCycles g := psiMPS_bondDim_le g
      _ ≤ (n + 2) ^ cycleThreshold n := Nat.pow_le_pow_right (by omega) hc
      _ ≤ 2 ^ mpsPadExp (partList lam, permList g) := pow_cycleThreshold_le_two_pow_mpsPadExp lam g
  have hfst := suffixBondDims_fst_eq (2 ^ mpsPadExp (partList lam, permList g))
    (permCycleLengthsDesc n (permList g)) hD_le
  rw [hfst, ite_eq_left hD_le]
  exact mpsContractList_eq_spechtChar lam g (permCycleLengthsDesc_coe_multiset g) hD_le

/-! ### Part 3: Polynomial-time verification of `mpsPadExp` and `mpsCharPadded` -/

private theorem computableInPolyTime_cycleThreshold :
    ComputableInPolyTime cycleThreshold encUnary encUnary := by
  unfold cycleThreshold
  fun_prop

theorem computableInPolyTime_mpsPadExp :
    ComputableInPolyTime mpsPadExp encCharInput encUnary := by
  unfold mpsPadExp cycleThreshold
  have hn : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.length) encCharInput encUnary :=
    (ComputableInPolyTime.length encUnary).comp (ComputableInPolyTime.snd _ _)
  have hlog1 : ComputableInPolyTime (fun p : List ℕ × List ℕ => Nat.log 2 p.2.length)
      encCharInput encUnary :=
    ComputableInPolyTime.unary_log_two.comp hn
  have hlog2 : ComputableInPolyTime (fun p : List ℕ × List ℕ => Nat.log 2 (p.2.length + 2))
      encCharInput encUnary :=
    ComputableInPolyTime.unary_log_two.comp (ComputableInPolyTime.unary_add' hn (by fun_prop))
  have h1 : ComputableInPolyTime (fun p : List ℕ × List ℕ => 302 * (Nat.log 2 p.2.length + 1))
      encCharInput encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 302)
      (ComputableInPolyTime.unary_add' hlog1 (ComputableInPolyTime.const 1))
  have h2 : ComputableInPolyTime (fun p : List ℕ × List ℕ => Nat.log 2 (p.2.length + 2) + 1)
      encCharInput encUnary :=
    ComputableInPolyTime.unary_add' hlog2 (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.unary_mul' h1 h2

private def mpsCharPre (inp : (List ℕ × List ℕ) × ℕ) :
    (ℕ × List ℕ) × (List Bool × ℕ) :=
  let n := inp.1.2.length
  ((n, permCycleLengthsDesc n inp.1.2), (betaBitsList n inp.1.1, inp.2))

private def mpsCharMid (x : (ℕ × List ℕ) × (List Bool × ℕ)) :
    (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) :=
  ((x.1.1, suffixBondDims x.2.2 x.1.2), x.2)

private def mpsCharDispatch (y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ)) : ℤ :=
  if y.1.2.1 ≤ y.2.2 then
    mpsContractList y.1.1 y.1.2.1 y.1.2.2 y.2.1
  else 0

private theorem computableInPolyTime_mpsCharPre :
    ComputableInPolyTime mpsCharPre (encPair encCharInput encUnary)
      (encPair (encPair encUnary (encList encUnary)) (encPair (encList encBool) encUnary)) := by
  let encIn := encPair encCharInput encUnary
  have hlam : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hg : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpad : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2.length) encIn encUnary :=
    (ComputableInPolyTime.length encUnary).comp hg
  have hν := computableInPolyTime_permCycleLengthsDesc.comp (hn.prod hg)
  have hbeta := computableInPolyTime_betaBitsList.comp (hn.prod hlam)
  exact (hn.prod hν).prod (hbeta.prod hpad)

private theorem computableInPolyTime_mpsCharMid :
    ComputableInPolyTime mpsCharMid
      (encPair (encPair encUnary (encList encUnary)) (encPair (encList encBool) encUnary))
      (encPair (encPair encUnary (encPair encUnary (encList (encPair encUnary encUnary))))
        (encPair (encList encBool) encUnary)) := by
  let encX := encPair (encPair encUnary (encList encUnary)) (encPair (encList encBool) encUnary)
  have hn : ComputableInPolyTime (fun x : (ℕ × List ℕ) × (List Bool × ℕ) => x.1.1) encX encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hν : ComputableInPolyTime (fun x : (ℕ × List ℕ) × (List Bool × ℕ) => x.1.2)
      encX (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpad : ComputableInPolyTime (fun x : (ℕ × List ℕ) × (List Bool × ℕ) => x.2.2)
      encX encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hsd := computableInPolyTime_suffixBondDims.comp (hpad.prod hν)
  exact (hn.prod hsd).prod (ComputableInPolyTime.snd _ _)

private theorem computableInPolyTime_mpsCharDispatch :
    ComputableInPolyTime mpsCharDispatch
      (encPair (encPair encUnary (encPair encUnary (encList (encPair encUnary encUnary))))
        (encPair (encList encBool) encUnary))
      encIntBin := by
  let encY := encPair (encPair encUnary (encPair encUnary (encList (encPair encUnary encUnary))))
    (encPair (encList encBool) encUnary)
  have hn : ComputableInPolyTime
      (fun y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) => y.1.1) encY encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hsd : ComputableInPolyTime
      (fun y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) => y.1.2)
      encY (encPair encUnary (encList (encPair encUnary encUnary))) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hD : ComputableInPolyTime
      (fun y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) => y.1.2.1) encY encUnary :=
    (ComputableInPolyTime.fst _ _).comp hsd
  have hpairs : ComputableInPolyTime
      (fun y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) => y.1.2.2)
      encY (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp hsd
  have hbeta : ComputableInPolyTime
      (fun y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) => y.2.1) encY (encList encBool) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpad : ComputableInPolyTime
      (fun y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) => y.2.2) encY encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hcond : ComputableInPolyTime
      (fun y : (ℕ × (ℕ × List (ℕ × ℕ))) × (List Bool × ℕ) => decide (y.1.2.1 ≤ y.2.2))
      encY encBool :=
    ComputableInPolyTime.unary_le.comp (hD.prod hpad)
  have hcontract := computableInPolyTime_mpsContractList.comp
    ((hn.prod hD).prod (hpairs.prod hbeta))
  exact (ComputableInPolyTime.ite' hcond hcontract (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq
    fun y => by
      congr 1
      dsimp only [mpsCharDispatch]
      by_cases h : y.1.2.1 ≤ y.2.2 <;> simp [h]

theorem computableInPolyTime_mpsCharPadded :
    ComputableInPolyTime mpsCharPadded (encPair encCharInput encUnary) encIntBin := by
  let encX := encPair (encPair encUnary (encList encUnary)) (encPair (encList encBool) encUnary)
  have hn : ComputableInPolyTime (fun x : (ℕ × List ℕ) × (List Bool × ℕ) => x.1.1) encX encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hν : ComputableInPolyTime (fun x : (ℕ × List ℕ) × (List Bool × ℕ) => x.1.2)
      encX (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcond : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List Bool × ℕ) => decide (x.1.2.length ≤ cycleThreshold x.1.1))
      encX encBool :=
    ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.length encUnary).comp hν).prod
        (computableInPolyTime_cycleThreshold.comp hn))
  have hbody := computableInPolyTime_mpsCharDispatch.comp computableInPolyTime_mpsCharMid
  have hstep := ComputableInPolyTime.ite' hcond hbody (ComputableInPolyTime.const (0 : ℤ))
  exact (hstep.comp computableInPolyTime_mpsCharPre).of_enc_eq fun p => by
    congr 1
    dsimp only [Function.comp_def, mpsCharPadded, mpsCharPre, mpsCharMid, mpsCharDispatch]
    by_cases h : (permCycleLengthsDesc p.1.2.length p.1.2).length ≤ cycleThreshold p.1.2.length
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp [h]

/-! ### Part 4: Quasipolynomial `ComputableInO` runtime bound `n^{O(log n)}` -/

/-- **Quasipolynomial Turing-machine complexity of `mpsCharAlgo`**: there exists a universal
constant `K : ℕ` such that `mpsCharAlgo` runs in time and space
`T(a) ≤ (|a| + 2) ^ (K * (⌊log₂(|a| + 2)⌋ + 1))` on all inputs `a`, which specializes on every
valid `(partList lam, permList g)` of degree `n` to `(n + 2) ^ (K * (⌊log₂(n + 2)⌋ + 1))`. -/
theorem mpsCharAlgo_computableInO_quasipoly :
    ∃ (T : List ℕ × List ℕ → ℕ) (K : ℕ),
      ComputableInO mpsCharAlgo encCharInput encIntBin T T ∧
        (∀ a,
          T a ≤ ((encCharInput a).length + 2) ^
            (K * (Nat.log 2 ((encCharInput a).length + 2) + 1))) ∧
        (∀ {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)),
          T (partList lam, permList g) ≤ (n + 2) ^ (K * (Nat.log 2 (n + 2) + 1))) := by
  obtain ⟨C, D, hO⟩ :=
    computableInPolyTime_mpsCharPadded.exists_computableInO_pad computableInPolyTime_mpsPadExp
  let T : List ℕ × List ℕ → ℕ :=
    fun a => C * 2 ^ (D * mpsPadExp a) * ((encCharInput a).length + 1) ^ D
  have hO' : ComputableInO mpsCharAlgo encCharInput encIntBin T T := hO
  let K : ℕ := C + 604 * D + 10 * D + 1
  refine ⟨T, K, hO', fun a => ?_, fun {n} lam g => ?_⟩
  · set L := (encCharInput a).length
    have hn_le_L : a.2.length ≤ L := by
      have h1 : a.2.length ≤ (encList encUnary a.2).length :=
        SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) a.2
      have h2 : (encList encUnary a.2).length ≤ L := by
        have hlen := length_encCharInput a
        omega
      exact h1.trans h2
    have hlog1 : Nat.log 2 a.2.length ≤ Nat.log 2 (L + 2) := Nat.log_mono_right (by omega)
    have hlog2 : Nat.log 2 (a.2.length + 2) ≤ Nat.log 2 (L + 2) := Nat.log_mono_right (by omega)
    have hpow_log : 2 ^ (Nat.log 2 (L + 2) + 1) ≤ (L + 2) ^ 2 := by
      rw [pow_succ, pow_two]
      have h1 : 2 ^ Nat.log 2 (L + 2) ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ≤ L + 2 := by omega
      exact Nat.mul_le_mul h1 h2
    have hexp_le :
        D * mpsPadExp a ≤ (302 * D * (Nat.log 2 (L + 2) + 1)) * (Nat.log 2 (L + 2) + 1) := by
      dsimp only [mpsPadExp, cycleThreshold]
      calc D * (302 * (Nat.log 2 a.2.length + 1) * (Nat.log 2 (a.2.length + 2) + 1))
          = 302 * D * (Nat.log 2 a.2.length + 1) * (Nat.log 2 (a.2.length + 2) + 1) := by ring
        _ ≤ 302 * D * (Nat.log 2 (L + 2) + 1) * (Nat.log 2 (L + 2) + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog1 1))
              (Nat.add_le_add_right hlog2 1)
    have h2pow : 2 ^ (D * mpsPadExp a) ≤ (L + 2) ^ (604 * D * (Nat.log 2 (L + 2) + 1)) := by
      calc 2 ^ (D * mpsPadExp a)
          ≤ 2 ^ ((Nat.log 2 (L + 2) + 1) * (302 * D * (Nat.log 2 (L + 2) + 1))) := by
            rw [mul_comm (Nat.log 2 (L + 2) + 1)]
            exact Nat.pow_le_pow_right (by omega) hexp_le
        _ = (2 ^ (Nat.log 2 (L + 2) + 1)) ^ (302 * D * (Nat.log 2 (L + 2) + 1)) := by
            rw [pow_mul]
        _ ≤ ((L + 2) ^ 2) ^ (302 * D * (Nat.log 2 (L + 2) + 1)) :=
            Nat.pow_le_pow_left hpow_log _
        _ = (L + 2) ^ (604 * D * (Nat.log 2 (L + 2) + 1)) := by
            rw [← pow_mul]; congr 1; ring
    have hC_le : C ≤ (L + 2) ^ C := by
      calc C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ (L + 2) ^ C := Nat.pow_le_pow_left (by omega) C
    have hL_le : (L + 1) ^ D ≤ (L + 2) ^ D := Nat.pow_le_pow_left (by omega) D
    calc T a = C * 2 ^ (D * mpsPadExp a) * (L + 1) ^ D := rfl
      _ ≤ (L + 2) ^ C * (L + 2) ^ (604 * D * (Nat.log 2 (L + 2) + 1)) * (L + 2) ^ D :=
          Nat.mul_le_mul (Nat.mul_le_mul hC_le h2pow) hL_le
      _ = (L + 2) ^ (C + 604 * D * (Nat.log 2 (L + 2) + 1) + D) := by
          rw [← pow_add, ← pow_add]
      _ ≤ (L + 2) ^ (K * (Nat.log 2 (L + 2) + 1)) := by
          apply Nat.pow_le_pow_right (by omega)
          have hpos : 1 ≤ Nat.log 2 (L + 2) + 1 := by omega
          have hC1 : C ≤ C * (Nat.log 2 (L + 2) + 1) := Nat.le_mul_of_pos_right C hpos
          have hD1 : D ≤ 10 * D * (Nat.log 2 (L + 2) + 1) := by
            calc D ≤ 10 * D := by omega
              _ ≤ 10 * D * (Nat.log 2 (L + 2) + 1) := Nat.le_mul_of_pos_right _ hpos
          dsimp only [K]
          nlinarith
  · set a := (partList lam, permList g)
    have hlen_g : a.2.length = n := permList_length g
    have hpow_log : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ (n + 2) ^ 2 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (by omega)
    have hlog_le : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    have h2pow : 2 ^ (D * mpsPadExp a) ≤ (n + 2) ^ (604 * D * (Nat.log 2 (n + 2) + 1)) := by
      have hexp :
          D * mpsPadExp a ≤ (Nat.log 2 (n + 2) + 1) * (302 * D * (Nat.log 2 (n + 2) + 1)) := by
        dsimp only [mpsPadExp, cycleThreshold]
        rw [hlen_g]
        have : D * (302 * (Nat.log 2 n + 1) * (Nat.log 2 (n + 2) + 1)) =
            (Nat.log 2 (n + 2) + 1) * (302 * D * (Nat.log 2 n + 1)) := by ring
        rw [this]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_le 1))
      calc 2 ^ (D * mpsPadExp a)
          ≤ 2 ^ ((Nat.log 2 (n + 2) + 1) * (302 * D * (Nat.log 2 (n + 2) + 1))) :=
            Nat.pow_le_pow_right (by omega) hexp
        _ = (2 ^ (Nat.log 2 (n + 2) + 1)) ^ (302 * D * (Nat.log 2 (n + 2) + 1)) := by rw [pow_mul]
        _ ≤ ((n + 2) ^ 2) ^ (302 * D * (Nat.log 2 (n + 2) + 1)) := Nat.pow_le_pow_left hpow_log _
        _ = (n + 2) ^ (604 * D * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul]; congr 1; ring
    have henc_le : (encCharInput a).length + 1 ≤ (n + 2) ^ 4 := by
      have h1 : (encCharInput a).length ≤ 3 * (n * (2 * n + 1)) + 1 :=
        length_encCharInput_valid lam g
      have h2 : 3 * (n * (2 * n + 1)) + 2 ≤ (n + 2) ^ 4 := by
        have hsq : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
        nlinarith
      omega
    have hL_le : ((encCharInput a).length + 1) ^ D ≤ (n + 2) ^ (4 * D) := by
      calc ((encCharInput a).length + 1) ^ D
          ≤ ((n + 2) ^ 4) ^ D := Nat.pow_le_pow_left henc_le D
        _ = (n + 2) ^ (4 * D) := by rw [← pow_mul]
    have hC_le : C ≤ (n + 2) ^ C :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) C)
    calc T a = C * 2 ^ (D * mpsPadExp a) * ((encCharInput a).length + 1) ^ D := rfl
      _ ≤ (n + 2) ^ C * (n + 2) ^ (604 * D * (Nat.log 2 (n + 2) + 1)) * (n + 2) ^ (4 * D) :=
          Nat.mul_le_mul (Nat.mul_le_mul hC_le h2pow) hL_le
      _ = (n + 2) ^ (C + 604 * D * (Nat.log 2 (n + 2) + 1) + 4 * D) := by
          rw [← pow_add, ← pow_add]
      _ ≤ (n + 2) ^ (K * (Nat.log 2 (n + 2) + 1)) := by
          apply Nat.pow_le_pow_right (by omega)
          have hpos : 1 ≤ Nat.log 2 (n + 2) + 1 := by omega
          have hC1 : C ≤ C * (Nat.log 2 (n + 2) + 1) := Nat.le_mul_of_pos_right C hpos
          have hD1 : 4 * D ≤ 10 * D * (Nat.log 2 (n + 2) + 1) := by
            calc 4 * D ≤ 10 * D := by omega
              _ ≤ 10 * D * (Nat.log 2 (n + 2) + 1) := Nat.le_mul_of_pos_right _ hpos
          dsimp only [K]
          nlinarith

end Papers.arxiv_2501_12579
