module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2507_18796.DesignsAndCircuits
public import Papers.arxiv_2507_18796.QuantumDefs
public import Papers.arxiv_2507_18796.Schmidt
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Random phased subspace states, entanglement entropy, and subspace counting

This module formalizes **Definition `def:subspaces`**, the Schmidt-rank and von Neumann
entanglement entropy bound `S(ρ_A) ≤ d` across every cut (**Corollary `col:pre`**), the
orthonormal symmetric distinct-subset vectors `|Sym_X⟩`, and the `𝔽₂`-linear independence
counting lemmas used in `SubspaceDesign.lean` and `SubspaceSeparation.lean`.

## Main definitions

* `Papers.arxiv_2507_18796.bitToF2Equiv`: canonical bijection `(Fin n → Bool) ≃ (Fin n → ZMod 2)`.
* `Papers.arxiv_2507_18796.SubspaceDim`: finite type of `d`-dimensional subspaces of `𝔽₂ⁿ`.
* `Papers.arxiv_2507_18796.phasedSubspaceState`: `|ψ_{S,f}⟩` (Definition `def:subspaces`).
* `Papers.arxiv_2507_18796.symSetVec`: normalized symmetric basis vector `|Sym_X⟩`.

## Main results

* `Papers.arxiv_2507_18796.vonNeumannEntropy_phasedSubspaceState_le`: `S(ρ_A) ≤ d` for every
  cut `A ⊆ Fin n`.
* `Papers.arxiv_2507_18796.linDep_fraction_subspace_le`: fraction of linearly dependent
  `t`-subsets in a `d`-dimensional subspace is at most `(2^t - 1) / 2^d`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset
open scoped ComplexOrder MatrixOrder ENNReal BigOperators

/-! ### Canonical identification `(Fin n → Bool) ≃ (Fin n → ZMod 2)` and `SubspaceDim` -/

/-- Equivalence between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToF2Equiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := x ≠ 0
  left_inv b := by cases b <;> decide
  right_inv x := by
    fin_cases x
    · change (if (decide ((0 : ZMod 2) ≠ 0)) = true then (1 : ZMod 2) else 0) = 0; decide
    · change (if (decide ((1 : ZMod 2) ≠ 0)) = true then (1 : ZMod 2) else 0) = 1; decide

/-- Canonical bijection `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def bitToF2Equiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolToF2Equiv

/-- The type of `d`-dimensional linear subspaces of `𝔽₂ⁿ = (Fin n → ZMod 2)`. -/
abbrev SubspaceDim (n d : ℕ) : Type :=
  {S : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) S = d}

noncomputable instance instFintypeSubspaceDim (n d : ℕ) : Fintype (SubspaceDim n d) := by
  have hfin : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective (fun S : Submodule (ZMod 2) (Fin n → ZMod 2) => (S : Set (Fin n → ZMod 2)))
      SetLike.coe_injective
  exact Fintype.ofFinite (SubspaceDim n d)

/-- Coordinate subspace of dimension `d` in `𝔽₂ⁿ` when `d ≤ n`, witnessing `Nonempty`. -/
theorem nonempty_subspaceDim {n d : ℕ} (hd : d ≤ n) : Nonempty (SubspaceDim n d) := by
  let b := Pi.basisFun (ZMod 2) (Fin n)
  let e : Fin d ↪ Fin n := Fin.castLEEmb hd
  let S : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun i : Fin d => b (e i)))
  have hli : LinearIndependent (ZMod 2) (fun i : Fin d => b (e i)) :=
    b.linearIndependent.comp e e.injective
  have hfin : Module.finrank (ZMod 2) S = d := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨⟨S, hfin⟩⟩

/-- The `Finset` of bitstrings lying in a `d`-dimensional subspace `S ⊆ 𝔽₂ⁿ`. -/
noncomputable def subspaceBitstrings {n d : ℕ} (S : SubspaceDim n d) : Finset (Fin n → Bool) :=
  by classical exact Finset.univ.filter fun x => bitToF2Equiv n x ∈ S.1

/-- Membership characterization for `subspaceBitstrings`. -/
theorem mem_subspaceBitstrings_iff {n d : ℕ} (S : SubspaceDim n d) (x : Fin n → Bool) :
    x ∈ subspaceBitstrings S ↔ bitToF2Equiv n x ∈ S.1 := by
  classical
  simp [subspaceBitstrings]

/-- A `d`-dimensional subspace of `𝔽₂ⁿ` has cardinality `2 ^ d`. -/
theorem card_subspaceBitstrings {n d : ℕ} (S : SubspaceDim n d) :
    (subspaceBitstrings S).card = 2 ^ d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardS : Fintype.card S.1 = 2 ^ d := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := S.1)
    simpa [ZMod.card, S.2] using h
  let e : {x : Fin n → Bool // bitToF2Equiv n x ∈ S.1} ≃ S.1 :=
    { toFun := fun ⟨x, hx⟩ => ⟨bitToF2Equiv n x, hx⟩
      invFun := fun ⟨v, hv⟩ => ⟨(bitToF2Equiv n).symm v, by simpa using hv⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨v, _⟩ => by ext; simp }
  rw [subspaceBitstrings, ← Fintype.card_subtype, Fintype.card_congr e, hcardS]

/-! ### Definition `def:subspaces`: Random phased subspace states and entropy bound -/

/-- **Definition `def:subspaces`** (`main.tex` L573): the `d`-dimensional phased subspace state
`|ψ_{S, f}⟩ = 2^{-d/2} ∑_{x ∈ S} (-1)^{f(x)} |x⟩` on `n` qubits. -/
noncomputable def phasedSubspaceState {n d : ℕ} (S : SubspaceDim n d)
    (f : (Fin n → Bool) → Bool) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool =>
    if x ∈ subspaceBitstrings S then
      ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f x then (-1 : ℂ) else 1)
    else 0

/-- Coordinate formula for `phasedSubspaceState`. -/
theorem phasedSubspaceState_apply {n d : ℕ} (S : SubspaceDim n d)
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (phasedSubspaceState S f).ofLp x =
      if x ∈ subspaceBitstrings S then
        ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f x then (-1 : ℂ) else 1)
      else 0 := by rfl

/-- Every phased subspace state is a unit vector. -/
theorem norm_phasedSubspaceState {n d : ℕ} (S : SubspaceDim n d)
    (f : (Fin n → Bool) → Bool) : ‖phasedSubspaceState S f‖ = 1 := by
  have hsq : ‖phasedSubspaceState S f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool,
        ‖(phasedSubspaceState S f).ofLp x‖ ^ 2 =
          if x ∈ subspaceBitstrings S then ((2 : ℝ) ^ d)⁻¹ else 0 := fun x => by
      rw [phasedSubspaceState_apply]
      split_ifs with hx hf
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg,
          norm_one, mul_one, Real.sq_sqrt (by positivity)]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one,
          mul_one, Real.sq_sqrt (by positivity)]
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      card_subspaceBitstrings S, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (phasedSubspaceState S f)]

private theorem phasedSubspaceState_decomp {n d : ℕ} (S : SubspaceDim n d)
    (f : (Fin n → Bool) → Bool) (A : Finset (Fin n)) :
    ∃ (α : Fin (2 ^ d) → ℂ)
      (v : Fin (2 ^ d) → EuclideanSpace ℂ ({j : Fin n // j ∈ A} → Bool))
      (w : Fin (2 ^ d) → EuclideanSpace ℂ ({j : Fin n // j ∉ A} → Bool)),
      IsTensorProductDecomp
        (WithLp.toLp 2 fun p => (phasedSubspaceState S f).ofLp ((qubitSplitEquiv A).symm p))
        (2 ^ d) α v w := by
  let eS : Fin (2 ^ d) ≃ {x : Fin n → Bool // x ∈ subspaceBitstrings S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_subspaceBitstrings S])).symm
  let eA := qubitSplitEquiv A
  let α : Fin (2 ^ d) → ℂ := fun i =>
    ((((2 : ℝ) ^ d)⁻¹.sqrt : ℝ) : ℂ) * (if f (eS i).1 then (-1 : ℂ) else 1)
  let v : Fin (2 ^ d) → EuclideanSpace ℂ ({j : Fin n // j ∈ A} → Bool) := fun i =>
    WithLp.toLp 2 fun a => if a = (eA (eS i).1).1 then 1 else 0
  let w : Fin (2 ^ d) → EuclideanSpace ℂ ({j : Fin n // j ∉ A} → Bool) := fun i =>
    WithLp.toLp 2 fun b => if b = (eA (eS i).1).2 then 1 else 0
  refine ⟨α, v, w, ?_⟩
  rw [isTensorProductDecomp_iff]
  ext ⟨a, b⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.prodState_apply, phasedSubspaceState_apply]
  dsimp only [α, v, w]
  by_cases hmem : eA.symm (a, b) ∈ subspaceBitstrings S
  · rw [ite_eq_left hmem]
    let i0 : Fin (2 ^ d) := eS.symm ⟨eA.symm (a, b), hmem⟩
    rw [Finset.sum_eq_single i0]
    · have hi0 : (eS i0).1 = eA.symm (a, b) := by simp [i0]
      simp [hi0, eA.apply_symm_apply, eA]
    · intro i _ hi
      have hne : (eS i).1 ≠ eA.symm (a, b) := fun h =>
        hi (eS.injective (Subtype.ext (by simp [i0, h])))
      have hnePair : eA (eS i).1 ≠ (a, b) := fun h =>
        hne (eA.injective (h.trans (eA.apply_symm_apply (a, b)).symm))
      by_cases ha : a = (eA (eS i).1).1
      · have hb : b ≠ (eA (eS i).1).2 := fun hb =>
          hnePair (Prod.ext ha.symm hb.symm)
        simp [ha, hb]
      · simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hmem]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (eS i).1 ≠ eA.symm (a, b) := fun h => hmem (h ▸ (eS i).2)
    have hnePair : eA (eS i).1 ≠ (a, b) := fun h =>
      hne (eA.injective (h.trans (eA.apply_symm_apply (a, b)).symm))
    by_cases ha : a = (eA (eS i).1).1
    · have hb : b ≠ (eA (eS i).1).2 := fun hb =>
        hnePair (Prod.ext ha.symm hb.symm)
      simp [ha, hb]
    · simp [ha]

/-- **Schmidt rank bound for phased subspace states** (`main.tex` L690–695):
across every cut `A ⊆ Fin n`, `phasedSubspaceState S f` has Schmidt rank at most `2 ^ d`. -/
theorem schmidtRank_phasedSubspaceState_le {n d : ℕ} (S : SubspaceDim n d)
    (f : (Fin n → Bool) → Bool) (A : Finset (Fin n)) :
    schmidtRank (WithLp.toLp 2 fun p =>
      (phasedSubspaceState S f).ofLp ((qubitSplitEquiv A).symm p)) ≤ 2 ^ d := by
  obtain ⟨α, v, w, hdecomp⟩ := phasedSubspaceState_decomp S f A
  exact schmidtRank_le_of_isTensorProductDecomp hdecomp

/-- **Entanglement entropy bound for phased subspace states** (Corollary `col:pre`, `main.tex`
L678): across any bipartition `A ⊆ Fin n`, the von Neumann entanglement entropy of
`phasedSubspaceState S f` is at most `d`. -/
theorem vonNeumannEntropy_phasedSubspaceState_le {n d : ℕ} (S : SubspaceDim n d)
    (f : (Fin n → Bool) → Bool) (A : Finset (Fin n)) :
    vonNeumannEntropy
        (reducedState A (Cslib.Quantum.pureState (phasedSubspaceState S f))) ≤ (d : ℝ) := by
  obtain ⟨α, v, w, hdecomp⟩ := phasedSubspaceState_decomp S f A
  have h1 := vonNeumannEntropy_reducedState_le_logb_of_decomp A (norm_phasedSubspaceState S f)
    hdecomp
  have hlog : Real.logb 2 ((2 ^ d : ℕ) : ℝ) = (d : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact h1.trans_eq hlog

/-! ### Phase averaging (`eq:append`) and symmetric distinct-tuple projectors -/

/-- Normalized symmetric basis vector `|Sym_X⟩ = (t!)^{-1/2} ∑_{a bijective to X} |a⟩` for a
`t`-element subset `X ⊆ Fin n → Bool`. -/
noncomputable def symSetVec (n t : ℕ) (X : Finset (Fin n → Bool)) :
    EuclideanSpace ℂ (Fin t → Fin n → Bool) :=
  WithLp.toLp 2 fun a : Fin t → Fin n → Bool =>
    if Function.Injective a ∧ Finset.image a Finset.univ = X then
      (((t.factorial : ℝ).sqrt : ℝ) : ℂ)⁻¹
    else 0

/-- Support characterization for `symSetVec`: its entries vanish unless `a` is injective with
image `X`. -/
theorem symSetVec_apply (n t : ℕ) (X : Finset (Fin n → Bool)) (a : Fin t → Fin n → Bool) :
    (symSetVec n t X).ofLp a =
      if Function.Injective a ∧ Finset.image a Finset.univ = X then
        (((t.factorial : ℝ).sqrt : ℝ) : ℂ)⁻¹
      else 0 := by rfl

/-- Number of injective functions `a : Fin t → Fin n → Bool` with image equal to a fixed
`t`-element finset `X` is `t!`. -/
theorem card_injective_image_eq {n t : ℕ} {X : Finset (Fin n → Bool)} (hX : X.card = t) :
    #(Finset.univ.filter fun a : Fin t → Fin n → Bool =>
        Function.Injective a ∧ Finset.image a Finset.univ = X) = t.factorial := by
  let eX : Fin t ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let e : {a : Fin t → Fin n → Bool // Function.Injective a ∧ Finset.image a Finset.univ = X} ≃
      Equiv.Perm (Fin t) :=
    { toFun := fun ⟨a, hinj, himg⟩ =>
        Equiv.ofBijective (fun i => eX.symm ⟨a i,
          himg ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
          ((Finite.injective_iff_bijective).mp fun i j hij => by
            have := congrArg (fun k => (eX k).1) hij
            simp only [Equiv.apply_symm_apply] at this
            exact hinj this)
      invFun := fun σ =>
        ⟨fun i => (eX (σ i)).1,
          fun i j hij => σ.injective (eX.injective (Subtype.ext hij)),
          by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (eX (σ i)).2
            · intro hx
              refine ⟨σ.symm (eX.symm ⟨x, hx⟩), ?_⟩
              simp⟩
      left_inv := fun ⟨a, _, _⟩ => by
        apply Subtype.ext; funext i; simp
      right_inv := fun σ => by
        ext i; simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- `{symSetVec n t X | X.card = t}` is orthonormal. -/
theorem inner_symSetVec {n t : ℕ} {X Y : Finset (Fin n → Bool)}
    (hX : X.card = t) :
    inner ℂ (symSetVec n t X) (symSetVec n t Y) = if X = Y then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl]
    have hterm : ∀ a : Fin t → Fin n → Bool,
        (symSetVec n t X).ofLp a * star ((symSetVec n t X).ofLp a) =
          if Function.Injective a ∧ Finset.image a Finset.univ = X then
            ((t.factorial : ℝ) : ℂ)⁻¹
          else 0 := fun a => by
      rw [symSetVec_apply]
      split_ifs with ha
      · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
    simp only [Pi.star_apply]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_injective_image_eq hX]
    have hfac : ((t.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
    simpa [Complex.ofReal_natCast] using mul_inv_cancel₀ hfac
  · rw [ite_eq_right hXY]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Pi.star_apply, symSetVec_apply]
    by_cases h1 : Function.Injective a ∧ Finset.image a Finset.univ = X
    · have h2 : ¬ (Function.Injective a ∧ Finset.image a Finset.univ = Y) :=
        fun h2 => hXY (h1.2.symm.trans h2.2)
      rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
    · rw [ite_eq_right h1, star_zero, mul_zero]

/-- Trace norm of a Hermitian linear combination of mutually orthogonal rank-1 projectors
`∑_{X ∈ s} c X • |v X⟩⟨v X|` equals `∑_{X ∈ s} |c X|`. -/
theorem traceNorm_sum_orth_pureState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (s : Finset κ) (v : κ → EuclideanSpace ℂ ι)
    (horth : ∀ x ∈ s, ∀ y ∈ s, inner ℂ (v x) (v y) = if x = y then 1 else 0)
    (c : κ → ℝ) :
    (∑ x ∈ s, (c x : ℂ) • Cslib.Quantum.pureState (v x)).traceNorm = ∑ x ∈ s, |c x| := by
  let M : Matrix ι ι ℂ := ∑ x ∈ s, (c x : ℂ) • Cslib.Quantum.pureState (v x)
  have hv_norm : ∀ x ∈ s, ‖v x‖ = 1 := fun x hx => by
    have h1 := horth x hx x hx
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h1
    have hsq : ‖v x‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
    nlinarith [norm_nonneg (v x)]
  -- Upper bound via triangle inequality + `‖|v⟩⟨v|‖₁ = 1`.
  have hle : M.traceNorm ≤ ∑ x ∈ s, |c x| := by
    calc
      M.traceNorm ≤ ∑ x ∈ s, ((c x : ℂ) • Cslib.Quantum.pureState (v x)).traceNorm :=
        traceNorm_sum_le s _
      _ = ∑ x ∈ s, |c x| := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          traceNorm_eq_one_of_isDensityMatrix
            (Cslib.Quantum.isDensityMatrix_pureState (hv_norm x hx)),
          mul_one]
  -- Lower bound via the Householder-type unitary `U = 1 + ∑_{x ∈ s} (sgn x - 1) |v x⟩⟨v x|`.
  have hpure_mul : ∀ x ∈ s, ∀ y ∈ s,
      Cslib.Quantum.pureState (v x) * Cslib.Quantum.pureState (v y) =
        if x = y then Cslib.Quantum.pureState (v x) else 0 := fun x hx y hy => by
    ext i j
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply]
    have hpull : ∑ k : ι,
          (v x).ofLp i * star ((v x).ofLp k) * ((v y).ofLp k * star ((v y).ofLp j)) =
        (v x).ofLp i * (∑ k : ι, star ((v x).ofLp k) * (v y).ofLp k) * star ((v y).ofLp j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hin : ∑ k : ι, star ((v x).ofLp k) * (v y).ofLp k = if x = y then 1 else 0 := by
      have h := horth x hx y hy
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hpull, hin]
    split_ifs with hxy
    · subst hxy; simp [Cslib.Quantum.pureState_apply]
    · simp
  let sgn : κ → ℂ := fun x => if 0 ≤ c x then 1 else -1
  let S : Matrix ι ι ℂ := ∑ x ∈ s, (sgn x - 1) • Cslib.Quantum.pureState (v x)
  let U : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ) + S
  have hS_herm : Sᴴ = S := by
    have hcoeff : ∀ x, star (sgn x - 1) = sgn x - 1 := fun x => by
      dsimp only [sgn]; split_ifs <;> simp
    ext i j
    simp only [S, conjTranspose_sum, conjTranspose_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, hcoeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [conjTranspose_apply, Cslib.Quantum.pureState_apply, star_mul', star_star]
    ring
  have hU_herm : Uᴴ = U := by
    rw [conjTranspose_add, conjTranspose_one, hS_herm]
  have hSS : S * S = ∑ x ∈ s, ((sgn x - 1) * (sgn x - 1)) • Cslib.Quantum.pureState (v x) := by
    simp only [S, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_eq_single x]
    · rw [hpure_mul x hx x hx, ite_eq_left rfl]
    · intro y hy hne
      rw [hpure_mul y hy x hx, ite_eq_right hne, smul_zero]
    · intro h; exact absurd hx h
  have hU_unit : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hU_herm]
    have hexp : U * U = 1 + (S + S + S * S) := by
      dsimp only [U]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one]
      abel
    have hzero : S + S + S * S = 0 := by
      rw [hSS]
      simp only [S, ← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : (sgn x - 1) + (sgn x - 1) + (sgn x - 1) * (sgn x - 1) = 0 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      rw [h0, zero_smul]
    rw [hexp, hzero, add_zero]
  have hSM : S * M = ∑ x ∈ s, ((sgn x - 1) * (c x : ℂ)) • Cslib.Quantum.pureState (v x) := by
    simp only [S, M, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_eq_single x]
    · rw [hpure_mul x hx x hx, ite_eq_left rfl, mul_comm]
    · intro y hy hne
      rw [hpure_mul y hy x hx, ite_eq_right hne, smul_zero]
    · intro h; exact absurd hx h
  have hUM : Uᴴ * M = ∑ x ∈ s, ((|c x| : ℝ) : ℂ) • Cslib.Quantum.pureState (v x) := by
    rw [hU_herm]
    change (1 + S) * M = _
    rw [Matrix.add_mul, Matrix.one_mul, hSM]
    simp only [M, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hcx : (c x : ℂ) + (sgn x - 1) * (c x : ℂ) = sgn x * (c x : ℂ) := by ring
    rw [hcx]
    dsimp only [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Complex.ofReal_neg]
  have htr : (Uᴴ * M).trace.re = ∑ x ∈ s, |c x| := by
    rw [hUM, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Matrix.trace_smul, smul_eq_mul,
      (Cslib.Quantum.isDensityMatrix_pureState (hv_norm x hx)).trace_eq_one, mul_one,
      Complex.ofReal_re]
  have hge : ∑ x ∈ s, |c x| ≤ M.traceNorm := by
    rw [← htr]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm M U hU_unit
  exact le_antisymm hle hge

/-- A positive semidefinite matrix has trace norm equal to the real part of its trace. -/
theorem traceNorm_eq_re_trace_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : M.traceNorm = M.trace.re :=
  traceNorm_of_posSemidef hM

/-- Elementary product lower bound `∏_{j=0}^{t-1} (1 - a_j) ≥ 1 - ∑_{j=0}^{t-1} a_j` for
`0 ≤ a_j ≤ 1`. -/
theorem one_sub_sum_le_prod_one_sub {t : ℕ} (a : Fin t → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    1 - ∑ i : Fin t, a i ≤ ∏ i : Fin t, (1 - a i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := ih (fun i => a i.castSucc) (fun i => ha0 _) (fun i => ha1 _)
    have hprod_nn : 0 ≤ ∏ i : Fin t, (1 - a i.castSucc) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (ha1 _)
    have hprod_le1 : ∏ i : Fin t, (1 - a i.castSucc) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (ha1 _))
        (fun i _ => sub_le_self 1 (ha0 _))
    nlinarith [ha0 (Fin.last t), ha1 (Fin.last t)]

/-- Fraction of `t`-element subsets of a `d`-dimensional subspace of `𝔽₂ⁿ` that are linearly
dependent is strictly less than `2 ^ t / 2 ^ d` (and in fact at most `(2^t - 1) / 2^d`). -/
theorem card_linIndep_tuples_subspace {n d t : ℕ} (S : SubspaceDim n d) :
    #(@Finset.filter _ (fun a : Fin t → Fin n → Bool =>
        (∀ i, a i ∈ subspaceBitstrings S) ∧
          LinearIndependent (ZMod 2) (fun i : Fin t => bitToF2Equiv n (a i)))
        (Classical.decPred _) Finset.univ) =
      ∏ j : Fin t, (2 ^ d - 2 ^ j.val) := by
  classical
  have hdec : @Finset.filter _ (fun a : Fin t → Fin n → Bool =>
      (∀ i, a i ∈ subspaceBitstrings S) ∧
        LinearIndependent (ZMod 2) (fun i : Fin t => bitToF2Equiv n (a i)))
      (Classical.decPred _) Finset.univ =
      Finset.univ.filter fun a : Fin t → Fin n → Bool =>
        (∀ i, a i ∈ subspaceBitstrings S) ∧
          LinearIndependent (ZMod 2) (fun i : Fin t => bitToF2Equiv n (a i)) := by
    ext a; simp
  rw [hdec]; clear hdec
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction t with
  | zero =>
    have h1 : (Finset.univ.filter fun a : Fin 0 → Fin n → Bool =>
        (∀ i, a i ∈ subspaceBitstrings S) ∧
          LinearIndependent (ZMod 2) (fun i : Fin 0 => bitToF2Equiv n (a i))) = Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => i.elim0, linearIndependent_empty_type⟩
    rw [h1, Finset.card_univ, Fin.prod_univ_zero]
    simp
  | succ t ih =>
    rw [Fin.prod_univ_castSucc]
    let prev := Finset.univ.filter fun a : Fin t → Fin n → Bool =>
      (∀ i, a i ∈ subspaceBitstrings S) ∧
        LinearIndependent (ZMod 2) (fun i : Fin t => bitToF2Equiv n (a i))
    let curr := Finset.univ.filter fun a : Fin (t + 1) → Fin n → Bool =>
      (∀ i, a i ∈ subspaceBitstrings S) ∧
        LinearIndependent (ZMod 2) (fun i : Fin (t + 1) => bitToF2Equiv n (a i))
    let proj : (Fin (t + 1) → Fin n → Bool) → (Fin t → Fin n → Bool) := fun a i => a i.castSucc
    have hmaps : ∀ a ∈ curr, proj a ∈ prev := by
      intro a ha
      obtain ⟨hmem, hli⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hmem i.castSucc,
        hli.comp Fin.castSucc (Fin.castSucc_injective t)⟩
    change #curr = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ b ∈ prev,
        #(curr.filter fun a => proj a = b) = 2 ^ d - 2 ^ t := by
      intro b hb
      obtain ⟨hb_mem, hb_li⟩ := (Finset.mem_filter.mp hb).2
      let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
        Submodule.span (ZMod 2) (Set.range fun i : Fin t => bitToF2Equiv n (b i))
      have hWS : W ≤ S.1 := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (Finset.mem_filter.mp (hb_mem i)).2
      let Wbits : Finset (Fin n → Bool) := Finset.univ.filter fun x => bitToF2Equiv n x ∈ W
      have hWsub : Wbits ⊆ subspaceBitstrings S := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWS (Finset.mem_filter.mp hx).2⟩
      have hcardW : Wbits.card = 2 ^ t := by
        have hfinW : Module.finrank (ZMod 2) W = t := by
          rw [finrank_span_eq_card hb_li, Fintype.card_fin]
        have hcardS : Fintype.card W = 2 ^ t := by
          have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
          simpa [ZMod.card, hfinW] using h
        let e : {x : Fin n → Bool // bitToF2Equiv n x ∈ W} ≃ W :=
          { toFun := fun ⟨x, hx⟩ => ⟨bitToF2Equiv n x, hx⟩
            invFun := fun ⟨v, hv⟩ => ⟨(bitToF2Equiv n).symm v, by simpa using hv⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨v, _⟩ => by ext; simp }
        rw [← Fintype.card_subtype, Fintype.card_congr e, hcardS]
      let eFib : {a : Fin (t + 1) → Fin n → Bool // a ∈ curr ∧ proj a = b} ≃
          {x : Fin n → Bool // x ∈ subspaceBitstrings S \ Wbits} :=
        { toFun := fun ⟨a, ha, hpa⟩ =>
            ⟨a (Fin.last t), Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).2.1 (Fin.last t), by
              intro hxW
              have hmemW : bitToF2Equiv n (a (Fin.last t)) ∈ W := (Finset.mem_filter.mp hxW).2
              have hli := (Finset.mem_filter.mp ha).2.2
              have hnot : bitToF2Equiv n (a (Fin.last t)) ∉
                  Submodule.span (ZMod 2)
                    ((fun i : Fin (t + 1) => bitToF2Equiv n (a i)) '' {i | i ≠ Fin.last t}) :=
                hli.notMem_span_image (by simp)
              apply hnot
              have hset : Set.range (fun i : Fin t => bitToF2Equiv n (b i)) ⊆
                  (fun i : Fin (t + 1) => bitToF2Equiv n (a i)) '' {i | i ≠ Fin.last t} := by
                rintro _ ⟨i, rfl⟩
                refine ⟨i.castSucc, Fin.castSucc_ne_last i, ?_⟩
                rw [← hpa]
              exact Submodule.span_mono hset hmemW⟩⟩
          invFun := fun ⟨x, hx⟩ =>
            ⟨Fin.snoc b x,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun i => by
                  refine Fin.lastCases ?_ (fun j => ?_) i
                  · simpa using (Finset.mem_sdiff.mp hx).1
                  · simpa using hb_mem j,
                by
                  rw [Fintype.linearIndependent_iff]
                  intro g hg
                  rw [Fin.sum_univ_castSucc] at hg
                  have hsnoc_cast : ∀ j : Fin t,
                      (Fin.snoc (α := fun _ => Fin n → Bool) b x) j.castSucc = b j := fun j =>
                    Fin.snoc_castSucc (α := fun _ => Fin n → Bool) x b j
                  have hsnoc_last :
                      (Fin.snoc (α := fun _ => Fin n → Bool) b x) (Fin.last t) = x :=
                    Fin.snoc_last (α := fun _ => Fin n → Bool) x b
                  simp_rw [hsnoc_cast, hsnoc_last] at hg
                  have hlast : g (Fin.last t) = 0 := by
                    by_contra hne
                    have hmemW : bitToF2Equiv n x ∈ W := by
                      have hsum_mem : ∑ j : Fin t, g j.castSucc • bitToF2Equiv n (b j) ∈ W :=
                        Submodule.sum_mem W fun j _ =>
                          Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
                      have hneg : -(∑ j : Fin t, g j.castSucc • bitToF2Equiv n (b j)) ∈ W :=
                        Submodule.neg_mem W hsum_mem
                      have heq : bitToF2Equiv n x =
                          (g (Fin.last t))⁻¹ •
                            (-(∑ j : Fin t, g j.castSucc • bitToF2Equiv n (b j))) := by
                        have h1 : g (Fin.last t) • bitToF2Equiv n x =
                            -(∑ j : Fin t, g j.castSucc • bitToF2Equiv n (b j)) :=
                          eq_neg_of_add_eq_zero_right hg
                        rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
                      rw [heq]
                      exact Submodule.smul_mem W _ hneg
                    exact (Finset.mem_sdiff.mp hx).2
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemW⟩)
                  rw [hlast, zero_smul, add_zero] at hg
                  have hprev : ∀ j : Fin t, g j.castSucc = 0 :=
                    Fintype.linearIndependent_iff.mp hb_li _ hg
                  intro i
                  refine Fin.lastCases hlast hprev i⟩,
              by funext j; simp [proj]⟩
          left_inv := fun ⟨a, _, hpa⟩ => by
            apply Subtype.ext; funext i
            refine Fin.lastCases (by simp) (fun j => by simp [← hpa, proj]) i
          right_inv := fun ⟨x, _⟩ => by apply Subtype.ext; simp }
      have hcard : #(curr.filter fun a => proj a = b) = (subspaceBitstrings S \ Wbits).card := by
        have h1 : #(curr.filter fun a => proj a = b) =
            Fintype.card {a : Fin (t + 1) → Fin n → Bool // a ∈ curr ∧ proj a = b} := by
          rw [Fintype.card_subtype]; congr 1; ext a; simp
        have h2 : Fintype.card {x : Fin n → Bool // x ∈ subspaceBitstrings S \ Wbits} =
            (subspaceBitstrings S \ Wbits).card := Fintype.card_coe _
        rw [h1, Fintype.card_congr eFib, h2]
      rw [hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hWsub, card_subspaceBitstrings S,
        hcardW]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih]
    simp [Fin.val_castSucc, Fin.val_last]

/-- Number of injective `t`-tuples inside a `d`-dimensional subspace `S ⊆ 𝔽₂ⁿ` is
`∏_{j=0}^{t-1} (2^d - j)`. -/
theorem card_distinct_tuples_subspace {n d t : ℕ} (S : SubspaceDim n d) :
    #(Finset.univ.filter fun a : Fin t → Fin n → Bool =>
        (∀ i, a i ∈ subspaceBitstrings S) ∧ Function.Injective a) =
      ∏ j : Fin t, (2 ^ d - j.val) := by
  classical
  induction t with
  | zero =>
    have h1 : (Finset.univ.filter fun a : Fin 0 → Fin n → Bool =>
        (∀ i, a i ∈ subspaceBitstrings S) ∧ Function.Injective a) = Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [h1, Finset.card_univ, Fin.prod_univ_zero]; simp
  | succ t ih =>
    rw [Fin.prod_univ_castSucc]
    let prev := Finset.univ.filter fun a : Fin t → Fin n → Bool =>
      (∀ i, a i ∈ subspaceBitstrings S) ∧ Function.Injective a
    let curr := Finset.univ.filter fun a : Fin (t + 1) → Fin n → Bool =>
      (∀ i, a i ∈ subspaceBitstrings S) ∧ Function.Injective a
    let proj : (Fin (t + 1) → Fin n → Bool) → (Fin t → Fin n → Bool) := fun a i => a i.castSucc
    have hmaps : ∀ a ∈ curr, proj a ∈ prev := fun a ha => by
      obtain ⟨hmem, hinj⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hmem i.castSucc,
        hinj.comp (Fin.castSucc_injective t)⟩
    change #curr = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ b ∈ prev, #(curr.filter fun a => proj a = b) = 2 ^ d - t := by
      intro b hb
      obtain ⟨hb_mem, hb_inj⟩ := (Finset.mem_filter.mp hb).2
      let img : Finset (Fin n → Bool) := Finset.univ.image b
      have himg_sub : img ⊆ subspaceBitstrings S := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hb_mem i
      have hcard_img : img.card = t := by
        rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
      let eFib : {a : Fin (t + 1) → Fin n → Bool // a ∈ curr ∧ proj a = b} ≃
          {x : Fin n → Bool // x ∈ subspaceBitstrings S \ img} :=
        { toFun := fun ⟨a, ha, hpa⟩ =>
            ⟨a (Fin.last t), Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).2.1 (Fin.last t), by
              intro hxim
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxim
              have hEq : a j.castSucc = a (Fin.last t) := by
                have := congrFun hpa j; dsimp only [proj] at this; exact this.trans hj
              exact Fin.castSucc_ne_last j ((Finset.mem_filter.mp ha).2.2 hEq)⟩⟩
          invFun := fun ⟨x, hx⟩ =>
            ⟨Fin.snoc b x,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun i => Fin.lastCases (by simpa using (Finset.mem_sdiff.mp hx).1)
                  (fun j => by simpa using hb_mem j) i,
                fun i₁ i₂ => by
                  refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
                  · refine Fin.lastCases (fun _ => rfl) (fun j₂ h => ?_) i₂
                    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                    exact absurd (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, h.symm⟩)
                      (Finset.mem_sdiff.mp hx).2
                  · refine Fin.lastCases (fun h => ?_) (fun j₂ h => ?_) i₂
                    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                      exact absurd (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, h⟩)
                        (Finset.mem_sdiff.mp hx).2
                    · simp only [Fin.snoc_castSucc] at h
                      exact congrArg Fin.castSucc (hb_inj h)⟩,
              by funext j; simp [proj]⟩
          left_inv := fun ⟨a, _, hpa⟩ => by
            apply Subtype.ext; funext i
            refine Fin.lastCases (by simp) (fun j => by simp [← hpa, proj]) i
          right_inv := fun ⟨x, _⟩ => by apply Subtype.ext; simp }
      have hcard : #(curr.filter fun a => proj a = b) = (subspaceBitstrings S \ img).card := by
        have h1 : #(curr.filter fun a => proj a = b) =
            Fintype.card {a : Fin (t + 1) → Fin n → Bool // a ∈ curr ∧ proj a = b} := by
          rw [Fintype.card_subtype]; congr 1; ext a; simp
        have h2 : Fintype.card {x : Fin n → Bool // x ∈ subspaceBitstrings S \ img} =
            (subspaceBitstrings S \ img).card := Fintype.card_coe _
        rw [h1, Fintype.card_congr eFib, h2]
      rw [hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, card_subspaceBitstrings S,
        hcard_img]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih]
    simp [Fin.val_castSucc, Fin.val_last]

/-- Number of `t`-element subsets of `S` that are linearly independent is
`(#LinIndepTuples(S, t)) / t!`. -/
def IsLinIndepSet {n : ℕ} (X : Finset (Fin n → Bool)) : Prop :=
  LinearIndependent (ZMod 2) (fun x : X => bitToF2Equiv n x.1)

theorem isLinIndepSet_iff_tuple {n t : ℕ} {a : Fin t → Fin n → Bool}
    (ha : Function.Injective a) :
    IsLinIndepSet (Finset.image a Finset.univ) ↔
      LinearIndependent (ZMod 2) (fun i : Fin t => bitToF2Equiv n (a i)) := by
  let e : Fin t ≃ Finset.image a Finset.univ :=
    Equiv.ofBijective (fun i => ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
      ⟨fun i j hij => ha (congrArg Subtype.val hij), fun ⟨x, hx⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i, rfl⟩⟩
  have hcomp : (fun i : Fin t => bitToF2Equiv n (a i)) =
      (fun x : Finset.image a Finset.univ => bitToF2Equiv n x.1) ∘ e := rfl
  rw [IsLinIndepSet, hcomp, linearIndependent_equiv e]

/-- Number of `t`-element linearly independent subsets of `S` times `t!` equals the number of
linearly independent `t`-tuples. -/
theorem card_linIndep_subsets_mul_fact {n d t : ℕ} (S : SubspaceDim n d) :
    #(@Finset.filter _ (fun X => IsLinIndepSet X) (Classical.decPred _)
        ((subspaceBitstrings S).powersetCard t)) *
      t.factorial = ∏ j : Fin t, (2 ^ d - 2 ^ j.val) := by
  classical
  let T := Finset.univ.filter fun a : Fin t → Fin n → Bool =>
    (∀ i, a i ∈ subspaceBitstrings S) ∧
      LinearIndependent (ZMod 2) (fun i : Fin t => bitToF2Equiv n (a i))
  let U := Finset.filter (fun X => IsLinIndepSet X) ((subspaceBitstrings S).powersetCard t)
  have hmaps : ∀ a ∈ T, Finset.image a Finset.univ ∈ U := by
    intro a ha
    obtain ⟨hmem, hli⟩ := (Finset.mem_filter.mp ha).2
    have hinj : Function.Injective a := fun i j hij =>
      hli.injective (congrArg (bitToF2Equiv n) hij)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
      (isLinIndepSet_iff_tuple hinj).mpr hli⟩
    · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcardT : #T = ∏ j : Fin t, (2 ^ d - 2 ^ j.val) := by
    rw [← card_linIndep_tuples_subspace (t := t) S]
    congr 1
    ext a; simp [T]
  have hfib : ∀ X ∈ U, #(T.filter fun a => Finset.image a Finset.univ = X) = t.factorial := by
    intro X hX
    obtain ⟨hXpow, hXli⟩ := Finset.mem_filter.mp hX
    obtain ⟨hXsub, hXcard⟩ := Finset.mem_powersetCard.mp hXpow
    rw [← card_injective_image_eq hXcard]
    congr 1
    ext a
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hli⟩, rfl⟩
      exact ⟨fun i j hij => hli.injective (congrArg (bitToF2Equiv n) hij), rfl⟩
    · rintro ⟨hinj, rfl⟩
      refine ⟨⟨fun i => hXsub (Finset.mem_image_of_mem a (Finset.mem_univ i)),
        (isLinIndepSet_iff_tuple hinj).mp hXli⟩, rfl⟩
  change #U * t.factorial = _
  rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hfib,
    ← Finset.card_eq_sum_card_fiberwise hmaps, hcardT]

/-- The fraction of linearly dependent `t`-element subsets of a `d`-dimensional subspace (`t ≤ d`)
is at most `(2^t - 1) / 2^d ≤ 2^t / 2^d`. -/
theorem linDep_fraction_subspace_le {n d t : ℕ} (S : SubspaceDim n d) (htd : t ≤ d) :
    1 - (#(@Finset.filter _ (fun X => IsLinIndepSet X) (Classical.decPred _)
          ((subspaceBitstrings S).powersetCard t)) : ℝ) /
        (Nat.choose (2 ^ d) t : ℝ) ≤
      ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d := by
  classical
  have ht_le_2d : t ≤ 2 ^ d := htd.trans (Nat.lt_two_pow_self.le)
  have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ d) t : ℝ) := by
    exact_mod_cast Nat.choose_pos ht_le_2d
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hdenom_eq : (Nat.choose (2 ^ d) t : ℝ) * (t.factorial : ℝ) =
      ∏ j : Fin t, ((2 : ℝ) ^ d - (j.val : ℝ)) := by
    have hnat : Nat.choose (2 ^ d) t * t.factorial = ∏ j : Fin t, (2 ^ d - j.val) := by
      have h1 := card_distinct_tuples_subspace (t := t) S
      let T := Finset.univ.filter fun a : Fin t → Fin n → Bool =>
        (∀ i, a i ∈ subspaceBitstrings S) ∧ Function.Injective a
      let U := (subspaceBitstrings S).powersetCard t
      have hmaps : ∀ a ∈ T, Finset.image a Finset.univ ∈ U := fun a ha => by
        obtain ⟨hmem, hinj⟩ := (Finset.mem_filter.mp ha).2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem i
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hfib : ∀ X ∈ U, #(T.filter fun a => Finset.image a Finset.univ = X) = t.factorial := by
        intro X hX
        obtain ⟨hXsub, hXcard⟩ := Finset.mem_powersetCard.mp hX
        rw [← card_injective_image_eq hXcard]
        congr 1; ext a; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hinj⟩, rfl⟩; exact ⟨hinj, rfl⟩
        · rintro ⟨hinj, rfl⟩
          exact ⟨⟨fun i => hXsub (Finset.mem_image_of_mem a (Finset.mem_univ i)), hinj⟩, rfl⟩
      have hUcard : U.card = Nat.choose (2 ^ d) t := by
        rw [Finset.card_powersetCard, card_subspaceBitstrings S]
      rw [← hUcard, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hfib,
        ← Finset.card_eq_sum_card_fiberwise hmaps]
      exact h1
    have hcast : ((Nat.choose (2 ^ d) t * t.factorial : ℕ) : ℝ) =
        ((∏ j : Fin t, (2 ^ d - j.val) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.val ≤ 2 ^ d := j.isLt.le.trans ht_le_2d
    rw [Nat.cast_sub hj, Nat.cast_pow, Nat.cast_ofNat]
  have hnum_eq : (#(Finset.filter (fun X => IsLinIndepSet X)
        ((subspaceBitstrings S).powersetCard t)) : ℝ) * (t.factorial : ℝ) =
      ∏ j : Fin t, ((2 : ℝ) ^ d - (2 : ℝ) ^ j.val) := by
    have hcast : ((#(Finset.filter (fun X => IsLinIndepSet X)
        ((subspaceBitstrings S).powersetCard t)) * t.factorial : ℕ) : ℝ) =
        ((∏ j : Fin t, (2 ^ d - 2 ^ j.val) : ℕ) : ℝ) := by
      exact_mod_cast card_linIndep_subsets_mul_fact (t := t) S
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : 2 ^ j.val ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (j.isLt.le.trans htd)
    rw [Nat.cast_sub hj, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hratio : (#(Finset.filter (fun X => IsLinIndepSet X)
        ((subspaceBitstrings S).powersetCard t)) : ℝ) / (Nat.choose (2 ^ d) t : ℝ) =
      ∏ j : Fin t, (1 - ((2 : ℝ) ^ j.val - (j.val : ℝ)) / ((2 : ℝ) ^ d - (j.val : ℝ))) := by
    have h1 : (#(Finset.filter (fun X => IsLinIndepSet X)
        ((subspaceBitstrings S).powersetCard t)) : ℝ) / (Nat.choose (2 ^ d) t : ℝ) =
        (∏ j : Fin t, ((2 : ℝ) ^ d - (2 : ℝ) ^ j.val)) /
          (∏ j : Fin t, ((2 : ℝ) ^ d - (j.val : ℝ))) := by
      rw [← hnum_eq, ← hdenom_eq, mul_div_mul_right _ _ hfac_pos.ne']
    rw [h1, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ d - (j.val : ℝ) := by
      have : j.val < 2 ^ d := j.isLt.trans_le ht_le_2d
      have : (j.val : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast this
      linarith
    field_simp [hpos.ne']
    ring
  rw [hratio]
  let a : Fin t → ℝ := fun j => ((2 : ℝ) ^ j.val - (j.val : ℝ)) / ((2 : ℝ) ^ d - (j.val : ℝ))
  have ha0 : ∀ j : Fin t, 0 ≤ a j := fun j => by
    dsimp only [a]
    have h1 : (j.val : ℝ) ≤ (2 : ℝ) ^ j.val := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (j.val : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast j.isLt.trans_le ht_le_2d
    exact div_nonneg (by linarith) (by linarith)
  have ha1 : ∀ j : Fin t, a j ≤ 1 := fun j => by
    dsimp only [a]
    have h2 : (j.val : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast j.isLt.trans_le ht_le_2d
    have h3 : (2 : ℝ) ^ j.val ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (j.isLt.le.trans htd)
    rw [div_le_one (by linarith)]
    linarith
  have ha_le : ∀ j : Fin t, a j ≤ (2 : ℝ) ^ j.val / (2 : ℝ) ^ d := fun j => by
    dsimp only [a]
    have h2 : (j.val : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast j.isLt.trans_le ht_le_2d
    have h3 : (2 : ℝ) ^ j.val ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (j.isLt.le.trans htd)
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hprod := one_sub_sum_le_prod_one_sub a ha0 ha1
  have hsum : ∑ j : Fin t, a j ≤ ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d := by
    calc
      ∑ j : Fin t, a j ≤ ∑ j : Fin t, (2 : ℝ) ^ j.val / (2 : ℝ) ^ d :=
        Finset.sum_le_sum fun j _ => ha_le j
      _ = (∑ j : Fin t, (2 : ℝ) ^ j.val) / (2 : ℝ) ^ d := (Finset.sum_div _ _ _).symm
      _ = ((2 : ℝ) ^ t - 1) / (2 : ℝ) ^ d := by
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ) ^ k)]
        have hgeom := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) t
        linarith
  linarith

/-- Any two linearly independent `t`-element subsets of `𝔽₂ⁿ` are contained in the exact same
number of `d`-dimensional subspaces. -/
theorem card_subspaceDim_containing_eq {n d t : ℕ} {X₁ X₂ : Finset (Fin n → Bool)}
    (hX₁ : X₁.card = t) (hX₂ : X₂.card = t)
    (hli₁ : IsLinIndepSet X₁) (hli₂ : IsLinIndepSet X₂) :
    #(Finset.univ.filter fun S : SubspaceDim n d => X₁ ⊆ subspaceBitstrings S) =
      #(Finset.univ.filter fun S : SubspaceDim n d => X₂ ⊆ subspaceBitstrings S) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Extend `X₁` and `X₂` to bases of `Fin n → ZMod 2` to obtain a linear automorphism `L`
  -- mapping `bitToF2Equiv '' X₁` to `bitToF2Equiv '' X₂`.
  let s₁ : Set (Fin n → ZMod 2) := (fun x : Fin n → Bool => bitToF2Equiv n x) '' (X₁ : Set _)
  let s₂ : Set (Fin n → ZMod 2) := (fun x : Fin n → Bool => bitToF2Equiv n x) '' (X₂ : Set _)
  have hs₁_li : LinearIndepOn (ZMod 2) id s₁ := by
    let e : X₁ ≃ s₁ :=
      Equiv.ofBijective (fun x => ⟨bitToF2Equiv n x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x y hxy => Subtype.ext ((bitToF2Equiv n).injective (congrArg Subtype.val hxy)),
          fun ⟨v, x, hx, hv⟩ => ⟨⟨x, hx⟩, Subtype.ext hv⟩⟩
    exact (linearIndependent_equiv e).mp hli₁
  have hs₂_li : LinearIndepOn (ZMod 2) id s₂ := by
    let e : X₂ ≃ s₂ :=
      Equiv.ofBijective (fun x => ⟨bitToF2Equiv n x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x y hxy => Subtype.ext ((bitToF2Equiv n).injective (congrArg Subtype.val hxy)),
          fun ⟨v, x, hx, hv⟩ => ⟨⟨x, hx⟩, Subtype.ext hv⟩⟩
    exact (linearIndependent_equiv e).mp hli₂
  obtain ⟨t₁, _, hs₁t₁, hspan₁, hli₁'⟩ :=
    exists_linearIndepOn_id_extension hs₁_li (Set.subset_univ s₁)
  obtain ⟨t₂, _, hs₂t₂, hspan₂, hli₂'⟩ :=
    exists_linearIndepOn_id_extension hs₂_li (Set.subset_univ s₂)
  let B₁ : Module.Basis t₁ (ZMod 2) (Fin n → ZMod 2) :=
    Module.Basis.mk hli₁' (fun x _ => by
      simpa [Subtype.range_coe] using hspan₁ (Set.mem_univ x))
  let B₂ : Module.Basis t₂ (ZMod 2) (Fin n → ZMod 2) :=
    Module.Basis.mk hli₂' (fun x _ => by
      simpa [Subtype.range_coe] using hspan₂ (Set.mem_univ x))
  have hcard_s₁ : Fintype.card s₁ = t := by
    let e : X₁ ≃ s₁ :=
      Equiv.ofBijective (fun x => ⟨bitToF2Equiv n x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x y hxy => Subtype.ext ((bitToF2Equiv n).injective (congrArg Subtype.val hxy)),
          fun ⟨v, x, hx, hv⟩ => ⟨⟨x, hx⟩, Subtype.ext hv⟩⟩
    rw [← Fintype.card_congr e, Fintype.card_coe, hX₁]
  have hcard_s₂ : Fintype.card s₂ = t := by
    let e : X₂ ≃ s₂ :=
      Equiv.ofBijective (fun x => ⟨bitToF2Equiv n x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x y hxy => Subtype.ext ((bitToF2Equiv n).injective (congrArg Subtype.val hxy)),
          fun ⟨v, x, hx, hv⟩ => ⟨⟨x, hx⟩, Subtype.ext hv⟩⟩
    rw [← Fintype.card_congr e, Fintype.card_coe, hX₂]
  have hcard_t₁ : Fintype.card t₁ = n := by
    have := Module.finrank_eq_card_basis B₁
    simpa [Module.finrank_pi] using this.symm
  have hcard_t₂ : Fintype.card t₂ = n := by
    have := Module.finrank_eq_card_basis B₂
    simpa [Module.finrank_pi] using this.symm
  let t₁_s : Finset t₁ := Finset.univ.filter fun v => v.1 ∈ s₁
  let t₂_s : Finset t₂ := Finset.univ.filter fun v => v.1 ∈ s₂
  have ht₁_s_card : t₁_s.card = t := by
    let e : t₁_s ≃ s₁ :=
      { toFun := fun ⟨⟨v, _⟩, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
        invFun := fun ⟨v, hv⟩ => ⟨⟨v, hs₁t₁ hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, hcard_s₁]
  have ht₂_s_card : t₂_s.card = t := by
    let e : t₂_s ≃ s₂ :=
      { toFun := fun ⟨⟨v, _⟩, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
        invFun := fun ⟨v, hv⟩ => ⟨⟨v, hs₂t₂ hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, hcard_s₂]
  have hcard_compl : (t₁_sᶜ : Finset t₁).card = (t₂_sᶜ : Finset t₂).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_t₁, hcard_t₂, ht₁_s_card, ht₂_s_card]
  let e_in : {v : t₁ // v ∈ t₁_s} ≃ {v : t₂ // v ∈ t₂_s} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, ht₁_s_card, ht₂_s_card])
  let e_out : {v : t₁ // v ∉ t₁_s} ≃ {v : t₂ // v ∉ t₂_s} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {v : t₁ // v ∉ t₁_s} = (t₁_sᶜ : Finset t₁).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp
      have h2 : Fintype.card {v : t₂ // v ∉ t₂_s} = (t₂_sᶜ : Finset t₂).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp
      rw [h1, h2, hcard_compl])
  let eBasis : t₁ ≃ t₂ :=
    (Equiv.sumCompl (· ∈ t₁_s)).symm.trans ((Equiv.sumCongr e_in e_out).trans
      (Equiv.sumCompl (· ∈ t₂_s)))
  let L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := B₁.equiv B₂ eBasis
  have hL_image : L '' s₁ = s₂ := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvt : v ∈ t₁ := hs₁t₁ hv
      have hv_in : ⟨v, hvt⟩ ∈ t₁_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hLv : L v = (e_in ⟨⟨v, hvt⟩, hv_in⟩).1.1 := by
        have hB1 : B₁ ⟨v, hvt⟩ = v := by simp [B₁]
        have hL1 : L (B₁ ⟨v, hvt⟩) = B₂ (eBasis ⟨v, hvt⟩) := by
          simp only [L, Module.Basis.equiv_apply]
        rw [hB1] at hL1
        rw [hL1]
        have hEB : eBasis ⟨v, hvt⟩ = (e_in ⟨⟨v, hvt⟩, hv_in⟩).1 := by
          simp [eBasis, Equiv.sumCompl, hv_in]
        rw [hEB]
        simp [B₂]
      rw [hLv]
      exact (Finset.mem_filter.mp (e_in ⟨⟨v, hvt⟩, hv_in⟩).2).2
    · intro hw
      have hwt : w ∈ t₂ := hs₂t₂ hw
      have hw_in : ⟨w, hwt⟩ ∈ t₂_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      let u := e_in.symm ⟨⟨w, hwt⟩, hw_in⟩
      refine ⟨u.1.1, (Finset.mem_filter.mp u.2).2, ?_⟩
      have hB1 : B₁ u.1 = u.1.1 := by simp [B₁]
      rw [← hB1]
      simp only [L, Module.Basis.equiv_apply]
      have hEB : eBasis u.1 = ⟨w, hwt⟩ := by
        simp [eBasis, Equiv.sumCompl, u.2, u]
      rw [hEB]
      simp [B₂]
  let eSub : {S : SubspaceDim n d // X₁ ⊆ subspaceBitstrings S} ≃
      {S : SubspaceDim n d // X₂ ⊆ subspaceBitstrings S} :=
    { toFun := fun ⟨S, hS⟩ =>
        ⟨⟨S.1.map L.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq, S.2]⟩, by
          intro x hx
          have hx_s2 : bitToF2Equiv n x ∈ s₂ := ⟨x, hx, rfl⟩
          rw [← hL_image] at hx_s2
          obtain ⟨v, ⟨y, hy, rfl⟩, hLy⟩ := hx_s2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨bitToF2Equiv n y, (Finset.mem_filter.mp (hS hy)).2, hLy⟩⟩
      invFun := fun ⟨S, hS⟩ =>
        ⟨⟨S.1.map L.symm.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq, S.2]⟩, by
          intro x hx
          have hx_s1 : bitToF2Equiv n x ∈ s₁ := ⟨x, hx, rfl⟩
          have hLx_s2 : L (bitToF2Equiv n x) ∈ s₂ := hL_image ▸ ⟨_, hx_s1, rfl⟩
          obtain ⟨y, hy, hLy⟩ := hLx_s2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          refine ⟨bitToF2Equiv n y, (Finset.mem_filter.mp (hS hy)).2, ?_⟩
          simpa using congrArg L.symm hLy⟩
      left_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext; apply Subtype.ext
        ext v; simp
      right_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext; apply Subtype.ext
        ext v; simp }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_congr eSub]


end Papers.arxiv_2507_18796
