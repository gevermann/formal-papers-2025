module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import Papers.arxiv_2510_03645.BinaryFieldGaussElim
public import Papers.arxiv_2510_03645.ClassicalLowerBound

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.ReedSolomon

/-!
# The 𝔽₂-Dual of the Yamakawa–Zhandry Folded Reed–Solomon Code

This module characterizes the binary (`𝔽₂`) dual code `yzDualCode n` of `yzCode n` under the
power-basis bit encoding `yzCodewordEquiv n`, using the nondegenerate `ZMod 2`-bilinear pairing
`(x, y) ↦ tr₀ (x * y)` on `Cslib.BinaryField w` together with Lagrange Euclidean duality for
Reed–Solomon codes (`TauCeti.euclideanDual_reedSolomonCode`). It constructs an explicit
polynomial-time bijection `yzDualEncode n : BitString (yzDualBits n) → BitString (yzOutBits n)`
onto `yzDualCode n`, proves its block minimum distance `≥ n - n / 8`, and compiles the encoder to
a uniform polynomial-size De Morgan circuit family.

## Main definitions

* `Papers.arxiv_2510_03645.yzDualDim`, `yzDualBits`: dual polynomial dimension `4 n²` and bit
  dimension `4 n² w`.
* `Papers.arxiv_2510_03645.yzDualCode`: the `𝔽₂`-dual code finset inside
  `BitString (yzOutBits n)`.
* `Papers.arxiv_2510_03645.bfPairMap`: `ZMod 2`-linear pairing isomorphism on `BinaryField w`.
* `Papers.arxiv_2510_03645.yzDualEncode`, `yzDualEncodeBits`: mathematical and computable
  polynomial-time encoders for `yzDualCode n`.
* `Papers.arxiv_2510_03645.blockHWBits`: block Hamming weight on `BitString (yzOutBits n)`.

## Main results

* `Papers.arxiv_2510_03645.yzDualEncode_mem_yzDualCode`, `injective_yzDualEncode`,
  `surjective_yzDualEncode`, `card_yzDualCode`: exact bijection onto `yzDualCode n` and
  cardinality `2 ^ (4 n² w)`.
* `Papers.arxiv_2510_03645.blockHWBits_yzDualCode_ge`: every nonzero dual codeword has block
  Hamming weight at least `n - n / 8`.
* `Papers.arxiv_2510_03645.yzDualEncodeBits_eq`, `computableInPolyTime_yzDualEncodeBits`,
  `exists_uniformCircuit_yzDualEncode`: exact bit-level agreement and uniform circuit compilation.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BinaryField Cslib.BitString InformationTheory TauCeti
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

private theorem list_sum_map_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  have h : (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [h, List.sum_ofFn]

/-! ### 1. Dimensions, block Hamming weight on bit strings, and the `𝔽₂`-dual code -/

/-- Polynomial degree bound `K^⊥ = 4 n²` of the dual code of `yzCode n`. -/
def yzDualDim (n : ℕ) : ℕ :=
  4 * n ^ 2

/-- Bit dimension `k^⊥ = 4 n² w` of the `𝔽₂`-dual code of `yzCode n`. -/
def yzDualBits (n : ℕ) : ℕ :=
  yzDualDim n * yzFieldDeg n

theorem yzDualDim_eq (n : ℕ) : yzDualDim n = 4 * n ^ 2 := by rfl

theorem yzDualBits_eq (n : ℕ) : yzDualBits n = yzDualDim n * yzFieldDeg n := by rfl

/-- Index equivalence `Fin n × Fin (yzBlockBits n) ≃ Fin (yzOutBits n)`. -/
def yzOutIdxEquiv (n : ℕ) : Fin n × Fin (yzBlockBits n) ≃ Fin (yzOutBits n) :=
  finProdFinEquiv.trans (finCongr (yzOutBits_eq n).symm)

/-- Index equivalence `Fin (yzFolding n) × Fin (yzFieldDeg n) ≃ Fin (yzBlockBits n)`. -/
def yzBlockIdxEquiv (n : ℕ) : Fin (yzFolding n) × Fin (yzFieldDeg n) ≃ Fin (yzBlockBits n) :=
  finProdFinEquiv.trans (finCongr (yzBlockBits_eq n).symm)

theorem yzOutIdxEquiv_val (n : ℕ) (i : Fin n) (j : Fin (yzBlockBits n)) :
    (yzOutIdxEquiv n (i, j) : ℕ) = i.val * yzBlockBits n + j.val := by
  simp only [yzOutIdxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
    Equiv.coe_fn_mk]
  ring

theorem yzBlockIdxEquiv_val (n : ℕ) (j : Fin (yzFolding n)) (k : Fin (yzFieldDeg n)) :
    (yzBlockIdxEquiv n (j, k) : ℕ) = j.val * yzFieldDeg n + k.val := by
  simp only [yzBlockIdxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
    Equiv.coe_fn_mk]
  ring

theorem yzCodewordEquiv_apply_idx (n : ℕ)
    (c : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n))
    (i : Fin n) (j : Fin (yzFolding n)) (k : Fin (yzFieldDeg n)) :
    yzCodewordEquiv n c (yzOutIdxEquiv n (i, yzBlockIdxEquiv n (j, k))) =
      BinaryField.equivBits (yzFieldDeg_ne_zero n) (c i j) k := by
  simp only [yzOutIdxEquiv, yzBlockIdxEquiv, Equiv.trans_apply, yzCodewordEquiv_apply,
    yzBlockEquiv_apply]

/-- The `𝔽₂`-dual code of `yzCode n` inside `BitString (yzOutBits n)`: all bit strings orthogonal
modulo 2 to every encoded codeword of `yzCode n`. -/
noncomputable def yzDualCode (n : ℕ) : Finset (BitString (yzOutBits n)) := by
  classical
  exact Finset.univ.filter fun y => ∀ c ∈ yzCode n, (yzCodewordEquiv n c ⬝ᵥ y) = false

theorem mem_yzDualCode {n : ℕ} {y : BitString (yzOutBits n)} :
    y ∈ yzDualCode n ↔ ∀ c ∈ yzCode n, (yzCodewordEquiv n c ⬝ᵥ y) = false := by
  classical
  simp [yzDualCode]

/-- Block Hamming weight of a bit string `x : BitString (yzOutBits n)`: number of blocks
`i : Fin n` containing at least one `true` bit. -/
noncomputable def blockHWBits (n : ℕ) (x : BitString (yzOutBits n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin (yzBlockBits n), x (yzOutIdxEquiv n (i, j)) = true).card

theorem blockHWBits_yzCodewordEquiv {n : ℕ}
    (c : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n)) :
    blockHWBits n (yzCodewordEquiv n c) = blockHammingWeight c := by
  classical
  rw [blockHWBits, blockHammingWeight_eq]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩ h0
    have hbit : yzCodewordEquiv n c (yzOutIdxEquiv n (i, j)) = yzBlockEquiv n (c i) j :=
      yzCodewordEquiv_apply n c i j
    rw [hbit, h0, yzBlockEquiv_zero] at hj
    exact Bool.false_ne_true hj
  · intro hne
    have hne_blk : yzBlockEquiv n (c i) ≠ 0 := fun h0 =>
      hne ((yzBlockEquiv n).injective (h0.trans (yzBlockEquiv_zero n).symm))
    have hex : ∃ j : Fin (yzBlockBits n), yzBlockEquiv n (c i) j ≠ false := by
      by_contra hall
      push Not at hall
      exact hne_blk (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    rw [yzOutIdxEquiv, Equiv.trans_apply, yzCodewordEquiv_apply]
    cases h : yzBlockEquiv n (c i) j <;> simp_all

/-! ### 2. Nondegenerate `ZMod 2`-bilinear pairing on `BinaryField w` -/

/-- Coordinate-0 `ZMod 2`-linear functional `tr₀(x) = (basis.repr x) 0` on `BinaryField w`. -/
noncomputable def bfTr0 {w : ℕ} (hw : w ≠ 0) : BinaryField w →ₗ[ZMod 2] ZMod 2 where
  toFun x := (BinaryField.basis hw).repr x ⟨0, Nat.pos_of_ne_zero hw⟩
  map_add' x y := by simp
  map_smul' c x := by simp

theorem bfTr0_apply {w : ℕ} (hw : w ≠ 0) (x : BinaryField w) :
    bfTr0 hw x = (BinaryField.basis hw).repr x ⟨0, Nat.pos_of_ne_zero hw⟩ := by
  rfl

theorem bfTr0_one {w : ℕ} (hw : w ≠ 0) : bfTr0 hw 1 = 1 := by
  have h1 : (1 : BinaryField w) = BinaryField.basis hw ⟨0, Nat.pos_of_ne_zero hw⟩ := by
    rw [BinaryField.basis_apply, pow_zero]
  rw [bfTr0, LinearMap.coe_mk, AddHom.coe_mk, h1, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The `ZMod 2`-linear map sending `y` to the element whose `u`-th power-basis coordinate is
`tr₀(B_u * y)`. -/
noncomputable def bfPairLin {w : ℕ} (hw : w ≠ 0) : BinaryField w →ₗ[ZMod 2] BinaryField w where
  toFun y := ∑ u : Fin w, bfTr0 hw (BinaryField.basis hw u * y) • BinaryField.basis hw u
  map_add' y₁ y₂ := by
    simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [mul_smul_comm, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem repr_bfPairLin {w : ℕ} (hw : w ≠ 0) (y : BinaryField w) (u : Fin w) :
    (BinaryField.basis hw).repr (bfPairLin hw y) u =
      bfTr0 hw (BinaryField.basis hw u * y) := by
  simp [bfPairLin, Finsupp.single_apply]

theorem injective_bfPairLin {w : ℕ} (hw : w ≠ 0) : Function.Injective (bfPairLin hw) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  by_contra hy0
  have hbasis : ∀ u : Fin w, bfTr0 hw (BinaryField.basis hw u * y) = 0 := by
    intro u
    rw [← repr_bfPairLin hw y u, hy, map_zero, Finsupp.zero_apply]
  have hall : ∀ z : BinaryField w, bfTr0 hw (z * y) = 0 := by
    intro z
    rw [← (BinaryField.basis hw).sum_repr z, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun u _ => by
      rw [smul_mul_assoc, map_smul, hbasis u, smul_zero]
  have h1 := hall y⁻¹
  rw [inv_mul_cancel₀ hy0, bfTr0_one hw] at h1
  exact one_ne_zero h1

/-- Bundled `ZMod 2`-linear equivalence `bfPairMap hw : BinaryField w ≃ₗ[ZMod 2] BinaryField w`. -/
noncomputable def bfPairMap {w : ℕ} (hw : w ≠ 0) : BinaryField w ≃ₗ[ZMod 2] BinaryField w :=
  LinearEquiv.ofBijective (bfPairLin hw)
    (Finite.injective_iff_bijective.mp (injective_bfPairLin hw))

theorem bfPairMap_apply {w : ℕ} (hw : w ≠ 0) (y : BinaryField w) :
    bfPairMap hw y = bfPairLin hw y := by
  unfold bfPairMap
  rfl

theorem bitEquiv_dotProduct_equivBits_bfPairMap {w : ℕ} (hw : w ≠ 0) (x y : BinaryField w) :
    bitEquiv.symm (BinaryField.equivBits hw x ⬝ᵥ BinaryField.equivBits hw (bfPairMap hw y)) =
      bfTr0 hw (x * y) := by
  have hdot :
      bitEquiv.symm (BinaryField.equivBits hw x ⬝ᵥ BinaryField.equivBits hw (bfPairMap hw y)) =
      ∑ u : Fin w, (BinaryField.basis hw).repr x u *
        (BinaryField.basis hw).repr (bfPairMap hw y) u := by
    simp only [dotProduct, map_sum, map_mul, BinaryField.equivBits_apply,
      RingEquiv.symm_apply_apply]
  rw [hdot]
  calc ∑ u : Fin w, (BinaryField.basis hw).repr x u *
          (BinaryField.basis hw).repr (bfPairMap hw y) u
      = ∑ u : Fin w, (BinaryField.basis hw).repr x u *
          bfTr0 hw (BinaryField.basis hw u * y) := by
        refine Finset.sum_congr rfl fun u _ => by rw [bfPairMap_apply, repr_bfPairLin]
    _ = bfTr0 hw ((∑ u : Fin w, (BinaryField.basis hw).repr x u • BinaryField.basis hw u) * y) := by
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun u _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    _ = bfTr0 hw (x * y) := by rw [(BinaryField.basis hw).sum_repr x]

/-! ### 3. Exact `𝔽₂`-dual characterization via Lagrange GRS duality -/

/-- Flattened evaluation points `α(t) = γ^t` for `t : Fin (yzFolding n * n)`. -/
private noncomputable def yzEvalPts (n : ℕ) :
    Fin (yzFolding n * n) → BinaryField (yzFieldDeg n) :=
  fun t => (yzPrimitive n) ^ (t : ℕ)

/-- Flatten `(i, j) : Fin n × Fin (yzFolding n)` to `i * m + j : Fin (yzFolding n * n)`. -/
private def yzFlatEquiv (n : ℕ) : Fin n × Fin (yzFolding n) ≃ Fin (yzFolding n * n) :=
  finProdFinEquiv.trans (finCongr (mul_comm n (yzFolding n)))

private theorem val_yzFlatEquiv (n : ℕ) (i : Fin n) (j : Fin (yzFolding n)) :
    ((yzFlatEquiv n (i, j) : Fin (yzFolding n * n)) : ℕ) = (i : ℕ) * yzFolding n + (j : ℕ) := by
  simp [yzFlatEquiv, finProdFinEquiv]
  ring

/-- Nodal weight units `w_{i, j} = ∏_{s ≠ i*m+j} (γ^{i*m+j} - γ^s)⁻¹` for `yzCode n`. -/
noncomputable def yzNodalUnit (n : ℕ) (i : Fin n) (j : Fin (yzFolding n)) :
    (BinaryField (yzFieldDeg n))ˣ :=
  grsNodalUnit (injective_yzPrimitive_pow n) (yzFlatEquiv n (i, j))

/-- Unfolded dot product of two bit-encoded `yzCode n` words equals the sum of per-symbol dot
products. -/
private theorem dotProduct_yzCodewordEquiv {n : ℕ}
    (c d : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n)) :
    bitEquiv.symm (yzCodewordEquiv n c ⬝ᵥ yzCodewordEquiv n d) =
      ∑ i : Fin n, ∑ j : Fin (yzFolding n),
        bitEquiv.symm (BinaryField.equivBits (yzFieldDeg_ne_zero n) (c i j) ⬝ᵥ
          BinaryField.equivBits (yzFieldDeg_ne_zero n) (d i j)) := by
  simp only [dotProduct, map_sum, map_mul]
  rw [← Equiv.sum_comp (yzOutIdxEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (yzBlockIdxEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [yzOutIdxEquiv, yzBlockIdxEquiv, Equiv.trans_apply, yzCodewordEquiv_apply,
    yzBlockEquiv_apply]

/-- **Exact `𝔽₂`-dual characterization**: `yzCodewordEquiv n (fun i j => bfPairMap _ (y i j))` lies
in `yzDualCode n` if and only if `y` is a weighted evaluation `(yzNodalUnit n i j) * g(γ^{i*m+j})`
for some polynomial `g` of degree strictly less than `4 n²`. -/
theorem mem_yzDualCode_iff {n : ℕ}
    (y : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n)) :
    yzCodewordEquiv n (fun i j => bfPairMap (yzFieldDeg_ne_zero n) (y i j)) ∈ yzDualCode n ↔
      ∃ g : Polynomial (BinaryField (yzFieldDeg n)),
        g ∈ Polynomial.degreeLT (BinaryField (yzFieldDeg n)) (yzDualDim n) ∧
        ∀ (i : Fin n) (j : Fin (yzFolding n)),
          (yzNodalUnit n i j : BinaryField (yzFieldDeg n)) *
            g.eval ((yzPrimitive n) ^ ((i : ℕ) * yzFolding n + (j : ℕ))) = y i j := by
  have hw : yzFieldDeg n ≠ 0 := yzFieldDeg_ne_zero n
  let yFlat : Fin (yzFolding n * n) → BinaryField (yzFieldDeg n) :=
    fun t => y ((yzFlatEquiv n).symm t).1 ((yzFlatEquiv n).symm t).2
  have hcode_equiv : ∀ c : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n),
      c ∈ yzCode n ↔
        (fun t : Fin (yzFolding n * n) =>
          c ((yzFlatEquiv n).symm t).1 ((yzFlatEquiv n).symm t).2) ∈
          reedSolomonCode (yzEvalPts n) (yzDim n) := by
    intro c
    rw [mem_yzCode, mem_frsCode, mem_reedSolomonCode]
    refine exists_congr fun f => and_congr_right fun _ => ?_
    constructor
    · intro h t
      rcases (yzFlatEquiv n).surjective t with ⟨⟨i, j⟩, rfl⟩
      simp only [Equiv.symm_apply_apply, yzEvalPts, val_yzFlatEquiv]
      exact h i j
    · intro h i j
      have ht := h (yzFlatEquiv n (i, j))
      simpa only [Equiv.symm_apply_apply, yzEvalPts, val_yzFlatEquiv] using ht
  have htr_iff :
      yzCodewordEquiv n (fun i j => bfPairMap hw (y i j)) ∈ yzDualCode n ↔
        yFlat ∈ Submodule.euclideanDual (reedSolomonCode (yzEvalPts n) (yzDim n)) := by
    rw [mem_yzDualCode, Submodule.mem_euclideanDual]
    constructor
    · intro h x hx
      let c : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n) :=
        fun i j => x (yzFlatEquiv n (i, j))
      have hc : c ∈ yzCode n := by
        rw [hcode_equiv]
        convert hx using 1
        funext t; simp [c]
      by_contra hne
      set s := (x ⬝ᵥ yFlat)⁻¹
      have hsc : (s • c) ∈ yzCode n :=
        mem_yzCode.mpr (Submodule.smul_mem _ s (mem_yzCode.mp hc))
      have hdot0 : yzCodewordEquiv n (s • c) ⬝ᵥ
          yzCodewordEquiv n (fun i j => bfPairMap hw (y i j)) = false := h (s • c) hsc
      have htr0 : bitEquiv.symm (yzCodewordEquiv n (s • c) ⬝ᵥ
          yzCodewordEquiv n (fun i j => bfPairMap hw (y i j))) = 0 := by
        rw [hdot0, bitEquiv_symm_false]
      rw [dotProduct_yzCodewordEquiv] at htr0
      simp_rw [bitEquiv_dotProduct_equivBits_bfPairMap hw, ← map_sum] at htr0
      have hsum : (∑ i : Fin n, ∑ j : Fin (yzFolding n), (s • c) i j * y i j) = 1 := by
        have h1 : (∑ i : Fin n, ∑ j : Fin (yzFolding n), (s • c) i j * y i j) =
            s * ∑ i : Fin n, ∑ j : Fin (yzFolding n), c i j * y i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
        have h2 : (∑ i : Fin n, ∑ j : Fin (yzFolding n), c i j * y i j) = x ⬝ᵥ yFlat := by
          rw [← Fintype.sum_prod_type', dotProduct, ← Equiv.sum_comp (yzFlatEquiv n)]
          refine Finset.sum_congr rfl fun p _ => by simp [c, yFlat]
        rw [h1, h2, inv_mul_cancel₀ hne]
      rw [hsum, bfTr0_one hw] at htr0
      exact one_ne_zero htr0
    · intro h c hc
      have hx := h (fun t => c ((yzFlatEquiv n).symm t).1 ((yzFlatEquiv n).symm t).2)
        ((hcode_equiv c).mp hc)
      apply bitEquiv.symm.injective
      rw [bitEquiv_symm_false, dotProduct_yzCodewordEquiv]
      simp_rw [bitEquiv_dotProduct_equivBits_bfPairMap hw, ← map_sum]
      have hsum : (∑ i : Fin n, ∑ j : Fin (yzFolding n), c i j * y i j) = 0 := by
        rw [← Fintype.sum_prod_type']
        rw [dotProduct, ← Equiv.sum_comp (yzFlatEquiv n)] at hx
        simpa [yFlat] using hx
      rw [hsum, map_zero]
  rw [htr_iff]
  unfold yzEvalPts
  rw [euclideanDual_reedSolomonCode (injective_yzPrimitive_pow n) (by
    simpa [Fintype.card_fin] using yzDim_le_folding_mul n)]
  have hdim_sub : Fintype.card (Fin (yzFolding n * n)) - yzDim n = yzDualDim n := by
    rw [Fintype.card_fin, yzFolding_eq, yzDim_eq, yzDualDim_eq]
    have : 32 * n * n = 32 * n ^ 2 := by ring
    omega
  rw [hdim_sub, mem_grsCode]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  constructor
  · intro h i j
    have ht := h (yzFlatEquiv n (i, j))
    simpa only [yFlat, Equiv.symm_apply_apply, yzNodalUnit, yzEvalPts, val_yzFlatEquiv] using ht
  · intro h t
    rcases (yzFlatEquiv n).surjective t with ⟨⟨i, j⟩, rfl⟩
    simpa only [yFlat, Equiv.symm_apply_apply, yzNodalUnit, yzEvalPts, val_yzFlatEquiv] using h i j

/-! ### 4. Bijective `𝔽₂`-dual encoder and minimum block Hamming distance -/

/-- Index equivalence `Fin (yzDualDim n) × Fin (yzFieldDeg n) ≃ Fin (yzDualBits n)`. -/
def yzDualMsgIdxEquiv (n : ℕ) :
    Fin (yzDualDim n) × Fin (yzFieldDeg n) ≃ Fin (yzDualBits n) :=
  finProdFinEquiv.trans (finCongr (yzDualBits_eq n).symm)

theorem yzDualMsgIdxEquiv_val (n : ℕ) (d : Fin (yzDualDim n)) (k : Fin (yzFieldDeg n)) :
    (yzDualMsgIdxEquiv n (d, k) : ℕ) = d.val * yzFieldDeg n + k.val := by
  simp only [yzDualMsgIdxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
    Equiv.coe_fn_mk]
  ring

/-- Unpack `BitString (yzDualBits n)` to a coefficient vector
`Fin (yzDualDim n) → BinaryField w`. -/
noncomputable def yzDualMsgEquiv (n : ℕ) :
    BitString (yzDualBits n) ≃ (Fin (yzDualDim n) → BinaryField (yzFieldDeg n)) :=
  (Equiv.piCongrLeft' (fun _ => Bool) (yzDualMsgIdxEquiv n)).symm.trans
    ((Equiv.curry (Fin (yzDualDim n)) (Fin (yzFieldDeg n)) Bool).trans
      (Equiv.piCongrRight fun _ => (BinaryField.equivBits (yzFieldDeg_ne_zero n)).symm.toEquiv))

theorem equivBits_yzDualMsgEquiv (n : ℕ) (u : BitString (yzDualBits n))
    (d : Fin (yzDualDim n)) (k : Fin (yzFieldDeg n)) :
    BinaryField.equivBits (yzFieldDeg_ne_zero n) (yzDualMsgEquiv n u d) k =
      u (yzDualMsgIdxEquiv n (d, k)) := by
  simp [yzDualMsgEquiv]

/-- Construct the degree-`< yzDualDim n` polynomial from a bit message `u`. -/
noncomputable def yzDualPoly (n : ℕ) (u : BitString (yzDualBits n)) :
    Polynomial.degreeLT (BinaryField (yzFieldDeg n)) (yzDualDim n) :=
  (Polynomial.degreeLTEquiv (BinaryField (yzFieldDeg n)) (yzDualDim n)).symm (yzDualMsgEquiv n u)

theorem degreeLTEquiv_yzDualPoly (n : ℕ) (u : BitString (yzDualBits n)) :
    Polynomial.degreeLTEquiv (BinaryField (yzFieldDeg n)) (yzDualDim n) (yzDualPoly n u) =
      yzDualMsgEquiv n u := by
  simp [yzDualPoly]

/-- Mathematical `𝔽₂`-dual encoder `BitString (yzDualBits n) → BitString (yzOutBits n)` sending
a `4 n² w`-bit message `u` to its encoded codeword in `yzDualCode n`. -/
noncomputable def yzDualEncode (n : ℕ) (u : BitString (yzDualBits n)) :
    BitString (yzOutBits n) :=
  yzCodewordEquiv n fun i j =>
    bfPairMap (yzFieldDeg_ne_zero n)
      ((yzNodalUnit n i j : BinaryField (yzFieldDeg n)) *
        (yzDualPoly n u).1.eval ((yzPrimitive n) ^ ((i : ℕ) * yzFolding n + (j : ℕ))))

theorem yzCodewordEquiv_symm_yzDualEncode (n : ℕ) (u : BitString (yzDualBits n))
    (i : Fin n) (j : Fin (yzFolding n)) :
    (yzCodewordEquiv n).symm (yzDualEncode n u) i j =
      bfPairMap (yzFieldDeg_ne_zero n)
        ((yzNodalUnit n i j : BinaryField (yzFieldDeg n)) *
          (yzDualPoly n u).1.eval ((yzPrimitive n) ^ ((i : ℕ) * yzFolding n + (j : ℕ)))) := by
  rw [yzDualEncode, Equiv.symm_apply_apply]

theorem yzDualEncode_mem_yzDualCode (n : ℕ) (u : BitString (yzDualBits n)) :
    yzDualEncode n u ∈ yzDualCode n :=
  (mem_yzDualCode_iff _).mpr ⟨(yzDualPoly n u).1, (yzDualPoly n u).2, fun _ _ => rfl⟩

theorem yzDualEncode_add (n : ℕ) (u v : BitString (yzDualBits n)) :
    yzDualEncode n (u + v) = yzDualEncode n u + yzDualEncode n v := by
  have hmsg : yzDualMsgEquiv n (u + v) = yzDualMsgEquiv n u + yzDualMsgEquiv n v := by
    funext d
    apply (BinaryField.equivBits (yzFieldDeg_ne_zero n)).injective
    change BinaryField.equivBits (yzFieldDeg_ne_zero n) (yzDualMsgEquiv n (u + v) d) =
      BinaryField.equivBits (yzFieldDeg_ne_zero n) (yzDualMsgEquiv n u d + yzDualMsgEquiv n v d)
    rw [map_add (BinaryField.equivBits (yzFieldDeg_ne_zero n))]
    funext k
    rw [Pi.add_apply, equivBits_yzDualMsgEquiv, equivBits_yzDualMsgEquiv,
      equivBits_yzDualMsgEquiv, Pi.add_apply]
  have hpoly : yzDualPoly n (u + v) = yzDualPoly n u + yzDualPoly n v := by
    simp only [yzDualPoly, hmsg, map_add]
  unfold yzDualEncode
  rw [← yzCodewordEquiv_add]
  congr 1
  funext i j
  rw [hpoly, Submodule.coe_add, Polynomial.eval_add, mul_add, map_add, Pi.add_apply, Pi.add_apply]

theorem yzDualEncode_zero (n : ℕ) : yzDualEncode n 0 = 0 := by
  have h := yzDualEncode_add n 0 0
  rw [add_zero] at h
  funext idx
  have hi := congrFun h idx
  simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor] at hi ⊢
  cases h0 : yzDualEncode n 0 idx <;> simp_all

theorem injective_yzDualEncode (n : ℕ) : Function.Injective (yzDualEncode n) := by
  intro u₁ u₂ heq
  have h1 : ∀ i j,
      (yzNodalUnit n i j : BinaryField (yzFieldDeg n)) *
        (yzDualPoly n u₁).1.eval ((yzPrimitive n) ^ ((i : ℕ) * yzFolding n + (j : ℕ))) =
      (yzNodalUnit n i j : BinaryField (yzFieldDeg n)) *
        (yzDualPoly n u₂).1.eval ((yzPrimitive n) ^ ((i : ℕ) * yzFolding n + (j : ℕ))) := by
    intro i j
    have hpair := congrFun (congrFun ((yzCodewordEquiv n).injective heq) i) j
    exact (bfPairMap (yzFieldDeg_ne_zero n)).injective hpair
  have heval : ∀ t : Fin (yzFolding n * n),
      (yzDualPoly n u₁).1.eval ((yzPrimitive n) ^ (t : ℕ)) =
      (yzDualPoly n u₂).1.eval ((yzPrimitive n) ^ (t : ℕ)) := by
    intro t
    rcases (yzFlatEquiv n).surjective t with ⟨⟨i, j⟩, rfl⟩
    have hij := Units.mul_right_inj (yzNodalUnit n i j) |>.mp (h1 i j)
    rw [val_yzFlatEquiv]
    exact hij
  have hgrs := injective_grsEvalLinearMap (injective_yzPrimitive_pow n) 1 (k := yzDualDim n)
    (by
      rw [Fintype.card_fin, yzDualDim_eq, yzFolding_eq]
      have : 32 * n * n = 32 * n ^ 2 := by ring
      omega)
  have hpoly_eq : yzDualPoly n u₁ = yzDualPoly n u₂ := hgrs (funext fun t => by
    simpa [grsEvalLinearMap_apply] using heval t)
  exact (yzDualMsgEquiv n).injective
    ((Polynomial.degreeLTEquiv (BinaryField (yzFieldDeg n)) (yzDualDim n)).symm.injective
      hpoly_eq)

theorem surjective_yzDualEncode (n : ℕ) :
    ∀ y ∈ yzDualCode n, ∃ u : BitString (yzDualBits n), yzDualEncode n u = y := by
  intro y hy
  let c : Fin n → Fin (yzFolding n) → BinaryField (yzFieldDeg n) :=
    fun i j => (bfPairMap (yzFieldDeg_ne_zero n)).symm ((yzCodewordEquiv n).symm y i j)
  have hy_eq : yzCodewordEquiv n (fun i j => bfPairMap (yzFieldDeg_ne_zero n) (c i j)) = y := by
    have : (fun i j => bfPairMap (yzFieldDeg_ne_zero n) (c i j)) = (yzCodewordEquiv n).symm y := by
      funext i j; simp [c]
    rw [this, Equiv.apply_symm_apply]
  obtain ⟨g, hg, hgeval⟩ := (mem_yzDualCode_iff c).mp (hy_eq.symm ▸ hy)
  let u := (yzDualMsgEquiv n).symm
    (Polynomial.degreeLTEquiv (BinaryField (yzFieldDeg n)) (yzDualDim n) ⟨g, hg⟩)
  refine ⟨u, ?_⟩
  have hpoly : yzDualPoly n u = ⟨g, hg⟩ := by
    simp [yzDualPoly, u]
  rw [← hy_eq]
  unfold yzDualEncode
  congr 1
  funext i j
  rw [hpoly, hgeval i j]

theorem card_yzDualCode (n : ℕ) : (yzDualCode n).card = 2 ^ yzDualBits n := by
  have himg : Finset.univ.image (yzDualEncode n) = yzDualCode n := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ yzDualEncode_mem_yzDualCode n u, surjective_yzDualEncode n y⟩
  rw [← himg, Finset.card_image_of_injective _ (injective_yzDualEncode n), Finset.card_univ,
    BitString.card]

/-- **Minimum block Hamming distance of `yzDualCode n`**: every nonzero dual codeword has block
Hamming weight at least `n - n / 8` (at least `7 n / 8`). -/
theorem blockHWBits_yzDualCode_ge {n : ℕ} (_hn : 1 ≤ n) {v : BitString (yzOutBits n)}
    (hv : v ∈ yzDualCode n) (hv0 : v ≠ 0) :
    n - n / 8 ≤ blockHWBits n v := by
  classical
  obtain ⟨u, rfl⟩ := surjective_yzDualEncode n v hv
  have hu0 : u ≠ 0 := fun h => hv0 (by rw [h, yzDualEncode_zero])
  have hf0 : yzDualPoly n u ≠ 0 := by
    intro h0
    have hzero : yzDualPoly n u = yzDualPoly n 0 := by
      rw [h0]
      have hmsg0 : yzDualMsgEquiv n 0 = 0 := by
        funext d
        apply (BinaryField.equivBits (yzFieldDeg_ne_zero n)).injective
        funext k
        rw [equivBits_yzDualMsgEquiv, Pi.zero_apply, Pi.zero_apply, map_zero, Pi.zero_apply]
      simp [yzDualPoly, hmsg0]
    exact hu0 ((yzDualMsgEquiv n).injective
      ((Polynomial.degreeLTEquiv _ _).symm.injective hzero))
  have hblk_eq : blockHWBits n (yzDualEncode n u) =
      blockHammingWeight (frsEncode (yzPrimitive n) (yzFolding n) n (yzDualPoly n u).1) := by
    rw [yzDualEncode, blockHWBits_yzCodewordEquiv, blockHammingWeight_eq, blockHammingWeight_eq]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hne h0 <;> apply hne <;> funext j
    · have hj := congrFun h0 j
      rw [Pi.zero_apply, frsEncode_apply] at hj
      simp [hj]
    · have hj := congrFun h0 j
      rw [Pi.zero_apply] at hj
      have hj' := (map_eq_zero_iff _ (bfPairMap (yzFieldDeg_ne_zero n)).injective).mp hj
      have hj'' := (Units.mul_right_eq_zero (yzNodalUnit n i j)).mp hj'
      rw [frsEncode_apply]
      exact hj''
  rw [hblk_eq]
  have hzero_lt :
      yzFolding n *
        (Finset.univ.filter fun i : Fin n =>
          frsEncode (yzPrimitive n) (yzFolding n) n (yzDualPoly n u).1 i = 0).card <
      yzDualDim n :=
    card_block_eq_zero_lt_of_frsEncode (injective_yzPrimitive_pow n) (f := yzDualPoly n u) hf0
  have hzero_le :
      (Finset.univ.filter fun i : Fin n =>
        frsEncode (yzPrimitive n) (yzFolding n) n (yzDualPoly n u).1 i = 0).card ≤ n / 8 := by
    set z := (Finset.univ.filter fun i : Fin n =>
      frsEncode (yzPrimitive n) (yzFolding n) n (yzDualPoly n u).1 i = 0).card
    have hzero_lt' : 32 * n * z < 4 * n ^ 2 := by
      rw [← yzFolding_eq n, ← yzDualDim_eq n]
      exact hzero_lt
    have h1 : (4 * n) * (8 * z) < (4 * n) * n := by nlinarith
    have h2 : 8 * z < n := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hpart := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun i : Fin n => frsEncode (yzPrimitive n) (yzFolding n) n (yzDualPoly n u).1 i = 0)
  rw [Finset.card_univ, Fintype.card_fin, ← blockHammingWeight_eq] at hpart
  omega

/-! ### 5. Computable polynomial-time `𝔽₂`-dual encoder and uniform circuit family -/

/-- Compute `2 ^ (yzFieldDeg n)` as a unary natural (bounded by `64 n² + 4`). -/
def yzFieldSize (n : ℕ) : ℕ :=
  2 ^ yzFieldDeg n

theorem yzFieldSize_eq (n : ℕ) : yzFieldSize n = 2 ^ yzFieldDeg n := by rfl

/-- Apply `bfPairMap` in power-basis coordinates: bit `u` of `bfPairMap y` is the parity of
`∑_v y_v * (tab[u][v][0])`. -/
def bfPairApply (tab : List (List (List Bool))) (y : List Bool) : List Bool :=
  (List.range tab.length).map fun u =>
    ((List.range tab.length).map fun v =>
      y.getD v false && (tableEntry tab u v).getD 0 false).foldl Bool.xor false

theorem length_bfPairApply (tab : List (List (List Bool))) (y : List Bool) :
    (bfPairApply tab y).length = tab.length := by
  simp [bfPairApply]

theorem fieldOfBits_bfPairApply {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) (y : List Bool) :
    fieldOfBits (BinaryField.basis hw) (bfPairApply tab y) =
      bfPairMap hw (fieldOfBits (BinaryField.basis hw) y) := by
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [repr_fieldOfBits, bfPairMap_apply, repr_bfPairLin]
  have hget : (bfPairApply tab y).getD u false =
      ((List.range w).map fun v =>
        y.getD v false && (tableEntry tab u v).getD 0 false).foldl Bool.xor false := by
    simp [bfPairApply, htab.1, List.getD_eq_getElem?_getD, u.isLt]
  rw [hget, bitEquiv_symm_foldl_xor, List.map_map, Function.comp_def, list_sum_map_range]
  have hy_exp : fieldOfBits (BinaryField.basis hw) y =
      ∑ v : Fin w, bitEquiv.symm (y.getD v false) • BinaryField.basis hw v := rfl
  rw [hy_exp, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, htab.2 u v, bfTr0, LinearMap.coe_mk, AddHom.coe_mk,
    repr_fieldOfBits, ← map_mul]
  congr 1

/-- Compute all powers `[γ^0, γ^1, ..., γ^(N-1)]` via unary `bfPow`. -/
def bfPowList (tab : List (List (List Bool))) (γ : List Bool) (N : ℕ) : List (List Bool) :=
  (List.range N).map (bfPow tab γ)

theorem length_bfPowList (tab : List (List (List Bool))) (γ : List Bool) (N : ℕ) :
    (bfPowList tab γ N).length = N := by
  simp [bfPowList]

theorem getD_bfPowList (tab : List (List (List Bool))) (γ : List Bool) {N s : ℕ} (hs : s < N) :
    (bfPowList tab γ N).getD s [] = bfPow tab γ s := by
  simp [bfPowList, List.getD_eq_getElem?_getD, hs]

theorem mem_bfPowList_iff (tab : List (List (List Bool))) (γ : List Bool) (N : ℕ)
    (e : List Bool) :
    e ∈ bfPowList tab γ N ↔ ∃ d < N, bfPow tab γ d = e := by
  simp [bfPowList]

/-- Compute the nodal denominators `∏_{s ≠ t} (γ^t + γ^s)` for `t < N` from the precomputed
list `pows = [γ^0, ..., γ^(N-1)]`. -/
def bfNodalDenoms (tab : List (List (List Bool))) (pows : List (List Bool)) : List (List Bool) :=
  (List.range pows.length).map fun t =>
    (List.range pows.length).foldl
      (fun acc s =>
        if s == t then acc
        else fieldMul tab acc (bfAdd tab.length (pows.getD t []) (pows.getD s [])))
      (bfOne tab.length)

/-- Evaluate a polynomial with coefficient words `coeffs` at `x` via `∑_d coeffs[d] * x^d`. -/
def bfPolyEval (tab : List (List (List Bool))) (coeffs : List (List Bool)) (x : List Bool) :
    List Bool :=
  listXor tab.length
    ((List.range coeffs.length).map fun d =>
      fieldMul tab (coeffs.getD d []) (bfPow tab x d))

/-- Encode `K_d` binary-field words `uWords` into `N` binary-field words of `yzDualCode n`. -/
def yzDualEncodeWords (tab : List (List (List Bool)))
    (pows nodalWeights uWords : List (List Bool)) : List (List Bool) :=
  (List.range pows.length).map fun t =>
    bfPairApply tab
      (fieldMul tab (nodalWeights.getD t []) (bfPolyEval tab uWords (pows.getD t [])))

/-- Slice a flat bit list into `count` consecutive `w`-bit words. -/
def sliceWords (count w : ℕ) (bits : List Bool) : List (List Bool) :=
  (List.range count).map fun i =>
    (List.range w).map fun j => bits.getD (i * w + j) false

theorem length_sliceWords (count w : ℕ) (bits : List Bool) :
    (sliceWords count w bits).length = count := by
  simp [sliceWords]

theorem getD_sliceWords {count w i j : ℕ} (hi : i < count) (hj : j < w) (bits : List Bool) :
    ((sliceWords count w bits).getD i []).getD j false = bits.getD (i * w + j) false := by
  simp [sliceWords, List.getD_eq_getElem?_getD, hi, hj]

/-- Precomputed primitive element word of `Cslib.BinaryField (yzFieldDeg n)`. -/
def yzSetupPrim (n : ℕ) : List Bool :=
  bfFindPrimitive (fieldTable (yzFieldDeg n)) (yzFieldSize n)

/-- Precomputed evaluation points `[γ^0, ..., γ^(32 n² - 1)]`. -/
def yzSetupPows (n : ℕ) : List (List Bool) :=
  bfPowList (fieldTable (yzFieldDeg n)) (yzSetupPrim n) (yzFolding n * n)

/-- Precomputed nodal denominators `∏_{s ≠ t} (γ^t + γ^s)` for `t < 32 n²`. -/
def yzSetupDenoms (n : ℕ) : List (List Bool) :=
  bfNodalDenoms (fieldTable (yzFieldDeg n)) (yzSetupPows n)

/-- Precomputed nodal weights `(∏_{s ≠ t} (γ^t + γ^s))⁻¹` for `t < 32 n²`. -/
def yzSetupWeights (n : ℕ) : List (List Bool) :=
  (yzSetupDenoms n).map (bfInv (fieldTable (yzFieldDeg n)))

theorem fieldOfBits_yzSetupPows {n s : ℕ} (hs : s < yzFolding n * n) :
    fieldOfBits (BinaryField.basis (yzFieldDeg_ne_zero n)) ((yzSetupPows n).getD s []) =
      (yzPrimitive n) ^ s := by
  have hw := yzFieldDeg_ne_zero n
  have htab := isMulTable_fieldTable hw
  rw [yzSetupPows, getD_bfPowList _ _ hs, fieldOfBits_bfPow hw htab]
  rw [yzSetupPrim, yzFieldSize, fieldOfBits_bfFindPrimitive_eq_yzPrimitive]

/-- Computable polynomial-time encoder for `yzDualCode n`: maps `4 n² w` bits to `32 n² w` bits. -/
def yzDualEncodeBits (n : ℕ) (u : List Bool) : List Bool :=
  (yzDualEncodeWords (fieldTable (yzFieldDeg n)) (yzSetupPows n) (yzSetupWeights n)
    (sliceWords (yzDualDim n) (yzFieldDeg n) u)).flatten

theorem fieldOfBits_bfNodalDenoms {n : ℕ} (t : Fin (yzFolding n * n)) :
    let w := yzFieldDeg n
    let hw := yzFieldDeg_ne_zero n
    let tab := fieldTable w
    let γ := bfFindPrimitive tab (yzFieldSize n)
    let pows := bfPowList tab γ (yzFolding n * n)
    fieldOfBits (BinaryField.basis hw) ((bfNodalDenoms tab pows).getD t.val []) =
      ∏ s ∈ Finset.univ.erase t, ((yzPrimitive n) ^ (t : ℕ) - (yzPrimitive n) ^ (s : ℕ)) := by
  dsimp only
  let w := yzFieldDeg n
  have hw : w ≠ 0 := yzFieldDeg_ne_zero n
  have htab : IsMulTable (BinaryField.basis hw) (fieldTable w) := isMulTable_fieldTable hw
  let γ := bfFindPrimitive (fieldTable w) (yzFieldSize n)
  have hγ : fieldOfBits (BinaryField.basis hw) γ = yzPrimitive n :=
    fieldOfBits_bfFindPrimitive_eq_yzPrimitive n
  let N := yzFolding n * n
  let pows := bfPowList (fieldTable w) γ N
  have hpows_len : pows.length = N := by simp [pows, bfPowList]
  have hpows_get : ∀ s < N, fieldOfBits (BinaryField.basis hw) (pows.getD s []) =
      (yzPrimitive n) ^ s := by
    intro s hs
    have hget : pows.getD s [] = bfPow (fieldTable w) γ s := by
      simp [pows, bfPowList, List.getD_eq_getElem?_getD, hs]
    rw [hget, fieldOfBits_bfPow hw htab, hγ]
  have hget_denom : (bfNodalDenoms (fieldTable w) pows).getD t.val [] =
      (List.range N).foldl
        (fun acc s =>
          if s == t.val then acc
          else fieldMul (fieldTable w) acc (bfAdd w (pows.getD t.val []) (pows.getD s [])))
        (bfOne w) := by
    simp [bfNodalDenoms, hpows_len, htab.1, List.getD_eq_getElem?_getD, N, t.isLt]
  change fieldOfBits (BinaryField.basis hw) ((bfNodalDenoms (fieldTable w) pows).getD t.val []) = _
  rw [hget_denom]
  have hfold := fieldOfBits_foldl_ite htab (fun s : ℕ => s == t.val)
    (fun s => bfAdd w (pows.getD t.val []) (pows.getD s [])) (List.range N) (bfOne w)
  have hfold' :
      fieldOfBits (BinaryField.basis hw)
        ((List.range N).foldl
          (fun acc s =>
            if s == t.val then acc
            else fieldMul (fieldTable w) acc (bfAdd w (pows.getD t.val []) (pows.getD s [])))
          (bfOne w)) =
      ((List.range N).filter (fun s => !decide ((s == t.val) = true)) |>.map fun s =>
        fieldOfBits (BinaryField.basis hw)
          (bfAdd w (pows.getD t.val []) (pows.getD s []))).prod := by
    simpa [fieldOfBits_bfOne hw] using hfold
  rw [hfold']
  have hnodup : ((List.range N).filter fun s => !decide ((s == t.val) = true)).Nodup :=
    List.nodup_range.filter _
  rw [← List.prod_toFinset _ hnodup]
  refine Finset.prod_bij (fun s hs => ⟨s, by
      have := List.mem_toFinset.mp hs
      rw [List.mem_filter, List.mem_range] at this
      exact this.1⟩) ?_ ?_ ?_ ?_
  · intro s hs
    have hmem := List.mem_toFinset.mp hs
    rw [List.mem_filter, List.mem_range] at hmem
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval : s = t.val := congrArg Fin.val heq
    simp [hval] at hmem
  · intro s₁ _ s₂ _ heq
    exact congrArg Fin.val heq
  · intro s hs
    have hne : s ≠ t := (Finset.mem_erase.mp hs).1
    refine ⟨s.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr s.isLt, ?_⟩), Fin.ext rfl⟩
    simp [Fin.ext_iff] at hne
    simp [hne]
  · intro s hs
    have hs_lt : s < N := (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hs)).1)
    rw [fieldOfBits_bfAdd, hpows_get t.val t.isLt, hpows_get s hs_lt, CharTwo.sub_eq_add]

theorem fieldOfBits_yzSetupDenoms {n : ℕ} (i : Fin n) (j : Fin (yzFolding n)) :
    fieldOfBits (BinaryField.basis (yzFieldDeg_ne_zero n))
      ((yzSetupDenoms n).getD (i.val * yzFolding n + j.val) []) =
      (yzNodalUnit n i j : BinaryField (yzFieldDeg n))⁻¹ := by
  have ht_lt : i.val * yzFolding n + j.val < yzFolding n * n := by
    have := i.isLt; have := j.isLt; nlinarith
  let t : Fin (yzFolding n * n) := ⟨i.val * yzFolding n + j.val, ht_lt⟩
  have hden : fieldOfBits (BinaryField.basis (yzFieldDeg_ne_zero n))
      ((yzSetupDenoms n).getD t.val []) =
      ∏ s ∈ Finset.univ.erase t, ((yzPrimitive n) ^ (t : ℕ) - (yzPrimitive n) ^ (s : ℕ)) := by
    simpa only [yzSetupDenoms, yzSetupPows, yzSetupPrim] using fieldOfBits_bfNodalDenoms t
  change fieldOfBits (BinaryField.basis (yzFieldDeg_ne_zero n))
      ((yzSetupDenoms n).getD t.val []) = _
  rw [hden]
  have hflat : yzFlatEquiv n (i, j) = t := by
    apply Fin.ext; exact val_yzFlatEquiv n i j
  rw [yzNodalUnit, hflat, coe_grsNodalUnit (injective_yzPrimitive_pow n) t,
    Finset.prod_inv_distrib, inv_inv]

theorem yzDualEncodeWords_fieldOfBits {n : ℕ}
    (uWords : List (List Bool)) (huLen : uWords.length = yzDualDim n) :
    let hw := yzFieldDeg_ne_zero n
    let outWords := yzDualEncodeWords (fieldTable (yzFieldDeg n))
      (yzSetupPows n) (yzSetupWeights n) uWords
    let u : BitString (yzDualBits n) := (yzDualMsgEquiv n).symm fun d =>
      fieldOfBits (BinaryField.basis hw) (uWords.getD d.val [])
    ∀ (i : Fin n) (j : Fin (yzFolding n)),
      fieldOfBits (BinaryField.basis hw) (outWords.getD (i.val * yzFolding n + j.val) []) =
        (yzCodewordEquiv n).symm (yzDualEncode n u) i j := by
  dsimp only
  let w := yzFieldDeg n
  have hw : w ≠ 0 := yzFieldDeg_ne_zero n
  have htab : IsMulTable (BinaryField.basis hw) (fieldTable w) := isMulTable_fieldTable hw
  let m := yzFolding n
  let N := m * n
  let pows := yzSetupPows n
  let nodalWeights := yzSetupWeights n
  let outWords := yzDualEncodeWords (fieldTable w) pows nodalWeights uWords
  let u : BitString (yzDualBits n) := (yzDualMsgEquiv n).symm fun d =>
    fieldOfBits (BinaryField.basis hw) (uWords.getD d.val [])
  have hpows_len : pows.length = N := length_bfPowList _ _ _
  have hout_len : outWords.length = N := by simp [outWords, yzDualEncodeWords, hpows_len]
  intro i j
  have ht_lt : i.val * m + j.val < N := by
    have hi := i.isLt; have hj := j.isLt
    have : i.val * m + j.val < n * m := by nlinarith
    dsimp only [N]
    linarith [mul_comm m n]
  let t : Fin N := ⟨i.val * m + j.val, ht_lt⟩
  have hget : outWords.getD t.val [] =
      bfPairApply (fieldTable w)
        (fieldMul (fieldTable w) (nodalWeights.getD t.val [])
          (bfPolyEval (fieldTable w) uWords (pows.getD t.val []))) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [outWords, yzDualEncodeWords, hpows_len]
  change fieldOfBits (BinaryField.basis hw) (outWords.getD t.val []) = _
  rw [hget, fieldOfBits_bfPairApply hw htab, fieldOfBits_fieldMul htab]
  have hpolyEval :
      fieldOfBits (BinaryField.basis hw) (bfPolyEval (fieldTable w) uWords (pows.getD t.val [])) =
        (yzDualPoly n u).1.eval ((yzPrimitive n) ^ (t : ℕ)) := by
    have hpt : fieldOfBits (BinaryField.basis hw) (pows.getD t.val []) =
        (yzPrimitive n) ^ (t : ℕ) := fieldOfBits_yzSetupPows ht_lt
    rw [bfPolyEval, htab.1, fieldOfBits_listXor, List.map_map, Function.comp_def,
      list_sum_map_range, Polynomial.eval_eq_sum_degreeLTEquiv (yzDualPoly n u).2,
      degreeLTEquiv_yzDualPoly]
    simp only [u, Equiv.apply_symm_apply]
    refine Finset.sum_bij (fun d _ => Fin.cast huLen d)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.cast_injective huLen h)
      (fun d _ => ⟨Fin.cast huLen.symm d, Finset.mem_univ _, by simp⟩)
      (fun d _ => ?_)
    rw [fieldOfBits_fieldMul htab, fieldOfBits_bfPow hw htab, hpt]
    rfl
  rw [hpolyEval]
  have hlen_d : (yzSetupDenoms n).length = N := by
    simp only [yzSetupDenoms, bfNodalDenoms, List.length_map, List.length_range]
    exact hpows_len
  have hget_nw : nodalWeights.getD t.val [] =
      bfInv (fieldTable w) ((yzSetupDenoms n).getD t.val []) := by
    rw [List.getD_eq_getElem _ _ (by simp [nodalWeights, yzSetupWeights, hlen_d]),
      List.getD_eq_getElem _ _ (by omega)]
    simp only [nodalWeights, yzSetupWeights, List.getElem_map]
    rfl
  rw [hget_nw, fieldOfBits_bfInv hw htab]
  have hden := fieldOfBits_yzSetupDenoms i j
  rw [hden, inv_inv, yzCodewordEquiv_symm_yzDualEncode]

theorem yzDualEncodeBits_eq (n : ℕ) (u : BitString (yzDualBits n)) :
    yzDualEncodeBits n (List.ofFn u) = List.ofFn (yzDualEncode n u) := by
  set w := yzFieldDeg n
  have hw : w ≠ 0 := yzFieldDeg_ne_zero n
  have htab : IsMulTable (BinaryField.basis hw) (fieldTable w) := isMulTable_fieldTable hw
  set γ := bfFindPrimitive (fieldTable w) (yzFieldSize n)
  have hγ : fieldOfBits (BinaryField.basis hw) γ = yzPrimitive n :=
    fieldOfBits_bfFindPrimitive_eq_yzPrimitive n
  set m := yzFolding n
  set N := m * n
  set pows := bfPowList (fieldTable w) γ N
  set nodalWeights := (bfNodalDenoms (fieldTable w) pows).map (bfInv (fieldTable w))
  set uWords := sliceWords (yzDualDim n) w (List.ofFn u)
  set outWords := yzDualEncodeWords (fieldTable w) pows nodalWeights uWords
  have hpows_len : pows.length = N := by simp [pows, bfPowList]
  have hout_len : outWords.length = N := by simp [outWords, yzDualEncodeWords, hpows_len]
  have hout_word_len : ∀ word ∈ outWords, word.length = w := by
    intro word hword
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hword
    rw [length_bfPairApply, htab.1]
  have hflat_len : outWords.flatten.length = yzOutBits n := by
    have hsum : (outWords.map List.length).sum = outWords.length * w := by
      have : outWords.map List.length = List.replicate outWords.length w :=
        List.ext_getElem (by simp) fun i hi _ => by
          simp [hout_word_len _ (List.getElem_mem (by simpa using hi))]
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [List.length_flatten, hsum, hout_len, yzOutBits_eq, yzBlockBits_eq]
    ring
  have huWord : ∀ d : Fin (yzDualDim n),
      fieldOfBits (BinaryField.basis hw) (uWords.getD d.val []) = yzDualMsgEquiv n u d := by
    intro d
    apply (BinaryField.equivBits hw).injective
    funext k
    rw [equivBits_fieldOfBits hw, equivBits_yzDualMsgEquiv]
    have h1 : uWords.getD d.val [] =
        (List.range w).map fun j => (List.ofFn u).getD (d.val * w + j) false := by
      simp [uWords, sliceWords, List.getD_eq_getElem?_getD, d.isLt]
    rw [h1]
    have h2 : ((List.range w).map fun j =>
        (List.ofFn u).getD (d.val * w + j) false).getD k.val false =
        (List.ofFn u).getD (d.val * w + k.val) false := by
      simp [List.getD_eq_getElem?_getD, k.isLt]
    rw [h2]
    have hlt : d.val * w + k.val < yzDualBits n := by
      rw [yzDualBits_eq]
      have hdk : (d : ℕ) * w + (k : ℕ) < yzDualDim n * w := by
        have := d.isLt; have := k.isLt; nlinarith
      exact hdk
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [yzDualMsgIdxEquiv, finProdFinEquiv, w]
    ring
  have hpolyEval : ∀ t : Fin N,
      fieldOfBits (BinaryField.basis hw) (bfPolyEval (fieldTable w) uWords (pows.getD t.val [])) =
        (yzDualPoly n u).1.eval ((yzPrimitive n) ^ (t : ℕ)) := by
    intro t
    have hpt : fieldOfBits (BinaryField.basis hw) (pows.getD t.val []) =
        (yzPrimitive n) ^ (t : ℕ) := by
      have hget : pows.getD t.val [] = bfPow (fieldTable w) γ t.val := by
        simp [pows, bfPowList, List.getD_eq_getElem?_getD, t.isLt]
      rw [hget, fieldOfBits_bfPow hw htab, hγ]
    rw [bfPolyEval, htab.1, fieldOfBits_listXor, List.map_map, Function.comp_def,
      list_sum_map_range]
    have hu_len : uWords.length = yzDualDim n := by simp [uWords, sliceWords]
    rw [Polynomial.eval_eq_sum_degreeLTEquiv (yzDualPoly n u).2]
    have hdeg_eq : Polynomial.degreeLTEquiv (BinaryField (yzFieldDeg n)) (yzDualDim n)
        (yzDualPoly n u) = yzDualMsgEquiv n u := by
      simp [yzDualPoly]
    rw [hdeg_eq]
    refine Finset.sum_bij (fun d _ => Fin.cast hu_len d)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.cast_injective hu_len h)
      (fun d _ => ⟨Fin.cast hu_len.symm d, Finset.mem_univ _, by simp⟩)
      (fun d _ => ?_)
    rw [fieldOfBits_fieldMul htab, fieldOfBits_bfPow hw htab, hpt]
    simpa using congrArg (· * ((yzPrimitive n) ^ (t : ℕ)) ^ (d : ℕ))
      (huWord (Fin.cast hu_len d))
  have houtWord : ∀ (i : Fin n) (j : Fin m),
      fieldOfBits (BinaryField.basis hw) (outWords.getD (yzFlatEquiv n (i, j)).val []) =
        bfPairMap hw
          ((yzNodalUnit n i j : BinaryField w) *
            (yzDualPoly n u).1.eval ((yzPrimitive n) ^ ((i : ℕ) * m + (j : ℕ)))) := by
    intro i j
    set t := yzFlatEquiv n (i, j)
    have ht_lt : t.val < N := t.isLt
    have hget : outWords.getD t.val [] =
        bfPairApply (fieldTable w)
          (fieldMul (fieldTable w) (nodalWeights.getD t.val [])
            (bfPolyEval (fieldTable w) uWords (pows.getD t.val []))) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [outWords, yzDualEncodeWords, hpows_len]
    rw [hget, fieldOfBits_bfPairApply hw htab, fieldOfBits_fieldMul htab, hpolyEval t]
    congr 1
    have hlen_d : (bfNodalDenoms (fieldTable w) pows).length = N := by
      simp [bfNodalDenoms, hpows_len]
    have hget_nw : nodalWeights.getD t.val [] =
        bfInv (fieldTable w) ((bfNodalDenoms (fieldTable w) pows).getD t.val []) := by
      rw [List.getD_eq_getElem _ _ (by simp [nodalWeights, hlen_d, ht_lt]),
        List.getD_eq_getElem _ _ (by omega)]
      simp [nodalWeights]
    rw [hget_nw, fieldOfBits_bfInv hw htab, fieldOfBits_bfNodalDenoms t,
      yzNodalUnit, coe_grsNodalUnit (injective_yzPrimitive_pow n) t, ← Finset.prod_inv_distrib,
      val_yzFlatEquiv n i j]
  apply List.ext_getElem (by
    simpa [yzDualEncodeBits, yzSetupWeights, yzSetupDenoms, yzSetupPows, yzSetupPrim,
      List.length_ofFn] using hflat_len)
  intro idx hidx_l hidx_r
  have hidx_lt : idx < yzOutBits n := by simpa [List.length_ofFn] using hidx_r
  rw [List.getElem_ofFn]
  have hcode_eq : yzDualEncodeBits n (List.ofFn u) = outWords.flatten := by
    simp only [yzDualEncodeBits, yzSetupWeights, yzSetupDenoms, yzSetupPows, yzSetupPrim,
      outWords, nodalWeights, pows, γ, uWords, w, m, N]
  simp only [hcode_eq]
  let ij_u := (yzOutIdxEquiv n).symm ⟨idx, hidx_lt⟩
  let i : Fin n := ij_u.1
  let j_u := (yzBlockIdxEquiv n).symm ij_u.2
  let j : Fin m := j_u.1
  let k : Fin w := j_u.2
  set t := yzFlatEquiv n (i, j)
  have hidx_eq : idx = t.val * w + k.val := by
    have h1 : (⟨idx, hidx_lt⟩ : Fin (yzOutBits n)) = yzOutIdxEquiv n (i, ij_u.2) := by
      simp [i, ij_u]
    have h2 : ij_u.2 = yzBlockIdxEquiv n (j, k) := by simp [j, k, j_u]
    have h3 : idx = i.val * (m * w) + (j.val * w + k.val) := by
      have := congrArg Fin.val (h1.trans (by rw [h2]))
      simp only [yzOutIdxEquiv, yzBlockIdxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finProdFinEquiv, Equiv.coe_fn_mk, yzBlockBits_eq] at this
      linarith
    have htval : t.val = i.val * m + j.val := val_yzFlatEquiv n i j
    rw [htval, h3]; ring
  have hflat_get :
      outWords.flatten[idx]'(by omega) = (outWords.getD t.val []).getD k.val false := by
    have hflat_idx : ∀ (l : List (List Bool)) (hl : ∀ r ∈ l, r.length = w)
        (a b : ℕ) (ha : a < l.length) (hb : b < w),
          l.flatten[a * w + b]'(by
            have hlen : l.flatten.length = l.length * w := by
              rw [List.length_flatten]
              have hmap : l.map List.length = List.replicate l.length w :=
                List.ext_getElem (by simp) fun p hp _ => by
                  simp [hl _ (List.getElem_mem (by simpa using hp))]
              rw [hmap, List.sum_replicate, smul_eq_mul]
            rw [hlen]; nlinarith) = (l.getD a []).getD b false := by
      intro l hl a b ha hb
      induction l generalizing a with
      | nil => simp at ha
      | cons hd tl ih =>
        have hhd : hd.length = w := hl hd (List.mem_cons_self ..)
        have htl : ∀ r ∈ tl, r.length = w := fun r hr => hl r (List.mem_cons_of_mem _ hr)
        cases a with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_append_left
            (by omega : b < hd.length), List.getD_eq_getElem _ _ (by omega : b < hd.length),
            List.getD_cons_zero]
        | succ a =>
          have hge : hd.length ≤ (a + 1) * w + b := by rw [hhd, Nat.add_mul, one_mul]; omega
          simp only [List.flatten_cons, List.getElem_append_right hge, List.getD_cons_succ]
          have hsub : (a + 1) * w + b - hd.length = a * w + b := by
            rw [hhd, Nat.add_mul, one_mul]; omega
          simp only [hsub]
          exact ih htl a (by simpa using ha)
    have ht_out : t.val < outWords.length := by rw [hout_len]; exact t.isLt
    have h := hflat_idx outWords hout_word_len t.val k.val ht_out k.isLt
    simpa [hidx_eq] using h
  rw [hflat_get, ← equivBits_fieldOfBits hw, houtWord i j]
  have hfin_eq : (⟨idx, hidx_lt⟩ : Fin (yzOutBits n)) =
      yzOutIdxEquiv n (i, yzBlockIdxEquiv n (j, k)) := by
    apply Fin.ext
    have htval : t.val = i.val * m + j.val := val_yzFlatEquiv n i j
    simp only [yzOutIdxEquiv, yzBlockIdxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finProdFinEquiv, Equiv.coe_fn_mk, yzBlockBits_eq]
    rw [hidx_eq, htval]; ring
  rw [hfin_eq, yzOutIdxEquiv, yzBlockIdxEquiv, Equiv.trans_apply, Equiv.trans_apply]
  unfold yzDualEncode
  rw [yzCodewordEquiv_apply, yzBlockEquiv_apply]

/-! ### 6. Polynomial-time certificate and uniform Boolean circuit family for `yzDualEncodeBits` -/

@[fun_prop]
theorem computableInPolyTime_yzFieldDeg :
    ComputableInPolyTime yzFieldDeg encUnary encUnary := by
  have h : ComputableInPolyTime (fun n => Nat.log 2 (32 * n ^ 2 + 2) + 1) encUnary encUnary := by
    fun_prop
  exact h.of_enc_eq fun n => congrArg encUnary (yzFieldDeg_eq n)

@[fun_prop]
theorem computableInPolyTime_yzFolding :
    ComputableInPolyTime yzFolding encUnary encUnary := by
  have h : ComputableInPolyTime (fun n => 32 * n) encUnary encUnary := by fun_prop
  exact h.of_enc_eq fun n => congrArg encUnary (yzFolding_eq n)

@[fun_prop]
theorem computableInPolyTime_yzDualDim :
    ComputableInPolyTime yzDualDim encUnary encUnary := by
  unfold yzDualDim
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzDualBits :
    ComputableInPolyTime yzDualBits encUnary encUnary := by
  unfold yzDualBits
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzBlockBits :
    ComputableInPolyTime yzBlockBits encUnary encUnary := by
  have h : ComputableInPolyTime (fun n => yzFolding n * yzFieldDeg n) encUnary encUnary := by
    fun_prop
  exact h.of_enc_eq fun n => congrArg encUnary (yzBlockBits_eq n)

@[fun_prop]
theorem computableInPolyTime_yzOutBits :
    ComputableInPolyTime yzOutBits encUnary encUnary := by
  have h : ComputableInPolyTime (fun n => n * yzBlockBits n) encUnary encUnary := by fun_prop
  exact h.of_enc_eq fun n => congrArg encUnary (yzOutBits_eq n)

@[fun_prop]
theorem computableInPolyTime_yzFieldSize :
    ComputableInPolyTime yzFieldSize encUnary encUnary := by
  have hiter := iterate_spec (encIn := encUnary) (encState := encUnary)
    (count := yzFieldDeg) (init := fun _ => 1) (step := fun s => 2 * s)
    computableInPolyTime_yzFieldDeg (const 1) (by fun_prop)
    (fun n i st => st = 2 ^ i ∧ st ≤ 64 * n ^ 2 + 4)
    (fun _ => ⟨rfl, by omega⟩)
    (fun n i st hi h => by
      refine ⟨by rw [h.1, pow_succ'], ?_⟩
      have hle : 2 ^ (i + 1) ≤ 2 ^ yzFieldDeg n := Nat.pow_le_pow_right (by norm_num) hi
      rw [h.1, ← pow_succ']
      exact hle.trans (two_pow_yzFieldDeg_le n))
    (size := fun n => 64 * n ^ 2 + 4)
    (PolyBounded.of_forall_le 68 2 fun n => by
      simp only [encUnary_apply, List.length_replicate]
      have : 68 * (n + 1) ^ 2 = 68 * n ^ 2 + 136 * n + 68 := by ring
      omega)
    (fun _ _ st _ h => by simpa [encUnary_apply] using h.2)
  have heq : ∀ n, (fun s => 2 * s)^[yzFieldDeg n] 1 = yzFieldSize n :=
    fun n => (hiter.2 n).1
  exact hiter.1.of_enc_eq fun n => congrArg encUnary (heq n).symm

@[fun_prop]
theorem computableInPolyTime_yzFieldTable :
    ComputableInPolyTime (fun n => fieldTable (yzFieldDeg n)) encUnary encTable := by
  have hpow2 : ComputableInPolyTime (fun n => 2 ^ (yzFieldDeg n + 1)) encUnary encUnary := by
    have h : ComputableInPolyTime (fun n => 2 * yzFieldSize n) encUnary encUnary := by fun_prop
    exact h.of_enc_eq fun n => by
      congr 1; simp [yzFieldSize, pow_succ']
  have hcode : ComputableInPolyTime
      (fun n => leastIrreducibleCode (2 ^ (yzFieldDeg n + 1)) (yzFieldDeg n))
      encUnary encUnary :=
    computableInPolyTime_leastIrreducibleCode.comp (hpow2.prod computableInPolyTime_yzFieldDeg)
  have hmod : ComputableInPolyTime (fun n => modulusBits (yzFieldDeg n)) encUnary encBits :=
    computableInPolyTime_bits_unary.comp hcode
  exact computableInPolyTime_powerMulTable.comp hmod

@[fun_prop]
theorem computableInPolyTime_bfPairApply :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool => bfPairApply p.1 p.2)
      (encPair encTable encBits) encBits := by
  unfold bfPairApply
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfPowList :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × ℕ => bfPowList p.1 p.2.1 p.2.2)
      (encPair encTable (encPair encBits encUnary)) (encList encBits) := by
  unfold bfPowList
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfNodalDenoms :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) => bfNodalDenoms p.1 p.2)
      (encPair encTable (encList encBits)) (encList encBits) := by
  have hinner : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List (List Bool)) × ℕ =>
        (List.range q.1.2.length).foldl
          (fun acc s =>
            if s == q.2 then acc
            else fieldMul q.1.1 acc
              (bfAdd q.1.1.length (q.1.2.getD q.2 []) (q.1.2.getD s [])))
          (bfOne q.1.1.length))
      (encPair (encPair encTable (encList encBits)) encUnary) encBits := by
    have hstep : ComputableInPolyTime
        (fun r : (((List (List (List Bool)) × List (List Bool)) × ℕ) × List Bool) × ℕ =>
          if r.2 == r.1.1.2 then r.1.2
          else fieldMul r.1.1.1.1 r.1.2
            (bfAdd r.1.1.1.1.length (r.1.1.1.2.getD r.1.1.2 []) (r.1.1.1.2.getD r.2 [])))
        (encPair (encPair (encPair (encPair encTable (encList encBits)) encUnary) encBits) encUnary)
        encBits := by
      fun_prop
    exact (foldlWith_spec
      (encIn := encPair (encPair encTable (encList encBits)) encUnary)
      (encP := encPair (encPair encTable (encList encBits)) encUnary)
      (encA := encUnary) (encB := encBits) (encL := encList encUnary)
      (par := id)
      (list := fun q => List.range q.1.2.length)
      (init := fun q => bfOne q.1.1.length)
      (step := fun q acc s =>
        if s == q.2 then acc
        else fieldMul q.1.1 acc (bfAdd q.1.1.length (q.1.2.getD q.2 []) (q.1.2.getD s [])))
      id' (by fun_prop) (by fun_prop) hstep
      (fun q _ acc => acc.length = q.1.1.length)
      (fun q => length_bfOne _)
      (fun q _ acc s _ h => by
        split_ifs
        · exact h
        · exact length_fieldMul _ _ _)
      (size := fun q => q.1.1.length)
      (by
        have h : ComputableInPolyTime
            (fun q : (List (List (List Bool)) × List (List Bool)) × ℕ => q.1.1.length)
            (encPair (encPair encTable (encList encBits)) encUnary) encUnary := by fun_prop
        exact h.polyBounded)
      (fun _ _ _ _ h => by simpa [encBits_apply] using h.le)).1
  exact mapWithInput (by fun_prop) hinner

@[fun_prop]
theorem computableInPolyTime_bfPolyEval :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) × List Bool =>
        bfPolyEval p.1 p.2.1 p.2.2)
      (encPair encTable (encPair (encList encBits) encBits)) encBits := by
  unfold bfPolyEval
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzDualEncodeWords :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) × List (List Bool) × List (List Bool) =>
        yzDualEncodeWords p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encTable (encPair (encList encBits) (encPair (encList encBits) (encList encBits))))
      (encList encBits) := by
  unfold yzDualEncodeWords
  fun_prop

@[fun_prop]
theorem computableInPolyTime_sliceWords :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List Bool => sliceWords p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encBits)) (encList encBits) := by
  unfold sliceWords
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzSetupPrim :
    ComputableInPolyTime yzSetupPrim encUnary encBits := by
  unfold yzSetupPrim
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzSetupPows :
    ComputableInPolyTime yzSetupPows encUnary (encList encBits) := by
  unfold yzSetupPows
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzSetupDenoms :
    ComputableInPolyTime yzSetupDenoms encUnary (encList encBits) := by
  unfold yzSetupDenoms
  fun_prop

@[fun_prop]
theorem computableInPolyTime_yzSetupWeights :
    ComputableInPolyTime yzSetupWeights encUnary (encList encBits) :=
  mapWith computableInPolyTime_bfInv computableInPolyTime_yzFieldTable
    computableInPolyTime_yzSetupDenoms

theorem computableInPolyTime_yzDualEncodeBits :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => yzDualEncodeBits p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have h1 := fst encUnary encBits
  have h2 := snd encUnary encBits
  have htab := computableInPolyTime_yzFieldTable.comp h1
  have hpows := computableInPolyTime_yzSetupPows.comp h1
  have hweights := computableInPolyTime_yzSetupWeights.comp h1
  have huWords := computableInPolyTime_sliceWords.comp
    ((computableInPolyTime_yzDualDim.comp h1).prod
      ((computableInPolyTime_yzFieldDeg.comp h1).prod h2))
  have hwords := computableInPolyTime_yzDualEncodeWords.comp
    (htab.prod (hpows.prod (hweights.prod huWords)))
  exact (bitsFlatten hwords).of_enc_eq fun p => by
    simp only [Function.comp_def, yzDualEncodeBits]

/-- **Uniform polynomial-size De Morgan circuit family for `yzDualEncode`**: compiled directly
from `computableInPolyTime_yzDualEncodeBits` via `exists_uniformCircuitFamily`. -/
theorem exists_uniformCircuit_yzDualEncode :
    ∃ circuits : (n : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature
        (yzDualBits n) (yzOutBits n),
      ComputableInPolyTime (fun n => (circuits n).code) encUnary Cslib.Circuits.Boolean.encCode ∧
      ∀ (n : ℕ) (u : BitString (yzDualBits n)),
        (circuits n).eval Cslib.Circuits.Boolean.interpretation u = yzDualEncode n u := by
  obtain ⟨circuits, hcode, hsem⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    computableInPolyTime_yzDualBits computableInPolyTime_yzOutBits
    computableInPolyTime_yzDualEncodeBits
  refine ⟨circuits, hcode, fun n u => funext fun j => ?_⟩
  rw [hsem n u j, yzDualEncodeBits_eq]
  simp [List.getD_eq_getElem?_getD, j.isLt]

end Papers.arxiv_2510_03645
