module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily McMillon, Kathryn Haymaker,
   "Hierarchical Quasi-cyclic Codes from Reed-Solomon and Polynomial Evaluation Codes",
   arXiv:2512.23872 (v1), https://arxiv.org/abs/2512.23872v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2512_23872.LexOrder
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Disjunct Matrices, Hierarchical Quasi-Cyclic Representations, and Construction I

This module formalizes Definitions `\label{def:hqc}` and `\label{def:disjunct}`,
Constructions `\label{construction:KS}` and `\label{construction:MH}`, Proposition
`\label{prop:mindis}`, and the disjunctness bound `D = ⌊(n - 1) / (n - d)⌋` for Construction I
(`arXiv:2512.23872v1`).

## Main declarations

* `Papers.arxiv_2512_23872.shiftedId`: the `t × t` identity matrix cyclically shifted `s`
  positions to the left, denoted `I_{t, s}`.
* `Papers.arxiv_2512_23872.kronIndexEquiv` and `Papers.arxiv_2512_23872.kronMatrixProd`:
  multi-level Kronecker product `I_{t_{K-1}, s_{K-1}} ⊗ … ⊗ I_{t_0, s_0}` via
  `Matrix.kronecker` and its flattened coordinate form on `Fin (∏ i, t i)`.
* `Papers.arxiv_2512_23872.hqcSubmatrix` and `Papers.arxiv_2512_23872.hqcMatrix`:
  polynomial-to-binary expansion of a `K`-level hierarchical quasi-cyclic parity-check matrix
  `H(x₀, …, x_{K-1})` (`def:hqc`), together with `IsHQCRepresented` and the 3-level weight-2
  Example 2.9 (`exHQC2Poly3`, `exHQC2Poly2`, `exHQC2Poly1`, `exHQC2_hqc`).
* `Papers.arxiv_2512_23872.IsDisjunct`: $D$-disjunct matrix predicate (`def:disjunct`).
* `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_ge_of_isDisjunct`: a nonzero code checked
  by a $D$-disjunct matrix has minimum Hamming distance at least `D + 2` (`prop:mindis`).
* `Papers.arxiv_2512_23872.ksMatrix`, `Papers.arxiv_2512_23872.mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.codewordPAryEquiv`, and
  `Papers.arxiv_2512_23872.codewordPAryEquiv_symm_strictMono`:
  the Kautz–Singleton superimposed matrix (`construction:KS`), the McMillon–Haymaker binary
  parity-check matrix `H_C` (`construction:MH`), and its $p$-ary lexicographic codeword ordering.
* `Papers.arxiv_2512_23872.isDisjunct_mhParityCheckMatrix`: Construction I yields a
  `⌊(n - 1) / (n - d)⌋`-disjunct matrix `H_C` when `d < n`.

## Source correspondence

* `arxiv-journal-version.tex`:
  `\label{def:hqc}` (lines 299–312), `\label{ex:hqc2}` (lines 354–388),
  `\label{def:disjunct}` (lines 392–394), `\label{construction:KS}` (lines 398–401),
  `\label{construction:MH}` (lines 406–409), `\label{prop:mindis}` (lines 415–417), and line 411.

## Formalization Notes

None.
-/

public section

open Matrix Finset
open scoped BigOperators Kronecker

namespace Papers.arxiv_2512_23872

/-! ### 1. Shifted identity matrices `I_{t, s}` and circulant form -/

section ShiftedIdentity

/-- The `t × t` identity matrix cyclically shifted `s` positions to the left, denoted `I_{t, s}`
in `arXiv:2512.23872v1`: its `(i, j)` entry over `R` is `1` when `(j + s) % t = i` and `0`
otherwise (so column `0` has its `1` in row `s % t` and row `0` has its `1` in column
`(-s) % t`). -/
def shiftedId (R : Type*) [Zero R] [One R] (t s : ℕ) : Matrix (Fin t) (Fin t) R :=
  Matrix.of fun i j ↦ if (j.1 + s) % t = i.1 then 1 else 0

/-- Definitional equation for `shiftedId`. -/
theorem shiftedId_def (R : Type*) [Zero R] [One R] (t s : ℕ) :
    shiftedId R t s = Matrix.of fun i j ↦ if (j.1 + s) % t = i.1 then 1 else 0 := (rfl)

/-- Entry evaluation of `shiftedId R t s`. -/
@[simp, grind =]
theorem shiftedId_apply (R : Type*) [Zero R] [One R] (t s : ℕ) (i j : Fin t) :
    shiftedId R t s i j = if (j.1 + s) % t = i.1 then 1 else 0 := (rfl)

/-- `shiftedId R t 0` is the `t × t` identity matrix `1`. -/
@[simp]
theorem shiftedId_zero (R : Type*) [Zero R] [One R] (t : ℕ) :
    shiftedId R t 0 = (1 : Matrix (Fin t) (Fin t) R) := by
  classical
  ext i j
  simp only [shiftedId_apply, add_zero, Nat.mod_eq_of_lt j.2, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (Fin.ext h1.symm))
  · exact False.elim (h1 (congrArg Fin.val h2.symm))
  · rfl

/-- `shiftedId R t s` depends only on `s % t`. -/
theorem shiftedId_mod (R : Type*) [Zero R] [One R] (t s : ℕ) :
    shiftedId R t (s % t) = shiftedId R t s := by
  ext i j
  simp [Nat.add_mod_mod]

/-- `shiftedId R t s` equals `Matrix.circulant` of the standard basis vector at `s % t`. -/
theorem shiftedId_eq_circulant (R : Type*) [Zero R] [One R] (t s : ℕ) :
    shiftedId R t s =
      Matrix.circulant (fun k : Fin t ↦ if k.1 = s % t then (1 : R) else 0) := by
  ext i j
  simp only [shiftedId_apply, Matrix.circulant_apply]
  have hi : i.1 < t := i.2
  have hj : j.1 < t := j.2
  have hpos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hval : ((i - j : Fin t) : ℕ) = (t + i.1 - j.1) % t := by
    rw [Fin.val_sub]
    by_cases hji : j.1 ≤ i.1
    · have h1 : t - j.1 + i.1 = t + (i.1 - j.1) := by omega
      have h2 : t + i.1 - j.1 = t + (i.1 - j.1) := by omega
      rw [h1, h2]
    · have h1 : t - j.1 + i.1 = t + i.1 - j.1 := by omega
      rw [h1]
  have hmod_eq : ((i - j : Fin t) : ℕ) = s % t ↔ (j.1 + s) % t = i.1 := by
    rw [hval]
    constructor
    · intro h
      have h1 : (j.1 + (t + i.1 - j.1) % t) % t = (j.1 + s % t) % t := by rw [h]
      rw [Nat.add_mod_mod, Nat.add_mod_mod] at h1
      have heq : j.1 + (t + i.1 - j.1) = t + i.1 := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hi] at h1
      exact h1.symm
    · intro h
      let q := (j.1 + s) / t
      have hdiv_i : t * q + i.1 = j.1 + s := by
        have hd := Nat.div_add_mod (j.1 + s) t
        rw [h] at hd
        exact hd
      have hrel : (t + i.1 - j.1) + t * q = t + s := by omega
      have hmod1 : ((t + i.1 - j.1) + t * q) % t = (t + s) % t := congrArg (· % t) hrel
      rwa [Nat.add_mul_mod_self_left, Nat.add_mod_left] at hmod1
  by_cases h : (j.1 + s) % t = i.1
  · simp [h, hmod_eq.mpr h]
  · simp [h, mt hmod_eq.mp h]

/-- Each entry `(shiftedId R t s) i j = 1` iff `(j + s) % t = i`. -/
theorem shiftedId_apply_eq_one_iff (R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    (t s : ℕ) (i j : Fin t) :
    shiftedId R t s i j = 1 ↔ (j.1 + s) % t = i.1 := by
  simp only [shiftedId_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

end ShiftedIdentity

/-! ### 2. Multi-index Kronecker products and Hierarchical QC matrices (`def:hqc`) -/

section HierarchicalQC

private lemma prod_fin_castSucc_pos {K : ℕ} {t : Fin (K + 1) → ℕ}
    (hpos : 0 < ∏ i : Fin (K + 1), t i) : 0 < ∏ i : Fin K, t i.castSucc :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have : ∏ i : Fin (K + 1), t i = 0 := by rw [Fin.prod_univ_castSucc, h0, zero_mul]
    omega

private lemma lt_mul_of_lt_prod_succ {K : ℕ} {t : Fin (K + 1) → ℕ} {m : ℕ}
    (hk : m < ∏ i : Fin (K + 1), t i) :
    m < t (Fin.last K) * ∏ i : Fin K, t i.castSucc := by
  rwa [Fin.prod_univ_castSucc, mul_comm] at hk

/-- Product indexing equivalence `(i : Fin K) → Fin (t i)` flattened to `Fin (∏ i, t i)`,
ordered so that coordinate `K - 1` is the outermost (most significant) Kronecker factor and
coordinate `0` is the innermost (least significant) Kronecker factor. -/
def kronIndexEquiv : (K : ℕ) → (t : Fin K → ℕ) →
    ((i : Fin K) → Fin (t i)) ≃ Fin (∏ i : Fin K, t i)
  | 0, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun k ↦ Fin.ext (by
        have hk : (k : ℕ) < 1 := by simpa using k.2
        change (0 : ℕ) = (k : ℕ)
        omega) }
  | K + 1, t =>
    let tailEquiv := kronIndexEquiv K (fun i ↦ t i.castSucc)
    { toFun := fun f ↦
        let lo := tailEquiv (fun i ↦ f i.castSucc)
        let hi := f (Fin.last K)
        ⟨(hi : ℕ) * (∏ i : Fin K, t i.castSucc) + (lo : ℕ), by
          rw [Fin.prod_univ_castSucc]
          have hhi : (hi : ℕ) < t (Fin.last K) := hi.2
          have hlo : (lo : ℕ) < ∏ i : Fin K, t i.castSucc := lo.2
          nlinarith⟩
      invFun := fun k ↦
        let P := ∏ i : Fin K, t i.castSucc
        let hP : 0 < P := prod_fin_castSucc_pos (Fin.pos k)
        let hi : Fin (t (Fin.last K)) :=
          ⟨(k : ℕ) / P, (Nat.div_lt_iff_lt_mul hP).mpr (lt_mul_of_lt_prod_succ k.2)⟩
        let lo : Fin P := ⟨(k : ℕ) % P, Nat.mod_lt _ hP⟩
        Fin.snoc (tailEquiv.symm lo) hi
      left_inv := fun f ↦ by
        dsimp only
        have hP : 0 < ∏ i : Fin K, t i.castSucc :=
          Finset.prod_pos fun i _ ↦ Fin.pos (f i.castSucc)
        let P := ∏ i : Fin K, t i.castSucc
        let lo := tailEquiv (fun i ↦ f i.castSucc)
        let hi := f (Fin.last K)
        ext i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          change ((hi : ℕ) * P + (lo : ℕ)) / P = (hi : ℕ)
          rw [add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt lo.2, zero_add]
        | cast j =>
          simp only [Fin.snoc_castSucc]
          have hmod : ((hi : ℕ) * P + (lo : ℕ)) % P = (lo : ℕ) := by
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.2]
          have hfin : (⟨((hi : ℕ) * P + (lo : ℕ)) % P, Nat.mod_lt _ hP⟩ : Fin P) = lo :=
            Fin.ext hmod
          exact congrArg Fin.val (congrFun (congrArg (fun x ↦ tailEquiv.symm x) hfin) j |>.trans
            (congrFun (tailEquiv.symm_apply_apply (fun i ↦ f i.castSucc)) j))
      right_inv := fun k ↦ by
        dsimp only
        let P := ∏ i : Fin K, t i.castSucc
        have hP : 0 < P := prod_fin_castSucc_pos (Fin.pos k)
        let hi : Fin (t (Fin.last K)) :=
          ⟨(k : ℕ) / P, (Nat.div_lt_iff_lt_mul hP).mpr (lt_mul_of_lt_prod_succ k.2)⟩
        let lo : Fin P := ⟨(k : ℕ) % P, Nat.mod_lt _ hP⟩
        have hsnoc : (fun i : Fin K ↦
            (Fin.snoc (tailEquiv.symm lo) hi : (j : Fin (K + 1)) → Fin (t j)) i.castSucc) =
            tailEquiv.symm lo :=
          funext fun i ↦ Fin.snoc_castSucc (α := fun i : Fin (K + 1) ↦ Fin (t i))
            hi (tailEquiv.symm lo) i
        have hlast : (Fin.snoc (tailEquiv.symm lo) hi : (j : Fin (K + 1)) → Fin (t j))
            (Fin.last K) = hi :=
          Fin.snoc_last (α := fun i : Fin (K + 1) ↦ Fin (t i)) hi (tailEquiv.symm lo)
        ext
        change ((Fin.snoc (tailEquiv.symm lo) hi : (j : Fin (K + 1)) → Fin (t j))
            (Fin.last K) : ℕ) * P +
          (tailEquiv (fun i : Fin K ↦
            (Fin.snoc (tailEquiv.symm lo) hi : (j : Fin (K + 1)) → Fin (t j)) i.castSucc) : ℕ) =
          (k : ℕ)
        rw [hlast, hsnoc, tailEquiv.apply_symm_apply]
        change ((k : ℕ) / P) * P + (k : ℕ) % P = (k : ℕ)
        rw [mul_comm]
        exact Nat.div_add_mod (k : ℕ) P }

/-- Explicit evaluation of `kronIndexEquiv` as a mixed-radix sum over `Fin K`. -/
theorem kronIndexEquiv_apply_val : ∀ (K : ℕ) (t : Fin K → ℕ)
    (f : (i : Fin K) → Fin (t i)),
    (kronIndexEquiv K t f : ℕ) =
      ∑ i : Fin K, (f i : ℕ) * ∏ j : Fin K, if j < i then t j else 1
  | 0, _, _ => by simp [kronIndexEquiv]
  | K + 1, t, f => by
    dsimp only [kronIndexEquiv, Equiv.coe_fn_mk]
    rw [kronIndexEquiv_apply_val K (fun i ↦ t i.castSucc) (fun i ↦ f i.castSucc),
      Fin.sum_univ_castSucc, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Fin.prod_univ_castSucc]
      have hnot : ¬ Fin.last K < i.castSucc := not_lt_of_ge (Fin.le_last _)
      simp only [hnot, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.castSucc_lt_castSucc_iff]
    · congr 1
      rw [Fin.prod_univ_castSucc]
      simp [Fin.castSucc_lt_last]

/-- Uniform radix specialization of `kronIndexEquiv`: when `t _ = B`,
`kronIndexEquiv K (fun _ ↦ B)` agrees numerically with `tupleBaseEquiv B K`. -/
theorem kronIndexEquiv_const_val (B : ℕ) [NeZero B] (K : ℕ) (f : Fin K → Fin B) :
    (kronIndexEquiv K (fun _ ↦ B) f : ℕ) = (tupleBaseEquiv B K f : ℕ) := by
  rw [kronIndexEquiv_apply_val, tupleBaseEquiv_apply_val]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hite : (∏ j : Fin K, if j < i then B else 1) =
      ∏ _j ∈ Finset.univ.filter (· < i), B := by
    rw [← Finset.prod_filter]
  rw [hite, Finset.prod_const]
  have hcard : (Finset.univ.filter (· < i : Fin K → Prop)).card = (i : ℕ) := by
    let emb : Fin i.1 ↪ Fin K :=
      ⟨fun j ↦ ⟨j.1, lt_trans j.2 i.2⟩, fun a b h ↦ Fin.ext (by
        have hv : (⟨a.1, lt_trans a.2 i.2⟩ : Fin K).1 = (⟨b.1, lt_trans b.2 i.2⟩ : Fin K).1 :=
          congrArg Fin.val h
        exact hv)⟩
    have hset : Finset.univ.filter (· < i) = (Finset.univ : Finset (Fin i.1)).map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hji
        exact ⟨⟨j.1, hji⟩, Fin.ext rfl⟩
      · rintro ⟨a, ha⟩
        change j.1 < i.1
        rw [← congrArg Fin.val ha]
        exact a.2
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- Iterated Kronecker product `M (K - 1) ⊗ₖ … ⊗ₖ M 0` of square matrices `M i` of size `t i`,
reindexed to `Fin (∏ i, t i)` via `kronIndexEquiv K t`. -/
def kronMatrixProd (R : Type*) [CommSemiring R] :
    (K : ℕ) → (t : Fin K → ℕ) → ((i : Fin K) → Matrix (Fin (t i)) (Fin (t i)) R) →
      Matrix (Fin (∏ i : Fin K, t i)) (Fin (∏ i : Fin K, t i)) R
  | 0, _, _ => Matrix.of fun _ _ ↦ 1
  | K + 1, t, M =>
    let tailMat := kronMatrixProd R K (fun i ↦ t i.castSucc) (fun i ↦ M i.castSucc)
    let raw := M (Fin.last K) ⊗ₖ tailMat
    let equiv : Fin (t (Fin.last K)) × Fin (∏ i : Fin K, t i.castSucc) ≃
        Fin (∏ i : Fin (K + 1), t i) :=
      finProdFinEquiv.trans (finCongr (by rw [Fin.prod_univ_castSucc, mul_comm]))
    Matrix.reindex equiv equiv raw

/-- Entry formula for `kronMatrixProd`: entry at `(kronIndexEquiv K t r, kronIndexEquiv K t c)`
equals the product `∏ i : Fin K, M i (r i) (c i)`. -/
theorem kronMatrixProd_apply_kronIndexEquiv (R : Type*) [CommSemiring R] :
    ∀ (K : ℕ) (t : Fin K → ℕ) (M : (i : Fin K) → Matrix (Fin (t i)) (Fin (t i)) R)
      (r c : (i : Fin K) → Fin (t i)),
      kronMatrixProd R K t M (kronIndexEquiv K t r) (kronIndexEquiv K t c) =
        ∏ i : Fin K, M i (r i) (c i)
  | 0, _, _, _, _ => by simp [kronMatrixProd]
  | K + 1, t, M, r, c => by
    dsimp only [kronMatrixProd]
    have hmul : t (Fin.last K) * ∏ i : Fin K, t i.castSucc = ∏ i : Fin (K + 1), t i := by
      rw [Fin.prod_univ_castSucc, mul_comm]
    let e : Fin (t (Fin.last K)) × Fin (∏ i : Fin K, t i.castSucc) ≃
        Fin (∏ i : Fin (K + 1), t i) := finProdFinEquiv.trans (finCongr hmul)
    have hidx : ∀ f : (i : Fin (K + 1)) → Fin (t i),
        e.symm (kronIndexEquiv (K + 1) t f) =
          (f (Fin.last K), kronIndexEquiv K (fun i ↦ t i.castSucc) (fun i ↦ f i.castSucc)) := by
      intro f
      apply e.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      have hval : (kronIndexEquiv (K + 1) t f : ℕ) =
          (f (Fin.last K) : ℕ) * ∏ i : Fin K, t i.castSucc +
            (kronIndexEquiv K (fun i ↦ t i.castSucc) (fun i ↦ f i.castSucc) : ℕ) := rfl
      rw [hval, add_comm, mul_comm]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hidx r, hidx c, Matrix.kronecker_apply,
      kronMatrixProd_apply_kronIndexEquiv R K (fun i ↦ t i.castSucc) (fun i ↦ M i.castSucc),
      Fin.prod_univ_castSucc, mul_comm]

/-- Entry evaluation of `kronMatrixProd` for shifted identity matrices `I_{t_i, s_i}`. -/
theorem kronMatrixProd_shiftedId_apply (R : Type*) [CommSemiring R]
    (K : ℕ) (t s : Fin K → ℕ) (r c : (i : Fin K) → Fin (t i)) :
    kronMatrixProd R K t (fun i ↦ shiftedId R (t i) (s i))
      (kronIndexEquiv K t r) (kronIndexEquiv K t c) =
      if ∀ i : Fin K, ((c i : ℕ) + s i) % t i = (r i : ℕ) then 1 else 0 := by
  rw [kronMatrixProd_apply_kronIndexEquiv]
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ ↦ by simp [shiftedId_apply, h i]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [shiftedId_apply, hi])

/-- Submatrix `∑_{s} c_s (I_{t_{K-1}, s_{K-1}} ⊗ … ⊗ I_{t_0, s_0})` obtained by replacing a
$K$-variate polynomial `h : MvPolynomial (Fin K) R` with its Kronecker dispersion of shifted
identities (`def:hqc`, Equation `\ref{eq:hqc-pcmatrix}`). Here variable `X i` has lifting
degree `t i` (`0 ≤ i < K`). -/
noncomputable def hqcSubmatrix (R : Type*) [CommSemiring R] (K : ℕ) (t : Fin K → ℕ)
    (h : MvPolynomial (Fin K) R) :
    Matrix (Fin (∏ i : Fin K, t i)) (Fin (∏ i : Fin K, t i)) R :=
  ∑ s : (i : Fin K) → Fin (t i),
    (h.coeff (Finsupp.onFinset Finset.univ (fun i ↦ (s i : ℕ)) fun _ _ ↦ by
      simp only [Finset.mem_univ])) •
      kronMatrixProd R K t (fun i ↦ shiftedId R (t i) (s i : ℕ))

/-- Entry formula for `hqcSubmatrix` when all `t_i > 0`: entry
`(kronIndexEquiv K t r, kronIndexEquiv K t c)` equals the coefficient of `∏ i, X_i^{s_i}`
where `s_i = (t_i + r_i - c_i) % t_i`. -/
theorem hqcSubmatrix_apply_kronIndexEquiv (R : Type*) [CommSemiring R]
    (K : ℕ) (t : Fin K → ℕ) (ht : ∀ i, 0 < t i) (h : MvPolynomial (Fin K) R)
    (r c : (i : Fin K) → Fin (t i)) :
    hqcSubmatrix R K t h (kronIndexEquiv K t r) (kronIndexEquiv K t c) =
      h.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (t i + (r i : ℕ) - (c i : ℕ)) % t i) := by
  classical
  let s₀ : (i : Fin K) → Fin (t i) := fun i ↦
    ⟨(t i + (r i : ℕ) - (c i : ℕ)) % t i, Nat.mod_lt _ (ht i)⟩
  have huniq : ∀ s : (i : Fin K) → Fin (t i),
      (∀ i : Fin K, ((c i : ℕ) + s i) % t i = (r i : ℕ)) ↔ s = s₀ := by
    intro s
    constructor
    · intro hs
      ext i
      have hsi := hs i
      have hlt : (s i : ℕ) < t i := (s i).2
      have hr : (r i : ℕ) < t i := (r i).2
      have hc : (c i : ℕ) < t i := (c i).2
      change (s i : ℕ) = (t i + (r i : ℕ) - (c i : ℕ)) % t i
      by_cases hwrap : (c i : ℕ) + (s i : ℕ) < t i
      · rw [Nat.mod_eq_of_lt hwrap] at hsi
        rw [← hsi]
        have hsub : t i + ((c i : ℕ) + (s i : ℕ)) - (c i : ℕ) = t i + (s i : ℕ) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      · have hsub_lt : (c i : ℕ) + (s i : ℕ) - t i < t i := by omega
        have hmod2 : ((c i : ℕ) + (s i : ℕ)) % t i = (c i : ℕ) + (s i : ℕ) - t i := by
          have hdecomp : (c i : ℕ) + (s i : ℕ) = t i + ((c i : ℕ) + (s i : ℕ) - t i) := by omega
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
        rw [hmod2] at hsi
        have hsub : t i + (r i : ℕ) - (c i : ℕ) = (s i : ℕ) := by omega
        rw [hsub, Nat.mod_eq_of_lt hlt]
    · rintro rfl i
      have hr : (r i : ℕ) < t i := (r i).2
      have hc : (c i : ℕ) < t i := (c i).2
      change ((c i : ℕ) + (t i + (r i : ℕ) - (c i : ℕ)) % t i) % t i = (r i : ℕ)
      by_cases hle : (c i : ℕ) ≤ (r i : ℕ)
      · have h1 : t i + (r i : ℕ) - (c i : ℕ) = t i + ((r i : ℕ) - (c i : ℕ)) := by omega
        have hlt2 : (r i : ℕ) - (c i : ℕ) < t i := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2,
          show (c i : ℕ) + ((r i : ℕ) - (c i : ℕ)) = (r i : ℕ) by omega, Nat.mod_eq_of_lt hr]
      · have hlt2 : t i + (r i : ℕ) - (c i : ℕ) < t i := by omega
        rw [Nat.mod_eq_of_lt hlt2,
          show (c i : ℕ) + (t i + (r i : ℕ) - (c i : ℕ)) = t i + (r i : ℕ) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  simp only [hqcSubmatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    kronMatrixProd_shiftedId_apply]
  rw [Finset.sum_eq_single s₀]
  · have htrue : ∀ i : Fin K, ((c i : ℕ) + (s₀ i : ℕ)) % t i = (r i : ℕ) := (huniq s₀).mpr rfl
    simp only [htrue, implies_true, ↓reduceIte, mul_one]
    congr 1
    ext i
    rfl
  · intro s _ hs
    have hfalse : ¬ ∀ i : Fin K, ((c i : ℕ) + s i) % t i = (r i : ℕ) :=
      fun hh ↦ hs ((huniq s).mp hh)
    simp [hfalse]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Full block parity-check matrix `H ∈ R^{(J_K * ∏ t) × (L_K * ∏ t)}` defined by a `J_K × L_K`
matrix of `K`-variate polynomials `Hpoly` with lifting degrees `t : Fin K → ℕ` (`def:hqc`). -/
noncomputable def hqcMatrix (R : Type*) [CommSemiring R] (K J L : ℕ) (t : Fin K → ℕ)
    (Hpoly : Matrix (Fin J) (Fin L) (MvPolynomial (Fin K) R)) :
    Matrix (Fin J × Fin (∏ i : Fin K, t i)) (Fin L × Fin (∏ i : Fin K, t i)) R :=
  Matrix.of fun ⟨j, a⟩ ⟨l, b⟩ ↦ hqcSubmatrix R K t (Hpoly j l) a b

/-- Entry evaluation of `hqcMatrix`. -/
@[simp, grind =]
theorem hqcMatrix_apply (R : Type*) [CommSemiring R] (K J L : ℕ) (t : Fin K → ℕ)
    (Hpoly : Matrix (Fin J) (Fin L) (MvPolynomial (Fin K) R))
    (j : Fin J) (a : Fin (∏ i : Fin K, t i)) (l : Fin L) (b : Fin (∏ i : Fin K, t i)) :
    hqcMatrix R K J L t Hpoly (j, a) (l, b) = hqcSubmatrix R K t (Hpoly j l) a b := (rfl)

/-- Predicate asserting that a `K`-variate polynomial matrix `Hpoly` respects lifting degree bounds
`t : Fin K → ℕ` (every monomial in every entry has degree `< t i` in variable `x_i`, i.e., maximum
degree at most `t_i - 1`, `def:hqc`). -/
def HQCValidPolyMatrix {R : Type*} [CommSemiring R] (K J L : ℕ) (t : Fin K → ℕ)
    (Hpoly : Matrix (Fin J) (Fin L) (MvPolynomial (Fin K) R)) : Prop :=
  ∀ (j : Fin J) (l : Fin L) (m : Fin K →₀ ℕ), m ∈ (Hpoly j l).support → ∀ (i : Fin K), m i < t i

/-- Unfolding characterization of `HQCValidPolyMatrix`. -/
@[simp, grind =]
theorem hqcValidPolyMatrix_iff {R : Type*} [CommSemiring R] (K J L : ℕ) (t : Fin K → ℕ)
    (Hpoly : Matrix (Fin J) (Fin L) (MvPolynomial (Fin K) R)) :
    HQCValidPolyMatrix K J L t Hpoly ↔
      ∀ (j : Fin J) (l : Fin L) (m : Fin K →₀ ℕ),
        m ∈ (Hpoly j l).support → ∀ (i : Fin K), m i < t i := Iff.rfl

/-- `H` has a `K`-level hierarchical quasi-cyclic representation (`def:hqc`) with lifting degrees
`t : Fin K → ℕ` and top-level block dimensions `J × L` when `H` equals `hqcMatrix R K J L t Hpoly`
(reindexed via `finProdFinEquiv`) for a valid `K`-variate polynomial matrix `Hpoly`. -/
def IsHQCRepresented {R : Type*} [CommSemiring R] {m n : ℕ} (H : Matrix (Fin m) (Fin n) R)
    (K J L : ℕ) (t : Fin K → ℕ) : Prop :=
  ∃ (hm : m = J * ∏ i : Fin K, t i) (hn : n = L * ∏ i : Fin K, t i)
    (Hpoly : Matrix (Fin J) (Fin L) (MvPolynomial (Fin K) R)),
    HQCValidPolyMatrix K J L t Hpoly ∧
      H = Matrix.reindex (finProdFinEquiv.trans (finCongr hm.symm))
        (finProdFinEquiv.trans (finCongr hn.symm)) (hqcMatrix R K J L t Hpoly)

/-- Unfolding characterization of `IsHQCRepresented`. -/
theorem isHQCRepresented_iff {R : Type*} [CommSemiring R] {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) R) (K J L : ℕ) (t : Fin K → ℕ) :
    IsHQCRepresented H K J L t ↔
      ∃ (hm : m = J * ∏ i : Fin K, t i) (hn : n = L * ∏ i : Fin K, t i)
        (Hpoly : Matrix (Fin J) (Fin L) (MvPolynomial (Fin K) R)),
        HQCValidPolyMatrix K J L t Hpoly ∧
          H = Matrix.reindex (finProdFinEquiv.trans (finCongr hm.symm))
            (finProdFinEquiv.trans (finCongr hn.symm)) (hqcMatrix R K J L t Hpoly) := Iff.rfl

/-- Weight-one monomial `∏ i, X_i^{a i}` maps under `hqcSubmatrix` to the single Kronecker
product `kronMatrixProd R K t (fun i ↦ shiftedId R (t i) (a i))` when `a i < t i` for all `i`. -/
theorem hqcSubmatrix_monomial_one (R : Type*) [CommSemiring R] (K : ℕ) (t : Fin K → ℕ)
    (a : Fin K → ℕ) (ha : ∀ i, a i < t i) :
    hqcSubmatrix R K t (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1) =
      kronMatrixProd R K t (fun i ↦ shiftedId R (t i) (a i)) := by
  classical
  let s₀ : (i : Fin K) → Fin (t i) := fun i ↦ ⟨a i, ha i⟩
  ext r c
  let r' := (kronIndexEquiv K t).symm r
  let c' := (kronIndexEquiv K t).symm c
  have hr : r = kronIndexEquiv K t r' := ((kronIndexEquiv K t).apply_symm_apply r).symm
  have hc : c = kronIndexEquiv K t c' := ((kronIndexEquiv K t).apply_symm_apply c).symm
  rw [hr, hc]
  simp only [hqcSubmatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single s₀]
  · have hdeg : (Finsupp.equivFunOnFinite.symm a) =
        Finsupp.onFinset Finset.univ (fun i ↦ (s₀ i : ℕ)) (fun _ _ ↦ Finset.mem_univ _) := by
      ext i; simp [s₀]
    simp only [hdeg, ↓reduceIte, one_mul]
    rfl
  · intro s _ hs
    have hneq : Finsupp.equivFunOnFinite.symm a ≠
        Finsupp.onFinset Finset.univ (fun i ↦ (s i : ℕ)) (fun _ _ ↦ Finset.mem_univ _) := by
      intro heq
      apply hs
      ext i
      exact (congrArg (fun f : Fin K →₀ ℕ ↦ f i) heq).symm
    simp [hneq]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Three-level (`K = 3`, `t = ![7, 3, 2]`) `1 × 2` polynomial matrix `H(x_1, x_2, x_3)` of
Example 2.9 (`\label{ex:hqc2}`, lines 380–383). -/
noncomputable def exHQC2Poly3 :
    Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
  let x₁ : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 0
  let x₂ : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 1
  let x₃ : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 2
  Matrix.of ![![
    (1 + x₁) * x₂ ^ 2 + (1 + x₁ ^ 3 * x₂ ^ 2) * x₃,
    (x₁ ^ 3 + (1 + x₁ ^ 5) * x₂ + x₁ ^ 6 * x₂ ^ 2) * x₃]]

/-- Two-level (`K = 2`, `t = ![7, 3]`) `2 × 4` intermediate polynomial parity-check matrix
`H(x_1, x_2)` of Example 2.9 (`\label{ex:hqc2}`, lines 373–377). -/
noncomputable def exHQC2Poly2 :
    Matrix (Fin 2) (Fin 4) (MvPolynomial (Fin 2) (ZMod 2)) :=
  let x₁ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
  let x₂ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
  let p : MvPolynomial (Fin 2) (ZMod 2) := x₁ ^ 3 + (1 + x₁ ^ 5) * x₂ + x₁ ^ 6 * x₂ ^ 2
  Matrix.of ![
    ![(1 + x₁) * x₂ ^ 2, 1 + x₁ ^ 3 * x₂ ^ 2, 0, p],
    ![1 + x₁ ^ 3 * x₂ ^ 2, (1 + x₁) * x₂ ^ 2, p, 0]]

/-- One-level (`K = 1`, `t = ![7]`) `6 × 12` base polynomial parity-check matrix `H(x_1)` of
Example 2.9 (`\label{ex:hqc2}`, lines 360–369). -/
noncomputable def exHQC2Poly1 :
    Matrix (Fin 6) (Fin 12) (MvPolynomial (Fin 1) (ZMod 2)) :=
  let x₁ : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
  Matrix.of ![
    ![0, 1 + x₁, 0, 1, x₁ ^ 3, 0, 0, 0, 0, x₁ ^ 3, x₁ ^ 6, 1 + x₁ ^ 5],
    ![0, 0, 1 + x₁, 0, 1, x₁ ^ 3, 0, 0, 0, 1 + x₁ ^ 5, x₁ ^ 3, x₁ ^ 6],
    ![1 + x₁, 0, 0, x₁ ^ 3, 0, 1, 0, 0, 0, x₁ ^ 6, 1 + x₁ ^ 5, x₁ ^ 3],
    ![1, x₁ ^ 3, 0, 0, 1 + x₁, 0, x₁ ^ 3, x₁ ^ 6, 1 + x₁ ^ 5, 0, 0, 0],
    ![0, 1, x₁ ^ 3, 0, 0, 1 + x₁, 1 + x₁ ^ 5, x₁ ^ 3, x₁ ^ 6, 0, 0, 0],
    ![x₁ ^ 3, 0, 1, 1 + x₁, 0, 0, x₁ ^ 6, 1 + x₁ ^ 5, x₁ ^ 3, 0, 0, 0]]

private lemma coeff_X0_pow_fin1_dc {R : Type*} [CommSemiring R] (k : ℕ) (m : Fin 1 →₀ ℕ) :
    (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 1) R).coeff m = if m 0 = k then 1 else 0 := by
  rw [MvPolynomial.coeff_X_pow]
  congr 1
  simp [Finsupp.ext_iff, Fin.forall_fin_one, eq_comm]

private lemma coeff_X0_fin1_dc {R : Type*} [CommSemiring R] (m : Fin 1 →₀ ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) R).coeff m = if m 0 = 1 then 1 else 0 := by
  simpa using coeff_X0_pow_fin1_dc (R := R) 1 m

private lemma coeff_one_fin1_dc {R : Type*} [CommSemiring R] (m : Fin 1 →₀ ℕ) :
    (1 : MvPolynomial (Fin 1) R).coeff m = if m 0 = 0 then 1 else 0 := by
  simpa using coeff_X0_pow_fin1_dc (R := R) 0 m

private lemma coeff_rename_castSucc_mul_X_last_pow {R : Type*} [CommSemiring R]
    {K : ℕ} (p : MvPolynomial (Fin K) R) (s : ℕ) (m : Fin (K + 1) →₀ ℕ) :
    (MvPolynomial.rename Fin.castSucc p * MvPolynomial.X (Fin.last K) ^ s).coeff m =
      if m (Fin.last K) = s then
        p.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin K ↦ m i.castSucc)
      else 0 := by
  let m₀ : Fin K →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin K ↦ m i.castSucc
  rw [MvPolynomial.X_pow_eq_monomial]
  by_cases hs : m (Fin.last K) = s
  · have hm : m = m₀.mapDomain Fin.castSucc + Finsupp.single (Fin.last K) s := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Finsupp.add_apply, Finsupp.single_eq_same, hs]
        have hz : (m₀.mapDomain Fin.castSucc) (Fin.last K) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨j, hj⟩
          exact Fin.castSucc_ne_last j hj
        rw [hz, zero_add]
      · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective K)]
        have hz : (Finsupp.single (Fin.last K) s : Fin (K + 1) →₀ ℕ) j.castSucc = 0 := by
          simp [Fin.castSucc_ne_last]
        rw [hz, add_zero]
        rfl
    conv_lhs => rw [hm]
    rw [MvPolynomial.coeff_mul_monomial, mul_one,
      MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective K)]
    simp only [hs, ↓reduceIte]
    rfl
  · simp only [hs, ↓reduceIte]
    rw [MvPolynomial.coeff_mul_monomial']
    split_ifs with hle
    · have hle_last : s ≤ m (Fin.last K) := by
        simpa using hle (Fin.last K)
      have hgt : s < m (Fin.last K) := by omega
      have hzero : (MvPolynomial.rename Fin.castSucc p).coeff
          (m - Finsupp.single (Fin.last K) s) = 0 := by
        refine MvPolynomial.coeff_rename_eq_zero Fin.castSucc p _ fun u hu ↦ ?_
        have h1 : (u.mapDomain Fin.castSucc) (Fin.last K) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨j, hj⟩
          exact Fin.castSucc_ne_last j hj
        have h2 := congrArg (fun f : Fin (K + 1) →₀ ℕ ↦ f (Fin.last K)) hu
        simp only [h1, Finsupp.tsub_apply, Finsupp.single_eq_same] at h2
        omega
      rw [hzero, zero_mul]
    · rfl

private lemma hqcMatrix_coarsen_step {R : Type*} [CommSemiring R]
    {K J L J_lo L_lo M N : ℕ} (t_hi : Fin (K + 1) → ℕ) (t_lo : Fin K → ℕ)
    (ht : ∀ i, 0 < t_hi i) (hJ : J * t_hi (Fin.last K) = J_lo)
    (hL : L * t_hi (Fin.last K) = L_lo) (ht_lo : (fun i ↦ t_hi i.castSucc) = t_lo)
    (hM_hi : M = J * ∏ i : Fin (K + 1), t_hi i)
    (hN_hi : N = L * ∏ i : Fin (K + 1), t_hi i)
    (hM_lo : M = J_lo * ∏ i : Fin K, t_lo i)
    (hN_lo : N = L_lo * ∏ i : Fin K, t_lo i)
    (H_hi : Matrix (Fin J) (Fin L) (MvPolynomial (Fin (K + 1)) R))
    (H_lo : Matrix (Fin J_lo) (Fin L_lo) (MvPolynomial (Fin K) R))
    (B : Fin J → Fin L → Fin (t_hi (Fin.last K)) → MvPolynomial (Fin K) R)
    (hdecomp : ∀ j l, H_hi j l = ∑ s : Fin (t_hi (Fin.last K)),
      MvPolynomial.rename Fin.castSucc (B j l s) * MvPolynomial.X (Fin.last K) ^ (s : ℕ))
    (hblock : ∀ j l (rK cK : Fin (t_hi (Fin.last K))),
      H_lo (finCongr hJ (finProdFinEquiv (j, rK))) (finCongr hL (finProdFinEquiv (l, cK))) =
        B j l ⟨(t_hi (Fin.last K) + rK.1 - cK.1) % t_hi (Fin.last K),
          Nat.mod_lt _ (ht (Fin.last K))⟩) :
    (HQCValidPolyMatrix K J_lo L_lo t_lo H_lo →
      HQCValidPolyMatrix (K + 1) J L t_hi H_hi) ∧
    Matrix.reindex (finProdFinEquiv.trans (finCongr hM_hi.symm))
        (finProdFinEquiv.trans (finCongr hN_hi.symm))
        (hqcMatrix R (K + 1) J L t_hi H_hi) =
      Matrix.reindex (finProdFinEquiv.trans (finCongr hM_lo.symm))
        (finProdFinEquiv.trans (finCongr hN_lo.symm))
        (hqcMatrix R K J_lo L_lo t_lo H_lo) := by
  subst hJ; subst hL; subst ht_lo
  let t_K := t_hi (Fin.last K)
  let t_lo' : Fin K → ℕ := fun i ↦ t_hi i.castSucc
  refine ⟨fun hval_lo ↦ ?_, ?_⟩
  · rw [hqcValidPolyMatrix_iff] at hval_lo ⊢
    intro j l m hm i
    rw [MvPolynomial.mem_support_iff, hdecomp j l, MvPolynomial.coeff_sum] at hm
    obtain ⟨s, _, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_rename_castSucc_mul_X_last_pow] at hs_ne
    by_cases hms : m (Fin.last K) = (s : ℕ)
    · simp only [hms, ↓reduceIte] at hs_ne
      refine Fin.lastCases ?_ (fun u ↦ ?_) i
      · rw [hms]; exact s.2
      · have hbs : B j l s =
            H_lo (finProdFinEquiv (j, s)) (finProdFinEquiv (l, ⟨0, ht (Fin.last K)⟩)) := by
          have hblk := hblock j l s ⟨0, ht (Fin.last K)⟩
          simp only [finCongr_refl, Equiv.refl_apply] at hblk
          rw [hblk]
          congr 1
          apply Fin.ext
          simp [Nat.mod_eq_of_lt s.2]
        rw [hbs] at hs_ne
        have hm_supp := MvPolynomial.mem_support_iff.mpr hs_ne
        simpa using hval_lo _ _ _ hm_supp u
    · simp only [hms, ↓reduceIte] at hs_ne
      exact absurd rfl hs_ne
  · let eR_hi := finProdFinEquiv.trans (finCongr hM_hi.symm)
    let eC_hi := finProdFinEquiv.trans (finCongr hN_hi.symm)
    let eR_lo := finProdFinEquiv.trans (finCongr hM_lo.symm)
    let eC_lo := finProdFinEquiv.trans (finCongr hN_lo.symm)
    suffices hall : ∀ (j : Fin J) (rK : Fin t_K) (rLo : (i : Fin K) → Fin (t_lo' i))
        (l : Fin L) (cK : Fin t_K) (cLo : (i : Fin K) → Fin (t_lo' i)),
        Matrix.reindex eR_hi eC_hi (hqcMatrix R (K + 1) J L t_hi H_hi)
            (eR_lo (finProdFinEquiv (j, rK), kronIndexEquiv K t_lo' rLo))
            (eC_lo (finProdFinEquiv (l, cK), kronIndexEquiv K t_lo' cLo)) =
          Matrix.reindex eR_lo eC_lo
            (hqcMatrix R K (J * t_K) (L * t_K) t_lo' H_lo)
            (eR_lo (finProdFinEquiv (j, rK), kronIndexEquiv K t_lo' rLo))
            (eC_lo (finProdFinEquiv (l, cK), kronIndexEquiv K t_lo' cLo)) by
      ext row col
      obtain ⟨⟨j', aLo⟩, rfl⟩ := eR_lo.surjective row
      obtain ⟨⟨l', bLo⟩, rfl⟩ := eC_lo.surjective col
      obtain ⟨⟨j, rK⟩, rfl⟩ := finProdFinEquiv.surjective j'
      obtain ⟨⟨l, cK⟩, rfl⟩ := finProdFinEquiv.surjective l'
      obtain ⟨rLo, rfl⟩ := (kronIndexEquiv K t_lo').surjective aLo
      obtain ⟨cLo, rfl⟩ := (kronIndexEquiv K t_lo').surjective bLo
      exact hall j rK rLo l cK cLo
    intro j rK rLo l cK cLo
    let rHi : (i : Fin (K + 1)) → Fin (t_hi i) :=
      Fin.snoc (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) rLo rK
    let cHi : (i : Fin (K + 1)) → Fin (t_hi i) :=
      Fin.snoc (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) cLo cK
    have hp : ∏ i : Fin (K + 1), t_hi i = t_K * ∏ i : Fin K, t_lo' i := by
      rw [Fin.prod_univ_castSucc, mul_comm]
    have hR_eq : eR_lo (finProdFinEquiv (j, rK), kronIndexEquiv K t_lo' rLo) =
        eR_hi (j, kronIndexEquiv (K + 1) t_hi rHi) := by
      apply Fin.ext
      have hk_val : (kronIndexEquiv (K + 1) t_hi rHi : ℕ) =
          rK.1 * (∏ i : Fin K, t_lo' i) + (kronIndexEquiv K t_lo' rLo : ℕ) := by
        dsimp only [kronIndexEquiv, Equiv.coe_fn_mk]
        have hlast : rHi (Fin.last K) = rK :=
          Fin.snoc_last (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) rK rLo
        have hinit : (fun i : Fin K ↦ rHi i.castSucc) = rLo := funext fun i ↦
          Fin.snoc_castSucc (α := fun u : Fin (K + 1) ↦ Fin (t_hi u)) rK rLo i
        rw [hlast, hinit]
      simp only [eR_lo, eR_hi, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finProdFinEquiv, Equiv.coe_fn_mk]
      rw [hk_val, hp]
      ring
    have hC_eq : eC_lo (finProdFinEquiv (l, cK), kronIndexEquiv K t_lo' cLo) =
        eC_hi (l, kronIndexEquiv (K + 1) t_hi cHi) := by
      apply Fin.ext
      have hk_val : (kronIndexEquiv (K + 1) t_hi cHi : ℕ) =
          cK.1 * (∏ i : Fin K, t_lo' i) + (kronIndexEquiv K t_lo' cLo : ℕ) := by
        dsimp only [kronIndexEquiv, Equiv.coe_fn_mk]
        have hlast : cHi (Fin.last K) = cK :=
          Fin.snoc_last (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) cK cLo
        have hinit : (fun i : Fin K ↦ cHi i.castSucc) = cLo := funext fun i ↦
          Fin.snoc_castSucc (α := fun u : Fin (K + 1) ↦ Fin (t_hi u)) cK cLo i
        rw [hlast, hinit]
      simp only [eC_lo, eC_hi, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finProdFinEquiv, Equiv.coe_fn_mk]
      rw [hk_val, hp]
      ring
    conv_lhs => rw [hR_eq, hC_eq]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      hqcMatrix_apply]
    rw [hqcSubmatrix_apply_kronIndexEquiv R (K + 1) t_hi ht,
      hqcSubmatrix_apply_kronIndexEquiv R K t_lo' (fun i ↦ ht i.castSucc),
      hdecomp j l, show H_lo (finProdFinEquiv (j, rK)) (finProdFinEquiv (l, cK)) = _ from
        hblock j l rK cK, MvPolynomial.coeff_sum]
    let s₀ : Fin t_K := ⟨(t_K + rK.1 - cK.1) % t_K, Nat.mod_lt _ (ht (Fin.last K))⟩
    rw [Finset.sum_eq_single s₀]
    · rw [coeff_rename_castSucc_mul_X_last_pow]
      have hlast_eq : (Finsupp.equivFunOnFinite.symm fun i : Fin (K + 1) ↦
          (t_hi i + (rHi i : ℕ) - (cHi i : ℕ)) % t_hi i) (Fin.last K) = (s₀ : ℕ) := by
        have hr_last : rHi (Fin.last K) = rK :=
          Fin.snoc_last (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) rK rLo
        have hc_last : cHi (Fin.last K) = cK :=
          Fin.snoc_last (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) cK cLo
        simp [s₀, t_K, hr_last, hc_last]
      simp only [hlast_eq, ↓reduceIte]
      congr 1
      ext i
      have hr_init : rHi i.castSucc = rLo i :=
        Fin.snoc_castSucc (α := fun u : Fin (K + 1) ↦ Fin (t_hi u)) rK rLo i
      have hc_init : cHi i.castSucc = cLo i :=
        Fin.snoc_castSucc (α := fun u : Fin (K + 1) ↦ Fin (t_hi u)) cK cLo i
      simp [t_lo', hr_init, hc_init]
    · intro s _ hs
      rw [coeff_rename_castSucc_mul_X_last_pow]
      have hlast_ne : (Finsupp.equivFunOnFinite.symm fun i : Fin (K + 1) ↦
          (t_hi i + (rHi i : ℕ) - (cHi i : ℕ)) % t_hi i) (Fin.last K) ≠ (s : ℕ) := by
        have hr_last : rHi (Fin.last K) = rK :=
          Fin.snoc_last (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) rK rLo
        have hc_last : cHi (Fin.last K) = cK :=
          Fin.snoc_last (α := fun i : Fin (K + 1) ↦ Fin (t_hi i)) cK cLo
        intro heq
        apply hs
        ext
        simpa [s₀, t_K, hr_last, hc_last] using heq.symm
      split_ifs with hms
      · exact absurd hms hlast_ne
      · rfl
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- Verification of Example 2.9 (`\label{ex:hqc2}`, lines 354–388): the `3`-level (`1 × 2`,
`t = ![7, 3, 2]`), `2`-level (`2 × 4`, `t = ![7, 3]`), and `1`-level (`6 × 12`, `t = ![7]`)
polynomial matrices `exHQC2Poly3`, `exHQC2Poly2`, and `exHQC2Poly1` all satisfy
`HQCValidPolyMatrix` and expand under `hqcMatrix` to the exact same `42 × 84` binary parity-check
matrix, which is therefore simultaneously `IsHQCRepresented` at levels `3`, `2`, and `1`. -/
theorem exHQC2_hqc :
    let H₃ : Matrix (Fin 42) (Fin 84) (ZMod 2) :=
      Matrix.reindex (finProdFinEquiv.trans (finCongr (by decide)))
        (finProdFinEquiv.trans (finCongr (by decide)))
        (hqcMatrix (ZMod 2) 3 1 2 ![7, 3, 2] exHQC2Poly3)
    let H₂ : Matrix (Fin 42) (Fin 84) (ZMod 2) :=
      Matrix.reindex (finProdFinEquiv.trans (finCongr (by decide)))
        (finProdFinEquiv.trans (finCongr (by decide)))
        (hqcMatrix (ZMod 2) 2 2 4 ![7, 3] exHQC2Poly2)
    let H₁ : Matrix (Fin 42) (Fin 84) (ZMod 2) :=
      Matrix.reindex (finProdFinEquiv.trans (finCongr (by decide)))
        (finProdFinEquiv.trans (finCongr (by decide)))
        (hqcMatrix (ZMod 2) 1 6 12 ![7] exHQC2Poly1)
    HQCValidPolyMatrix 3 1 2 ![7, 3, 2] exHQC2Poly3 ∧
    HQCValidPolyMatrix 2 2 4 ![7, 3] exHQC2Poly2 ∧
    HQCValidPolyMatrix 1 6 12 ![7] exHQC2Poly1 ∧
    H₃ = H₂ ∧ H₂ = H₁ ∧
    IsHQCRepresented H₃ 3 1 2 ![7, 3, 2] ∧
    IsHQCRepresented H₃ 2 2 4 ![7, 3] ∧
    IsHQCRepresented H₃ 1 6 12 ![7] := by
  dsimp only
  have hval1 : HQCValidPolyMatrix 1 6 12 ![7] exHQC2Poly1 := by
    rw [hqcValidPolyMatrix_iff]
    intro j l m hm i
    rw [MvPolynomial.mem_support_iff] at hm
    fin_cases i
    change m 0 < 7
    by_contra! hge
    apply hm
    have h0 : m 0 ≠ 0 := by omega
    have h1 : m 0 ≠ 1 := by omega
    have h3 : m 0 ≠ 3 := by omega
    have h5 : m 0 ≠ 5 := by omega
    have h6 : m 0 ≠ 6 := by omega
    fin_cases j <;> fin_cases l <;>
      simp [exHQC2Poly1, coeff_X0_pow_fin1_dc, coeff_X0_fin1_dc, coeff_one_fin1_dc,
        h0, h1, h3, h5, h6]
  let x₁_1 : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
  let B₂₁ : Fin 2 → Fin 4 → Fin 3 → MvPolynomial (Fin 1) (ZMod 2) :=
    ![![![0, 0, 1 + x₁_1], ![1, 0, x₁_1 ^ 3], ![0, 0, 0], ![x₁_1 ^ 3, 1 + x₁_1 ^ 5, x₁_1 ^ 6]],
      ![![1, 0, x₁_1 ^ 3], ![0, 0, 1 + x₁_1], ![x₁_1 ^ 3, 1 + x₁_1 ^ 5, x₁_1 ^ 6], ![0, 0, 0]]]
  have ht21 : (fun i : Fin 1 ↦ (![7, 3] : Fin 2 → ℕ) i.castSucc) = ![7] := by
    ext i; fin_cases i; rfl
  have hstep21 := hqcMatrix_coarsen_step (R := ZMod 2) (K := 1) (J := 2) (L := 4)
    (J_lo := 6) (L_lo := 12) (M := 42) (N := 84) ![7, 3] ![7]
    (fun i ↦ by fin_cases i <;> decide) rfl rfl ht21
    (by decide) (by decide) (by decide) (by decide) exHQC2Poly2 exHQC2Poly1 B₂₁
    (fun j l ↦ by
      change exHQC2Poly2 j l = ∑ s : Fin 3,
        MvPolynomial.rename Fin.castSucc (B₂₁ j l s) * MvPolynomial.X 1 ^ (s : ℕ)
      rw [Fin.sum_univ_three]
      fin_cases j <;> fin_cases l <;> simp [exHQC2Poly2, B₂₁, x₁_1])
    (fun j l rK cK ↦ by
      fin_cases j <;> fin_cases l <;> fin_cases rK <;> fin_cases cK <;> rfl)
  have hval2 : HQCValidPolyMatrix 2 2 4 ![7, 3] exHQC2Poly2 := hstep21.1 hval1
  let x₁_2 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
  let x₂_2 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
  let p_2 : MvPolynomial (Fin 2) (ZMod 2) := x₁_2 ^ 3 + (1 + x₁_2 ^ 5) * x₂_2 + x₁_2 ^ 6 * x₂_2 ^ 2
  let B₃₂ : Fin 1 → Fin 2 → Fin 2 → MvPolynomial (Fin 2) (ZMod 2) :=
    ![![![(1 + x₁_2) * x₂_2 ^ 2, 1 + x₁_2 ^ 3 * x₂_2 ^ 2], ![0, p_2]]]
  have ht32 : (fun i : Fin 2 ↦ (![7, 3, 2] : Fin 3 → ℕ) i.castSucc) = ![7, 3] := by
    ext i; fin_cases i <;> rfl
  have hstep32 := hqcMatrix_coarsen_step (R := ZMod 2) (K := 2) (J := 1) (L := 2)
    (J_lo := 2) (L_lo := 4) (M := 42) (N := 84) ![7, 3, 2] ![7, 3]
    (fun i ↦ by fin_cases i <;> decide) rfl rfl ht32
    (by decide) (by decide) (by decide) (by decide) exHQC2Poly3 exHQC2Poly2 B₃₂
    (fun j l ↦ by
      change exHQC2Poly3 j l = ∑ s : Fin 2,
        MvPolynomial.rename Fin.castSucc (B₃₂ j l s) * MvPolynomial.X 2 ^ (s : ℕ)
      rw [Fin.sum_univ_two]
      fin_cases j; fin_cases l <;> simp [exHQC2Poly3, B₃₂, x₁_2, x₂_2, p_2])
    (fun j l rK cK ↦ by
      fin_cases j; fin_cases l <;> fin_cases rK <;> fin_cases cK <;> rfl)
  have hval3 : HQCValidPolyMatrix 3 1 2 ![7, 3, 2] exHQC2Poly3 := hstep32.1 hval2
  exact ⟨hval3, hval2, hval1, hstep32.2, hstep21.2,
    ⟨by decide, by decide, exHQC2Poly3, hval3, rfl⟩,
    ⟨by decide, by decide, exHQC2Poly2, hval2, hstep32.2⟩,
    ⟨by decide, by decide, exHQC2Poly1, hval1, hstep32.2.trans hstep21.2⟩⟩

end HierarchicalQC

/-! ### 3. $D$-disjunct matrices (`def:disjunct`) and minimum distance (`prop:mindis`) -/

section DisjunctAndMinDist

/-- A binary matrix `M : Matrix ρ ι (ZMod 2)` (or more generally over `F` with `0` and `1`) is
**$D$-disjunct** (`def:disjunct`) if for every subset `S` of at most `D` columns and every
designated column `j ∉ S`, there exists a row `i` such that `M i j = 1` and `M i k = 0` for all
`k ∈ S`. -/
def IsDisjunct {F ρ ι : Type*} [Zero F] [One F] (D : ℕ) (M : Matrix ρ ι F) : Prop :=
  ∀ (S : Finset ι) (j : ι), S.card ≤ D → j ∉ S →
    ∃ i : ρ, M i j = 1 ∧ ∀ k ∈ S, M i k = 0

/-- Unfolding `IsDisjunct`. -/
theorem isDisjunct_iff {F ρ ι : Type*} [Zero F] [One F] (D : ℕ) (M : Matrix ρ ι F) :
    IsDisjunct D M ↔
      ∀ (S : Finset ι) (j : ι), S.card ≤ D → j ∉ S →
        ∃ i : ρ, M i j = 1 ∧ ∀ k ∈ S, M i k = 0 := Iff.rfl

/-- Antitonicity of $D$-disjunctness: if `D₁ ≤ D₂` and `M` is `D₂`-disjunct, then `M` is
`D₁`-disjunct. -/
theorem IsDisjunct.mono {F ρ ι : Type*} [Zero F] [One F] {D₁ D₂ : ℕ} {M : Matrix ρ ι F}
    (h : IsDisjunct D₂ M) (hD : D₁ ≤ D₂) : IsDisjunct D₁ M :=
  fun S j hS hj ↦ h S j (hS.trans hD) hj

/-- **Proposition `prop:mindis`**: If `M : Matrix ρ ι F` is a $D$-disjunct matrix over a field `F`
and `M.checkedBy ≠ ⊥`, then the linear code `M.checkedBy` has minimum Hamming distance at least
`D + 2`. -/
theorem hammingMinDist_checkedBy_ge_of_isDisjunct {F ρ ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {D : ℕ} {M : Matrix ρ ι F}
    (hM : IsDisjunct D M) (hne : M.checkedBy ≠ ⊥) :
    D + 2 ≤ (M.checkedBy : Set (ι → F)).hammingMinDist := by
  classical
  have hparity : M.checkedBy.IsParityCheckMatrix M :=
    (TauCeti.LinearCode.isParityCheckMatrix_def M.checkedBy M).mpr rfl
  rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hne hparity
    (by omega)]
  intro s hs
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  by_contra hgi
  let S : Finset ι := s.erase i.1
  have hS_card : S.card ≤ D := by
    have hcard_erase : S.card = s.card - 1 := Finset.card_erase_of_mem i.2
    omega
  have hi_not : i.1 ∉ S := Finset.notMem_erase i.1 s
  obtain ⟨r, hr1, hr0⟩ := hM S i.1 hS_card hi_not
  have hrow := congrFun hsum r
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply] at hrow
  have hsingle : (∑ k : s, g k * M r k.1) = g i * M r i.1 := by
    refine Finset.sum_eq_single i ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))
    intro k _ hki
    have hk_ne : k.1 ≠ i.1 := fun heq ↦ hki (Subtype.ext heq)
    have hkS : k.1 ∈ S := Finset.mem_erase.mpr ⟨hk_ne, k.2⟩
    rw [hr0 k.1 hkS, mul_zero]
  rw [hsingle, hr1, mul_one] at hrow
  exact hgi hrow

end DisjunctAndMinDist

/-! ### 4. Kautz–Singleton (`construction:KS`) and McMillon–Haymaker (`construction:MH`) -/

section Constructions

/-- The Kautz–Singleton binary superimposed matrix (`construction:KS`) of a finite `F`-linear
code `C : LinearCode F ι`: rows are indexed by `(ι × F)` (replacing each symbol `β ∈ F` in
coordinate `i` by its standard unit column vector `e_β`) and columns by codewords `c : C`. -/
def ksMatrix {F ι : Type*} [Semiring F] [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    Matrix (ι × F) C (ZMod 2) :=
  Matrix.of fun ⟨i, β⟩ c ↦ if c.1 i = β then 1 else 0

/-- Entry formula for `ksMatrix`. -/
@[simp, grind =]
theorem ksMatrix_apply {F ι : Type*} [Semiring F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) (i : ι) (β : F) (c : C) :
    ksMatrix C (i, β) c = if c.1 i = β then 1 else 0 := (rfl)

/-- The McMillon–Haymaker binary parity-check matrix `H_C` (`construction:MH`) indexed in
canonical $p$-ary lexicographic order: rows are `Fin n × Fin (p ^ r)` (block row `i` ordered by
`pAryIndexEquiv hcard hα`) and columns are `Fin ((p ^ r) ^ k)` (codewords `c ∈ C` ordered via an
indexing equivalence `C ≃ Fin ((p ^ r) ^ k)`). -/
noncomputable def mhParityCheckMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) :
    Matrix (Fin n × Fin (p ^ r)) (Fin ((p ^ r) ^ k)) (ZMod 2) :=
  Matrix.of fun ⟨i, b⟩ col ↦
    if (eC.symm col).1 i = (pAryIndexEquiv hcard hα).symm b then 1 else 0

/-- Entry evaluation of `mhParityCheckMatrix`. -/
@[simp, grind =]
theorem mhParityCheckMatrix_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (i : Fin n) (b : Fin (p ^ r)) (col : Fin ((p ^ r) ^ k)) :
    mhParityCheckMatrix hcard hα C eC (i, b) col =
      if (eC.symm col).1 i = (pAryIndexEquiv hcard hα).symm b then 1 else 0 := (rfl)

/-- `mhParityCheckMatrix` is reindexing-equivalent to `ksMatrix C` via `pAryIndexEquiv` on rows
and `eC` on columns. -/
theorem mhParityCheckMatrix_eq_reindex_ksMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) :
    mhParityCheckMatrix hcard hα C eC =
      Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin n)) (pAryIndexEquiv hcard hα)) eC
        (ksMatrix C) := by
  ext ⟨i, b⟩ col
  simp [mhParityCheckMatrix_apply, ksMatrix_apply]

/-- Sufficient condition for $D$-disjunctness of `ksMatrix C` (`construction:KS`). -/
theorem isDisjunct_ksMatrix {F ι : Type*} [Semiring F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) {D : ℕ}
    (hD : ∀ (S : Finset C) (c₀ : C), S.card ≤ D → c₀ ∉ S →
      ∃ i : ι, ∀ c ∈ S, c.1 i ≠ c₀.1 i) :
    IsDisjunct D (ksMatrix C) := by
  intro S c₀ hS hc₀
  obtain ⟨i, hi⟩ := hD S c₀ hS hc₀
  refine ⟨(i, c₀.1 i), ?_, ?_⟩
  · simp [ksMatrix_apply]
  · intro c hcS
    simp [ksMatrix_apply, hi c hcS]

/-- Explicit $D$-disjunctness of `ksMatrix C` with `D = (Fintype.card ι - 1) / (Fintype.card ι - d)`
when `d ≤ (C : Set (ι → F)).hammingMinDist` and `d < Fintype.card ι` (line 411 of
`arXiv:2512.23872v1`). -/
theorem isDisjunct_ksMatrix_of_hammingMinDist {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) {d : ℕ}
    (hd : d ≤ (C : Set (ι → F)).hammingMinDist) (hd_lt : d < Fintype.card ι) :
    IsDisjunct ((Fintype.card ι - 1) / (Fintype.card ι - d)) (ksMatrix C) := by
  classical
  apply isDisjunct_ksMatrix
  intro S c₀ hS hc₀
  by_contra hno
  push Not at hno
  let hitCount : C → ℕ := fun c ↦ (Finset.univ.filter fun i : ι ↦ c.1 i = c₀.1 i).card
  have hhit_le : ∀ c ∈ S, hitCount c ≤ Fintype.card ι - d := by
    intro c hcS
    have hne : c.1 ≠ c₀.1 := fun heq ↦ hc₀ (Subtype.ext heq ▸ hcS)
    have hdist : d ≤ hammingDist c.1 c₀.1 :=
      hd.trans (Set.hammingMinDist_le c.2 c₀.2 hne)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun i ↦ c.1 i = c₀.1 i)
    rw [Finset.card_univ] at hpart
    change hitCount c + hammingDist c.1 c₀.1 = Fintype.card ι at hpart
    omega
  have hsum_le : ∑ c ∈ S, hitCount c ≤ S.card * (Fintype.card ι - d) := by
    calc
      ∑ c ∈ S, hitCount c ≤ ∑ _c ∈ S, (Fintype.card ι - d) := Finset.sum_le_sum hhit_le
      _ = S.card * (Fintype.card ι - d) := by rw [Finset.sum_const, smul_eq_mul]
  have hcov : (Finset.univ : Finset ι).card ≤ ∑ c ∈ S, hitCount c := by
    calc
      (Finset.univ : Finset ι).card ≤
          (S.biUnion fun c ↦ Finset.univ.filter fun i : ι ↦ c.1 i = c₀.1 i).card := by
        refine Finset.card_le_card fun i _ ↦ Finset.mem_biUnion.mpr ?_
        obtain ⟨c, hcS, hci⟩ := hno i
        exact ⟨c, hcS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
      _ ≤ ∑ c ∈ S, hitCount c := Finset.card_biUnion_le
  rw [Finset.card_univ] at hcov
  have hS_mul : S.card * (Fintype.card ι - d) ≤
      ((Fintype.card ι - 1) / (Fintype.card ι - d)) * (Fintype.card ι - d) :=
    Nat.mul_le_mul_right _ hS
  have hdiv_le : ((Fintype.card ι - 1) / (Fintype.card ι - d)) * (Fintype.card ι - d) ≤
      Fintype.card ι - 1 := by
    rw [mul_comm]
    exact Nat.mul_div_le (Fintype.card ι - 1) (Fintype.card ι - d)
  have hpos : 0 < Fintype.card ι := by omega
  omega

/-- Construction I's matrix `mhParityCheckMatrix` is
`⌊(n - 1) / (n - d)⌋`-disjunct whenever `d ≤ (C : Set (Fin n → F)).hammingMinDist` and
`d < n` (`construction:MH`, line 411). -/
theorem isDisjunct_mhParityCheckMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) {d : ℕ}
    (hd : d ≤ (C : Set (Fin n → F)).hammingMinDist) (hd_lt : d < n) :
    IsDisjunct ((n - 1) / (n - d)) (mhParityCheckMatrix hcard hα C eC) := by
  have hks := isDisjunct_ksMatrix_of_hammingMinDist C hd (by simpa using hd_lt)
  rw [Fintype.card_fin] at hks
  intro S col₀ hS hcol₀
  let eRow := Equiv.prodCongr (Equiv.refl (Fin n)) (pAryIndexEquiv hcard hα)
  have hS_ks : (S.image eC.symm).card ≤ (n - 1) / (n - d) :=
    (Finset.card_image_le).trans hS
  have hc₀_not : eC.symm col₀ ∉ S.image eC.symm := by
    intro hmem
    obtain ⟨col, hcolS, hcol_eq⟩ := Finset.mem_image.mp hmem
    exact hcol₀ (eC.symm.injective hcol_eq ▸ hcolS)
  obtain ⟨r_ks, hr1, hr0⟩ := hks (S.image eC.symm) (eC.symm col₀) hS_ks hc₀_not
  refine ⟨eRow r_ks, ?_, ?_⟩
  · rw [mhParityCheckMatrix_eq_reindex_ksMatrix]
    have hre : Matrix.reindex eRow eC (ksMatrix C) (eRow r_ks) col₀ =
        ksMatrix C r_ks (eC.symm col₀) := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact hre.trans hr1
  · intro col hcolS
    rw [mhParityCheckMatrix_eq_reindex_ksMatrix]
    have hre : Matrix.reindex eRow eC (ksMatrix C) (eRow r_ks) col =
        ksMatrix C r_ks (eC.symm col) := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact hre.trans (hr0 (eC.symm col) (Finset.mem_image_of_mem _ hcolS))

/-- Canonical $p$-ary lexicographic indexing `C ≃ Fin ((p ^ r) ^ k)` of the codewords of an
`[n, k]_q` linear code `C : LinearCode F (Fin n)` (`construction:MH`, line 407), ordered by
`tuplePAryIndexEquiv hcard hα n`. -/
noncomputable def codewordPAryEquiv {F : Type*} [Field F] [Fintype F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (hk : Module.finrank F C = k) :
    C ≃ Fin ((p ^ r) ^ k) := by
  classical
  let f : C → Fin ((p ^ r) ^ n) := fun c ↦ tuplePAryIndexEquiv hcard hα n c.1
  have hf : Function.Injective f := fun c₁ c₂ h ↦
    Subtype.ext ((tuplePAryIndexEquiv hcard hα n).injective h)
  let lo : LinearOrder C := LinearOrder.lift' f hf
  have hcardC : (Finset.univ : Finset C).card = (p ^ r) ^ k := by
    rw [Finset.card_univ]
    have hm : Fintype.card C = Fintype.card F ^ Module.finrank F C :=
      Module.card_eq_pow_finrank
    rw [hm, hcard, hk]
  exact ((@Finset.orderIsoOfFin C lo (Finset.univ : Finset C) ((p ^ r) ^ k) hcardC).toEquiv.trans
    (Equiv.subtypeUnivEquiv Finset.mem_univ)).symm

/-- `(codewordPAryEquiv hcard hα C hk).symm` is strictly monotone in the $p$-ary lexicographic
rank `tuplePAryIndexEquiv hcard hα n`. -/
theorem codewordPAryEquiv_symm_strictMono {F : Type*} [Field F] [Fintype F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (hk : Module.finrank F C = k) :
    StrictMono fun t : Fin ((p ^ r) ^ k) ↦
      (tuplePAryIndexEquiv hcard hα n ((codewordPAryEquiv hcard hα C hk).symm t).1 : ℕ) := by
  classical
  intro t₁ t₂ ht
  let f : C → Fin ((p ^ r) ^ n) := fun c ↦ tuplePAryIndexEquiv hcard hα n c.1
  have hf : Function.Injective f := fun c₁ c₂ h ↦
    Subtype.ext ((tuplePAryIndexEquiv hcard hα n).injective h)
  let lo : LinearOrder C := LinearOrder.lift' f hf
  have hcardC : (Finset.univ : Finset C).card = (p ^ r) ^ k := by
    rw [Finset.card_univ]
    have hm : Fintype.card C = Fintype.card F ^ Module.finrank F C :=
      Module.card_eq_pow_finrank
    rw [hm, hcard, hk]
  let iso : Fin ((p ^ r) ^ k) ≃o (Finset.univ : Finset C) :=
    @Finset.orderIsoOfFin C lo (Finset.univ : Finset C) ((p ^ r) ^ k) hcardC
  exact iso.strictMono ht

/-- Reindexing rows of a parity-check matrix `M` leaves `M.checkedBy` literally unchanged, while
reindexing columns by `eCol` maps `M.checkedBy` via `LinearEquiv.funCongrLeft F F eCol.symm`. -/
theorem checkedBy_reindex {F ρ ρ' ι ι' : Type*} [Field F] [Fintype ι] [Fintype ι']
    (M : Matrix ρ ι F) (eRow : ρ ≃ ρ') (eCol : ι ≃ ι') :
    (Matrix.reindex eRow eCol M).checkedBy =
      M.checkedBy.map (LinearEquiv.funCongrLeft F F eCol.symm).toLinearMap := by
  have hdecomp : Matrix.reindex eRow eCol M = (M.submatrix eRow.symm id).submatrix id eCol.symm :=
    rfl
  rw [hdecomp, Matrix.checkedBy_submatrix_equiv]
  congr 1
  ext x
  simp only [Matrix.mem_checkedBy_iff]
  constructor
  · intro h
    ext r
    have hr := congrFun h (eRow r)
    simpa [Matrix.mulVec, dotProduct] using hr
  · intro h
    ext r'
    have hr := congrFun h (eRow.symm r')
    simpa [Matrix.mulVec, dotProduct] using hr

/-- For any codeword ordering `eC : C ≃ Fin ((p ^ r) ^ k)`, `(mhParityCheckMatrix hcard hα C eC)`
checks a binary code permutation-equivalent to `(ksMatrix C).checkedBy`. -/
theorem isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n)) [Fintype C]
    (eC : C ≃ Fin ((p ^ r) ^ k)) :
    TauCeti.IsPermutationEquivalent
      (ksMatrix C).checkedBy (mhParityCheckMatrix hcard hα C eC).checkedBy := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨eC, ?_⟩
  rw [mhParityCheckMatrix_eq_reindex_ksMatrix, checkedBy_reindex]

/-- Any two column orderings `e₁, e₂` in `mhParityCheckMatrix` yield permutation-equivalent
binary codes. -/
theorem isPermutationEquivalent_checkedBy_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (e₁ e₂ : C ≃ Fin ((p ^ r) ^ k)) :
    TauCeti.IsPermutationEquivalent
      (mhParityCheckMatrix hcard hα C e₁).checkedBy
      (mhParityCheckMatrix hcard hα C e₂).checkedBy := by
  let _ : Fintype C := Fintype.ofEquiv _ e₁.symm
  exact (isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα C e₁).symm.trans
    (isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα C e₂)

private lemma zmod2_eq_one_of_ne_zero {u : ZMod 2} (hu : u ≠ 0) : u = 1 := by
  revert u; decide

/-- Every binary codeword in `(ksMatrix C).checkedBy` over a nonempty coordinate set `ι` has even
Hamming weight, because the rows `(i₀, β)` (`β ∈ F`) sum to the all-ones vector. -/
theorem even_hammingNorm_of_mem_checkedBy_ksMatrix
    {F ι : Type*} [Semiring F] [Finite F] [DecidableEq F] [Nonempty ι]
    {C : TauCeti.LinearCode F ι} [Fintype C] {x : C → ZMod 2}
    (hx : x ∈ (ksMatrix C).checkedBy) :
    Even (hammingNorm x) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hzero : ∀ β : F, (ksMatrix C *ᵥ x) (i₀, β) = 0 := fun β ↦
    congrFun (Matrix.mem_checkedBy_iff.mp hx) (i₀, β)
  have hsum : (∑ β : F, (ksMatrix C *ᵥ x) (i₀, β)) = 0 := by
    simp [hzero]
  have hcol : (∑ β : F, (ksMatrix C *ᵥ x) (i₀, β)) = ∑ c : C, x c := by
    simp only [Matrix.mulVec, dotProduct, ksMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_ite_eq Finset.univ (c.1 i₀) fun _ ↦ (1 : ZMod 2)]
    simp
  rw [hcol] at hsum
  have hwt : ((hammingNorm x : ℕ) : ZMod 2) = ∑ c : C, x c := by
    change ((Finset.univ.filter (fun c : C ↦ x c ≠ 0)).card : ZMod 2) = ∑ c : C, x c
    symm
    calc
      ∑ c : C, x c = ∑ c ∈ Finset.univ.filter (fun c : C ↦ x c ≠ 0), x c := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : x c = 0 <;> simp [hc]
      _ = ∑ _c ∈ Finset.univ.filter (fun c : C ↦ x c ≠ 0), (1 : ZMod 2) :=
        Finset.sum_congr rfl fun c hc ↦ zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hc).2
      _ = ((Finset.univ.filter (fun c : C ↦ x c ≠ 0)).card : ZMod 2) := by simp
  rw [← hwt] at hsum
  rwa [ZMod.natCast_eq_zero_iff_even] at hsum

end Constructions

end Papers.arxiv_2512_23872
