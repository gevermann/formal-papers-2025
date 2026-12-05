module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Sweke, Seongwook Shin, Elies
   Gil-Fuster, "Kernel-based dequantization of variational QML without Random Fourier Features",
   arXiv:2503.23931, https://arxiv.org/abs/2503.23931. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23931.Defs
public import Papers.arxiv_2503_23931.PQC
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MPS Weightings, Symmetrization, Feature-Map MPS, and Exact Contraction

This module formalizes Sections 3 and 4 (algebraic and tensor-network identities) of Sweke,
Shin, and Gil-Fuster (`arXiv:2503.23931`):

* Open-boundary MPS algebraic operations: rank-1 product states (`MPS.rankOne`), scalar
  scaling (`MPS.scale`), direct sum (`MPS.add`), Hadamard/copy-tensor product (`MPS.hadamard`),
  scalar ring-hom mapping (`MPS.map`), local-vector modulation (`MPS.mulLocalVec`), and
  index-flip (`MPS.flip`), together with exact evaluation and bond-dimension bounds.
* Symmetric MPS weightings (`MPS.IsSymmetricWeighting`), induced weightings on `Ω_D`
  (`MPS.inducedWeight`, Section 3, Eq. 21), additive symmetrization (`MPS.symmetrize`,
  Section 3, lines 431–437) with bond dimension at most `2 D`, its sharp non-vanishing
  condition, and a counterexample showing strict non-vanishing alone is not preserved by
  additive symmetrization (`symmetrize_not_always_nonzero`).
* Local Fourier vectors `|ψ^(j)_D(x)⟩` (Section 4, Eqs. 26–27), the bond-dimension-2 MPS
  representation `zeroBoostMPS` of tensor `C` (Eqs. 28–29), the copy tensor `δ_{i,j,k}`
  (Eq. 30), the weighted MPS `B^{w̃_s} = C ⊙ w̃_s` (Eqs. 31–34), its exact squared norm
  `⟨B^{w̃_s} | B^{w̃_s}⟩ = 2 ‖w‖_2^2` (Eqs. 35–38), the feature-map MPS representation of
  `|φ^(2)_{(D, w)}(x)⟩` (Eqs. 39–40), exactness of edge-bond-bond transfer-matrix contraction
  (`MPS.innerContract_eq_sum`), and the exact kernel contraction ratio identity (Eq. 42).
-/

public section

namespace Papers.arxiv_2503_23931

open scoped ComplexConjugate Matrix

/-! ### Fundamental MPS operations -/

namespace MPS

variable {𝕜 : Type*} {d : ℕ} {physDim : Fin d → ℕ}

/-- A rank-1 (bond-dimension-1) product MPS representing `k ↦ ∏_j v j (k j)`. -/
def rankOne (v : (j : Fin d) → Fin (physDim j) → 𝕜) : MPS 𝕜 physDim where
  bondDim _ := 1
  bondDim_zero := rfl
  bondDim_last := rfl
  site j k := fun _ _ ↦ v j k

/-- Bond dimension of `MPS.rankOne` is `1` at every bond. -/
theorem rankOne_bondDim (v : (j : Fin d) → Fin (physDim j) → 𝕜) (i : Fin (d + 1)) :
    (rankOne v).bondDim i = 1 := by
  rfl

/-- Bond dimension of `MPS.rankOne` is `1`. -/
theorem rankOne_maxBondDim (v : (j : Fin d) → Fin (physDim j) → 𝕜) :
    (rankOne v).maxBondDim = 1 := by
  apply le_antisymm
  · exact (rankOne v).maxBondDim_le fun _ ↦ le_rfl
  · exact (rankOne v).one_le_maxBondDim

/-- Prefix evaluation of `MPS.rankOne`. -/
private theorem rankOne_prefixVec [CommSemiring 𝕜]
    (v : (j : Fin d) → Fin (physDim j) → 𝕜) (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d) (α : Fin ((rankOne v).bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      (rankOne v).prefixVec k m hm α =
        ∏ r : Fin m, v ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ (k ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
  | 0, _, _ => by simp
  | m + 1, hm, α => by
      rw [prefixVec_succ]
      change ∑ x : Fin 1, (rankOne v).prefixVec k m (Nat.le_of_succ_le hm) x *
          v ⟨m, hm⟩ (k ⟨m, hm⟩) = _
      rw [Fin.sum_univ_one, Fin.prod_univ_castSucc]
      have ih := rankOne_prefixVec v k m (Nat.le_of_succ_le hm) ⟨0, by change 0 < 1; omega⟩
      exact congrArg (· * v ⟨m, hm⟩ (k ⟨m, hm⟩)) ih

/-- Exact evaluation of a rank-1 product MPS: `(rankOne v).eval k = ∏ j, v j (k j)`. -/
theorem rankOne_eval [CommSemiring 𝕜] (v : (j : Fin d) → Fin (physDim j) → 𝕜)
    (k : (j : Fin d) → Fin (physDim j)) :
    (rankOne v).eval k = ∏ j : Fin d, v j (k j) := by
  rw [eval_eq_prefixVec _ _ ⟨0, by change 0 < 1; omega⟩, rankOne_prefixVec]

/-- Scalar multiplication of an MPS on `d > 0` sites, implemented at site `0` without
increasing bond dimension. -/
def scale [Semiring 𝕜] (_hd : 0 < d) (c : 𝕜) (A : MPS 𝕜 physDim) : MPS 𝕜 physDim where
  bondDim := A.bondDim
  bondDim_zero := A.bondDim_zero
  bondDim_last := A.bondDim_last
  site j k := if j.val = 0 then c • A.site j k else A.site j k

/-- Bond dimension of `MPS.scale` equals that of `A`. -/
theorem scale_bondDim [Semiring 𝕜] (hd : 0 < d) (c : 𝕜) (A : MPS 𝕜 physDim)
    (i : Fin (d + 1)) :
    (A.scale hd c).bondDim i = A.bondDim i := by
  rfl

/-- Maximum bond dimension of `MPS.scale` equals that of `A`. -/
theorem scale_maxBondDim [Semiring 𝕜] (hd : 0 < d) (c : 𝕜) (A : MPS 𝕜 physDim) :
    (A.scale hd c).maxBondDim = A.maxBondDim :=
  maxBondDim_congr _ _ fun _ ↦ rfl

private theorem scale_prefixVec [CommSemiring 𝕜] (hd : 0 < d) (c : 𝕜) (A : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d), 1 ≤ m →
      (A.scale hd c).prefixVec k m hm = c • A.prefixVec k m hm
  | 0, _, h1 => by omega
  | 1, hm, _ => by
      rw [prefixVec_succ (A.scale hd c), prefixVec_succ A]
      ext β
      change (∑ α : Fin (A.bondDim ⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩),
          (A.scale hd c).prefixVec k 0 (Nat.zero_le d) α *
            (A.scale hd c).site ⟨0, hm⟩ (k ⟨0, hm⟩) α β) =
        c * ∑ α : Fin (A.bondDim ⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩),
          A.prefixVec k 0 (Nat.zero_le d) α * A.site ⟨0, hm⟩ (k ⟨0, hm⟩) α β
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have h0s : (A.scale hd c).prefixVec k 0 (Nat.zero_le d) α = 1 :=
        prefixVec_zero (A.scale hd c) k (Nat.zero_le d) α
      have h0a : A.prefixVec k 0 (Nat.zero_le d) α = 1 :=
        prefixVec_zero A k (Nat.zero_le d) α
      have hsite : (A.scale hd c).site ⟨0, hm⟩ (k ⟨0, hm⟩) α β =
          c * A.site ⟨0, hm⟩ (k ⟨0, hm⟩) α β := by
        dsimp only [scale]
        simp only [↓reduceIte]
        rfl
      rw [h0s, h0a, hsite]
      ring
  | m + 2, hm, _ => by
      rw [prefixVec_succ (A.scale hd c), prefixVec_succ A,
        scale_prefixVec hd c A k (m + 1) (Nat.le_of_succ_le hm) (by omega)]
      ext β
      change (∑ α : Fin (A.bondDim ⟨m + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
          (c * A.prefixVec k (m + 1) (Nat.le_of_succ_le hm) α) *
            (A.scale hd c).site ⟨m + 1, hm⟩ (k ⟨m + 1, hm⟩) α β) =
        c * ∑ α : Fin (A.bondDim ⟨m + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
          A.prefixVec k (m + 1) (Nat.le_of_succ_le hm) α *
            A.site ⟨m + 1, hm⟩ (k ⟨m + 1, hm⟩) α β
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hsite : (A.scale hd c).site ⟨m + 1, hm⟩ (k ⟨m + 1, hm⟩) α β =
          A.site ⟨m + 1, hm⟩ (k ⟨m + 1, hm⟩) α β := by
        simp [scale]
      rw [hsite]
      ring

/-- Exact evaluation of `MPS.scale`: `(A.scale hd c).eval k = c * A.eval k`. -/
theorem scale_eval [CommSemiring 𝕜] (hd : 0 < d) (c : 𝕜) (A : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    (A.scale hd c).eval k = c * A.eval k := by
  let α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
  rw [eval_eq_prefixVec (A.scale hd c) k α, eval_eq_prefixVec A k α,
    scale_prefixVec hd c A k d le_rfl hd]
  rfl

/-- Bond-dimension profile for the direct sum of two MPSs. -/
private def addBondDim (d : ℕ) (a b : Fin (d + 1) → ℕ) (i : Fin (d + 1)) : ℕ :=
  if i.val = 0 ∨ i.val = d then 1 else a i + b i

private theorem addBondDim_eq_add {a b : Fin (d + 1) → ℕ} {m : ℕ} (h0 : 0 < m) (hmd : m < d) :
    addBondDim d a b ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hmd)⟩ =
      a ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hmd)⟩ +
        b ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hmd)⟩ := by
  have h1 : ¬ (m = 0 ∨ m = d) := by omega
  simp [addBondDim, h1]

/-- Helper splitting a sum over `Fin (p + q)` into the first `p` and last `q` indices. -/
private theorem sum_fin_add_split {α : Type*} [AddCommMonoid α] {p q : ℕ}
    (f : Fin (p + q) → α) :
    ∑ i : Fin (p + q), f i =
      (∑ a : Fin p, f ⟨a.val, by omega⟩) + ∑ b : Fin q, f ⟨p + b.val, by omega⟩ := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rfl

private abbrev bondZeroFin (C : MPS 𝕜 physDim) {j : Fin d} (hj0 : j.val = 0) :
    Fin (C.bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
  ⟨0, by
    have hfin : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (d + 1)) = 0 := Fin.ext hj0
    rw [hfin, C.bondDim_zero]; omega⟩

private abbrev bondLastFin (C : MPS 𝕜 physDim) {j : Fin d} (hjd : j.val + 1 = d) :
    Fin (C.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
  ⟨0, by
    have hfin : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (d + 1)) = Fin.last d := Fin.ext hjd
    rw [hfin, C.bondDim_last]; omega⟩

/-- Direct sum `A + B` of two open-boundary MPSs on `d > 0` sites, with internal bond
dimensions `D_j + D'_j` (Section 3, lines 431–437; Section 4, Eq. 29). -/
def add [AddCommMonoid 𝕜] (_hd : 0 < d) (A B : MPS 𝕜 physDim) : MPS 𝕜 physDim where
  bondDim := addBondDim d A.bondDim B.bondDim
  bondDim_zero := by simp [addBondDim]
  bondDim_last := by simp [addBondDim]
  site j k := fun α β ↦
    if hj0 : j.val = 0 then
      if hjd : j.val + 1 = d then
        A.site j k (bondZeroFin A hj0) (bondLastFin A hjd) +
          B.site j k (bondZeroFin B hj0) (bondLastFin B hjd)
      else
        if hβ : β.val < A.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ then
          A.site j k (bondZeroFin A hj0) ⟨β.val, hβ⟩
        else
          B.site j k (bondZeroFin B hj0)
            ⟨β.val - A.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, by
              have hlt := β.isLt
              have hbd := addBondDim_eq_add (a := A.bondDim) (b := B.bondDim)
                (m := j.val + 1) (by omega) (by omega)
              omega⟩
    else
      if hjd : j.val + 1 = d then
        if hα : α.val < A.bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then
          A.site j k ⟨α.val, hα⟩ (bondLastFin A hjd)
        else
          B.site j k
            ⟨α.val - A.bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, by
              have hlt := α.isLt
              have hbd := addBondDim_eq_add (a := A.bondDim) (b := B.bondDim)
                (m := j.val) (by omega) j.isLt
              omega⟩
            (bondLastFin B hjd)
      else
        if hα : α.val < A.bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then
          if hβ : β.val < A.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ then
            A.site j k ⟨α.val, hα⟩ ⟨β.val, hβ⟩
          else 0
        else
          if _hβ : β.val < A.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ then 0
          else
            B.site j k
              ⟨α.val - A.bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, by
                have hlt := α.isLt
                have hbd := addBondDim_eq_add (a := A.bondDim) (b := B.bondDim)
                  (m := j.val) (by omega) j.isLt
                omega⟩
              ⟨β.val - A.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, by
                have hlt := β.isLt
                have hbd := addBondDim_eq_add (a := A.bondDim) (b := B.bondDim)
                  (m := j.val + 1) (by omega) (by omega)
                omega⟩

/-- Bond dimension of `MPS.add` at an interior bond `0 < i < d` equals
`A.bondDim i + B.bondDim i`. -/
theorem add_bondDim_interior [AddCommMonoid 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim)
    (i : Fin (d + 1)) (h0 : 0 < i.val) (hlt : i.val < d) :
    (A.add hd B).bondDim i = A.bondDim i + B.bondDim i := by
  change addBondDim d A.bondDim B.bondDim i = _
  have hnot : ¬ (i.val = 0 ∨ i.val = d) := by omega
  simp only [addBondDim, hnot, ↓reduceIte]

/-- Bond dimension of `MPS.add` is at most `A.maxBondDim + B.maxBondDim`. -/
theorem add_maxBondDim_le [AddCommMonoid 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim) :
    (A.add hd B).maxBondDim ≤ A.maxBondDim + B.maxBondDim := by
  refine (A.add hd B).maxBondDim_le fun i ↦ ?_
  change addBondDim d A.bondDim B.bondDim i ≤ A.maxBondDim + B.maxBondDim
  unfold addBondDim
  split_ifs
  · have hA := A.one_le_maxBondDim
    omega
  · exact Nat.add_le_add (A.bondDim_le_maxBondDim i) (B.bondDim_le_maxBondDim i)

private theorem add_site_interior_AA [AddCommMonoid 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim)
    {m : ℕ} (hm : m < d) (hm0 : m ≠ 0) (hmd : m + 1 ≠ d) (k : Fin (physDim ⟨m, hm⟩))
    (α : Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_lt hm⟩))
    (β : Fin ((A.add hd B).bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩))
    (hα : α.val < A.bondDim ⟨m, Nat.lt_succ_of_lt hm⟩)
    (hβ : β.val < A.bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩) :
    (A.add hd B).site ⟨m, hm⟩ k α β = A.site ⟨m, hm⟩ k ⟨α.val, hα⟩ ⟨β.val, hβ⟩ := by
  dsimp only [add]
  simp only [hm0, hmd, hα, hβ, ↓reduceDIte]

private theorem add_site_interior_AB [AddCommMonoid 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim)
    {m : ℕ} (hm : m < d) (hm0 : m ≠ 0) (hmd : m + 1 ≠ d) (k : Fin (physDim ⟨m, hm⟩))
    (α : Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_lt hm⟩))
    (β : Fin ((A.add hd B).bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩))
    (hα : α.val < A.bondDim ⟨m, Nat.lt_succ_of_lt hm⟩)
    (hβ : ¬ β.val < A.bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩) :
    (A.add hd B).site ⟨m, hm⟩ k α β = 0 := by
  dsimp only [add]
  simp only [hm0, hmd, hα, hβ, ↓reduceDIte]

private theorem add_site_interior_BA [AddCommMonoid 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim)
    {m : ℕ} (hm : m < d) (hm0 : m ≠ 0) (hmd : m + 1 ≠ d) (k : Fin (physDim ⟨m, hm⟩))
    (α : Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_lt hm⟩))
    (β : Fin ((A.add hd B).bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩))
    (hα : ¬ α.val < A.bondDim ⟨m, Nat.lt_succ_of_lt hm⟩)
    (hβ : β.val < A.bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩) :
    (A.add hd B).site ⟨m, hm⟩ k α β = 0 := by
  dsimp only [add]
  simp only [hm0, hmd, hα, hβ, ↓reduceDIte]

private theorem add_site_interior_BB [AddCommMonoid 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim)
    {m : ℕ} (hm : m < d) (hm0 : m ≠ 0) (hmd : m + 1 ≠ d) (k : Fin (physDim ⟨m, hm⟩))
    (α : Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_lt hm⟩))
    (β : Fin ((A.add hd B).bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩))
    (hα : ¬ α.val < A.bondDim ⟨m, Nat.lt_succ_of_lt hm⟩)
    (hβ : ¬ β.val < A.bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩)
    (hα' : α.val - A.bondDim ⟨m, Nat.lt_succ_of_lt hm⟩ < B.bondDim ⟨m, Nat.lt_succ_of_lt hm⟩)
    (hβ' : β.val - A.bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩ <
      B.bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩) :
    (A.add hd B).site ⟨m, hm⟩ k α β =
      B.site ⟨m, hm⟩ k ⟨α.val - A.bondDim ⟨m, Nat.lt_succ_of_lt hm⟩, hα'⟩
        ⟨β.val - A.bondDim ⟨m + 1, Nat.succ_lt_succ hm⟩, hβ'⟩ := by
  dsimp only [add]
  simp only [hm0, hmd, hα, hβ, ↓reduceDIte]

private theorem add_site_last_A [AddCommMonoid 𝕜] {m : ℕ} {physDim : Fin (m + 1) → ℕ}
    (hd : 0 < m + 1) (hm0 : m ≠ 0) (A B : MPS 𝕜 physDim) (k : Fin (physDim ⟨m, Nat.lt_succ_self m⟩))
    (α : Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩))
    (hα : α.val < A.bondDim ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) :
    (A.add hd B).site ⟨m, Nat.lt_succ_self m⟩ k α
        ⟨0, by
          change 0 < (A.add hd B).bondDim (Fin.last (m + 1))
          rw [(A.add hd B).bondDim_last]; omega⟩ =
      A.site ⟨m, Nat.lt_succ_self m⟩ k ⟨α.val, hα⟩
        ⟨0, by change 0 < A.bondDim (Fin.last (m + 1)); rw [A.bondDim_last]; omega⟩ := by
  dsimp only [add]
  simp only [hm0, hα, ↓reduceDIte]

private theorem add_site_last_B [AddCommMonoid 𝕜] {m : ℕ} {physDim : Fin (m + 1) → ℕ}
    (hd : 0 < m + 1) (hm0 : m ≠ 0) (A B : MPS 𝕜 physDim) (k : Fin (physDim ⟨m, Nat.lt_succ_self m⟩))
    (α : Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩))
    (hα : ¬ α.val < A.bondDim ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
    (hα' : α.val - A.bondDim ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ <
      B.bondDim ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) :
    (A.add hd B).site ⟨m, Nat.lt_succ_self m⟩ k α
        ⟨0, by
          change 0 < (A.add hd B).bondDim (Fin.last (m + 1))
          rw [(A.add hd B).bondDim_last]; omega⟩ =
      B.site ⟨m, Nat.lt_succ_self m⟩ k
        ⟨α.val - A.bondDim ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩, hα'⟩
        ⟨0, by change 0 < B.bondDim (Fin.last (m + 1)); rw [B.bondDim_last]; omega⟩ := by
  dsimp only [add]
  simp only [hm0, hα, ↓reduceDIte]

private theorem add_prefixVec_interior [Semiring 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d) (h0 : 0 < m) (hlt : m < d),
      ∀ (β : Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
        (A.add hd B).prefixVec k m hm β =
          if hβ : β.val < A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩ then
            A.prefixVec k m hm ⟨β.val, hβ⟩
          else
            B.prefixVec k m hm ⟨β.val - A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩, by
              have hβlt := β.isLt
              change β.val < addBondDim d A.bondDim B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩ at hβlt
              have hbd := addBondDim_eq_add (a := A.bondDim) (b := B.bondDim) h0 hlt
              omega⟩
  | 0, _, h0, _ => by omega
  | 1, hm, _, hlt => by
      intro β
      rw [prefixVec_succ (A.add hd B)]
      have h0eq : (A.add hd B).bondDim 0 = 1 := (A.add hd B).bondDim_zero
      have hA0 : A.bondDim 0 = 1 := A.bondDim_zero
      have hB0 : B.bondDim 0 = 1 := B.bondDim_zero
      have hsum1 : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → 𝕜),
          ∑ x : Fin n, f x = f ⟨0, by omega⟩ := by
        intro n hn f; subst hn; exact Fin.sum_univ_one f
      have hlhs :
          ((A.add hd B).prefixVec k 0 (Nat.zero_le d) ᵥ*
            (A.add hd B).site ⟨0, hm⟩ (k ⟨0, hm⟩)) β =
            (A.add hd B).site ⟨0, hm⟩ (k ⟨0, hm⟩)
              ⟨0, by change 0 < (A.add hd B).bondDim 0; omega⟩ β := by
        simp only [Matrix.vecMul, dotProduct, prefixVec_zero, one_mul]
        exact hsum1 _ h0eq (fun x ↦ (A.add hd B).site ⟨0, hm⟩ (k ⟨0, hm⟩) x β)
      rw [hlhs]
      have h1ne : (0 : ℕ) + 1 ≠ d := by omega
      by_cases hβ : β.val < A.bondDim ⟨1, Nat.lt_succ_of_le hm⟩
      · simp only [hβ, ↓reduceDIte]
        rw [prefixVec_succ A]
        have hrhs :
            (A.prefixVec k 0 (Nat.zero_le d) ᵥ* A.site ⟨0, hm⟩ (k ⟨0, hm⟩)) ⟨β.val, hβ⟩ =
              A.site ⟨0, hm⟩ (k ⟨0, hm⟩) ⟨0, by change 0 < A.bondDim 0; omega⟩ ⟨β.val, hβ⟩ := by
          simp only [Matrix.vecMul, dotProduct, prefixVec_zero, one_mul]
          exact hsum1 _ hA0 (fun x ↦ A.site ⟨0, hm⟩ (k ⟨0, hm⟩) x ⟨β.val, hβ⟩)
        rw [hrhs]
        dsimp only [add]
        simp only [h1ne, hβ, ↓reduceDIte]
      · simp only [hβ, ↓reduceDIte]
        rw [prefixVec_succ B]
        have hβsub : β.val - A.bondDim ⟨1, Nat.lt_succ_of_le hm⟩ <
            B.bondDim ⟨1, Nat.lt_succ_of_le hm⟩ := by
          have hβlt := β.isLt
          change β.val < addBondDim d A.bondDim B.bondDim ⟨1, Nat.lt_succ_of_le hm⟩ at hβlt
          have hbd := addBondDim_eq_add (a := A.bondDim) (b := B.bondDim) (m := 1) (by omega) hlt
          omega
        have hrhs :
            (B.prefixVec k 0 (Nat.zero_le d) ᵥ* B.site ⟨0, hm⟩ (k ⟨0, hm⟩))
              ⟨β.val - A.bondDim ⟨1, Nat.lt_succ_of_le hm⟩, hβsub⟩ =
              B.site ⟨0, hm⟩ (k ⟨0, hm⟩) ⟨0, by change 0 < B.bondDim 0; omega⟩
                ⟨β.val - A.bondDim ⟨1, Nat.lt_succ_of_le hm⟩, hβsub⟩ := by
          simp only [Matrix.vecMul, dotProduct, prefixVec_zero, one_mul]
          exact hsum1 _ hB0 (fun x ↦ B.site ⟨0, hm⟩ (k ⟨0, hm⟩) x _)
        rw [hrhs]
        dsimp only [add]
        simp only [h1ne, hβ, ↓reduceDIte]
  | m + 2, hm, _, hlt => by
      intro β
      have hm_le : m + 1 ≤ d := Nat.le_of_succ_le hm
      have hm_lt : m + 1 < d := by omega
      have ih := add_prefixVec_interior hd A B k (m + 1) hm_le (by omega) hm_lt
      rw [prefixVec_succ (A.add hd B)]
      simp only [Matrix.vecMul, dotProduct]
      have hbd : (A.add hd B).bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ =
          A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ +
            B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ :=
        addBondDim_eq_add (by omega) hm_lt
      let e : Fin (A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ +
          B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩) ≃
          Fin ((A.add hd B).bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩) := finCongr hbd.symm
      rw [← Equiv.sum_comp e, sum_fin_add_split]
      have hm0 : m + 1 ≠ 0 := by omega
      have hmd : m + 1 + 1 ≠ d := by omega
      by_cases hβ : β.val < A.bondDim ⟨m + 2, Nat.lt_succ_of_le hm⟩
      · simp only [hβ, ↓reduceDIte]
        rw [prefixVec_succ A]
        simp only [Matrix.vecMul, dotProduct]
        have hright :
            ∑ b : Fin (B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩),
              (A.add hd B).prefixVec k (m + 1) hm_le (e ⟨A.bondDim ⟨m + 1, _⟩ + b.val, by omega⟩) *
                (A.add hd B).site ⟨m + 1, hm⟩ (k ⟨m + 1, hm⟩)
                  (e ⟨A.bondDim ⟨m + 1, _⟩ + b.val, by omega⟩) β = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hnot : ¬ ((e ⟨A.bondDim ⟨m + 1, _⟩ + b.val, by omega⟩).val <
              A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩) := by
            simp only [e, finCongr_apply, Fin.val_cast]; omega
          rw [add_site_interior_BA hd A B hm hm0 hmd _ _ β hnot hβ, mul_zero]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have ha : (e ⟨a.val, by omega⟩).val < A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ := by
          simp only [e, finCongr_apply, Fin.val_cast]; exact a.isLt
        have ha_eq : (⟨(e ⟨a.val, by omega⟩).val, ha⟩ :
            Fin (A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩)) = a := by
          ext; simp [e]
        rw [ih (e ⟨a.val, by omega⟩), add_site_interior_AA hd A B hm hm0 hmd _ _ β ha hβ]
        simp only [ha, ↓reduceDIte, ha_eq]
      · simp only [hβ, ↓reduceDIte]
        rw [prefixVec_succ B]
        simp only [Matrix.vecMul, dotProduct]
        have hleft :
            ∑ a : Fin (A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩),
              (A.add hd B).prefixVec k (m + 1) hm_le (e ⟨a.val, by omega⟩) *
                (A.add hd B).site ⟨m + 1, hm⟩ (k ⟨m + 1, hm⟩) (e ⟨a.val, by omega⟩) β = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have ha : (e ⟨a.val, by omega⟩).val < A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ := by
            simp only [e, finCongr_apply, Fin.val_cast]; exact a.isLt
          rw [add_site_interior_AB hd A B hm hm0 hmd _ _ β ha hβ, mul_zero]
        rw [hleft, zero_add]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hnot : ¬ ((e ⟨A.bondDim ⟨m + 1, _⟩ + b.val, by omega⟩).val <
            A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩) := by
          simp only [e, finCongr_apply, Fin.val_cast]; omega
        have hb_lt : (e ⟨A.bondDim ⟨m + 1, _⟩ + b.val, by omega⟩).val -
            A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ <
            B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ := by
          simp only [e, finCongr_apply, Fin.val_cast]; omega
        have hb_eq :
            (⟨(e ⟨A.bondDim ⟨m + 1, _⟩ + b.val, by omega⟩).val -
              A.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩, hb_lt⟩ :
              Fin (B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm_le⟩)) = b := by
          ext; simp only [e, finCongr_apply, Fin.val_cast]; omega
        have hβ_lt : β.val - A.bondDim ⟨m + 2, Nat.lt_succ_of_le hm⟩ <
            B.bondDim ⟨m + 2, Nat.lt_succ_of_le hm⟩ := by
          have hβlt := β.isLt
          change β.val < addBondDim d A.bondDim B.bondDim ⟨m + 2, Nat.lt_succ_of_le hm⟩ at hβlt
          have hbd2 := addBondDim_eq_add (a := A.bondDim) (b := B.bondDim)
            (m := m + 2) (by omega) hlt
          omega
        rw [ih (e ⟨A.bondDim ⟨m + 1, _⟩ + b.val, by omega⟩),
          add_site_interior_BB hd A B hm hm0 hmd _ _ β hnot hβ hb_lt hβ_lt]
        simp only [hnot, ↓reduceDIte, hb_eq]

private theorem eval_one_site [Semiring 𝕜] {physDim : Fin 1 → ℕ} (C : MPS 𝕜 physDim)
    (k : (j : Fin 1) → Fin (physDim j)) :
    C.eval k = C.site ⟨0, Nat.zero_lt_one⟩ (k ⟨0, Nat.zero_lt_one⟩)
      ⟨0, by change 0 < C.bondDim 0; rw [C.bondDim_zero]; omega⟩
      ⟨0, by change 0 < C.bondDim (Fin.last 1); rw [C.bondDim_last]; omega⟩ := by
  have hsum1 : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → 𝕜), ∑ x : Fin n, f x = f ⟨0, by omega⟩ := by
    intro n hn f; subst hn; exact Fin.sum_univ_one f
  rw [eval_eq_prefixVec C k ⟨0, by change 0 < C.bondDim (Fin.last 1); rw [C.bondDim_last]; omega⟩,
    prefixVec_succ C]
  simp only [Matrix.vecMul, dotProduct, prefixVec_zero, one_mul]
  exact hsum1 _ C.bondDim_zero (fun x ↦ C.site ⟨0, Nat.zero_lt_one⟩ _ x _)

/-- Exact evaluation of the MPS direct sum: `(A.add hd B).eval k = A.eval k + B.eval k`. -/
theorem add_eval [Semiring 𝕜] (hd : 0 < d) (A B : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    (A.add hd B).eval k = A.eval k + B.eval k := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · rw [eval_one_site (A.add hd B), eval_one_site A, eval_one_site B]
    dsimp only [add]
    simp only [↓reduceDIte]
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm0 : 0 < m := by omega
    have hmlt : m < m + 1 := Nat.lt_succ_self m
    have hmle : m ≤ m + 1 := Nat.le_of_lt hmlt
    have ih := add_prefixVec_interior hd A B k m hmle hm0 hmlt
    rw [eval_eq_prefixVec (A.add hd B) k
        ⟨0, by
          change 0 < (A.add hd B).bondDim (Fin.last (m + 1))
          rw [(A.add hd B).bondDim_last]; omega⟩,
      eval_eq_prefixVec A k
        ⟨0, by change 0 < A.bondDim (Fin.last (m + 1)); rw [A.bondDim_last]; omega⟩,
      eval_eq_prefixVec B k
        ⟨0, by change 0 < B.bondDim (Fin.last (m + 1)); rw [B.bondDim_last]; omega⟩,
      prefixVec_succ (A.add hd B), prefixVec_succ A, prefixVec_succ B]
    simp only [Matrix.vecMul, dotProduct]
    have hbd : (A.add hd B).bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ =
        A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ + B.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ :=
      addBondDim_eq_add hm0 hmlt
    let e : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ + B.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩) ≃
        Fin ((A.add hd B).bondDim ⟨m, Nat.lt_succ_of_le hmle⟩) := finCongr hbd.symm
    rw [← Equiv.sum_comp e, sum_fin_add_split]
    have hmne : m ≠ 0 := by omega
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : (e ⟨a.val, by omega⟩).val < A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ := by
        simp only [e, finCongr_apply, Fin.val_cast]; exact a.isLt
      have ha_eq : (⟨(e ⟨a.val, by omega⟩).val, ha⟩ :
          Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩)) = a := by
        ext; simp [e]
      rw [ih (e ⟨a.val, by omega⟩), add_site_last_A hd hmne A B _ _ ha]
      simp only [ha, ↓reduceDIte, ha_eq]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hnot : ¬ ((e ⟨A.bondDim ⟨m, hmle.trans_lt (Nat.lt_succ_self _)⟩ + b.val, by omega⟩).val <
          A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩) := by
        simp only [e, finCongr_apply, Fin.val_cast]; omega
      have hb_lt : (e ⟨A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ + b.val, by omega⟩).val -
          A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ <
          B.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ := by
        simp only [e, finCongr_apply, Fin.val_cast]; omega
      have hb_eq :
          (⟨(e ⟨A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ + b.val, by omega⟩).val -
            A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩, hb_lt⟩ :
            Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩)) = b := by
        ext; simp only [e, finCongr_apply, Fin.val_cast]; omega
      rw [ih (e ⟨A.bondDim ⟨m, Nat.lt_succ_of_le hmle⟩ + b.val, by omega⟩),
        add_site_last_B hd hmne A B _ _ hnot hb_lt]
      simp only [hnot, ↓reduceDIte, hb_eq]

/-- The 3-leg copy / delta tensor `δ_{i, j, k}` (Section 4, Eq. 30). -/
def copyTensor [Zero 𝕜] [One 𝕜] {p : ℕ} (i j k : Fin p) : 𝕜 :=
  if i = j ∧ j = k then 1 else 0

/-- Contracting two site families with `copyTensor` selects their pointwise product. -/
theorem sum_copyTensor_mul [Semiring 𝕜] {p : ℕ} (f g : Fin p → 𝕜) (k : Fin p) :
    ∑ i : Fin p, ∑ j : Fin p, copyTensor i j k * (f i * g j) = f k * g k := by
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp [copyTensor]
    · intro j _ hjk
      simp [copyTensor, hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (i = j ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      exact hik rfl
    simp [copyTensor, hnot]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Entrywise (Hadamard) product of two MPSs via Kronecker product of site matrices, i.e.,
contraction of their physical legs with `copyTensor` `δ_{i, j, k}` (Section 4, Eqs. 30–33). -/
def hadamard [Mul 𝕜] (A B : MPS 𝕜 physDim) : MPS 𝕜 physDim where
  bondDim i := A.bondDim i * B.bondDim i
  bondDim_zero := by rw [A.bondDim_zero, B.bondDim_zero, mul_one]
  bondDim_last := by rw [A.bondDim_last, B.bondDim_last, mul_one]
  site j k := fun α β ↦
    A.site j k (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm β).1 *
      B.site j k (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm β).2

/-- Bond dimension of `MPS.hadamard` at bond `i` equals `A.bondDim i * B.bondDim i`. -/
theorem hadamard_bondDim [Mul 𝕜] (A B : MPS 𝕜 physDim) (i : Fin (d + 1)) :
    (A.hadamard B).bondDim i = A.bondDim i * B.bondDim i := by
  rfl

/-- Maximum bond dimension of `MPS.hadamard` is at most `A.maxBondDim * B.maxBondDim`. -/
theorem hadamard_maxBondDim_le [Mul 𝕜] (A B : MPS 𝕜 physDim) :
    (A.hadamard B).maxBondDim ≤ A.maxBondDim * B.maxBondDim :=
  (A.hadamard B).maxBondDim_le fun i ↦
    Nat.mul_le_mul (A.bondDim_le_maxBondDim i) (B.bondDim_le_maxBondDim i)

private theorem hadamard_prefixVec [CommSemiring 𝕜] (A B : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d)
      (α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩))
      (β : Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      (A.hadamard B).prefixVec k m hm (finProdFinEquiv (α, β)) =
        A.prefixVec k m hm α * B.prefixVec k m hm β
  | 0, hm, α, β => by
      have hAB := prefixVec_zero (A.hadamard B) k hm (finProdFinEquiv (α, β))
      have hA := prefixVec_zero A k hm α
      have hB := prefixVec_zero B k hm β
      rw [hAB, hA, hB, one_mul]
  | m + 1, hm, α', β' => by
      rw [prefixVec_succ (A.hadamard B), prefixVec_succ A, prefixVec_succ B]
      simp only [Matrix.vecMul, dotProduct]
      change (∑ x : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ *
          B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
          (A.hadamard B).prefixVec k m (Nat.le_of_succ_le hm) x *
            (A.hadamard B).site ⟨m, hm⟩ (k ⟨m, hm⟩) x (finProdFinEquiv (α', β'))) = _
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      have hsite :
          (A.hadamard B).site ⟨m, hm⟩ (k ⟨m, hm⟩) (finProdFinEquiv (α, β))
            (finProdFinEquiv (α', β')) =
            A.site ⟨m, hm⟩ (k ⟨m, hm⟩) α α' * B.site ⟨m, hm⟩ (k ⟨m, hm⟩) β β' := by
        simp [hadamard]
      rw [hadamard_prefixVec A B k m (Nat.le_of_succ_le hm) α β, hsite]
      ring

/-- Exact evaluation of `MPS.hadamard`: `(A.hadamard B).eval k = A.eval k * B.eval k`
(Section 4, Eq. 31). -/
theorem hadamard_eval [CommSemiring 𝕜] (A B : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    (A.hadamard B).eval k = A.eval k * B.eval k := by
  let α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
  let β : Fin (B.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < B.bondDim (Fin.last d); rw [B.bondDim_last]; omega⟩
  rw [eval_eq_prefixVec (A.hadamard B) k (finProdFinEquiv (α, β)),
    eval_eq_prefixVec A k α, eval_eq_prefixVec B k β]
  exact hadamard_prefixVec A B k d le_rfl α β

/-- Map all site entries of an MPS along a ring homomorphism `f : 𝕜 →+* 𝕜'`. -/
def map {𝕜' : Type*} [Semiring 𝕜] [Semiring 𝕜'] (f : 𝕜 →+* 𝕜') (A : MPS 𝕜 physDim) :
    MPS 𝕜' physDim where
  bondDim := A.bondDim
  bondDim_zero := A.bondDim_zero
  bondDim_last := A.bondDim_last
  site j k := (A.site j k).map f

/-- Bond dimension is preserved by `MPS.map`. -/
theorem map_bondDim {𝕜' : Type*} [Semiring 𝕜] [Semiring 𝕜'] (f : 𝕜 →+* 𝕜') (A : MPS 𝕜 physDim)
    (i : Fin (d + 1)) :
    (A.map f).bondDim i = A.bondDim i := by
  rfl

/-- Maximum bond dimension is preserved by `MPS.map`. -/
theorem map_maxBondDim {𝕜' : Type*} [Semiring 𝕜] [Semiring 𝕜'] (f : 𝕜 →+* 𝕜') (A : MPS 𝕜 physDim) :
    (A.map f).maxBondDim = A.maxBondDim :=
  maxBondDim_congr _ _ fun _ ↦ rfl

private theorem map_prefixVec {𝕜' : Type*} [Semiring 𝕜] [Semiring 𝕜'] (f : 𝕜 →+* 𝕜')
    (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d) (α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      (A.map f).prefixVec k m hm α = f (A.prefixVec k m hm α)
  | 0, hm, α => by
      have h1 : (A.map f).prefixVec k 0 hm α = 1 := prefixVec_zero (A.map f) k hm α
      have h2 : A.prefixVec k 0 hm α = 1 := prefixVec_zero A k hm α
      rw [h1, h2, map_one]
  | m + 1, hm, β => by
      rw [prefixVec_succ (A.map f), prefixVec_succ A]
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hsite : (A.map f).site ⟨m, hm⟩ (k ⟨m, hm⟩) α β =
          f (A.site ⟨m, hm⟩ (k ⟨m, hm⟩) α β) := rfl
      rw [map_prefixVec f A k m (Nat.le_of_succ_le hm) α, hsite]

/-- Exact evaluation of `MPS.map`: `(A.map f).eval k = f (A.eval k)`. -/
theorem map_eval {𝕜' : Type*} [Semiring 𝕜] [Semiring 𝕜'] (f : 𝕜 →+* 𝕜') (A : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    (A.map f).eval k = f (A.eval k) := by
  let α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
  rw [eval_eq_prefixVec (A.map f) k α, eval_eq_prefixVec A k α]
  exact map_prefixVec f A k d le_rfl α

/-- Modulating each site `j` of an MPS `A` by a local vector `v j : Fin (physDim j) → 𝕜`
(contraction of `A` with the product state `⨂_j |v^(j)⟩`, Section 4, Eq. 40). -/
def mulLocalVec [Semiring 𝕜] (A : MPS 𝕜 physDim)
    (v : (j : Fin d) → Fin (physDim j) → 𝕜) : MPS 𝕜 physDim where
  bondDim := A.bondDim
  bondDim_zero := A.bondDim_zero
  bondDim_last := A.bondDim_last
  site j k := v j k • A.site j k

/-- Bond dimension is preserved by `MPS.mulLocalVec`. -/
theorem mulLocalVec_bondDim [Semiring 𝕜] (A : MPS 𝕜 physDim)
    (v : (j : Fin d) → Fin (physDim j) → 𝕜) (i : Fin (d + 1)) :
    (A.mulLocalVec v).bondDim i = A.bondDim i := by
  rfl

/-- Maximum bond dimension is preserved by `MPS.mulLocalVec`. -/
theorem mulLocalVec_maxBondDim [Semiring 𝕜] (A : MPS 𝕜 physDim)
    (v : (j : Fin d) → Fin (physDim j) → 𝕜) :
    (A.mulLocalVec v).maxBondDim = A.maxBondDim :=
  maxBondDim_congr _ _ fun _ ↦ rfl

private theorem mulLocalVec_prefixVec [CommSemiring 𝕜] (A : MPS 𝕜 physDim)
    (v : (j : Fin d) → Fin (physDim j) → 𝕜) (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d) (α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      (A.mulLocalVec v).prefixVec k m hm α =
        (∏ r : Fin m, v ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ (k ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)) *
          A.prefixVec k m hm α
  | 0, hm, α => by
      have h1 : (A.mulLocalVec v).prefixVec k 0 hm α = 1 :=
        prefixVec_zero (A.mulLocalVec v) k hm α
      have h2 : A.prefixVec k 0 hm α = 1 := prefixVec_zero A k hm α
      rw [h1, h2, Fin.prod_univ_zero, one_mul]
  | m + 1, hm, β => by
      rw [prefixVec_succ (A.mulLocalVec v), prefixVec_succ A, Fin.prod_univ_castSucc]
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Fin.val_castSucc, Fin.val_last]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hsite : (A.mulLocalVec v).site ⟨m, hm⟩ (k ⟨m, hm⟩) α β =
          v ⟨m, hm⟩ (k ⟨m, hm⟩) * A.site ⟨m, hm⟩ (k ⟨m, hm⟩) α β := rfl
      rw [mulLocalVec_prefixVec A v k m (Nat.le_of_succ_le hm) α, hsite]
      ring

/-- Exact evaluation of `MPS.mulLocalVec`:
`(A.mulLocalVec v).eval k = (∏ j, v j (k j)) * A.eval k`. -/
theorem mulLocalVec_eval [CommSemiring 𝕜] (A : MPS 𝕜 physDim)
    (v : (j : Fin d) → Fin (physDim j) → 𝕜) (k : (j : Fin d) → Fin (physDim j)) :
    (A.mulLocalVec v).eval k = (∏ j : Fin d, v j (k j)) * A.eval k := by
  let α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
  rw [eval_eq_prefixVec (A.mulLocalVec v) k α, eval_eq_prefixVec A k α]
  exact mulLocalVec_prefixVec A v k d le_rfl α

/-- Reversing the physical index `k_j ↦ -k_j` at every site of an MPS (Section 3, line 431). -/
def flip {M : Fin d → ℕ} (A : MPS 𝕜 (fun j ↦ 2 * M j + 1)) : MPS 𝕜 (fun j ↦ 2 * M j + 1) where
  bondDim := A.bondDim
  bondDim_zero := A.bondDim_zero
  bondDim_last := A.bondDim_last
  site j k := A.site j k.rev

/-- Maximum bond dimension is preserved by `MPS.flip`. -/
theorem flip_maxBondDim {M : Fin d → ℕ} (A : MPS 𝕜 (fun j ↦ 2 * M j + 1)) :
    A.flip.maxBondDim = A.maxBondDim :=
  maxBondDim_congr _ _ fun _ ↦ rfl

private theorem flip_prefixVec [Semiring 𝕜] {M : Fin d → ℕ} (A : MPS 𝕜 (fun j ↦ 2 * M j + 1))
    (k : (j : Fin d) → Fin (2 * M j + 1)) :
    ∀ (m : ℕ) (hm : m ≤ d),
      A.flip.prefixVec k m hm = A.prefixVec (flipIdx k) m hm
  | 0, hm => by
      ext α
      have h1 : A.flip.prefixVec k 0 hm α = 1 := prefixVec_zero A.flip k hm α
      have h2 : A.prefixVec (flipIdx k) 0 hm α = 1 := prefixVec_zero A (flipIdx k) hm α
      exact h1.trans h2.symm
  | m + 1, hm => by
      rw [prefixVec_succ A.flip, prefixVec_succ A, flip_prefixVec A k m (Nat.le_of_succ_le hm)]
      congr 1
      change A.site ⟨m, hm⟩ (k ⟨m, hm⟩).rev = A.site ⟨m, hm⟩ (flipIdx k ⟨m, hm⟩)
      rw [flipIdx_apply]

/-- Exact evaluation of `MPS.flip`: `A.flip.eval k = A.eval (flipIdx k)`. -/
theorem flip_eval [Semiring 𝕜] {M : Fin d → ℕ} (A : MPS 𝕜 (fun j ↦ 2 * M j + 1))
    (k : (j : Fin d) → Fin (2 * M j + 1)) :
    A.flip.eval k = A.eval (flipIdx k) := by
  let α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
  rw [eval_eq_prefixVec A.flip k α, eval_eq_prefixVec A (flipIdx k) α,
    flip_prefixVec A k d le_rfl]

/-! ### Exactness of edge-bond-bond transfer-matrix contraction (Section 4, line 534) -/

/-- Prefix vector evaluated on a partial multi-index of length `m ≤ d`. -/
private def prefixVecPart [Semiring 𝕜] (A : MPS 𝕜 physDim) :
    (m : ℕ) → (hm : m ≤ d) →
      ((r : Fin m) → Fin (physDim ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)) →
      Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) → 𝕜
  | 0, _, _ => fun _ ↦ 1
  | m + 1, hm, p =>
      Matrix.vecMul
        (prefixVecPart A m (Nat.le_of_succ_le hm) (fun r ↦ p r.castSucc))
        (A.site ⟨m, hm⟩ (p (Fin.last m)))

private theorem prefixVecPart_eq_prefixVec [Semiring 𝕜] (A : MPS 𝕜 physDim)
    (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d),
      prefixVecPart A m hm (fun r ↦ k ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) = A.prefixVec k m hm
  | 0, _ => by
      ext α
      rw [prefixVec_zero]
      rfl
  | m + 1, hm => by
      rw [prefixVecPart, prefixVec_succ]
      have hrec :
          prefixVecPart A m (Nat.le_of_succ_le hm)
              (fun r : Fin m ↦ k ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)⟩) =
            A.prefixVec k m (Nat.le_of_succ_le hm) :=
        prefixVecPart_eq_prefixVec A k m (Nat.le_of_succ_le hm)
      exact congrArg (· ᵥ* A.site ⟨m, hm⟩ (k ⟨m, hm⟩)) hrec

private theorem innerEnv_eq_sum_prefixVecPart [CommSemiring 𝕜] [StarRing 𝕜]
    (A B : MPS 𝕜 physDim) :
    ∀ (m : ℕ) (hm : m ≤ d)
      (α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩))
      (β : Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      A.innerEnv B m hm α β =
        ∑ p : (r : Fin m) → Fin (physDim ⟨r.val, lt_of_lt_of_le r.isLt hm⟩),
          star (prefixVecPart A m hm p α) * prefixVecPart B m hm p β
  | 0, _, α, β => by
      simp [prefixVecPart]
  | m + 1, hm, α', β' => by
      rw [innerEnv_succ]
      let P := (r : Fin m) → Fin (physDim ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)⟩)
      let P' := (r : Fin (m + 1)) → Fin (physDim ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
      let e : Fin (physDim ⟨m, hm⟩) × P ≃ P' :=
        { toFun := fun q r ↦
            if hr : r.val < m then q.2 ⟨r.val, hr⟩
            else
              have hmeq : m = r.val := by have := r.isLt; omega
              have hreq : (⟨m, hm⟩ : Fin d) = ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ :=
                Fin.ext hmeq
              hreq ▸ q.1
          invFun := fun p ↦ (p (Fin.last m), fun r ↦ p r.castSucc)
          left_inv := fun ⟨k, p⟩ ↦ by
            ext
            · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
            · rename_i r
              simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte, Fin.eta]
          right_inv := fun p ↦ by
            funext r
            by_cases hr : r.val < m
            · simp only [hr, ↓reduceDIte]
              rfl
            · have hrm : r = Fin.last m := by ext; simp; omega
              subst hrm
              simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hbody : ∀ p : P,
          star (prefixVecPart A (m + 1) hm (e (k, p)) α') *
            prefixVecPart B (m + 1) hm (e (k, p)) β' =
          ∑ α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
            ∑ β : Fin (B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
              star (A.site ⟨m, hm⟩ k α α') *
                ((star (prefixVecPart A m (Nat.le_of_succ_le hm) p α) *
                  prefixVecPart B m (Nat.le_of_succ_le hm) p β) *
                  B.site ⟨m, hm⟩ k β β') := by
        intro p
        have he_last : e (k, p) (Fin.last m) = k := by
          simp [e]
        have he_cast : (fun r : Fin m ↦ e (k, p) r.castSucc) = p := by
          funext r
          simp [e]
        simp only [prefixVecPart, he_last, he_cast, Matrix.vecMul, dotProduct, star_sum, star_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
      simp_rw [hbody]
      have hcomm :
          ∑ p : P,
            ∑ α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
              ∑ β : Fin (B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
                star (A.site ⟨m, hm⟩ k α α') *
                  ((star (prefixVecPart A m (Nat.le_of_succ_le hm) p α) *
                    prefixVecPart B m (Nat.le_of_succ_le hm) p β) *
                    B.site ⟨m, hm⟩ k β β') =
          ∑ α : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
            star (A.site ⟨m, hm⟩ k α α') *
              ∑ β : Fin (B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
                (∑ p : P,
                  star (prefixVecPart A m (Nat.le_of_succ_le hm) p α) *
                    prefixVecPart B m (Nat.le_of_succ_le hm) p β) *
                  B.site ⟨m, hm⟩ k β β' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hcomm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [innerEnv_eq_sum_prefixVecPart A B m (Nat.le_of_succ_le hm) α β]

/-- **Exactness of Edge-Bond-Bond MPS Contraction** (Section 4, line 534):
The recursive left-to-right transfer-matrix contraction `A.innerContract B` equals the exact
full inner product `∑_k star (A.eval k) * B.eval k` over all exponentially many multi-indices. -/
theorem innerContract_eq_sum [CommSemiring 𝕜] [StarRing 𝕜] (A B : MPS 𝕜 physDim) :
    A.innerContract B =
      ∑ k : (j : Fin d) → Fin (physDim j), star (A.eval k) * B.eval k := by
  let α : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
  let β : Fin (B.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < B.bondDim (Fin.last d); rw [B.bondDim_last]; omega⟩
  rw [innerContract_eq_innerEnv A B α β, innerEnv_eq_sum_prefixVecPart A B d le_rfl α β]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_eq_prefixVec A k α, eval_eq_prefixVec B k β,
    ← prefixVecPart_eq_prefixVec A k d le_rfl, ← prefixVecPart_eq_prefixVec B k d le_rfl]

end MPS

/-! ### Symmetric MPS weightings and symmetrization (Section 3, lines 410–438) -/

/-- Predicate that a real MPS `A` on `G.localDim` defines a symmetric weighting of `Ω̃_D`:
all entries are strictly non-zero and invariant under coordinatewise index flip
`k ↦ -k` (Section 3, lines 415–429). -/
def MPS.IsSymmetricWeighting {d : ℕ} {G : SymmetricFreqGrid d}
    (A : MPS ℝ G.localDim) : Prop :=
  (∀ k : G.MultiIdx, A.eval k ≠ 0) ∧ (∀ k : G.MultiIdx, A.eval (flipIdx k) = A.eval k)

/-- Non-vanishing component of `MPS.IsSymmetricWeighting`. -/
theorem MPS.IsSymmetricWeighting.eval_ne_zero {d : ℕ} {G : SymmetricFreqGrid d}
    {A : MPS ℝ G.localDim} (hA : A.IsSymmetricWeighting) (k : G.MultiIdx) :
    A.eval k ≠ 0 :=
  hA.1 k

/-- Index-flip symmetry component of `MPS.IsSymmetricWeighting`. -/
theorem MPS.IsSymmetricWeighting.eval_flip {d : ℕ} {G : SymmetricFreqGrid d}
    {A : MPS ℝ G.localDim} (hA : A.IsSymmetricWeighting) (k : G.MultiIdx) :
    A.eval (flipIdx k) = A.eval k :=
  hA.2 k

/-- Constructor for `MPS.IsSymmetricWeighting`. -/
theorem MPS.isSymmetricWeighting_mk {d : ℕ} {G : SymmetricFreqGrid d}
    {A : MPS ℝ G.localDim} (hnz : ∀ k : G.MultiIdx, A.eval k ≠ 0)
    (hsym : ∀ k : G.MultiIdx, A.eval (flipIdx k) = A.eval k) :
    A.IsSymmetricWeighting :=
  ⟨hnz, hsym⟩

/-- The weighting `w : Ω_D → ℝ` induced from an MPS weighting `A` on `Ω̃_D` via restriction
`w[ω] = w̃[ω]` for `ω ∈ Ω_D` (Section 3, Eq. 21). -/
noncomputable def MPS.inducedWeight {d M : ℕ} {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) (A : MPS ℝ G.localDim) :
    EuclideanSpace ℝ (Fin (M + 1)) :=
  WithLp.toLp 2 fun i : Fin (M + 1) ↦
    have hmem : S.freq i ∈ G.fullSet := by
      rw [← (S.splitsGrid_iff G).mp hS]
      exact (S.mem_fullSet_iff _).mpr (Or.inl ⟨i, rfl⟩)
    A.eval (Classical.choose ((G.mem_fullSet_iff _).mp hmem))

/-- Evaluation of `A.inducedWeight S hS` at any multi-index `k` matching `S.freq i`. -/
theorem MPS.inducedWeight_apply_of_freqVec_eq {d M : ℕ} {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) (A : MPS ℝ G.localDim)
    {i : Fin (M + 1)} {k : G.MultiIdx} (hk : G.freqVec k = S.freq i) :
    A.inducedWeight S hS i = A.eval k := by
  have hmem : S.freq i ∈ G.fullSet := by
    rw [← (S.splitsGrid_iff G).mp hS]
    exact (S.mem_fullSet_iff _).mpr (Or.inl ⟨i, rfl⟩)
  have hspec : G.freqVec (Classical.choose ((G.mem_fullSet_iff _).mp hmem)) = S.freq i :=
    Classical.choose_spec ((G.mem_fullSet_iff _).mp hmem)
  have hkeq : Classical.choose ((G.mem_fullSet_iff _).mp hmem) = k :=
    G.freqVec_injective (hspec.trans hk.symm)
  simp only [MPS.inducedWeight, WithLp.ofLp_toLp, hkeq]

/-- If an MPS weighting `A` is strictly non-zero everywhere on `Ω̃_D`, its induced weighting
on `Ω_D` is a valid weighting (`IsWeighting`). -/
theorem MPS.inducedWeight_isWeighting {d M : ℕ} {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hnz : ∀ k : G.MultiIdx, A.eval k ≠ 0) :
    IsWeighting (A.inducedWeight S hS) := by
  rw [isWeighting_iff]
  intro i
  exact hnz _

/-- Additive symmetrization `w̃_s[ω_k] = (w̃[ω_k] + w̃[ω_{-k}]) / 2` of an MPS via the
index-flip operator `π(k) = -k` (Section 3, lines 431–437). -/
noncomputable def MPS.symmetrize {d : ℕ} (hd : 0 < d) {M : Fin d → ℕ}
    (A : MPS ℝ (fun j ↦ 2 * M j + 1)) : MPS ℝ (fun j ↦ 2 * M j + 1) :=
  (A.add hd A.flip).scale hd (2 : ℝ)⁻¹

/-- Exact evaluation of `MPS.symmetrize`. -/
theorem MPS.symmetrize_eval {d : ℕ} (hd : 0 < d) {M : Fin d → ℕ}
    (A : MPS ℝ (fun j ↦ 2 * M j + 1)) (k : (j : Fin d) → Fin (2 * M j + 1)) :
    (A.symmetrize hd).eval k = (A.eval k + A.eval (flipIdx k)) / 2 := by
  rw [MPS.symmetrize, MPS.scale_eval, MPS.add_eval, MPS.flip_eval]
  ring

/-- `MPS.symmetrize A` is invariant under coordinatewise index flip (Section 3, line 437). -/
theorem MPS.symmetrize_flip {d : ℕ} (hd : 0 < d) {M : Fin d → ℕ}
    (A : MPS ℝ (fun j ↦ 2 * M j + 1)) (k : (j : Fin d) → Fin (2 * M j + 1)) :
    (A.symmetrize hd).eval (flipIdx k) = (A.symmetrize hd).eval k := by
  rw [MPS.symmetrize_eval, MPS.symmetrize_eval, flipIdx_flipIdx, add_comm]

/-- `MPS.symmetrize A` has bond dimension at most double that of `A`
(Section 3, line 437). -/
theorem MPS.symmetrize_maxBondDim_le {d : ℕ} (hd : 0 < d) {M : Fin d → ℕ}
    (A : MPS ℝ (fun j ↦ 2 * M j + 1)) :
    (A.symmetrize hd).maxBondDim ≤ 2 * A.maxBondDim := by
  rw [MPS.symmetrize, MPS.scale_maxBondDim]
  calc
    (A.add hd A.flip).maxBondDim ≤ A.maxBondDim + A.flip.maxBondDim :=
      MPS.add_maxBondDim_le hd A A.flip
    _ = 2 * A.maxBondDim := by rw [A.flip_maxBondDim]; omega

/-- Sharp non-vanishing condition for `MPS.symmetrize`: if `A.eval k + A.eval (flipIdx k) ≠ 0`
for all `k` (in particular whenever `A` is strictly positive), then `A.symmetrize hd` is a
valid symmetric MPS weighting. -/
theorem MPS.symmetrize_isSymmetricWeighting {d : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (A : MPS ℝ G.localDim) (hsum : ∀ k : G.MultiIdx, A.eval k + A.eval (flipIdx k) ≠ 0) :
    (A.symmetrize hd).IsSymmetricWeighting :=
  ⟨fun k ↦ by
      rw [MPS.symmetrize_eval]
      exact div_ne_zero (hsum k) (by norm_num),
   fun k ↦ A.symmetrize_flip hd k⟩

/-- Corollary: additive symmetrization of any strictly positive MPS weighting is a valid
symmetric MPS weighting. -/
theorem MPS.symmetrize_isSymmetricWeighting_of_pos {d : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (A : MPS ℝ G.localDim) (hpos : ∀ k : G.MultiIdx, 0 < A.eval k) :
    (A.symmetrize hd).IsSymmetricWeighting :=
  A.symmetrize_isSymmetricWeighting hd fun k ↦ ne_of_gt (add_pos (hpos k) (hpos (flipIdx k)))

/-- **Counterexample for Section 3 Symmetrization (lines 431–437)**:
Strict non-vanishing of an MPS weighting `w̃` does not by itself guarantee that its additive
symmetrization `(w̃[ω_k] + w̃[ω_{-k}]) / 2` (nor unnormalized `w̃[ω_k] + w̃[ω_{-k}]`) remains
strictly non-zero: opposite signs at mirror-pair frequencies cancel to `0`. -/
theorem symmetrize_not_always_nonzero :
    ∃ (G : SymmetricFreqGrid 1) (A : MPS ℝ G.localDim),
      (∀ k : G.MultiIdx, A.eval k ≠ 0) ∧
      ∃ k : G.MultiIdx, (A.symmetrize (by omega)).eval k = 0 ∧
        (A.add (by omega) A.flip).eval k = 0 := by
  let G : SymmetricFreqGrid 1 :=
    { halfCount := fun _ ↦ 1
      coordFreq := fun _ k ↦ (k.val : ℝ) - 1
      coordFreq_center := fun _ ↦ by simp [symCenter_val]
      coordFreq_rev := fun _ k ↦ by
        simp only [Fin.val_rev]
        have hlt : k.val < 3 := k.isLt
        have hsub : ((3 - (k.val + 1) : ℕ) : ℝ) = 2 - (k.val : ℝ) := by
          have : 3 - (k.val + 1) = 2 - k.val := by omega
          rw [this, Nat.cast_sub (by omega)]
          norm_num
        rw [hsub]
        ring
      coordFreq_injective := fun _ a b h ↦ by
        ext
        have : (a.val : ℝ) = (b.val : ℝ) := by linarith
        exact Nat.cast_injective this }
  let A : MPS ℝ G.localDim :=
    MPS.rankOne fun _ k ↦ if k.val = 0 then (-1 : ℝ) else 1
  refine ⟨G, A, ?_, ?_⟩
  · intro k
    change (MPS.rankOne _).eval k ≠ 0
    rw [MPS.rankOne_eval, Fin.prod_univ_one]
    split_ifs <;> norm_num
  · let k₀ : G.MultiIdx := fun _ ↦ ⟨2, by change 2 < 2 * 1 + 1; omega⟩
    have h1 : A.eval k₀ = 1 := by
      change (MPS.rankOne _).eval k₀ = 1
      rw [MPS.rankOne_eval, Fin.prod_univ_one]
      simp [k₀]
    have h2 : A.eval (flipIdx k₀) = -1 := by
      change (MPS.rankOne _).eval (flipIdx k₀) = -1
      rw [MPS.rankOne_eval, Fin.prod_univ_one]
      have hval : (flipIdx k₀ 0).val = 0 := by
        rw [flipIdx_apply, Fin.val_rev]
        change 2 * 1 + 1 - (2 + 1) = 0
        omega
      simp only [hval, ↓reduceIte]
    refine ⟨k₀, ?_, ?_⟩
    · rw [MPS.symmetrize_eval, h1, h2]
      norm_num
    · rw [MPS.add_eval, MPS.flip_eval, h1, h2]
      norm_num

/-! ### Local Fourier vectors, tensor `C`, tensor `B`, and feature-map MPS (Section 4) -/

/-- The `j`-th local Fourier vector `|ψ^(j)_D(x)⟩` with entries `e^{i ω^(j)_{k_j} x_j}`
(Section 4, Eq. 26). -/
noncomputable def localFourierVec {d : ℕ} (G : SymmetricFreqGrid d) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (G.localDim j)) : ℂ :=
  Complex.exp (Complex.I * ((G.coordFreq j k * x j) : ℂ))

/-- Evaluation of `localFourierVec`. -/
theorem localFourierVec_apply {d : ℕ} (G : SymmetricFreqGrid d) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (G.localDim j)) :
    localFourierVec G j x k = Complex.exp (Complex.I * ((G.coordFreq j k * x j) : ℂ)) := by
  rfl

/-- At the central index `k_j = 0`, `|ψ^(j)_D(x)⟩_0 = 1` (Section 4, Eq. 26). -/
@[simp]
theorem localFourierVec_center {d : ℕ} (G : SymmetricFreqGrid d) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    localFourierVec G j x (symCenter (G.halfCount j)) = 1 := by
  rw [localFourierVec_apply, G.coordFreq_center j]
  simp

/-- Tensor product of local Fourier vectors equals `e^{i ⟨ω_{k_1, ..., k_d}, x⟩}`
(Section 4, Eq. 27). -/
theorem prod_localFourierVec {d : ℕ} (G : SymmetricFreqGrid d)
    (x : EuclideanSpace ℝ (Fin d)) (k : G.MultiIdx) :
    ∏ j : Fin d, localFourierVec G j x (k j) =
      Complex.exp (Complex.I * (inner ℝ (G.freqVec k) x : ℂ)) := by
  simp only [localFourierVec_apply, ← Complex.exp_sum, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial, G.freqVec_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The `d`-index tensor `C_{k_1, ..., k_d}` taking value `√2` at `(0, ..., 0)` and `1`
elsewhere (Section 4, Eq. 28). -/
noncomputable def zeroBoostTensor {d : ℕ} (M : Fin d → ℕ)
    (k : (j : Fin d) → Fin (2 * M j + 1)) : ℝ :=
  if k = zeroIdx M then Real.sqrt 2 else 1

/-- Explicit bond-dimension-2 MPS representation of the tensor `C`
(Section 4, Eq. 29). -/
noncomputable def zeroBoostMPS {d : ℕ} (hd : 0 < d) (M : Fin d → ℕ) :
    MPS ℝ (fun j ↦ 2 * M j + 1) :=
  MPS.add hd
    (MPS.rankOne (fun _ _ ↦ (1 : ℝ)))
    (MPS.scale hd (Real.sqrt 2 - 1)
      (MPS.rankOne (fun j k ↦ if k = symCenter (M j) then (1 : ℝ) else 0)))

/-- Exact evaluation of `zeroBoostMPS` matches `zeroBoostTensor` (Section 4, Eq. 29). -/
theorem zeroBoostMPS_eval {d : ℕ} (hd : 0 < d) (M : Fin d → ℕ)
    (k : (j : Fin d) → Fin (2 * M j + 1)) :
    (zeroBoostMPS hd M).eval k = zeroBoostTensor M k := by
  rw [zeroBoostMPS, MPS.add_eval, MPS.rankOne_eval, MPS.scale_eval, MPS.rankOne_eval,
    Finset.prod_const_one, zeroBoostTensor]
  by_cases hk : k = zeroIdx M
  · subst hk
    have hprod : (∏ j : Fin d, if zeroIdx M j = symCenter (M j) then (1 : ℝ) else 0) = 1 := by
      simp [zeroIdx_apply]
    rw [hprod]
    simp only [↓reduceIte]
    ring
  · have hex : ∃ j : Fin d, k j ≠ symCenter (M j) := by
      by_contra h
      push Not at h
      exact hk (funext fun j ↦ by rw [zeroIdx_apply]; exact h j)
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod : (∏ j : Fin d, if k j = symCenter (M j) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])
    rw [hprod]
    simp only [hk, ↓reduceIte]
    ring

/-- The MPS `zeroBoostMPS` has bond dimension at most `2` (Section 4, Eq. 29). -/
theorem zeroBoostMPS_maxBondDim_le {d : ℕ} (hd : 0 < d) (M : Fin d → ℕ) :
    (zeroBoostMPS hd M).maxBondDim ≤ 2 := by
  rw [zeroBoostMPS]
  calc
    (MPS.add hd _ _).maxBondDim
        ≤ (MPS.rankOne (fun _ _ ↦ (1 : ℝ))).maxBondDim +
          (MPS.scale hd (Real.sqrt 2 - 1) _).maxBondDim :=
      MPS.add_maxBondDim_le hd _ _
    _ = 1 + 1 := by
      rw [MPS.rankOne_maxBondDim, MPS.scale_maxBondDim, MPS.rankOne_maxBondDim]
    _ = 2 := rfl

/-- The weighted `d`-index MPS `B^{w̃_s} = C ⊙ w̃_s` obtained by contracting `zeroBoostMPS`
and `A` via copy tensors (Section 4, Eqs. 31–34). -/
noncomputable def weightedMPS {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) : MPS ℝ G.localDim :=
  (zeroBoostMPS hd G.halfCount).hadamard A

/-- Exact entrywise formula for `B^{w̃_s}` (Section 4, Eq. 34). -/
theorem weightedMPS_eval {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (k : G.MultiIdx) :
    (weightedMPS hd G A).eval k =
      if k = G.zero then Real.sqrt 2 * A.eval k else A.eval k := by
  rw [weightedMPS, MPS.hadamard_eval, zeroBoostMPS_eval, zeroBoostTensor]
  have hz : zeroIdx G.halfCount = G.zero := by
    funext j; rw [zeroIdx_apply, G.zero_apply]
  rw [hz]
  split_ifs <;> ring

/-- Bond dimension bound for `B^{w̃_s}`: at most `2 * A.maxBondDim`. -/
theorem weightedMPS_maxBondDim_le {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) :
    (weightedMPS hd G A).maxBondDim ≤ 2 * A.maxBondDim := by
  rw [weightedMPS]
  calc
    ((zeroBoostMPS hd G.halfCount).hadamard A).maxBondDim
        ≤ (zeroBoostMPS hd G.halfCount).maxBondDim * A.maxBondDim :=
      MPS.hadamard_maxBondDim_le _ _
    _ ≤ 2 * A.maxBondDim :=
      Nat.mul_le_mul_right _ (zeroBoostMPS_maxBondDim_le hd G.halfCount)

/-- Symmetry of `B^{w̃_s}` under coordinatewise index flip (Section 4, line 511). -/
theorem weightedMPS_eval_flip {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    {A : MPS ℝ G.localDim} (hsym : ∀ k : G.MultiIdx, A.eval (flipIdx k) = A.eval k)
    (k : G.MultiIdx) :
    (weightedMPS hd G A).eval (flipIdx k) = (weightedMPS hd G A).eval k := by
  rw [weightedMPS_eval, weightedMPS_eval, hsym k]
  have hiff : flipIdx k = G.zero ↔ k = G.zero := by
    have hz : G.zero = zeroIdx G.halfCount := by
      funext j; rw [G.zero_apply, zeroIdx_apply]
    constructor
    · intro h
      have := congrArg flipIdx h
      rw [flipIdx_flipIdx, hz, flipIdx_zeroIdx] at this
      exact this.trans hz.symm
    · rintro rfl
      rw [hz, flipIdx_zeroIdx]
  by_cases hk : k = G.zero
  · have hfk : flipIdx k = G.zero := hiff.mpr hk
    simp only [hfk, ↓reduceIte]
    simp only [hk, ↓reduceIte]
  · have hfk : flipIdx k ≠ G.zero := mt hiff.mp hk
    simp only [hfk, hk, ↓reduceIte]

/-- Splitting a sum over all multi-indices `G.MultiIdx` using any mirror-pair splitting `S`
of `G`. -/
theorem sum_multiIdx_eq_splitting {α : Type*} [AddCommMonoid α] {d M : ℕ}
    {G : SymmetricFreqGrid d} (S : FreqSplitting d M) (hS : S.SplitsGrid G)
    (f : EuclideanSpace ℝ (Fin d) → α) :
    ∑ k : G.MultiIdx, f (G.freqVec k) =
      f 0 + ∑ i : Fin M, (f (S.freq i.succ) + f (-S.freq i.succ)) := by
  rw [← G.sum_fullSet, ← (S.splitsGrid_iff G).mp hS, S.sum_fullSet]

/-- **Norm Identity (`TNL15`, Section 4, Eqs. 35–38)**:
The self-contraction of `B^{w̃_s}` equals `2 ‖w‖_2^2`. -/
theorem weightedMPS_innerContract_self {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) :
    (weightedMPS hd G A).innerContract (weightedMPS hd G A) =
      2 * ‖A.inducedWeight S hS‖ ^ 2 := by
  classical
  rw [MPS.innerContract_eq_sum]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦
    if hmem : ω ∈ G.fullSet then
      ((weightedMPS hd G A).eval (Classical.choose ((G.mem_fullSet_iff ω).mp hmem))) ^ 2
    else 0
  have hgeval : ∀ k : G.MultiIdx, g (G.freqVec k) = ((weightedMPS hd G A).eval k) ^ 2 := by
    intro k
    have hmem : G.freqVec k ∈ G.fullSet := G.freqVec_mem_fullSet k
    have hch : Classical.choose ((G.mem_fullSet_iff _).mp hmem) = k :=
      G.freqVec_injective (Classical.choose_spec ((G.mem_fullSet_iff _).mp hmem))
    simp only [g, hmem, ↓reduceDIte, hch]
  have hsum :
      ∑ k : G.MultiIdx, star ((weightedMPS hd G A).eval k) * (weightedMPS hd G A).eval k =
        ∑ k : G.MultiIdx, g (G.freqVec k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hgeval k, star_trivial, sq]
  rw [hsum, sum_multiIdx_eq_splitting S hS g, norm_sq_eq_sum_sq, Fin.sum_univ_succ, mul_add,
    Finset.mul_sum]
  congr 1
  · have hg0 : g 0 = ((weightedMPS hd G A).eval G.zero) ^ 2 := by
      rw [← G.freqVec_zero, hgeval]
    rw [hg0, weightedMPS_eval]
    simp only [↓reduceIte, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      A.inducedWeight_apply_of_freqVec_eq S hS (G.freqVec_zero.trans S.freq_zero.symm)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : S.freq i.succ ∈ G.fullSet := by
      rw [← (S.splitsGrid_iff G).mp hS]
      exact (S.mem_fullSet_iff _).mpr (Or.inl ⟨i.succ, rfl⟩)
    obtain ⟨k, hk⟩ := (G.mem_fullSet_iff _).mp hmem
    have hkne : k ≠ G.zero := by
      intro h0
      rw [h0, G.freqVec_zero] at hk
      exact S.freq_succ_ne_zero i hk.symm
    have hpos : g (S.freq i.succ) = (A.eval k) ^ 2 := by
      rw [← hk, hgeval, weightedMPS_eval]
      simp only [hkne, ↓reduceIte]
    have hneg : g (-S.freq i.succ) = (A.eval k) ^ 2 := by
      rw [← hk, ← G.freqVec_flipIdx, hgeval, weightedMPS_eval_flip hd G hA.2, weightedMPS_eval]
      simp only [hkne, ↓reduceIte]
    rw [hpos, hneg, A.inducedWeight_apply_of_freqVec_eq S hS hk]
    ring

/-- The self-contraction of `B^{w̃_s}` is strictly positive for any symmetric MPS weighting. -/
theorem weightedMPS_innerContract_self_pos {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) :
    0 < (weightedMPS hd G A).innerContract (weightedMPS hd G A) := by
  rw [weightedMPS_innerContract_self hd S hS hA]
  have hw := A.inducedWeight_isWeighting S hS hA.1
  positivity [hw.norm_pos]

/-- The complex unnormalized feature-map MPS `Φ^{w̃_s}(x)` obtained by modulating `B^{w̃_s}`
with the local Fourier vectors `|ψ^(j)_D(x)⟩` (Section 4, Eqs. 39–40). -/
noncomputable def featureMPS {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (x : EuclideanSpace ℝ (Fin d)) : MPS ℂ G.localDim :=
  ((weightedMPS hd G A).map Complex.ofRealHom).mulLocalVec (fun j k ↦ localFourierVec G j x k)

/-- Exact entrywise evaluation of `featureMPS` (Section 4, Eq. 40). -/
theorem featureMPS_eval {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (x : EuclideanSpace ℝ (Fin d)) (k : G.MultiIdx) :
    (featureMPS hd G A x).eval k =
      ((weightedMPS hd G A).eval k : ℂ) *
        Complex.exp (Complex.I * (inner ℝ (G.freqVec k) x : ℂ)) := by
  rw [featureMPS, MPS.mulLocalVec_eval, MPS.map_eval, prod_localFourierVec]
  simp only [Complex.ofRealHom_eq_coe]
  ring

/-- Bond dimension bound for `featureMPS`: at most `2 * A.maxBondDim`. -/
theorem featureMPS_maxBondDim_le {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (x : EuclideanSpace ℝ (Fin d)) :
    (featureMPS hd G A x).maxBondDim ≤ 2 * A.maxBondDim := by
  rw [featureMPS, MPS.mulLocalVec_maxBondDim, MPS.map_maxBondDim]
  exact weightedMPS_maxBondDim_le hd G A

/-- **Exact Feature-Map MPS Representation (`TNL18` / `TNL13`, Section 4, Eqs. 39–40)**:
Up to the canonical bijection `G.MultiIdx ≃ Fin (2 M + 1)` determined by the mirror-pair
splitting `S`, scaling `featureMPS hd G A x` by `(√2 ‖w‖_2)⁻¹` reproduces `|φ^(2)_{(D, w)}(x)⟩`
entrywise. -/
theorem featureMPS_matches_phiTwo {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) :
    ∃ e : G.MultiIdx ≃ Fin (2 * M + 1),
      ∀ (x : EuclideanSpace ℝ (Fin d)) (k : G.MultiIdx),
        ((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ) * (featureMPS hd G A x).eval k =
          phiTwo S (A.inducedWeight S hS) x (e k) := by
  classical
  have hmemPos : ∀ i : Fin M, S.freq i.succ ∈ G.fullSet := fun i ↦ by
    rw [← (S.splitsGrid_iff G).mp hS]
    exact (S.mem_fullSet_iff _).mpr (Or.inl ⟨i.succ, rfl⟩)
  let idxOfPos : Fin M → G.MultiIdx := fun i ↦
    Classical.choose ((G.mem_fullSet_iff _).mp (hmemPos i))
  have hidxOfPos : ∀ i : Fin M, G.freqVec (idxOfPos i) = S.freq i.succ := fun i ↦
    Classical.choose_spec ((G.mem_fullSet_iff _).mp (hmemPos i))
  let toMulti : Fin (2 * M + 1) → G.MultiIdx := fun idx ↦
    if hlt : idx.val < M then flipIdx (idxOfPos ⟨M - 1 - idx.val, by omega⟩)
    else if heq : idx.val = M then G.zero
    else idxOfPos ⟨idx.val - M - 1, by omega⟩
  have htoMulti_inj : Function.Injective toMulti := by
    intro a b hab
    have hfreq : G.freqVec (toMulti a) = G.freqVec (toMulti b) := congrArg G.freqVec hab
    have hval : ∀ idx : Fin (2 * M + 1),
        G.freqVec (toMulti idx) =
          if hlt : idx.val < M then -S.freq (⟨M - 1 - idx.val, by omega⟩ : Fin M).succ
          else if heq : idx.val = M then 0
          else S.freq (⟨idx.val - M - 1, by omega⟩ : Fin M).succ := by
      intro idx
      unfold toMulti
      by_cases h1 : idx.val < M
      · simp only [h1, ↓reduceDIte, G.freqVec_flipIdx, hidxOfPos]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : idx.val = M
        · simp only [h2, ↓reduceDIte, G.freqVec_zero]
        · simp only [h2, ↓reduceDIte, hidxOfPos]
    rw [hval a, hval b] at hfreq
    by_cases ha1 : a.val < M <;> by_cases hb1 : b.val < M
    · simp only [ha1, hb1, ↓reduceDIte] at hfreq
      have := Fin.succ_injective M (S.freq_injective (neg_injective hfreq))
      have hv := congrArg Fin.val this
      dsimp at hv
      ext; omega
    · simp only [ha1, hb1, ↓reduceDIte] at hfreq
      by_cases hb2 : b.val = M
      · simp only [hb2, ↓reduceDIte] at hfreq
        exact (S.freq_succ_ne_zero _ (neg_eq_zero.mp hfreq)).elim
      · simp only [hb2, ↓reduceDIte] at hfreq
        exact (S.freq_succ_ne_neg _ _ hfreq.symm).elim
    · simp only [ha1, hb1, ↓reduceDIte] at hfreq
      by_cases ha2 : a.val = M
      · simp only [ha2, ↓reduceDIte] at hfreq
        exact (S.freq_succ_ne_zero _ (neg_eq_zero.mp hfreq.symm)).elim
      · simp only [ha2, ↓reduceDIte] at hfreq
        exact (S.freq_succ_ne_neg _ _ hfreq).elim
    · simp only [ha1, hb1, ↓reduceDIte] at hfreq
      by_cases ha2 : a.val = M <;> by_cases hb2 : b.val = M
      · ext; omega
      · simp only [ha2, hb2, ↓reduceDIte] at hfreq
        exact (S.freq_succ_ne_zero _ hfreq.symm).elim
      · simp only [ha2, hb2, ↓reduceDIte] at hfreq
        exact (S.freq_succ_ne_zero _ hfreq).elim
      · simp only [ha2, hb2, ↓reduceDIte] at hfreq
        have := Fin.succ_injective M (S.freq_injective hfreq)
        have hv := congrArg Fin.val this
        dsimp at hv
        ext; omega
  have hcard : Fintype.card (Fin (2 * M + 1)) = Fintype.card G.MultiIdx := by
    have h1 := S.card_fullSet
    rw [(S.splitsGrid_iff G).mp hS, G.card_fullSet] at h1
    simp only [Fintype.card_fin, Fintype.card_pi]
    exact h1.symm
  let eInv : Fin (2 * M + 1) ≃ G.MultiIdx :=
    Equiv.ofBijective toMulti ((Fintype.bijective_iff_injective_and_card toMulti).mpr
      ⟨htoMulti_inj, hcard⟩)
  refine ⟨eInv.symm, fun x k ↦ ?_⟩
  set idx := eInv.symm k
  have hk : toMulti idx = k := eInv.apply_symm_apply k
  rw [← hk, featureMPS_eval]
  by_cases h1 : idx.val < M
  · let i : Fin M := ⟨M - 1 - idx.val, by omega⟩
    have hidx : idx = ⟨M - 1 - i.val, by omega⟩ := by ext; dsimp [i]; omega
    have hto : toMulti idx = flipIdx (idxOfPos i) := by
      simp only [toMulti, h1, ↓reduceDIte, i]
    have hne : flipIdx (idxOfPos i) ≠ G.zero := by
      intro h0
      have := congrArg G.freqVec h0
      rw [G.freqVec_flipIdx, hidxOfPos, G.freqVec_zero, neg_eq_zero] at this
      exact S.freq_succ_ne_zero i this
    rw [hto, hidx, phiTwo_neg, weightedMPS_eval]
    simp only [hne, ↓reduceIte, hA.2, G.freqVec_flipIdx, hidxOfPos, inner_neg_left,
      Complex.ofReal_neg, ← A.inducedWeight_apply_of_freqVec_eq S hS (hidxOfPos i)]
    have hneg_mul : Complex.I * -(inner ℝ (S.freq i.succ) x : ℂ) =
        -Complex.I * (inner ℝ (S.freq i.succ) x : ℂ) := by ring
    rw [hneg_mul]
  · by_cases h2 : idx.val = M
    · have hidx : idx = symCenter M := Fin.ext (by rw [h2, symCenter_val])
      have hto : toMulti idx = G.zero := by
        dsimp only [toMulti]
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
      rw [hto, hidx, phiTwo_center, weightedMPS_eval]
      simp only [↓reduceIte, G.freqVec_zero, inner_zero_left, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, Complex.ofReal_mul,
        ← A.inducedWeight_apply_of_freqVec_eq S hS (G.freqVec_zero.trans S.freq_zero.symm)]
    · let i : Fin M := ⟨idx.val - M - 1, by omega⟩
      have hidx : idx = ⟨M + 1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
      have hto : toMulti idx = idxOfPos i := by
        dsimp only [toMulti]
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte, i]
      have hne : idxOfPos i ≠ G.zero := by
        intro h0
        have := congrArg G.freqVec h0
        rw [hidxOfPos, G.freqVec_zero] at this
        exact S.freq_succ_ne_zero i this
      rw [hto, hidx, phiTwo_pos, weightedMPS_eval]
      simp only [hne, ↓reduceIte, hidxOfPos,
        ← A.inducedWeight_apply_of_freqVec_eq S hS (hidxOfPos i)]

/-- **Exact MPS Contraction Ratio Identity (`TNL14 / TNL15`, Section 4, Eq. 42)**:
For any weighting `w` induced from a symmetric MPS weighting `A` of `Ω̃_D`, the reweighted
PQC-inspired kernel equals the ratio of two MPS inner-product contractions:
`K_{(D, w)}(x, x') = ⟨Φ^{w̃_s}(x) | Φ^{w̃_s}(x')⟩ / ⟨B^{w̃_s} | B^{w̃_s}⟩`. -/
theorem reweightedKernel_eq_mpsContract_div {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) (x x' : EuclideanSpace ℝ (Fin d)) :
    (reweightedKernel S (A.inducedWeight S hS) x x' : ℂ) =
      (featureMPS hd G A x).innerContract (featureMPS hd G A x') /
        ((weightedMPS hd G A).innerContract (weightedMPS hd G A) : ℂ) := by
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hden : ((weightedMPS hd G A).innerContract (weightedMPS hd G A) : ℂ) =
      2 * (‖A.inducedWeight S hS‖ : ℂ) ^ 2 := by
    rw [weightedMPS_innerContract_self hd S hS hA]
    push_cast
    rfl
  obtain ⟨e, he⟩ := featureMPS_matches_phiTwo hd S hS hA
  rw [reweightedKernel_eq_inner_phiTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Equiv.sum_comp e, MPS.innerContract_eq_sum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconj_scale :
      conj (((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ)) =
        ((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ) := by
    simp only [map_inv₀, map_mul, Complex.conj_ofReal]
  have hinv :
      ((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ) *
        ((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ) =
        (2 * (‖A.inducedWeight S hS‖ : ℂ) ^ 2)⁻¹ := by
    rw [← sq, inv_pow, mul_pow, hsqrt2_sq]
  change (phiTwo S (A.inducedWeight S hS) x' (e k)) *
      star (phiTwo S (A.inducedWeight S hS) x (e k)) = _
  rw [← he x k, ← he x' k]
  simp only [RCLike.star_def, map_mul, hconj_scale]
  calc
    (((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ) * (featureMPS hd G A x').eval k) *
        (((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ) *
          conj ((featureMPS hd G A x).eval k))
        = (((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ) *
            ((Real.sqrt 2 * ‖A.inducedWeight S hS‖)⁻¹ : ℂ)) *
            (conj ((featureMPS hd G A x).eval k) * (featureMPS hd G A x').eval k) := by ring
    _ = (2 * (‖A.inducedWeight S hS‖ : ℂ) ^ 2)⁻¹ *
            (conj ((featureMPS hd G A x).eval k) * (featureMPS hd G A x').eval k) := by
          rw [hinv]
    _ = (conj ((featureMPS hd G A x).eval k) * (featureMPS hd G A x').eval k) /
          (2 * (‖A.inducedWeight S hS‖ : ℂ) ^ 2) := by
          rw [div_eq_inv_mul]

/-- Real-valued form of the exact MPS contraction ratio identity (Section 4, Eq. 42). -/
theorem reweightedKernel_eq_re_mpsContract_div {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) (x x' : EuclideanSpace ℝ (Fin d)) :
    reweightedKernel S (A.inducedWeight S hS) x x' =
      ((featureMPS hd G A x).innerContract (featureMPS hd G A x')).re /
        (weightedMPS hd G A).innerContract (weightedMPS hd G A) := by
  have hC := reweightedKernel_eq_mpsContract_div hd S hS hA x x'
  have hre := congrArg Complex.re hC
  simpa only [Complex.ofReal_re, Complex.div_ofReal_re] using hre

end Papers.arxiv_2503_23931

end
