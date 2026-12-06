module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priti Prasanna Mondal, M. Rajesh Kannan,
   Fouzul Atik, "When Are Standard Graph Products Isomorphic?", arXiv:2508.04137v1,
   https://arxiv.org/abs/2508.04137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
import PaperLib.Combinatorics.SimpleGraph.Spectrum
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Isomorphism Characterization of Cartesian and Kronecker Products

This module formalizes, under standard Lean axioms, the explicit isomorphism between the
Cartesian (box) square and the Kronecker (direct) square of an odd cycle, the real adjacency
spectrum of cycle graphs `cycleGraph n` (`3 ≤ n`), the complete characterization of connected
finite simple graphs whose Cartesian and Kronecker products are isomorphic, and concrete
intended-domain witnesses.

## Main declarations

* `Papers.arxiv_2508_04137.oddCycleBoxTensorIso`,
  `Papers.arxiv_2508_04137.oddCycleBoxTensorIso_def`,
  `Papers.arxiv_2508_04137.oddCycleBoxTensorIso_apply`,
  `Papers.arxiv_2508_04137.oddCycleBoxTensorIso_symm_apply`:
  explicit isomorphism `cycleGraph n □ cycleGraph n ≃g (cycleGraph n).tensorProd (cycleGraph n)`
  for odd `n ≥ 3`.
* `Papers.arxiv_2508_04137.roots_charpoly_adjMatrix_cycleGraph`,
  `Papers.arxiv_2508_04137.roots_charpoly_adjMatrix_cycleGraph_zero_indexed`:
  complete multiset characterization of the real adjacency eigenvalues of `cycleGraph n` (`3 ≤ n`).
* `Papers.arxiv_2508_04137.charpoly_adjMatrix_cycleGraph_two`,
  `Papers.arxiv_2508_04137.roots_charpoly_cycleGraph_two_eq`,
  `Papers.arxiv_2508_04137.two_notMem_roots_charpoly_cycleGraph_two`,
  `Papers.arxiv_2508_04137.roots_charpoly_cycleGraph_two_ne_cos`:
  explicit spectral computation and discrepancy witness for `cycleGraph 2 = K₂`.
* `Papers.arxiv_2508_04137.nonempty_iso_boxProd_tensorProd_iff`,
  `Papers.arxiv_2508_04137.nonempty_iso_boxProd_tensorProd_iff_isOddCycle`,
  `Papers.arxiv_2508_04137.nonempty_iso_boxProd_tensorProd_iff_unrestricted`,
  `Papers.arxiv_2508_04137.iso_boxProd_tensorProd_fin_one`:
  repaired `[Nontrivial V] [Nontrivial W]` and unrestricted characterizations of
  `Nonempty (G □ H ≃g G.tensorProd H)`, plus the `K₁` boundary witness.
* `Papers.arxiv_2508_04137.cycleGraph_five_boxProd_tensorProd_witness`:
  concrete intended-domain non-vacuity and case-separation witness on `C₅`, `C₄`, `C₇`, and `K₁`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (Main Results, lines 215–286):
* Theorem 3.1 (`main.tex:221–282`): `oddCycleBoxTensorIso`,
  `nonempty_iso_boxProd_tensorProd_iff`, `nonempty_iso_boxProd_tensorProd_iff_isOddCycle`,
  `nonempty_iso_boxProd_tensorProd_iff_unrestricted`, `iso_boxProd_tensorProd_fin_one`.
* Theorem 3.2 (`main.tex:284–286`): `roots_charpoly_adjMatrix_cycleGraph`,
  `roots_charpoly_adjMatrix_cycleGraph_zero_indexed`, `charpoly_adjMatrix_cycleGraph_two`,
  `roots_charpoly_cycleGraph_two_eq`, `roots_charpoly_cycleGraph_two_ne_cos`.

## Formalization Notes

* For single-vertex graphs `G = H = K₁` (`⊤ : SimpleGraph (Fin 1)`), `G □ H` and
  `G.tensorProd H` are both single-vertex edgeless graphs and hence isomorphic, even though `K₁` is
  not an odd cycle (`iso_boxProd_tensorProd_fin_one`). Under `[Nontrivial V] [Nontrivial W]`,
  isomorphism holds iff `G` and `H` are odd cycles of the same length
  (`nonempty_iso_boxProd_tensorProd_iff`); in general, it holds iff both factors are `K₁` or odd
  cycles of the same length (`nonempty_iso_boxProd_tensorProd_iff_unrestricted`).
* For the simple graph `cycleGraph 2 = K₂`, the adjacency characteristic polynomial is
  `X ^ 2 - 1` with eigenvalues `{1, -1}` rather than `{-2, 2}`
  (`roots_charpoly_cycleGraph_two_eq`, `roots_charpoly_cycleGraph_two_ne_cos`; `{-2, 2}` instead
  corresponds to a 2-vertex multigraph with parallel edges). The cosine formula
  `2 cos(2π k / n)` (`k = 1, ..., n`) holds for all `n ≥ 3`
  (`roots_charpoly_adjMatrix_cycleGraph`).
-/

public section

namespace Papers.arxiv_2508_04137

open SimpleGraph
open scoped Polynomial Matrix InnerProductSpace

/-! ### 1. Explicit Odd-Cycle Cartesian-to-Kronecker Isomorphism -/

section OddCycleIso

private lemma fin_two_mul_invTwo {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    (2 : Fin n) * ⟨(n + 1) / 2, by omega⟩ = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  ext
  rw [Fin.val_mul]
  change (2 % (2 * k + 1) * ((2 * k + 1 + 1) / 2)) % (2 * k + 1) = 1 % (2 * k + 1)
  rw [Nat.mod_eq_of_lt (by omega : 2 < 2 * k + 1),
    Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1),
    show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]

private lemma fin_eq_zero_of_two_mul_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {x : Fin n} (hx : (2 : Fin n) * x = 0) : x = 0 := by
  let _ : CommRing (Fin n) := Fin.instCommRing n
  let inv2 : Fin n := ⟨(n + 1) / 2, by omega⟩
  calc x = 1 * x := (one_mul x).symm
    _ = ((2 : Fin n) * inv2) * x := by rw [fin_two_mul_invTwo hn hodd]
    _ = inv2 * ((2 : Fin n) * x) := by ring
    _ = inv2 * 0 := by rw [hx]
    _ = 0 := mul_zero inv2

private lemma cycleGraph_adj_iff_pm_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ a - b = 1 ∨ a - b = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj]
  refine or_congr_right ?_
  rw [← neg_sub a b, neg_eq_iff_eq_neg]

private lemma box_adj_iff_tensor_adj_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (p p' : Fin n × Fin n) :
    (cycleGraph n □ cycleGraph n).Adj p p' ↔
      ((cycleGraph n).tensorProd (cycleGraph n)).Adj
        (p.1 + p.2, p.2 - p.1) (p'.1 + p'.2, p'.2 - p'.1) := by
  have : NeZero n := ⟨by omega⟩
  let _ : CommRing (Fin n) := Fin.instCommRing n
  simp only [boxProd_adj, tensorProd_adj, cycleGraph_adj_iff_pm_one hn]
  have h1 : (p.1 + p.2) - (p'.1 + p'.2) = (p.1 - p'.1) + (p.2 - p'.2) := by ring
  have h2 : (p.2 - p.1) - (p'.2 - p'.1) = (p.2 - p'.2) - (p.1 - p'.1) := by ring
  have hfst : p.1 = p'.1 ↔ p.1 - p'.1 = 0 := sub_eq_zero.symm
  have hsnd : p.2 = p'.2 ↔ p.2 - p'.2 = 0 := sub_eq_zero.symm
  rw [h1, h2, hfst, hsnd]
  set u : Fin n := p.1 - p'.1
  set v : Fin n := p.2 - p'.2
  constructor
  · rintro (⟨hu | hu, hv⟩ | ⟨hv | hv, hu⟩)
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  · rintro ⟨hu | hu, hv | hv⟩
    · have h2v : (2 : Fin n) * (v - 1) = 0 := by
        calc (2 : Fin n) * (v - 1) = (u + v) + (v - u) - 2 := by ring
          _ = 1 + 1 - 2 := by rw [hu, hv]
          _ = 0 := by ring
      have hv1 : v = 1 := sub_eq_zero.mp (fin_eq_zero_of_two_mul_eq_zero hn hodd h2v)
      have hu0 : u = 0 := by rw [hv1] at hu; linear_combination hu
      exact Or.inr ⟨Or.inl hv1, hu0⟩
    · have h2u : (2 : Fin n) * (u - 1) = 0 := by
        calc (2 : Fin n) * (u - 1) = (u + v) - (v - u) - 2 := by ring
          _ = 1 - (-1) - 2 := by rw [hu, hv]
          _ = 0 := by ring
      have hu1 : u = 1 := sub_eq_zero.mp (fin_eq_zero_of_two_mul_eq_zero hn hodd h2u)
      have hv0 : v = 0 := by rw [hu1] at hu; linear_combination hu
      exact Or.inl ⟨Or.inl hu1, hv0⟩
    · have h2u : (2 : Fin n) * (u + 1) = 0 := by
        calc (2 : Fin n) * (u + 1) = (u + v) - (v - u) + 2 := by ring
          _ = -1 - 1 + 2 := by rw [hu, hv]
          _ = 0 := by ring
      have hu1 : u = -1 := eq_neg_of_add_eq_zero_left
        (fin_eq_zero_of_two_mul_eq_zero hn hodd h2u)
      have hv0 : v = 0 := by rw [hu1] at hu; linear_combination hu
      exact Or.inl ⟨Or.inr hu1, hv0⟩
    · have h2v : (2 : Fin n) * (v + 1) = 0 := by
        calc (2 : Fin n) * (v + 1) = (u + v) + (v - u) + 2 := by ring
          _ = -1 + -1 + 2 := by rw [hu, hv]
          _ = 0 := by ring
      have hv1 : v = -1 := eq_neg_of_add_eq_zero_left
        (fin_eq_zero_of_two_mul_eq_zero hn hodd h2v)
      have hu0 : u = 0 := by rw [hv1] at hu; linear_combination hu
      exact Or.inr ⟨Or.inr hv1, hu0⟩

/-- Explicit graph isomorphism `cycleGraph n □ cycleGraph n ≃g (cycleGraph n).tensorProd
(cycleGraph n)` for odd `n ≥ 3`, sending `(l, m)` to `(l + m, m - l)` modulo `n`. -/
@[expose, nolint defsWithUnderscore]
def oddCycleBoxTensorIso {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    cycleGraph n □ cycleGraph n ≃g (cycleGraph n).tensorProd (cycleGraph n) where
  toFun p := (p.1 + p.2, p.2 - p.1)
  invFun q :=
    ((q.1 - q.2) * ⟨(n + 1) / 2, by omega⟩, (q.1 + q.2) * ⟨(n + 1) / 2, by omega⟩)
  left_inv p := by
    have : NeZero n := ⟨by omega⟩
    let _ : CommRing (Fin n) := Fin.instCommRing n
    let inv2 : Fin n := ⟨(n + 1) / 2, by omega⟩
    have hinv := fin_two_mul_invTwo hn hodd
    refine Prod.ext ?_ ?_
    · calc ((p.1 + p.2) - (p.2 - p.1)) * inv2
          = p.1 * ((2 : Fin n) * inv2) := by ring
        _ = p.1 := by rw [hinv, mul_one]
    · calc ((p.1 + p.2) + (p.2 - p.1)) * inv2
          = p.2 * ((2 : Fin n) * inv2) := by ring
        _ = p.2 := by rw [hinv, mul_one]
  right_inv q := by
    have : NeZero n := ⟨by omega⟩
    let _ : CommRing (Fin n) := Fin.instCommRing n
    let inv2 : Fin n := ⟨(n + 1) / 2, by omega⟩
    have hinv := fin_two_mul_invTwo hn hodd
    refine Prod.ext ?_ ?_
    · calc (q.1 - q.2) * inv2 + (q.1 + q.2) * inv2
          = q.1 * ((2 : Fin n) * inv2) := by ring
        _ = q.1 := by rw [hinv, mul_one]
    · calc (q.1 + q.2) * inv2 - (q.1 - q.2) * inv2
          = q.2 * ((2 : Fin n) * inv2) := by ring
        _ = q.2 := by rw [hinv, mul_one]
  map_rel_iff' {p p'} := by exact (box_adj_iff_tensor_adj_odd hn hodd p p').symm

/-- Definitional expansion of `oddCycleBoxTensorIso`. -/
theorem oddCycleBoxTensorIso_def {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (oddCycleBoxTensorIso hn hodd : Fin n × Fin n → Fin n × Fin n) =
      fun p ↦ (p.1 + p.2, p.2 - p.1) := rfl

/-- Forward evaluation of `oddCycleBoxTensorIso`. -/
@[simp, grind =]
theorem oddCycleBoxTensorIso_apply {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (p : Fin n × Fin n) :
    oddCycleBoxTensorIso hn hodd p = (p.1 + p.2, p.2 - p.1) := rfl

/-- Inverse evaluation of `oddCycleBoxTensorIso`. -/
@[simp, grind =]
theorem oddCycleBoxTensorIso_symm_apply {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (q : Fin n × Fin n) :
    (oddCycleBoxTensorIso hn hodd).symm q =
      ((q.1 - q.2) * ⟨(n + 1) / 2, by omega⟩, (q.1 + q.2) * ⟨(n + 1) / 2, by omega⟩) := rfl

end OddCycleIso

/-! ### 2. Adjacency Spectrum of Cycle Graphs and `n = 2` Discrepancy -/

section CycleSpectrum

private lemma roots_charpoly_of_orthonormalBasis {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (A : Matrix V V ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i : ι, A *ᵥ ⇑(b i) = μ i • ⇑(b i)) :
    A.charpoly.roots = (Finset.univ : Finset ι).val.map μ := by
  classical
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_b : LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
    have hTj : T (b j) = μ j • b j := by
      apply PiLp.ext; intro x
      simp only [T, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (heig j) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (μ i)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal μ).charpoly = T.charpoly := by
      rw [← hT_b, LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
  rw [hchar, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma cos_cycleFourierFreq_eq {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cycleFourierFreq_apply]
  split_ifs with hk
  · rfl
  · have harg : 2 * Real.pi * ((n - k.val : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub k.isLt.le]
      field_simp [hn0]
    rw [harg, Real.cos_two_pi_sub]

private lemma adjMatrix_mulVec_cycleFourierBasis_real {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    (cycleGraph n).adjMatrix ℝ *ᵥ ⇑(cycleFourierBasis n k) =
      (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) • ⇑(cycleFourierBasis n k) := by
  let sc : ℝ :=
    if k.val = 0 ∨ 2 * k.val = n then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))
  have hcb : ⇑(cycleFourierBasis n k) = sc • ⇑(cycleFourierVec n k) := by
    ext v
    rw [cycleFourierBasis_apply]
    rfl
  rw [hcb, Matrix.mulVec_smul, adjMatrix_mulVec_cycleFourierVec hn k, smul_comm,
    cos_cycleFourierFreq_eq hn k]

/-- For every `n ≥ 3`, the multiset of real adjacency eigenvalues of `cycleGraph n` equals
`{2 * cos (2π * k / n) | k ∈ Fin n}` (0-indexed). -/
theorem roots_charpoly_adjMatrix_cycleGraph_zero_indexed {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix ℝ).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map
        (fun k : Fin n ↦ 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) :=
  roots_charpoly_of_orthonormalBasis ((cycleGraph n).adjMatrix ℝ) (cycleFourierBasis n)
    (fun k ↦ 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
    (adjMatrix_mulVec_cycleFourierBasis_real hn)

/-- For every `n ≥ 3`, the multiset of real adjacency eigenvalues of `cycleGraph n` equals
`{2 * cos (2π * (k + 1) / n) | k ∈ Fin n}` (matching `2 cos (2π k / n)` for `k = 1, ..., n`). -/
theorem roots_charpoly_adjMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix ℝ).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map
        (fun k : Fin n ↦ 2 * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  have : NeZero n := ⟨by omega⟩
  rw [roots_charpoly_adjMatrix_cycleGraph_zero_indexed hn]
  let e : Fin n ≃ Fin n := Equiv.addRight (1 : Fin n)
  have huniv : (Finset.univ : Finset (Fin n)).val.map e = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  conv_lhs => rw [← huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  dsimp [Function.comp_def, e]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hwrap : k.val + 1 = n
  · have hk0 : (k + 1 : Fin n) = 0 := by
      ext
      rw [Fin.val_add, Fin.val_zero]
      change (k.val + 1 % n) % n = 0
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), hwrap, Nat.mod_self]
    rw [hk0, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, hwrap,
      show 2 * Real.pi * (n : ℝ) / (n : ℝ) = 2 * Real.pi by field_simp [hn0], Real.cos_two_pi]
  · have hkval : (k + 1 : Fin n).val = k.val + 1 := by
      rw [Fin.val_add]
      change (k.val + 1 % n) % n = k.val + 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    rw [hkval]

/-- For the simple graph `cycleGraph 2 = K₂`, the adjacency characteristic polynomial is
`X ^ 2 - 1`. -/
theorem charpoly_adjMatrix_cycleGraph_two :
    ((cycleGraph 2).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), adjMatrix_apply,
    cycleGraph_two_eq_top, top_adj, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, ↓reduceIte]
  norm_num
  ring

/-- For the simple graph `cycleGraph 2 = K₂`, the multiset of adjacency eigenvalues is `{1, -1}`. -/
theorem roots_charpoly_cycleGraph_two_eq :
    ((cycleGraph 2).adjMatrix ℝ).charpoly.roots = {1, -1} := by
  have hfac : (Polynomial.X ^ 2 - 1 : ℝ[X]) = (Polynomial.X - 1) * (Polynomial.X + 1) := by ring
  have hne : (Polynomial.X - 1 : ℝ[X]) * (Polynomial.X + 1) ≠ 0 := by
    refine mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) ?_
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℝ)
  rw [charpoly_adjMatrix_cycleGraph_two, hfac, Polynomial.roots_mul hne]
  have h1 : (Polynomial.X - 1 : ℝ[X]).roots = {1} := by
    simpa using Polynomial.roots_X_sub_C (1 : ℝ)
  have h2 : (Polynomial.X + 1 : ℝ[X]).roots = {-1} := by
    simpa [sub_neg_eq_add] using Polynomial.roots_X_sub_C (-1 : ℝ)
  rw [h1, h2]
  rfl

/-- `2` is not an adjacency eigenvalue of the simple graph `cycleGraph 2 = K₂`. -/
theorem two_notMem_roots_charpoly_cycleGraph_two :
    (2 : ℝ) ∉ ((cycleGraph 2).adjMatrix ℝ).charpoly.roots := by
  rw [roots_charpoly_cycleGraph_two_eq]
  norm_num

/-- Counterexample for the `n = 2` case of the cycle-spectrum formula: the eigenvalues of the
simple graph `cycleGraph 2` (`{1, -1}`) do not equal `{2 * cos (2π k / 2) | k = 1, 2}`
(`{-2, 2}`). -/
theorem roots_charpoly_cycleGraph_two_ne_cos :
    ((cycleGraph 2).adjMatrix ℝ).charpoly.roots ≠
      (Finset.univ : Finset (Fin 2)).val.map
        (fun k : Fin 2 ↦ 2 * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (2 : ℝ))) := by
  intro heq
  apply two_notMem_roots_charpoly_cycleGraph_two
  rw [heq]
  refine Multiset.mem_map.mpr ⟨(1 : Fin 2), Finset.mem_univ (1 : Fin 2), ?_⟩
  simp [Real.cos_two_pi]

end CycleSpectrum

/-! ### 3. Complete Characterization of `G □ H ≃g G.tensorProd H` -/

section CartKronCharacterization

private lemma degree_boxProd_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (p : V × W) [inst : Fintype ((G □ H).neighborSet p)] :
    (G □ H).degree p = G.degree p.1 + H.degree p.2 := by
  have hsub : inst = SimpleGraph.boxProdFintypeNeighborSet (G := G) (H := H) p :=
    Subsingleton.elim _ _
  subst hsub
  exact @SimpleGraph.degree_boxProd V W G H p inferInstance inferInstance _

private lemma minDegree_boxProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj] :
    (G □ H).minDegree = G.minDegree + H.minDegree := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
    have hdeg := @degree_boxProd_eq V W _ _ G H _ _ (v, w)
      (Subtype.fintype (· ∈ (G □ H).neighborSet (v, w)))
    calc (G □ H).minDegree
        ≤ @SimpleGraph.degree (V × W) (G □ H) (v, w)
            (Subtype.fintype (· ∈ (G □ H).neighborSet (v, w))) := (G □ H).minDegree_le_degree (v, w)
      _ = G.degree v + H.degree w := hdeg
      _ = G.minDegree + H.minDegree := by rw [hv, hw]
  · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun p ↦ ?_
    rw [degree_boxProd_eq]
    exact Nat.add_le_add (G.minDegree_le_degree p.1) (H.minDegree_le_degree p.2)

private lemma maxDegree_boxProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree = G.maxDegree + H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [degree_boxProd_eq]
    exact Nat.add_le_add (G.degree_le_maxDegree p.1) (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    have hdeg := @degree_boxProd_eq V W _ _ G H _ _ (v, w)
      (Subtype.fintype (· ∈ (G □ H).neighborSet (v, w)))
    calc G.maxDegree + H.maxDegree
        = G.degree v + H.degree w := by rw [hv, hw]
      _ = @SimpleGraph.degree (V × W) (G □ H) (v, w)
            (Subtype.fintype (· ∈ (G □ H).neighborSet (v, w))) := hdeg.symm
      _ ≤ (G □ H).maxDegree := (G □ H).degree_le_maxDegree (v, w)

private lemma minDegree_tensorProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.tensorProd H).Adj] :
    (G.tensorProd H).minDegree = G.minDegree * H.minDegree := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
    calc (G.tensorProd H).minDegree
        ≤ (G.tensorProd H).degree (v, w) := (G.tensorProd H).minDegree_le_degree (v, w)
      _ = G.degree v * H.degree w := SimpleGraph.degree_tensorProd G H v w
      _ = G.minDegree * H.minDegree := by rw [hv, hw]
  · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun p ↦ ?_
    rw [SimpleGraph.degree_tensorProd]
    exact Nat.mul_le_mul (G.minDegree_le_degree p.1) (H.minDegree_le_degree p.2)

private lemma maxDegree_tensorProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.tensorProd H).Adj] :
    (G.tensorProd H).maxDegree = G.maxDegree * H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [SimpleGraph.degree_tensorProd]
    exact Nat.mul_le_mul (G.degree_le_maxDegree p.1) (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    calc G.maxDegree * H.maxDegree
        = G.degree v * H.degree w := by rw [hv, hw]
      _ = (G.tensorProd H).degree (v, w) := (SimpleGraph.degree_tensorProd G H v w).symm
      _ ≤ (G.tensorProd H).maxDegree := (G.tensorProd H).degree_le_maxDegree (v, w)

private lemma one_le_minDegree_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) : 1 ≤ G.minDegree := by
  refine G.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ => exact hadj.degree_pos_left

private lemma eq_two_of_add_eq_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a + b = a * b) :
    a = 2 ∧ b = 2 := by
  have hmul : (a - 1) * (b - 1) = 1 := by
    zify [ha, hb]
    linarith [show (a : ℤ) + b = a * b by exact_mod_cast h]
  have ha1 : a - 1 = 1 := Nat.eq_one_of_mul_eq_one_right hmul
  have hb1 : b - 1 = 1 := Nat.eq_one_of_mul_eq_one_left hmul
  omega

private lemma isRegularOfDegree_two_of_iso_boxProd_tensorProd {V W : Type*} [Fintype V]
    [Fintype W] [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.Connected) (hH : H.Connected)
    (e : G □ H ≃g G.tensorProd H) :
    G.IsRegularOfDegree 2 ∧ H.IsRegularOfDegree 2 := by
  classical
  have hmin := e.minDegree_eq
  rw [minDegree_boxProd G H, minDegree_tensorProd G H] at hmin
  have hGmin1 : 1 ≤ G.minDegree := one_le_minDegree_of_connected hG
  have hHmin1 : 1 ≤ H.minDegree := one_le_minDegree_of_connected hH
  obtain ⟨hGmin2, hHmin2⟩ := eq_two_of_add_eq_mul hGmin1 hHmin1 hmin
  have hmax := e.maxDegree_eq
  rw [maxDegree_boxProd G H, maxDegree_tensorProd G H] at hmax
  have hGmax1 : 1 ≤ G.maxDegree := hGmin1.trans G.minDegree_le_maxDegree
  have hHmax1 : 1 ≤ H.maxDegree := hHmin1.trans H.minDegree_le_maxDegree
  obtain ⟨hGmax2, hHmax2⟩ := eq_two_of_add_eq_mul hGmax1 hHmax1 hmax
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · have h1 := G.minDegree_le_degree v
    have h2 := G.degree_le_maxDegree v
    omega
  · have h1 := H.minDegree_le_degree w
    have h2 := H.degree_le_maxDegree w
    omega

private def isoBoxProdCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ ≃g G₂) (g : H₁ ≃g H₂) :
    G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' := by simp [boxProd_adj, f.map_rel_iff, g.map_rel_iff]

private noncomputable def cycleFourierBasisProd (p q : ℕ) :
    OrthonormalBasis (Fin p × Fin q) ℝ (EuclideanSpace ℝ (Fin p × Fin q)) :=
  let v : Fin p × Fin q → EuclideanSpace ℝ (Fin p × Fin q) := fun ij ↦
    WithLp.toLp 2 fun xy : Fin p × Fin q ↦
      cycleFourierBasis p ij.1 xy.1 * cycleFourierBasis q ij.2 xy.2
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Fintype.sum_prod_type]
    have hsum :
        (∑ x : Fin p, ∑ y : Fin q,
            (cycleFourierBasis p i₂ x * cycleFourierBasis q j₂ y) *
              (cycleFourierBasis p i₁ x * cycleFourierBasis q j₁ y)) =
          (∑ x : Fin p, cycleFourierBasis p i₂ x * cycleFourierBasis p i₁ x) *
            (∑ y : Fin q, cycleFourierBasis q j₂ y * cycleFourierBasis q j₁ y) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hp : ∑ x : Fin p, cycleFourierBasis p i₂ x * cycleFourierBasis p i₁ x =
        if i₁ = i₂ then 1 else 0 := by
      have h := orthonormal_iff_ite.mp (cycleFourierBasis p).orthonormal i₁ i₂
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h
    have hq : ∑ y : Fin q, cycleFourierBasis q j₂ y * cycleFourierBasis q j₁ y =
        if j₁ = j₂ then 1 else 0 := by
      have h := orthonormal_iff_ite.mp (cycleFourierBasis q).orthonormal j₁ j₂
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h
    rw [hsum, hp, hq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  OrthonormalBasis.mk hv_ortho
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

private lemma cycleFourierBasisProd_apply (p q : ℕ) (ij xy : Fin p × Fin q) :
    cycleFourierBasisProd p q ij xy =
      cycleFourierBasis p ij.1 xy.1 * cycleFourierBasis q ij.2 xy.2 := by
  dsimp [cycleFourierBasisProd]
  rw [OrthonormalBasis.coe_mk]

private lemma roots_charpoly_boxProd_cycleGraph {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ((cycleGraph p □ cycleGraph q).adjMatrix ℝ).charpoly.roots =
      (Finset.univ : Finset (Fin p × Fin q)).val.map fun ij ↦
        2 * Real.cos (2 * Real.pi * (ij.1.val : ℝ) / (p : ℝ)) +
          2 * Real.cos (2 * Real.pi * (ij.2.val : ℝ) / (q : ℝ)) := by
  refine roots_charpoly_of_orthonormalBasis ((cycleGraph p □ cycleGraph q).adjMatrix ℝ)
    (cycleFourierBasisProd p q) _ fun ⟨i, j⟩ ↦ ?_
  rw [SimpleGraph.adjMatrix_boxProd]
  have hfun : ⇑(cycleFourierBasisProd p q (i, j)) = fun xy : Fin p × Fin q ↦
      (cycleFourierBasis p i) xy.1 * (cycleFourierBasis q j) xy.2 :=
    funext fun xy ↦ cycleFourierBasisProd_apply p q (i, j) xy
  rw [hfun]
  exact Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    (adjMatrix_mulVec_cycleFourierBasis_real hp i)
    (adjMatrix_mulVec_cycleFourierBasis_real hq j)

private lemma roots_charpoly_tensorProd_cycleGraph {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (((cycleGraph p).tensorProd (cycleGraph q)).adjMatrix ℝ).charpoly.roots =
      (Finset.univ : Finset (Fin p × Fin q)).val.map fun ij ↦
        (2 * Real.cos (2 * Real.pi * (ij.1.val : ℝ) / (p : ℝ))) *
          (2 * Real.cos (2 * Real.pi * (ij.2.val : ℝ) / (q : ℝ))) := by
  refine roots_charpoly_of_orthonormalBasis
    (((cycleGraph p).tensorProd (cycleGraph q)).adjMatrix ℝ)
    (cycleFourierBasisProd p q) _ fun ⟨i, j⟩ ↦ ?_
  rw [SimpleGraph.adjMatrix_tensorProd]
  have hfun : ⇑(cycleFourierBasisProd p q (i, j)) = fun xy : Fin p × Fin q ↦
      (cycleFourierBasis p i) xy.1 * (cycleFourierBasis q j) xy.2 :=
    funext fun xy ↦ cycleFourierBasisProd_apply p q (i, j) xy
  rw [hfun]
  exact Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul
    (adjMatrix_mulVec_cycleFourierBasis_real hp i)
    (adjMatrix_mulVec_cycleFourierBasis_real hq j)

private lemma odd_cycle_cos_ge_and_gt_neg_two {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m + 1)) :
    -2 < 2 * Real.cos (2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ∧
      2 * Real.cos (2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤
        2 * Real.cos (2 * Real.pi * (k.val : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by
  let q := 2 * m + 1
  have hq3 : 3 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let f := cycleFourierFreq q k
  have hf_le : f ≤ m := by
    have h2f : 2 * f ≤ 2 * m + 1 := two_mul_cycleFourierFreq_le k
    omega
  have hx_mem : 2 * Real.pi * (f : ℝ) / (q : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hq_pos).mpr ?_⟩
    have : (2 : ℝ) * (f : ℝ) ≤ (q : ℝ) := by exact_mod_cast show 2 * f ≤ q by omega
    nlinarith [Real.pi_pos]
  have hm_mem : 2 * Real.pi * (m : ℝ) / (q : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hq_pos).mpr ?_⟩
    have : (2 : ℝ) * (m : ℝ) < (q : ℝ) := by exact_mod_cast show 2 * m < q by omega
    nlinarith [Real.pi_pos]
  have hm_lt_pi : 2 * Real.pi * (m : ℝ) / (q : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hq_pos]
    have : (2 : ℝ) * (m : ℝ) < (q : ℝ) := by exact_mod_cast show 2 * m < q by omega
    nlinarith [Real.pi_pos]
  have hlt_neg1 : -1 < Real.cos (2 * Real.pi * (m : ℝ) / (q : ℝ)) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos hm_mem ⟨Real.pi_pos.le, le_rfl⟩ hm_lt_pi
  have hle_cos : Real.cos (2 * Real.pi * (m : ℝ) / (q : ℝ)) ≤
      Real.cos (2 * Real.pi * (f : ℝ) / (q : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn hx_mem hm_mem (by gcongr)
  rw [← cos_cycleFourierFreq_eq hq3 k]
  exact ⟨by linarith, by linarith⟩

private lemma not_iso_boxProd_tensorProd_of_even_even {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hpe : Even p) (hqe : Even q) :
    ¬ Nonempty (cycleGraph p □ cycleGraph q ≃g (cycleGraph p).tensorProd (cycleGraph q)) := by
  rintro ⟨e⟩
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a, ha⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  have hpConn : (cycleGraph p).Connected := ha ▸ connected_cycleGraph_add_one
  have hqConn : (cycleGraph q).Connected := hb ▸ connected_cycleGraph_add_one
  have hboxConn : (cycleGraph p □ cycleGraph q).Connected :=
    connected_boxProd.mpr ⟨hpConn, hqConn⟩
  have htenConn : ((cycleGraph p).tensorProd (cycleGraph q)).Connected :=
    e.connected_iff.mp hboxConn
  have hpbip : (cycleGraph p).IsBipartite := (isBipartite_cycleGraph_iff hp).mpr hpe
  have hqbip : (cycleGraph q).IsBipartite := (isBipartite_cycleGraph_iff hq).mpr hqe
  exact not_tensorProd_connected_of_isBipartite hpConn hqConn hpbip hqbip htenConn

private lemma not_iso_boxProd_tensorProd_of_even_odd {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hpe : Even p) (hqo : Odd q) :
    ¬ Nonempty (cycleGraph p □ cycleGraph q ≃g (cycleGraph p).tensorProd (cycleGraph q)) := by
  rintro ⟨e⟩
  obtain ⟨m, rfl⟩ := hqo
  have hm : 1 ≤ m := by omega
  let q' := 2 * m + 1
  have hchar := congrArg Polynomial.roots (e.charpoly_adjMatrix_eq ℝ)
  rw [roots_charpoly_boxProd_cycleGraph hp hq,
    roots_charpoly_tensorProd_cycleGraph hp hq] at hchar
  have hmem_ten :
      (-4 : ℝ) ∈ (Finset.univ : Finset (Fin p × Fin q')).val.map fun ij ↦
        (2 * Real.cos (2 * Real.pi * (ij.1.val : ℝ) / (p : ℝ))) *
          (2 * Real.cos (2 * Real.pi * (ij.2.val : ℝ) / (q' : ℝ))) := by
    obtain ⟨k, hk⟩ := hpe
    have hp_eq : p = 2 * k := by omega
    have hk_pos : 0 < k := by omega
    have hk_lt : k < p := by omega
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    refine Multiset.mem_map.mpr ⟨(⟨k, hk_lt⟩, ⟨0, by omega⟩), Finset.mem_univ _, ?_⟩
    have harg1 : 2 * Real.pi * (k : ℝ) / (p : ℝ) = Real.pi := by
      rw [hp_eq]; push_cast; field_simp [hk_ne]
    simp only [harg1, Real.cos_pi, mul_neg, mul_one, Nat.cast_zero, mul_zero, zero_div,
      Real.cos_zero]
    norm_num
  rw [← hchar] at hmem_ten
  obtain ⟨⟨i, j⟩, -, hij⟩ := Multiset.mem_map.mp hmem_ten
  have h1 : (-2 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (p : ℝ)) := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * (i.val : ℝ) / (p : ℝ))]
  obtain ⟨hmin, h2⟩ := odd_cycle_cos_ge_and_gt_neg_two hm j
  linarith

private lemma not_iso_boxProd_tensorProd_of_odd_odd_lt {p q : ℕ} (hp : 3 ≤ p)
    (hpo : Odd p) (hqo : Odd q) (hlt : p < q) :
    ¬ Nonempty (cycleGraph p □ cycleGraph q ≃g (cycleGraph p).tensorProd (cycleGraph q)) := by
  rintro ⟨e⟩
  have hq : 3 ≤ q := by omega
  obtain ⟨n, rfl⟩ := hpo
  obtain ⟨m, rfl⟩ := hqo
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hnm : n < m := by omega
  let p' := 2 * n + 1
  let q' := 2 * m + 1
  let α : ℝ := 2 * Real.cos (2 * Real.pi * (n : ℝ) / (p' : ℝ))
  let β : ℝ := 2 * Real.cos (2 * Real.pi * (m : ℝ) / (q' : ℝ))
  have hβα : β < α := by
    have hp'_pos : (0 : ℝ) < (p' : ℝ) := by positivity
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by positivity
    have hmem_n : 2 * Real.pi * (n : ℝ) / (p' : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, (div_le_iff₀ hp'_pos).mpr ?_⟩
      have : (2 : ℝ) * (n : ℝ) ≤ (p' : ℝ) := by exact_mod_cast show 2 * n ≤ p' by omega
      nlinarith [Real.pi_pos]
    have hmem_m : 2 * Real.pi * (m : ℝ) / (q' : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, (div_le_iff₀ hq'_pos).mpr ?_⟩
      have : (2 : ℝ) * (m : ℝ) ≤ (q' : ℝ) := by exact_mod_cast show 2 * m ≤ q' by omega
      nlinarith [Real.pi_pos]
    have harg_lt : 2 * Real.pi * (n : ℝ) / (p' : ℝ) < 2 * Real.pi * (m : ℝ) / (q' : ℝ) := by
      rw [div_lt_div_iff₀ hp'_pos hq'_pos]
      have hcross : (n : ℝ) * (q' : ℝ) < (m : ℝ) * (p' : ℝ) := by
        exact_mod_cast show n * (2 * m + 1) < m * (2 * n + 1) by nlinarith
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos hmem_n hmem_m harg_lt
    dsimp [α, β]
    linarith
  have hchar := congrArg Polynomial.roots (e.charpoly_adjMatrix_eq ℝ)
  rw [roots_charpoly_boxProd_cycleGraph hp hq,
    roots_charpoly_tensorProd_cycleGraph hp hq] at hchar
  have hmem_ten :
      2 * β ∈ (Finset.univ : Finset (Fin p' × Fin q')).val.map fun ij ↦
        (2 * Real.cos (2 * Real.pi * (ij.1.val : ℝ) / (p' : ℝ))) *
          (2 * Real.cos (2 * Real.pi * (ij.2.val : ℝ) / (q' : ℝ))) := by
    refine Multiset.mem_map.mpr ⟨(⟨0, by omega⟩, ⟨m, by omega⟩), Finset.mem_univ _, ?_⟩
    simp [β]
  rw [← hchar] at hmem_ten
  obtain ⟨⟨i, j⟩, -, hij⟩ := Multiset.mem_map.mp hmem_ten
  have hi := (odd_cycle_cos_ge_and_gt_neg_two hn1 i).2
  have hj := (odd_cycle_cos_ge_and_gt_neg_two hm1 j).2
  linarith

/-- Characterization of isomorphic Cartesian and Kronecker products of finite connected simple
graphs on vertex types of order at least `2`: `G □ H ≃g G.tensorProd H` holds if and only if
`G` and `H` are odd cycles of the same length `n ≥ 3`. -/
theorem nonempty_iso_boxProd_tensorProd_iff {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    Nonempty (G □ H ≃g G.tensorProd H) ↔
      ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n) ∧ Nonempty (H ≃g cycleGraph n) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨n, hn, hodd, ⟨eG⟩, ⟨eH⟩⟩ ↦ ?_⟩
  · obtain ⟨hGreg, hHreg⟩ := isRegularOfDegree_two_of_iso_boxProd_tensorProd hG hH e
    obtain ⟨p, hp, ⟨eG⟩⟩ :=
      connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mp ⟨hG, hGreg⟩
    obtain ⟨q, hq, ⟨eH⟩⟩ :=
      connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mp ⟨hH, hHreg⟩
    have heC : Nonempty (cycleGraph p □ cycleGraph q ≃g (cycleGraph p).tensorProd (cycleGraph q)) :=
      ⟨((isoBoxProdCongr eG.symm eH.symm).trans e).trans (Iso.tensorProdCongr eG eH)⟩
    have heC_swap :
        Nonempty (cycleGraph q □ cycleGraph p ≃g (cycleGraph q).tensorProd (cycleGraph p)) :=
      ⟨((SimpleGraph.boxProdComm (cycleGraph p) (cycleGraph q)).symm.trans heC.some).trans
        Iso.tensorProdComm⟩
    rcases Nat.even_or_odd p with hpe | hpo <;> rcases Nat.even_or_odd q with hqe | hqo
    · exact absurd heC (not_iso_boxProd_tensorProd_of_even_even hp hq hpe hqe)
    · exact absurd heC (not_iso_boxProd_tensorProd_of_even_odd hp hq hpe hqo)
    · exact absurd heC_swap (not_iso_boxProd_tensorProd_of_even_odd hq hp hqe hpo)
    · rcases lt_trichotomy p q with hpq | rfl | hqp
      · exact absurd heC (not_iso_boxProd_tensorProd_of_odd_odd_lt hp hpo hqo hpq)
      · exact ⟨p, hp, hpo, ⟨eG⟩, ⟨eH⟩⟩
      · exact absurd heC_swap (not_iso_boxProd_tensorProd_of_odd_odd_lt hq hqo hpo hqp)
  · exact ⟨((isoBoxProdCongr eG eH).trans (oddCycleBoxTensorIso hn hodd)).trans
      (Iso.tensorProdCongr eG.symm eH.symm)⟩

/-- Equivalent `SimpleGraph.IsOddCycle` formulation of `nonempty_iso_boxProd_tensorProd_iff`:
for connected finite simple graphs on vertex types of order at least `2`, `G □ H ≃g G.tensorProd H`
holds if and only if both `G` and `H` are odd cycles of equal vertex cardinality. -/
theorem nonempty_iso_boxProd_tensorProd_iff_isOddCycle {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    Nonempty (G □ H ≃g G.tensorProd H) ↔
      G.IsOddCycle ∧ H.IsOddCycle ∧ Nat.card V = Nat.card W := by
  rw [nonempty_iso_boxProd_tensorProd_iff hG hH]
  refine ⟨fun ⟨n, hn, hodd, ⟨eG⟩, ⟨eH⟩⟩ ↦ ?_, fun ⟨⟨p, hp, hpo, ⟨eG⟩⟩, ⟨q, hq, hqo, ⟨eH⟩⟩, hc⟩ ↦ ?_⟩
  · refine ⟨⟨n, hn, hodd, ⟨eG⟩⟩, ⟨n, hn, hodd, ⟨eH⟩⟩, ?_⟩
    rw [Nat.card_congr eG.toEquiv, Nat.card_congr eH.toEquiv]
  · have hpq : p = q := by
      have hpV : Nat.card V = p := by simpa [Nat.card_fin] using Nat.card_congr eG.toEquiv
      have hqW : Nat.card W = q := by simpa [Nat.card_fin] using Nat.card_congr eH.toEquiv
      omega
    subst hpq
    exact ⟨p, hp, hpo, ⟨eG⟩, ⟨eH⟩⟩

private lemma exists_adj_of_connected_of_nontrivial {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) : ∃ u v : V, G.Adj u v := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact ⟨u, w, hadj⟩

/-- Unrestricted characterization of `G □ H ≃g G.tensorProd H` for all connected finite simple
graphs (including single-vertex graphs `K₁`): isomorphism holds if and only if both `V` and `W`
are singletons (`G ≃g K₁` and `H ≃g K₁`) or `G` and `H` are odd cycles of the same length
`n ≥ 3`. -/
theorem nonempty_iso_boxProd_tensorProd_iff_unrestricted {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    Nonempty (G □ H ≃g G.tensorProd H) ↔
      (Subsingleton V ∧ Subsingleton W) ∨
        ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n) ∧ Nonempty (H ≃g cycleGraph n) := by
  rcases subsingleton_or_nontrivial V with hV | hV <;>
    rcases subsingleton_or_nontrivial W with hW | hW
  · refine ⟨fun _ ↦ Or.inl ⟨hV, hW⟩, fun _ ↦ ⟨?_⟩⟩
    exact
      { toEquiv := Equiv.refl (V × W)
        map_rel_iff' := fun {x y} ↦ by simp [Subsingleton.elim x y] }
  · refine ⟨fun ⟨e⟩ ↦ ?_, ?_⟩
    · exfalso
      obtain ⟨w₁, w₂, hw⟩ := exists_adj_of_connected_of_nontrivial hH
      obtain ⟨v₀⟩ := hG.nonempty
      have hadj : (G □ H).Adj (v₀, w₁) (v₀, w₂) := SimpleGraph.boxProd_adj_right.mpr hw
      have hten := e.map_rel_iff.mpr hadj
      rw [SimpleGraph.tensorProd_adj] at hten
      exact G.loopless.irrefl _ (Subsingleton.elim (e (v₀, w₁)).1 (e (v₀, w₂)).1 ▸ hten.1)
    · rintro (⟨_, hW'⟩ | ⟨n, hn, _, ⟨eG⟩, -⟩)
      · exact absurd hW' (not_subsingleton W)
      · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
        exact absurd eG.symm.toEquiv.injective.nontrivial (not_nontrivial_iff_subsingleton.mpr hV)
  · refine ⟨fun ⟨e⟩ ↦ ?_, ?_⟩
    · exfalso
      obtain ⟨u₁, u₂, hu⟩ := exists_adj_of_connected_of_nontrivial hG
      obtain ⟨w₀⟩ := hH.nonempty
      have hadj : (G □ H).Adj (u₁, w₀) (u₂, w₀) := SimpleGraph.boxProd_adj_left.mpr hu
      have hten := e.map_rel_iff.mpr hadj
      rw [SimpleGraph.tensorProd_adj] at hten
      exact H.loopless.irrefl _ (Subsingleton.elim (e (u₁, w₀)).2 (e (u₂, w₀)).2 ▸ hten.2)
    · rintro (⟨hV', _⟩ | ⟨n, hn, _, -, ⟨eH⟩⟩)
      · exact absurd hV' (not_subsingleton V)
      · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
        exact absurd eH.symm.toEquiv.injective.nontrivial (not_nontrivial_iff_subsingleton.mpr hW)
  · rw [nonempty_iso_boxProd_tensorProd_iff hG hH]
    refine ⟨Or.inr, ?_⟩
    rintro (⟨hV', _⟩ | hcyc)
    · exact absurd hV' (not_subsingleton V)
    · exact hcyc

/-- Boundary counterexample witnessing the `K₁` omission in the unqualified product-isomorphism
statement: `⊤ : SimpleGraph (Fin 1)` is finite and connected, and `K₁ □ K₁ ≃g K₁.tensorProd K₁`
holds even though `K₁` is not an odd cycle. -/
theorem iso_boxProd_tensorProd_fin_one :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      Nonempty ((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 1)) ≃g
        (⊤ : SimpleGraph (Fin 1)).tensorProd (⊤ : SimpleGraph (Fin 1))) ∧
      ¬ (⊤ : SimpleGraph (Fin 1)).IsOddCycle := by
  refine ⟨SimpleGraph.connected_top, ?_, fun hodd ↦ ?_⟩
  · exact (nonempty_iso_boxProd_tensorProd_iff_unrestricted SimpleGraph.connected_top
      SimpleGraph.connected_top).mpr (Or.inl ⟨inferInstance, inferInstance⟩)
  · have h3 := hodd.card_odd_and_three_le.1
    rw [Fintype.card_fin] at h3
    omega

end CartKronCharacterization

/-! ### 4. Intended-Domain Non-Vacuity and Case-Separation Witnesses -/

section Witnesses

/-- Concrete intended-domain witness evaluating `oddCycleBoxTensorIso` on `C₅` and simultaneously
verifying all cases of the Cartesian–Kronecker characterization (`C₅ □ C₅ ≃g C₅ ⊗ C₅`,
non-isomorphism for `C₄ □ C₄`, `C₄ □ C₅`, and `C₅ □ C₇`, and the singleton `K₁` boundary). -/
theorem cycleGraph_five_boxProd_tensorProd_witness :
    (cycleGraph 5).Connected ∧
      oddCycleBoxTensorIso (n := 5) (by decide) (by decide) (1, 2) = (3, 1) ∧
      (oddCycleBoxTensorIso (n := 5) (by decide) (by decide)).symm (3, 1) = (1, 2) ∧
      Nonempty (cycleGraph 5 □ cycleGraph 5 ≃g (cycleGraph 5).tensorProd (cycleGraph 5)) ∧
      ¬ Nonempty (cycleGraph 4 □ cycleGraph 4 ≃g (cycleGraph 4).tensorProd (cycleGraph 4)) ∧
      ¬ Nonempty (cycleGraph 4 □ cycleGraph 5 ≃g (cycleGraph 4).tensorProd (cycleGraph 5)) ∧
      ¬ Nonempty (cycleGraph 5 □ cycleGraph 7 ≃g (cycleGraph 5).tensorProd (cycleGraph 7)) ∧
      Nonempty ((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 1)) ≃g
        (⊤ : SimpleGraph (Fin 1)).tensorProd (⊤ : SimpleGraph (Fin 1))) := by
  refine ⟨connected_cycleGraph_add_one, by decide, by decide,
    ⟨oddCycleBoxTensorIso (by decide) (by decide)⟩, ?_, ?_, ?_, iso_boxProd_tensorProd_fin_one.2.1⟩
  · exact not_iso_boxProd_tensorProd_of_even_even (by decide) (by decide) (by decide) (by decide)
  · exact not_iso_boxProd_tensorProd_of_even_odd (by decide) (by decide) (by decide) (by decide)
  · exact not_iso_boxProd_tensorProd_of_odd_odd_lt (by decide) (by decide) (by decide) (by decide)

end Witnesses

end Papers.arxiv_2508_04137
