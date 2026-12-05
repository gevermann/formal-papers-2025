module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.Defs
public import Papers.arxiv_2509_11322.FormulaBuilder
public import Papers.arxiv_2509_11322.SavagePartition
public import Papers.arxiv_2509_11322.ForestPartition
public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Output Planar Circuit and Formula Lower Bounds (`Theorem multiop`, `Theorem multiop-for`)

This module formalizes Section 4.1 of the paper (`multi-op.tex:1-125`, `intro.tex:117-127`):

* `Claim disjpaths` (`multi-op.tex:15-25`): in any arithmetic circuit computing a totally regular
  linear transformation `M x`, for any `k` input-variable leaf sets `L_{j_1}, ..., L_{j_k}` and
  any `k` output gates `O_{i_1}, ..., O_{i_k}`, there exist `k` vertex-disjoint directed paths
  pairing `L_{j_t}` with `O_{i_{π(t)}}` for some permutation `π : Equiv.Perm (Fin k)`.
* `Theorem multiop` (`multi-op.tex:8-31`, `intro.tex:117-119`): `C_p(M x) = Ω(n^{4/3})` for every
  totally regular matrix `M ∈ F^{n × n}`.
* `Theorem multiop-for` (`multi-op.tex:110-121`, `intro.tex:124-127`): `L(M x) = Ω(n² / log n)`
  for every totally regular matrix `M ∈ F^{n × n}`.

## Main definitions

* `ArithCircuit.circuitDigraph`: the underlying directed graph on `Fin Φ.size` whose arcs point
  from each wire source `u ∈ Φ.inEdges v` to `v`.

## Main results

* `multi_output_separator_ge`: any directed vertex separator between `k` input-variable leaf sets
  and `k` outputs of a circuit computing `M x` (`M` totally regular) has size at least `k`.
* `multi_output_vertex_disjoint_paths`: `Claim disjpaths` (`multi-op.tex:15-25`), proved via
  directed Menger's theorem (`exists_vertexDisjoint_iff_forall_isSeparator`).
* `exists_multi_formula_linearTransform`: every linear transformation `M x` is computable by a
  fan-in-2 multi-output formula (and hence planar circuit).
* `multi_output_planar_circuit_lower_bound`: `Theorem multiop` (`multi-op.tex:8-10`).
* `multi_output_formula_lower_bound`: `Theorem multiop-for` (`multi-op.tex:110-112`).
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Matrix Finset

section MultiOutput

variable {F : Type*} [Field F]

/-- The underlying directed graph of an arithmetic circuit `Φ` on `Fin Φ.size`, with directed arcs
`u → v` whenever `u ∈ Φ.inEdges v`. -/
@[expose]
def ArithCircuit.circuitDigraph {R ι : Type*} (Φ : ArithCircuit R ι) : Digraph (Fin Φ.size) where
  Adj u v := u ∈ Φ.inEdges v

/-! ### 1. Gradient-at-Zero Linear Algebra and `Claim disjpaths` -/

private noncomputable def grad0 {n : ℕ} (p : MvPolynomial (Fin n) F) : Fin n → F :=
  fun j => (MvPolynomial.pderiv j p).eval 0

private lemma grad0_zero {n : ℕ} : grad0 (0 : MvPolynomial (Fin n) F) = 0 := by
  ext j; simp [grad0]

private lemma grad0_C {n : ℕ} (c : F) : grad0 (C c : MvPolynomial (Fin n) F) = 0 := by
  ext j; simp [grad0]

private lemma grad0_X {n : ℕ} (i : Fin n) :
    grad0 (X i : MvPolynomial (Fin n) F) = Pi.single i 1 := by
  ext j
  simp only [grad0, pderiv_X, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma grad0_add {n : ℕ} (p q : MvPolynomial (Fin n) F) :
    grad0 (p + q) = grad0 p + grad0 q := by
  ext j; simp [grad0]

private lemma grad0_C_mul {n : ℕ} (c : F) (p : MvPolynomial (Fin n) F) :
    grad0 (C c * p) = c • grad0 p := by
  ext j; simp [grad0]

private lemma grad0_mul {n : ℕ} (p q : MvPolynomial (Fin n) F) :
    grad0 (p * q) = (q.eval 0) • grad0 p + (p.eval 0) • grad0 q := by
  ext j
  simp only [grad0, pderiv_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma grad0_linearForm {n : ℕ} (v : Fin n → F) :
    grad0 (linearForm v) = v := by
  ext j; simp [grad0, pderiv_linearForm]

private lemma grad0_sum_mem_span {ι' : Type*} {n m : ℕ} (c : Fin m → Fin n)
    (W : Submodule F (Fin m → F)) (s : Finset ι') (g : ι' → MvPolynomial (Fin n) F)
    (hg : ∀ a ∈ s, (fun t => grad0 (g a) (c t)) ∈ W) :
    (fun t => grad0 (∑ a ∈ s, g a) (c t)) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : (fun t => grad0 (0 : MvPolynomial (Fin n) F) (c t)) = 0 := by
      ext t; simp [grad0_zero]
    rw [h0]; exact W.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : (fun t => grad0 (g a + ∑ b ∈ s, g b) (c t)) =
        (fun t => grad0 (g a) (c t)) + (fun t => grad0 (∑ b ∈ s, g b) (c t)) := by
      ext t; simp [grad0_add]
    rw [h1]
    exact W.add_mem (hg a (Finset.mem_insert_self _ _))
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma grad0_prod_mem_span {ι' : Type*} {n m : ℕ} (c : Fin m → Fin n)
    (W : Submodule F (Fin m → F)) (s : Finset ι') (g : ι' → MvPolynomial (Fin n) F)
    (hg : ∀ a ∈ s, (fun t => grad0 (g a) (c t)) ∈ W) :
    (fun t => grad0 (∏ a ∈ s, g a) (c t)) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : MvPolynomial (Fin n) F) = C 1 := (map_one C).symm
    rw [Finset.prod_empty, h1]
    have h0 : (fun t => grad0 (C (1 : F) : MvPolynomial (Fin n) F) (c t)) = 0 := by
      ext t; rw [grad0_C]; rfl
    rw [h0]; exact W.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (fun t => grad0 (g a * ∏ b ∈ s, g b) (c t)) =
        ((∏ b ∈ s, g b).eval 0) • (fun t => grad0 (g a) (c t)) +
        ((g a).eval 0) • (fun t => grad0 (∏ b ∈ s, g b) (c t)) := by
      ext t; simp [grad0_mul]
    rw [h1]
    exact W.add_mem
      (W.smul_mem _ (hg a (Finset.mem_insert_self _ _)))
      (W.smul_mem _ (ih fun b hb => hg b (Finset.mem_insert_of_mem hb)))

private lemma rank_eq_of_det_ne_zero {m : ℕ} {N : Matrix (Fin m) (Fin m) F} (hdet : N.det ≠ 0) :
    N.rank = m := by
  have hunit : IsUnit N.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hunit
  have hsurj : LinearMap.range N.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨N⁻¹.mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [Matrix.rank, hsurj, finrank_top, Module.finrank_fin_fun]

private lemma rank_le_card_of_rows_mem_span {m : ℕ} {ι' : Type*}
    (N : Matrix (Fin m) (Fin m) F) (S : Finset ι') (v : ι' → (Fin m → F))
    (hrows : ∀ i : Fin m, N i ∈ Submodule.span F (v '' (S : Set ι'))) :
    N.rank ≤ S.card := by
  classical
  have hsub : LinearMap.range Nᵀ.mulVecLin ≤ Submodule.span F (v '' (S : Set ι')) := by
    rintro _ ⟨x, rfl⟩
    have heq : Nᵀ.mulVecLin x = ∑ i : Fin m, x i • N i := by
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrows i)
  have himg : (v '' (S : Set ι')) = ((S.image v : Finset (Fin m → F)) : Set (Fin m → F)) := by
    ext x; simp
  calc N.rank = Nᵀ.rank := (Matrix.rank_transpose N).symm
    _ = Module.finrank F (LinearMap.range Nᵀ.mulVecLin) := rfl
    _ ≤ Module.finrank F (Submodule.span F (v '' (S : Set ι'))) := Submodule.finrank_mono hsub
    _ = Module.finrank F (Submodule.span F ((S.image v : Finset (Fin m → F)) : Set (Fin m → F))) :=
        by rw [himg]
    _ ≤ (S.image v).card := by
        simpa [Set.ncard_coe_finset] using
          finrank_span_le_card (R := F) (s := ((S.image v : Finset (Fin m → F)) : Set (Fin m → F)))
    _ ≤ S.card := Finset.card_image_le

/-- If `M` is totally regular, then the output gates of any circuit computing `M x` are
pairwise distinct. -/
lemma out_injective_of_isTotallyRegular {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hTR : IsTotallyRegular M) (Φ : ArithCircuit F (Fin n)) (out : Fin n → Fin Φ.size)
    (hout : ∀ i : Fin n, Φ.gatePoly (out i) = linearTransform M i) :
    Function.Injective out := by
  intro i j hij
  by_contra hne
  have hrow : M i = M j := by
    have hpoly : linearForm (M i) = linearForm (M j) := (hout i).symm.trans (hij ▸ hout j)
    ext k
    have := congrArg (fun p => p.coeff (Finsupp.single k 1)) hpoly
    simpa [coeff_linearForm] using this
  let r : Fin 2 ↪ Fin n :=
    ⟨fun t => if t = 0 then i else j, fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hr0 : r 0 = i := rfl
  have hr1 : r 1 = j := rfl
  have hdet0 : (M.submatrix r r).det = 0 := by
    apply Matrix.det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1)
    ext t
    simp only [Matrix.submatrix_apply, hr0, hr1]
    exact congrFun hrow (r t)
  exact hTR 2 r r r.injective r.injective hdet0

/-- In an acyclic circuit digraph, every vertex on a directed path ending at `v` has index
`≤ v.val`. -/
private lemma dipath_le_end {R ι : Type*} (Φ : ArithCircuit R ι) {a b : Fin Φ.size}
    {p : List (Fin Φ.size)} (hp : Φ.circuitDigraph.IsDipath a b p) :
    ∀ x ∈ p, x.val ≤ b.val := by
  have hchain : p.IsChain (fun u v : Fin Φ.size => u.val < v.val) :=
    hp.2.2.2.imp fun _ _ h => Fin.lt_def.mp (Φ.acyclic _ _ h)
  have haux : ∀ (l : List (Fin Φ.size)) (b' : Fin Φ.size),
      l.getLast? = some b' → l.IsChain (fun u v : Fin Φ.size => u.val < v.val) →
      ∀ x ∈ l, x.val ≤ b'.val := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons y rest ih =>
      intro b' hlast hc x hx
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        simp only [List.mem_singleton] at hx
        subst hlast; subst hx; exact le_rfl
      | cons z tl =>
        rw [List.isChain_cons_cons] at hc
        have hlast' : (z :: tl).getLast? = some b' := by simpa using hlast
        have hz_le : z.val ≤ b'.val := ih b' hlast' hc.2 z List.mem_cons_self
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact (le_of_lt hc.1).trans hz_le
        · exact ih b' hlast' hc.2 x hmem
  exact haux p b hp.2.2.1 hchain

/-- Extending a directed path in `Φ.circuitDigraph` by one arc `u → v` preserves `IsDipath`. -/
private lemma isDipath_append_singleton {R ι : Type*} (Φ : ArithCircuit R ι)
    {a u v : Fin Φ.size} {p : List (Fin Φ.size)}
    (hp : Φ.circuitDigraph.IsDipath a u p) (huv : u ∈ Φ.inEdges v) :
    Φ.circuitDigraph.IsDipath a v (p ++ [v]) := by
  have hlt : u.val < v.val := Fin.lt_def.mp (Φ.acyclic v u huv)
  have hv_not : v ∉ p := fun hv => by
    have := dipath_le_end Φ hp v hv; omega
  have hp_ne : p ≠ [] := by intro h; rw [h] at hp; simp [Digraph.IsDipath] at hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hp.1, List.nodup_singleton v, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]; intro h; subst h; exact hv_not hx⟩
  · rw [List.head?_append_of_ne_nil _ hp_ne]; exact hp.2.1
  · simp
  · have haux : ∀ (l : List (Fin Φ.size)), l.getLast? = some u →
        l.IsChain Φ.circuitDigraph.Adj → (l ++ [v]).IsChain Φ.circuitDigraph.Adj := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons x rest ih =>
        intro hl hc
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          simpa [ArithCircuit.circuitDigraph] using huv
        | cons y tl =>
          rw [List.isChain_cons_cons] at hc
          simp only [List.cons_append, List.isChain_cons_cons]
          exact ⟨hc.1, ih (by simpa using hl) hc.2⟩
    exact haux p hp.2.2.1 hp.2.2.2

/-- Core gradient-span lemma: if no directed path in `Φ` avoiding `Y` goes from any `c`-variable
leaf to gate `v`, then the `c`-restricted gradient of `Φ.gatePoly v` at `0` lies in the span of
the `c`-restricted gradients of gates in `Y`. -/
private lemma grad0_mem_span_of_no_dipath {n m : ℕ} (Φ : ArithCircuit F (Fin n))
    (c : Fin m → Fin n) (Y : Finset (Fin Φ.size)) :
    ∀ k (v : Fin Φ.size), v.val < k →
      (∀ (t : Fin m) (u : Fin Φ.size), Φ.gate u = .var (c t) →
        ∀ p, Φ.circuitDigraph.IsDipath u v p → ∃ y ∈ p, y ∈ Y) →
      (fun t => grad0 (Φ.gatePoly v) (c t)) ∈
        Submodule.span F ((fun y : Fin Φ.size => (fun t => grad0 (Φ.gatePoly y) (c t))) ''
          (Y : Set (Fin Φ.size))) := by
  classical
  let W : Submodule F (Fin m → F) :=
    Submodule.span F ((fun y : Fin Φ.size => (fun t => grad0 (Φ.gatePoly y) (c t))) ''
      (Y : Set (Fin Φ.size)))
  intro k
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv hsep
    by_cases hvY : v ∈ Y
    · exact Submodule.subset_span ⟨v, hvY, rfl⟩
    · cases hgv : Φ.gate v with
      | const a =>
        rw [Φ.gatePoly_const hgv]
        have h0 : (fun t => grad0 (C a : MvPolynomial (Fin n) F) (c t)) = 0 := by
          ext t; simp [grad0_C]
        rw [h0]; exact W.zero_mem
      | var x =>
        rw [Φ.gatePoly_var hgv]
        have hzero : (fun t => grad0 (X x : MvPolynomial (Fin n) F) (c t)) = 0 := by
          ext t
          have hne : c t ≠ x := by
            intro heq
            have h1 : Φ.circuitDigraph.IsDipath v v [v] := by
              refine ⟨List.nodup_singleton v, rfl, rfl, List.isChain_singleton v⟩
            obtain ⟨y, hy, hyY⟩ := hsep t v (heq.symm ▸ hgv) [v] h1
            rw [List.mem_singleton.mp hy] at hyY
            exact hvY hyY
          simp [grad0_X, hne]
        rw [hzero]
        exact W.zero_mem
      | add =>
        rw [Φ.gatePoly_add hgv]
        apply grad0_sum_mem_span c W (Φ.inEdges v) (fun u => C (Φ.wireWeight u v) * Φ.gatePoly u)
        intro u hu
        have hu_lt : u.val < k := by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega
        have hu_sep : ∀ (t : Fin m) (a : Fin Φ.size), Φ.gate a = .var (c t) →
            ∀ p, Φ.circuitDigraph.IsDipath a u p → ∃ y ∈ p, y ∈ Y := by
          intro t a ha p hp
          obtain ⟨y, hy, hyY⟩ := hsep t a ha (p ++ [v]) (isDipath_append_singleton Φ hp hu)
          rcases List.mem_append.mp hy with h1 | h2
          · exact ⟨y, h1, hyY⟩
          · rw [List.mem_singleton.mp h2] at hyY; exact absurd hyY hvY
        have h1 : (fun t => grad0 (C (Φ.wireWeight u v) * Φ.gatePoly u) (c t)) =
            Φ.wireWeight u v • (fun t => grad0 (Φ.gatePoly u) (c t)) := by
          ext t; simp [grad0_C_mul]
        rw [h1]
        exact W.smul_mem _ (ih u hu_lt hu_sep)
      | mul =>
        rw [Φ.gatePoly_mul hgv]
        apply grad0_prod_mem_span c W (Φ.inEdges v) (fun u => C (Φ.wireWeight u v) * Φ.gatePoly u)
        intro u hu
        have hu_lt : u.val < k := by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega
        have hu_sep : ∀ (t : Fin m) (a : Fin Φ.size), Φ.gate a = .var (c t) →
            ∀ p, Φ.circuitDigraph.IsDipath a u p → ∃ y ∈ p, y ∈ Y := by
          intro t a ha p hp
          obtain ⟨y, hy, hyY⟩ := hsep t a ha (p ++ [v]) (isDipath_append_singleton Φ hp hu)
          rcases List.mem_append.mp hy with h1 | h2
          · exact ⟨y, h1, hyY⟩
          · rw [List.mem_singleton.mp h2] at hyY; exact absurd hyY hvY
        have h1 : (fun t => grad0 (C (Φ.wireWeight u v) * Φ.gatePoly u) (c t)) =
            Φ.wireWeight u v • (fun t => grad0 (Φ.gatePoly u) (c t)) := by
          ext t; simp [grad0_C_mul]
        rw [h1]
        exact W.smul_mem _ (ih u hu_lt hu_sep)

/-- Any directed vertex separator between `k` input-variable leaf sets and `k` outputs of a
circuit computing `M x` (`M` totally regular) has cardinality at least `k`. -/
theorem multi_output_separator_ge {n k : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hTR : IsTotallyRegular M) (Φ : ArithCircuit F (Fin n)) (out : Fin n → Fin Φ.size)
    (hout : ∀ i : Fin n, Φ.gatePoly (out i) = linearTransform M i)
    (row col : Fin k ↪ Fin n) (Y : Finset (Fin Φ.size))
    (hsep : Φ.circuitDigraph.IsSeparator
      {u : Fin Φ.size | ∃ t : Fin k, Φ.gate u = .var (col t)}
      {v : Fin Φ.size | ∃ t : Fin k, v = out (row t)}
      (Y : Set (Fin Φ.size))) :
    k ≤ Y.card := by
  let N : Matrix (Fin k) (Fin k) F := M.submatrix row col
  have hN_rank : N.rank = k := rank_eq_of_det_ne_zero (hTR k row col row.injective col.injective)
  have hrows : ∀ i : Fin k, N i ∈
      Submodule.span F ((fun y : Fin Φ.size => (fun t => grad0 (Φ.gatePoly y) (col t))) ''
        (Y : Set (Fin Φ.size))) := by
    intro i
    have hgi : (fun t => grad0 (Φ.gatePoly (out (row i))) (col t)) = N i := by
      ext t
      rw [hout (row i), linearTransform_apply, grad0_linearForm]
      rfl
    rw [← hgi]
    apply grad0_mem_span_of_no_dipath Φ col Y Φ.size (out (row i)) (out (row i)).isLt
    intro t u hu p hp
    obtain ⟨y, hy, hyY⟩ := hsep ⟨t, hu⟩ ⟨i, rfl⟩ p hp
    exact ⟨y, hy, hyY⟩
  rw [← hN_rank]
  exact rank_le_card_of_rows_mem_span N Y _ hrows

/-- **`Claim disjpaths` (`multi-op.tex:15-25`)**: in any arithmetic circuit `Φ` computing a
totally regular linear transformation `M x`, for any `k` distinct output indices
`row : Fin k ↪ Fin n` and any `k` distinct variable indices `col : Fin k ↪ Fin n`, there exist a
permutation `π : Equiv.Perm (Fin k)` and `k` pairwise vertex-disjoint directed paths
`P : Fin k → List (Fin Φ.size)` such that each `P t` starts at an input leaf labelled by variable
`col t` and ends at output gate `out (row (π t))`. -/
theorem multi_output_vertex_disjoint_paths {n k : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hTR : IsTotallyRegular M) (Φ : ArithCircuit F (Fin n)) (out : Fin n → Fin Φ.size)
    (hout : ∀ i : Fin n, Φ.gatePoly (out i) = linearTransform M i)
    (row col : Fin k ↪ Fin n) :
    ∃ (π : Equiv.Perm (Fin k)) (P : Fin k → List (Fin Φ.size)),
      (∀ t : Fin k, ∃ u : Fin Φ.size, Φ.gate u = .var (col t) ∧
        Φ.circuitDigraph.IsDipath u (out (row (π t))) (P t)) ∧
      Pairwise fun i j => (P i).Disjoint (P j) := by
  classical
  -- Augmented digraph with `k` super-source vertices `.inl t` connected to leaves of `col t`.
  let G : Digraph (Fin k ⊕ Fin Φ.size) :=
    { Adj := fun x y =>
        match x, y with
        | .inl t, .inr u => Φ.gate u = .var (col t)
        | .inr u, .inr v => u ∈ Φ.inEdges v
        | _, _ => False }
  let A : Set (Fin k ⊕ Fin Φ.size) := {x | ∃ t : Fin k, x = .inl t}
  let B : Set (Fin k ⊕ Fin Φ.size) := {x | ∃ t : Fin k, x = .inr (out (row t))}
  have hcut : ∀ Y : Finset (Fin k ⊕ Fin Φ.size), G.IsSeparator A B ↑Y → k ≤ Y.card := by
    intro Y hsep
    let Ysrc : Finset (Fin k) := Finset.univ.filter fun t => Sum.inl t ∈ Y
    let Ygate : Finset (Fin Φ.size) := Finset.univ.filter fun v => Sum.inr v ∈ Y
    have hcardY : Ysrc.card + Ygate.card = Y.card := by
      have hdisj : Disjoint (Ysrc.image Sum.inl) (Ygate.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        cases h
      have hunion : Ysrc.image Sum.inl ∪ Ygate.image Sum.inr = Y := by
        ext x
        cases x with
        | inl t => simp [Ysrc]
        | inr v => simp [Ygate]
      rw [← hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    let rem : Finset (Fin k) := Finset.univ \ Ysrc
    let m : ℕ := rem.card
    have hm_add : m + Ysrc.card = k := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Ysrc)
      simpa [m, rem] using h1
    let eRem : Fin m ≃ {t : Fin k // t ∈ rem} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe rem)).symm
    let col' : Fin m ↪ Fin n :=
      ⟨fun i => col (eRem i).val, fun a b hab =>
        eRem.injective (Subtype.ext (col.injective hab))⟩
    let row' : Fin m ↪ Fin n :=
      ⟨fun i => row ⟨i.val, by omega⟩, fun a b hab =>
        Fin.ext (by simpa using congrArg Fin.val (row.injective hab))⟩
    have hm_le : m ≤ Ygate.card := by
      apply multi_output_separator_ge hTR Φ out hout row' col' Ygate
      intro u hu v hv p hp
      obtain ⟨i, hi⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      let t0 : Fin k := (eRem i).val
      have ht0_not : Sum.inl t0 ∉ Y := by
        have hmem := (eRem i).property
        simp only [rem, Ysrc, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
          true_and] at hmem
        exact hmem
      let q : List (Fin k ⊕ Fin Φ.size) := Sum.inl t0 :: p.map Sum.inr
      have hq_dp : G.IsDipath (Sum.inl t0) (Sum.inr (out (row' j))) q := by
        have hp_ne : p ≠ [] := by intro h; rw [h] at hp; simp [Digraph.IsDipath] at hp
        refine ⟨?_, rfl, ?_, ?_⟩
        · rw [List.nodup_cons]
          exact ⟨(fun h => by obtain ⟨_, _, h'⟩ := List.mem_map.mp h; cases h'),
            hp.1.map Sum.inr_injective⟩
        · rw [List.getLast?_cons_of_ne_nil (by simpa using hp_ne), List.getLast?_map, hp.2.2.1]
          rfl
        · cases p with
          | nil => exact absurd rfl hp_ne
          | cons a rest =>
            have ha_eq : a = u := Option.some.inj (by simpa using hp.2.1)
            subst ha_eq
            dsimp only [q]
            simp only [List.map_cons, List.isChain_cons_cons]
            refine ⟨hi, ?_⟩
            have hchain : (a :: rest).IsChain Φ.circuitDigraph.Adj := hp.2.2.2
            clear hp hp_ne hi
            induction rest generalizing a with
            | nil => simp
            | cons b rs ih =>
              rw [List.isChain_cons_cons] at hchain
              simp only [List.map_cons, List.isChain_cons_cons]
              exact ⟨hchain.1, ih b hchain.2⟩
      obtain ⟨z, hz, hzY⟩ := hsep ⟨t0, rfl⟩ ⟨⟨j.val, by omega⟩, rfl⟩ q hq_dp
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact absurd hzY ht0_not
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
        exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzY⟩⟩
    omega
  obtain ⟨Q, hQ_dp, hQ_disj⟩ :=
    (Cslib.Algorithms.Lean.MaxFlow.exists_vertexDisjoint_iff_forall_isSeparator G A B k).mpr hcut
  -- Extract the unique starting source `srcIdx i` and ending output `tgtIdx i` of each path `Q i`.
  have hQ_src : ∀ i : Fin k, ∃ t : Fin k, (Q i).head? = some (Sum.inl t) := fun i => by
    obtain ⟨a, ⟨t, rfl⟩, _, _, hdp⟩ := hQ_dp i
    exact ⟨t, hdp.2.1⟩
  have hQ_tgt : ∀ i : Fin k, ∃ s : Fin k, (Q i).getLast? = some (Sum.inr (out (row s))) :=
    fun i => by
      obtain ⟨_, _, b, ⟨s, rfl⟩, hdp⟩ := hQ_dp i
      exact ⟨s, hdp.2.2.1⟩
  choose σ hσ using hQ_src
  choose τ hτ using hQ_tgt
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have hi : Sum.inl (σ i) ∈ Q i := List.mem_of_head? (hσ i)
    have hj : Sum.inl (σ i) ∈ Q j := hij ▸ List.mem_of_head? (hσ j)
    exact (hQ_disj hne) hi hj
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have hi : Sum.inr (out (row (τ i))) ∈ Q i := List.mem_of_getLast? (hτ i)
    have hj : Sum.inr (out (row (τ i))) ∈ Q j := hij ▸ List.mem_of_getLast? (hτ j)
    exact (hQ_disj hne) hi hj
  let eσ : Equiv.Perm (Fin k) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  let eτ : Equiv.Perm (Fin k) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  let π : Equiv.Perm (Fin k) := eσ.symm.trans eτ
  -- Strip the initial `.inl` vertex from each `Q i` to obtain a dipath in `Φ.circuitDigraph`.
  have hstrip : ∀ i : Fin k, ∃ p : List (Fin Φ.size),
      (Q i).tail = p.map Sum.inr ∧
      ∃ u : Fin Φ.size, Φ.gate u = .var (col (σ i)) ∧
        Φ.circuitDigraph.IsDipath u (out (row (τ i))) p := by
    intro i
    obtain ⟨a, ⟨t, rfl⟩, b, ⟨s, rfl⟩, hdp⟩ := hQ_dp i
    have ht : t = σ i := Sum.inl.inj (Option.some.inj (hdp.2.1.symm.trans (hσ i)))
    have hs : s = τ i := by
      have h1 : out (row s) = out (row (τ i)) :=
        Sum.inr.inj (Option.some.inj (hdp.2.2.1.symm.trans (hτ i)))
      exact row.injective (out_injective_of_isTotallyRegular hTR Φ out hout h1)
    subst ht; subst hs
    cases hq : Q i with
    | nil => rw [hq] at hdp; simp [Digraph.IsDipath] at hdp
    | cons x rest =>
      have hx : x = Sum.inl (σ i) := Option.some.inj (by simpa [hq] using hdp.2.1)
      subst hx
      cases rest with
      | nil =>
        have hlast := hdp.2.2.1
        rw [hq] at hlast
        simp at hlast
      | cons y tl =>
        rw [hq] at hdp
        have hc := hdp.2.2.2
        rw [List.isChain_cons_cons] at hc
        cases y with
        | inl _ => exact hc.1.elim
        | inr u =>
          -- Every vertex in `Sum.inr u :: tl` must be `Sum.inr _` by `G.Adj`.
          have hall : ∀ (l : List (Fin k ⊕ Fin Φ.size)) (w : Fin Φ.size),
              (Sum.inr w :: l).IsChain G.Adj →
              ∃ p : List (Fin Φ.size), Sum.inr w :: l = p.map Sum.inr ∧
                p.head? = some w ∧ p.IsChain Φ.circuitDigraph.Adj := by
            intro l
            induction l with
            | nil =>
              intro w _
              exact ⟨[w], rfl, rfl, List.isChain_singleton w⟩
            | cons z zs ih =>
              intro w hcz
              rw [List.isChain_cons_cons] at hcz
              cases z with
              | inl _ => exact hcz.1.elim
              | inr w' =>
                obtain ⟨p', hp', hph, hpc⟩ := ih w' hcz.2
                refine ⟨w :: p', by simp [hp'], rfl, ?_⟩
                cases p' with
                | nil => simp at hph
                | cons w1 ptl =>
                  have hw1 : w1 = w' := Option.some.inj (by simpa using hph)
                  subst hw1
                  rw [List.isChain_cons_cons]
                  exact ⟨hcz.1, hpc⟩
          obtain ⟨p, hp_map, hp_head, hp_chain⟩ := hall tl u hc.2
          refine ⟨p, by simp [hp_map], u, hc.1, ?_, hp_head, ?_, hp_chain⟩
          · have hnd : (Sum.inr u :: tl).Nodup := (List.nodup_cons.mp hdp.1).2
            rw [hp_map] at hnd
            exact List.Nodup.of_map Sum.inr hnd
          · have hlast : (Sum.inr u :: tl).getLast? = some (Sum.inr (out (row (τ i)))) := by
              simpa using hdp.2.2.1
            rw [hp_map, List.getLast?_map] at hlast
            cases hpl : p.getLast? with
            | none => rw [hpl] at hlast; cases hlast
            | some w =>
              rw [hpl] at hlast
              simp only [Option.map_some, Option.some.injEq, Sum.inr.injEq] at hlast
              rw [hlast]
  choose P0 hP0_tail hP0_dp using hstrip
  refine ⟨π, fun t => P0 (eσ.symm t), ?_, ?_⟩
  · intro t
    have hσ_eq : σ (eσ.symm t) = t := eσ.apply_symm_apply t
    have hτ_eq : τ (eσ.symm t) = π t := rfl
    simpa [hσ_eq, hτ_eq] using hP0_dp (eσ.symm t)
  · intro t1 t2 hne x hx1 hx2
    have hne' : eσ.symm t1 ≠ eσ.symm t2 := fun h => hne (eσ.symm.injective h)
    have hm1 : Sum.inr x ∈ Q (eσ.symm t1) :=
      List.mem_of_mem_tail (hP0_tail (eσ.symm t1) ▸ List.mem_map_of_mem hx1)
    have hm2 : Sum.inr x ∈ Q (eσ.symm t2) :=
      List.mem_of_mem_tail (hP0_tail (eσ.symm t2) ▸ List.mem_map_of_mem hx2)
    exact (hQ_disj hne') hm1 hm2

/-! ### 2. Unconditional Multi-Output Formula Realization for Linear Transformations -/

/-- Disjoint concatenation of a list of fan-in-2 arithmetic formulas into a single multi-output
fan-in-2 arithmetic formula. -/
theorem exists_multi_formula_of_exprs {ι : Type*} {k : ℕ} (es : Fin k → ArithExpr F ι) :
    ∃ Φ : ArithCircuit F ι,
      Φ.size = (∑ i : Fin k, (es i).size) + 1 ∧
      Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.ComputesTuple (fun i => (es i).eval) := by
  classical
  have haux : ∀ m : ℕ, ∀ fs : Fin m → ArithExpr F ι,
      ∃ Φ : ArithCircuit F ι,
        Φ.size = (∑ i : Fin m, (fs i).size) + 1 ∧
        Φ.IsFanInTwo ∧
        (∀ u v₁ v₂ : Fin Φ.size, u ∈ Φ.inEdges v₁ → u ∈ Φ.inEdges v₂ → v₁ = v₂) ∧
        Φ.ComputesTuple (fun i => (fs i).eval) := by
    intro m
    induction m with
    | zero =>
      intro fs
      let Φ : ArithCircuit F ι :=
        { size := 1
          gate := fun _ => .const 0
          inEdges := fun _ => ∅
          wireWeight := fun _ _ => 1
          acyclic := fun _ _ h => (Finset.notMem_empty _ h).elim
          input_inEdges_empty := fun _ _ => rfl }
      exact ⟨Φ, by simp [Φ], (Φ.isFanInTwo_iff).mpr fun _ => by simp [Φ],
        fun _ _ _ h => (Finset.notMem_empty _ h).elim,
        (Φ.computesTuple_iff _).mpr ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    | succ m ih =>
      intro fs
      obtain ⟨Φ₁, hsz1, hfi1, hout1, hcomp1⟩ := ih (fun i => fs i.castSucc)
      obtain ⟨out1, hout1_ev⟩ := (Φ₁.computesTuple_iff _).mp hcomp1
      obtain ⟨Φ₂, hsz2, hfi2, hout2, _, hev2, _⟩ := (fs (Fin.last m)).exists_formula
      let s1 := Φ₁.size; let s2 := Φ₂.size; let sz := s1 + s2
      let lift1 (u : Fin s1) : Fin sz := ⟨u.val, by omega⟩
      let lift2 (u : Fin s2) : Fin sz := ⟨s1 + u.val, by omega⟩
      let Φ : ArithCircuit F ι :=
        { size := sz
          gate := fun v =>
            if h1 : v.val < s1 then Φ₁.gate ⟨v.val, h1⟩
            else Φ₂.gate ⟨v.val - s1, by omega⟩
          inEdges := fun v =>
            if h1 : v.val < s1 then (Φ₁.inEdges ⟨v.val, h1⟩).image lift1
            else (Φ₂.inEdges ⟨v.val - s1, by omega⟩).image lift2
          wireWeight := fun u v =>
            if h1 : v.val < s1 then
              if hu : u.val < s1 then Φ₁.wireWeight ⟨u.val, hu⟩ ⟨v.val, h1⟩ else 1
            else
              if hu : s1 ≤ u.val then
                Φ₂.wireWeight ⟨u.val - s1, by omega⟩ ⟨v.val - s1, by omega⟩
              else 1
          acyclic := fun v u hu => by
            split_ifs at hu with h1
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
              exact Fin.lt_def.mpr (by dsimp [lift1]; exact Fin.lt_def.mp (Φ₁.acyclic _ _ ha))
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
              have := Fin.lt_def.mp (Φ₂.acyclic _ _ ha); dsimp at this
              exact Fin.lt_def.mpr (by dsimp [lift2]; omega)
          input_inEdges_empty := fun v hv => by
            split_ifs at hv ⊢ with h1
            · rw [Φ₁.input_inEdges_empty ⟨v.val, h1⟩ hv, Finset.image_empty]
            · rw [Φ₂.input_inEdges_empty ⟨v.val - s1, by omega⟩ hv, Finset.image_empty] }
      have hlift1_inj : Function.Injective lift1 := fun a b h =>
        Fin.ext (by simpa [lift1] using congrArg Fin.val h)
      have hlift2_inj : Function.Injective lift2 := fun a b h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [lift2] at this; omega)
      have hpoly1 : ∀ t (u : Fin s1), u.val < t → Φ.gatePoly (lift1 u) = Φ₁.gatePoly u := by
        intro t; induction t with
        | zero => intro u hu; omega
        | succ t ih1 =>
          intro u hu
          cases hgu : Φ₁.gate u with
          | var x =>
            rw [Φ₁.gatePoly_var hgu]
            exact Φ.gatePoly_var (by dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu)
          | const c =>
            rw [Φ₁.gatePoly_const hgu]
            exact Φ.gatePoly_const (by dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu)
          | add =>
            have hg : Φ.gate (lift1 u) = .add := by
              dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu
            have hin : Φ.inEdges (lift1 u) = (Φ₁.inEdges u).image lift1 := by
              dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]
            rw [Φ.gatePoly_add hg, Φ₁.gatePoly_add hgu, hin,
              Finset.sum_image (fun _ _ _ _ h => hlift1_inj h)]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hlt : a.val < t := by have := Fin.lt_def.mp (Φ₁.acyclic u a ha); omega
            have hw : Φ.wireWeight (lift1 a) (lift1 u) = Φ₁.wireWeight a u := by
              dsimp [Φ, lift1]; rw [dite_eq_left u.isLt, ite_eq_left a.isLt]
            rw [hw, ih1 a hlt]
          | mul =>
            have hg : Φ.gate (lift1 u) = .mul := by
              dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu
            have hin : Φ.inEdges (lift1 u) = (Φ₁.inEdges u).image lift1 := by
              dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]
            rw [Φ.gatePoly_mul hg, Φ₁.gatePoly_mul hgu, hin,
              Finset.prod_image (fun _ _ _ _ h => hlift1_inj h)]
            refine Finset.prod_congr rfl fun a ha => ?_
            have hlt : a.val < t := by have := Fin.lt_def.mp (Φ₁.acyclic u a ha); omega
            have hw : Φ.wireWeight (lift1 a) (lift1 u) = Φ₁.wireWeight a u := by
              dsimp [Φ, lift1]; rw [dite_eq_left u.isLt, ite_eq_left a.isLt]
            rw [hw, ih1 a hlt]
      have hpoly2 : ∀ t (u : Fin s2), u.val < t → Φ.gatePoly (lift2 u) = Φ₂.gatePoly u := by
        intro t; induction t with
        | zero => intro u hu; omega
        | succ t ih2 =>
          intro u hu
          have hmk : (⟨(lift2 u).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = u :=
            Fin.ext (by dsimp [lift2]; omega)
          cases hgu : Φ₂.gate u with
          | var x =>
            rw [Φ₂.gatePoly_var hgu]
            exact Φ.gatePoly_var (by
              dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega), hmk]; exact hgu)
          | const c =>
            rw [Φ₂.gatePoly_const hgu]
            exact Φ.gatePoly_const (by
              dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega), hmk]; exact hgu)
          | add =>
            have hg : Φ.gate (lift2 u) = .add := by
              dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega), hmk]; exact hgu
            have hin : Φ.inEdges (lift2 u) = (Φ₂.inEdges u).image lift2 := by
              dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega), hmk]
            rw [Φ.gatePoly_add hg, Φ₂.gatePoly_add hgu, hin,
              Finset.sum_image (fun _ _ _ _ h => hlift2_inj h)]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hlt : a.val < t := by have := Fin.lt_def.mp (Φ₂.acyclic u a ha); omega
            have hmka : (⟨(lift2 a).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = a :=
              Fin.ext (by dsimp [lift2]; omega)
            have hw : Φ.wireWeight (lift2 a) (lift2 u) = Φ₂.wireWeight a u := by
              dsimp [Φ]
              rw [dite_eq_right (by dsimp [lift2]; omega),
                dite_eq_left (by dsimp [lift2]; omega), hmk, hmka]
            rw [hw, ih2 a hlt]
          | mul =>
            have hg : Φ.gate (lift2 u) = .mul := by
              dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega), hmk]; exact hgu
            have hin : Φ.inEdges (lift2 u) = (Φ₂.inEdges u).image lift2 := by
              dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega), hmk]
            rw [Φ.gatePoly_mul hg, Φ₂.gatePoly_mul hgu, hin,
              Finset.prod_image (fun _ _ _ _ h => hlift2_inj h)]
            refine Finset.prod_congr rfl fun a ha => ?_
            have hlt : a.val < t := by have := Fin.lt_def.mp (Φ₂.acyclic u a ha); omega
            have hmka : (⟨(lift2 a).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = a :=
              Fin.ext (by dsimp [lift2]; omega)
            have hw : Φ.wireWeight (lift2 a) (lift2 u) = Φ₂.wireWeight a u := by
              dsimp [Φ]
              rw [dite_eq_right (by dsimp [lift2]; omega),
                dite_eq_left (by dsimp [lift2]; omega), hmk, hmka]
            rw [hw, ih2 a hlt]
      have hsz : Φ.size = (∑ i : Fin (m + 1), (fs i).size) + 1 := by
        rw [Fin.sum_univ_castSucc]
        dsimp [Φ, sz, s1, s2]; omega
      have hfi : Φ.IsFanInTwo := (Φ.isFanInTwo_iff).mpr fun v => by
        dsimp only [Φ]
        split_ifs with h1
        · exact Finset.card_image_le.trans ((Φ₁.isFanInTwo_iff).mp hfi1 _)
        · exact Finset.card_image_le.trans ((Φ₂.isFanInTwo_iff).mp hfi2 _)
      have hout : ∀ u v₁ v₂ : Fin Φ.size, u ∈ Φ.inEdges v₁ → u ∈ Φ.inEdges v₂ → v₁ = v₂ := by
        intro u v₁ v₂ h1 h2
        dsimp only [Φ] at h1 h2
        split_ifs at h1 with a1 <;> split_ifs at h2 with a2
        · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
          have hxeq : x1 = x2 := hlift1_inj (he1.trans he2.symm)
          subst hxeq
          exact Fin.ext (by simpa using congrArg Fin.val (hout1 x1 _ _ hx1 hx2))
        · obtain ⟨x1, _, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨x2, _, he2⟩ := Finset.mem_image.mp h2
          have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1, lift2] at this; omega
        · obtain ⟨x1, _, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨x2, _, he2⟩ := Finset.mem_image.mp h2
          have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1, lift2] at this; omega
        · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
          have hxeq : x1 = x2 := hlift2_inj (he1.trans he2.symm)
          subst hxeq
          have hv := congrArg Fin.val (hout2 x1 _ _ hx1 hx2)
          apply Fin.ext; dsimp at hv; omega
      have hpos2 := (fs (Fin.last m)).size_pos
      let out : Fin (m + 1) → Fin Φ.size :=
        Fin.lastCases (lift2 ⟨Φ₂.size - 1, by omega⟩) (fun i => lift1 (out1 i))
      refine ⟨Φ, hsz, hfi, hout, (Φ.computesTuple_iff _).mpr ⟨out, fun i => ?_⟩⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [out, Fin.lastCases_last]
        exact (hpoly2 s2 _ (by omega)).trans hev2
      · simp only [out, Fin.lastCases_castSucc]
        exact (hpoly1 s1 _ (out1 j).isLt).trans (hout1_ev j)
  obtain ⟨Φ, hsz, hfi, hout, hcomp⟩ := haux k es
  exact ⟨Φ, hsz, hfi, isFormula_of_outdeg_le_one Φ hout, hcomp⟩

/-- Every linear transformation `M x` is computable by a fan-in-2 multi-output formula (and hence
by a fan-in-2 multi-output planar circuit) of size `O(n²)`. -/
theorem exists_multi_formula_linearTransform {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    ∃ Φ : ArithCircuit F (Fin n),
      Φ.size ≤ n * (2 * n + 1) + 1 ∧
      Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.IsPlanar ∧ Φ.ComputesTuple (linearTransform M) := by
  classical
  let rowExpr (i : Fin n) : ArithExpr F (Fin n) :=
    ArithExpr.sumList ((Finset.univ : Finset (Fin n)).toList.map fun j => (M i j, .var j))
  have hrow_eval : ∀ i : Fin n, (rowExpr i).eval = linearTransform M i := fun i => by
    dsimp only [rowExpr]
    rw [linearTransform_apply, linearForm_eq_sum, ArithExpr.eval_sumList, List.map_map]
    simp [Function.comp_def, Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe]
  have hrow_sz : ∀ i : Fin n, (rowExpr i).size = 2 * n + 1 := fun i => by
    dsimp only [rowExpr]
    rw [ArithExpr.size_sumList, List.map_map]
    have hconst : ((Finset.univ : Finset (Fin n)).toList.map
        ((fun p : F × ArithExpr F (Fin n) => p.2.size + 1) ∘ fun j => (M i j, .var j))) =
        List.replicate (Finset.univ : Finset (Fin n)).toList.length 2 := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [hconst, List.sum_replicate, smul_eq_mul, Finset.length_toList, Finset.card_univ,
      Fintype.card_fin]
    ring
  obtain ⟨Φ, hsz, hfi, hF, hcomp⟩ := exists_multi_formula_of_exprs rowExpr
  have hsz_le : Φ.size ≤ n * (2 * n + 1) + 1 := by
    rw [hsz]
    simp [hrow_sz]
  have hcomp' : Φ.ComputesTuple (linearTransform M) := by
    obtain ⟨out, hout⟩ := (Φ.computesTuple_iff _).mp hcomp
    exact (Φ.computesTuple_iff _).mpr ⟨out, fun i => (hout i).trans (hrow_eval i)⟩
  have hP : Φ.IsPlanar := Φ.isPlanar_iff.mpr (isPlanarGraph_of_isAcyclic _ (Φ.isFormula_iff.mp hF))
  exact ⟨Φ, hsz_le, hfi, hF, hP, hcomp'⟩

/-! ### 3. Core Pigeonhole-Partition Reduction for Multi-Output Lower Bounds -/

/-- Shared partition-and-`disjpaths` deduction used by both `Theorem multiop` (`savage_partition`)
and `Theorem multiop-for` (`forest_partition`): given any partition `(part, sep)` of `Fin Φ.size`
into `p` parts where `p * (part i).card ≤ Φ.size`, `2 * (part i).card < n`, `(sep i).card < n / 4`,
and no undirected edge joins `part i \ sep i` to `V \ (part i ∪ sep i)`, we have
`|V' ∩ part i| ≤ 2 * |sep i|`. -/
private lemma outputs_in_part_le_two_mul_sep {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hTR : IsTotallyRegular M) (Φ : ArithCircuit F (Fin n)) (out : Fin n → Fin Φ.size)
    (hout : ∀ i : Fin n, Φ.gatePoly (out i) = linearTransform M i)
    (P S : Finset (Fin Φ.size))
    (hP_small : 2 * P.card < n) (hS_small : 4 * S.card < n)
    (hno_edge : ∀ a ∈ P \ S, ∀ b ∈ Finset.univ \ (P ∪ S), ¬ Φ.underlyingGraph.Adj a b) :
    ((Finset.univ.image out) ∩ P).card ≤ 2 * S.card := by
  classical
  have hout_inj := out_injective_of_isTotallyRegular hTR Φ out hout
  let V' : Finset (Fin Φ.size) := Finset.univ.image out
  let Aset : Finset (Fin Φ.size) := (V' ∩ P) \ S
  let usedVars : Finset (Fin n) := Finset.univ.filter fun j =>
    ∃ v ∈ P ∪ S, Φ.gate v = .var j
  have hused_le : usedVars.card ≤ (P ∪ S).card := by
    let getVar (v : Fin Φ.size) : Option (Fin n) :=
      match Φ.gate v with | .var j => some j | _ => none
    have hsub : usedVars.image some ⊆ (P ∪ S).image getVar := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, hgv⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨v, hv, by simp [getVar, hgv]⟩
    calc usedVars.card = (usedVars.image some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ ((P ∪ S).image getVar).card := Finset.card_le_card hsub
      _ ≤ (P ∪ S).card := Finset.card_image_le
  have hPS_le : (P ∪ S).card ≤ P.card + S.card := Finset.card_union_le P S
  let freeVars : Finset (Fin n) := Finset.univ \ usedVars
  have hfree_ge : S.card < freeVars.card := by
    have h1 : freeVars.card + usedVars.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedVars)
    have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  let k : ℕ := min Aset.card freeVars.card
  let eA : Fin Aset.card ≃ {v : Fin Φ.size // v ∈ Aset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Aset)).symm
  let eF : Fin freeVars.card ≃ {j : Fin n // j ∈ freeVars} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe freeVars)).symm
  have hA_out : ∀ v ∈ Aset, ∃ r : Fin n, out r = v := fun v hv => by
    have hvV' : v ∈ V' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
    exact Finset.mem_image.mp hvV' |>.imp fun r hr => hr.2
  let rowFun : Fin k → Fin n := fun t =>
    (hA_out (eA ⟨t.val, lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)⟩).val
      (eA ⟨t.val, lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)⟩).property).choose
  have hrow_spec : ∀ t : Fin k, out (rowFun t) =
      (eA ⟨t.val, lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)⟩).val := fun t =>
    (hA_out (eA ⟨t.val, lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)⟩).val
      (eA ⟨t.val, lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)⟩).property).choose_spec
  let row : Fin k ↪ Fin n :=
    ⟨rowFun, fun a b hab => by
      have h1 : out (rowFun a) = out (rowFun b) := congrArg out hab
      rw [hrow_spec a, hrow_spec b] at h1
      have h2 := congrArg Fin.val (eA.injective (Subtype.ext h1))
      exact Fin.ext h2⟩
  let col : Fin k ↪ Fin n :=
    ⟨fun t => (eF ⟨t.val, lt_of_lt_of_le t.isLt (Nat.min_le_right _ _)⟩).val, fun a b hab => by
      have h2 := congrArg Fin.val (eF.injective (Subtype.ext hab))
      exact Fin.ext h2⟩
  have hsep_S : Φ.circuitDigraph.IsSeparator
      {u : Fin Φ.size | ∃ t : Fin k, Φ.gate u = .var (col t)}
      {v : Fin Φ.size | ∃ t : Fin k, v = out (row t)}
      (S : Set (Fin Φ.size)) := by
    apply Digraph.isSeparator_of_forall_adj (fun u => u ∉ P ∪ S)
    · intro u v huv hu hvS hvPS
      rcases Finset.mem_union.mp hvPS with hvP | hvS'
      · exact hno_edge v (Finset.mem_sdiff.mpr ⟨hvP, hvS⟩)
          u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
          (Φ.underlyingGraph_adj_iff.mpr (Or.inr huv))
      · exact hvS hvS'
    · intro u hu _
      obtain ⟨t, ht⟩ := hu
      intro huPS
      have hfree_mem := (eF ⟨t.val, lt_of_lt_of_le t.isLt (Nat.min_le_right _ _)⟩).property
      have hnot_used : col t ∉ usedVars := (Finset.mem_sdiff.mp hfree_mem).2
      exact hnot_used (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huPS, ht⟩)
    · intro v hv _
      obtain ⟨t, rfl⟩ := hv
      have hmem : out (row t) ∈ Aset := by
        rw [show row t = rowFun t from rfl, hrow_spec t]
        exact (eA _).property
      have hvP : out (row t) ∈ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmem).1).2
      exact fun h => h (Finset.mem_union_left _ hvP)
  have hk_le : k ≤ S.card := multi_output_separator_ge hTR Φ out hout row col S hsep_S
  have hA_le : Aset.card ≤ S.card := by dsimp [k] at hk_le; omega
  have hcard_sdiff : (V' ∩ P).card ≤ Aset.card + S.card := by
    have hsub : V' ∩ P ⊆ Aset ∪ S := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change (V' ∩ P).card ≤ 2 * S.card
  omega

/-- Pigeonhole over a disjoint partition of `Fin s` into `p` parts: some part has
`p * (part i).card ≤ s`. -/
private lemma exists_part_card_le_div {s p : ℕ} (hp : 1 ≤ p) (part : Fin p → Finset (Fin s))
    (hdisj : ∀ i j : Fin p, i ≠ j → Disjoint (part i) (part j))
    (hcov : Finset.univ.biUnion part = Finset.univ) :
    ∃ i : Fin p, p * (part i).card ≤ s := by
  classical
  have hsum : ∑ i : Fin p, (part i).card = s := by
    have h1 := Finset.card_biUnion (s := (Finset.univ : Finset (Fin p))) (t := part)
      (fun i _ j _ hij => hdisj i j hij)
    rw [hcov, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  by_contra hall
  push Not at hall
  have hgt : p * s < p * (∑ i : Fin p, (part i).card) := by
    calc p * s = ∑ _i : Fin p, s := by simp
      _ < ∑ i : Fin p, p * (part i).card :=
          Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i _ => hall i)
      _ = p * ∑ i : Fin p, (part i).card := (Finset.mul_sum _ _ _).symm
  rw [hsum] at hgt
  exact lt_irrefl _ hgt

/-! ### 4. `Theorem multiop` (`Ω(n^{4/3})`) and `Theorem multiop-for` (`Ω(n² / log n)`) -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith

/-- **`Theorem multiop` (`multi-op.tex:8-31`, `intro.tex:117-119`)**: for every field `F`, there
exists a universal constant `c > 0` such that for every `n` and every totally regular `n × n`
matrix `M` over `F`, `c * n^{4/3} ≤ C_p(M x)`. -/
theorem multi_output_planar_circuit_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F), IsTotallyRegular M →
      c * (n : ℝ) ^ (4 / 3 : ℝ) ≤ (multiPlanarCircuitSize (linearTransform M) : ℝ) := by
  classical
  refine ⟨1 / 100000, by positivity, fun n M hTR => ?_⟩
  let Sset : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.ComputesTuple (linearTransform M)}
  have hne : Sset.Nonempty := by
    obtain ⟨Φ, _, hfi, _, hP, hcomp⟩ := exists_multi_formula_linearTransform M
    exact ⟨Φ.size, Φ, rfl, hfi, hP, hcomp⟩
  obtain ⟨Φ, hsz, _, hP, hcomp⟩ := Nat.sInf_mem hne
  have hEq : multiPlanarCircuitSize (linearTransform M) = Φ.size := hsz.symm
  rw [hEq]
  obtain ⟨out, hout⟩ := (Φ.computesTuple_iff _).mp hcomp
  have hout_inj := out_injective_of_isTotallyRegular hTR Φ out hout
  have hs_ge_n : n ≤ Φ.size := by
    have h1 := Fintype.card_le_of_injective out hout_inj
    simpa using h1
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsR_pos : (0 : ℝ) < (Φ.size : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn_pos hs_ge_n)
    by_cases hn256 : n < 256
    · have hn_le : (n : ℝ) ≤ 256 := by exact_mod_cast hn256.le
      have hrpow_le : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by norm_num)
      have hsq : (n : ℝ) ^ (2 : ℝ) ≤ 256 ^ 2 := by
        rw [Real.rpow_two]; nlinarith
      have h1 : (1 : ℝ) ≤ (Φ.size : ℝ) := by exact_mod_cast (show 1 ≤ Φ.size by omega)
      calc (1 / 100000 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)
          ≤ (1 / 100000 : ℝ) * 256 ^ 2 := by nlinarith
        _ ≤ 1 := by norm_num
        _ ≤ (Φ.size : ℝ) := h1
    · push Not at hn256
      by_cases hbig : n * n / 4 ≤ Φ.size
      · have hrpow_le : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by norm_num)
        rw [Real.rpow_two] at hrpow_le
        have hbigR : ((n : ℝ) ^ 2 - 4) / 4 ≤ (Φ.size : ℝ) := by
          have : n * n ≤ 4 * Φ.size + 3 := by omega
          have hR : (n : ℝ) * (n : ℝ) ≤ 4 * (Φ.size : ℝ) + 3 := by exact_mod_cast this
          nlinarith
        have hn_ge : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
        nlinarith
      · push Not at hbig
        let p : ℕ := 2 * Φ.size / n + 1
        have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
        have hp_le_n : p ≤ n := by
          have hdiv : 2 * Φ.size / n < n := by
            rw [Nat.div_lt_iff_lt_mul hn_pos]
            have : 4 * Φ.size < n * n := by omega
            omega
          dsimp [p]; omega
        let V' : Finset (Fin Φ.size) := Finset.univ.image out
        have hV'_card : V'.card = n := by
          rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ, Fintype.card_fin]
        obtain ⟨part, sep, hdisj, hcov, hbal, hseps⟩ :=
          savage_partition Φ.underlyingGraph (Φ.isPlanar_iff.mp hP) V' p hp1
            (by rw [hV'_card]; exact hp_le_n)
        obtain ⟨i, hi_card⟩ := exists_part_card_le_div hp1 part hdisj hcov
        have hP_small : 2 * (part i).card < n := by
          have hp_gt : 2 * Φ.size < p * n := by
            have := Nat.lt_mul_div_succ (2 * Φ.size) hn_pos
            dsimp [p]; linarith
          nlinarith
        have hsep_bound := (hseps i).1
        by_cases hS_big : n ≤ 4 * (sep i).card
        · have hS_bigR : (n : ℝ) ≤ 4 * ((sep i).card : ℝ) := by exact_mod_cast hS_big
          have hsqrt : (n : ℝ) ≤ 240 * Real.sqrt (Φ.size : ℝ) := by linarith
          have hsq : (n : ℝ) ^ 2 ≤ 240 ^ 2 * (Φ.size : ℝ) := by
            have h1 : (n : ℝ) ^ 2 ≤ (240 * Real.sqrt (Φ.size : ℝ)) ^ 2 := by nlinarith
            rw [mul_pow, Real.sq_sqrt hsR_pos.le] at h1
            exact h1
          have hrpow_le : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by norm_num)
          rw [Real.rpow_two] at hrpow_le
          nlinarith
        · push Not at hS_big
          have hout_le := outputs_in_part_le_two_mul_sep hTR Φ out hout (part i) (sep i)
            hP_small hS_big (hseps i).2
          have hbal_lo := (hbal i).1
          rw [hV'_card] at hbal_lo
          have hout_leR : ((V' ∩ part i).card : ℝ) ≤ 2 * ((sep i).card : ℝ) := by
            exact_mod_cast hout_le
          have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn_le_sep : (n : ℝ) ≤ 480 * (p : ℝ) * Real.sqrt (Φ.size : ℝ) := by
            have h1 : (n : ℝ) / (4 * (p : ℝ)) ≤ 120 * Real.sqrt (Φ.size : ℝ) := by linarith
            rw [div_le_iff₀ (by positivity)] at h1
            linarith
          have hp_le_3s : (p : ℝ) * (n : ℝ) ≤ 3 * (Φ.size : ℝ) := by
            have hnat : p * n ≤ 3 * Φ.size := by
              have hdiv : (2 * Φ.size / n) * n ≤ 2 * Φ.size := Nat.div_mul_le_self _ _
              dsimp [p]; nlinarith
            exact_mod_cast hnat
          have hn2_le : (n : ℝ) ^ 2 ≤ 1440 * (Φ.size : ℝ) * Real.sqrt (Φ.size : ℝ) := by
            have hmul : (n : ℝ) * (n : ℝ) ≤
                (480 * (p : ℝ) * Real.sqrt (Φ.size : ℝ)) * (n : ℝ) := by nlinarith
            have hsqrt_nn : 0 ≤ Real.sqrt (Φ.size : ℝ) := Real.sqrt_nonneg _
            calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
              _ ≤ 480 * ((p : ℝ) * (n : ℝ)) * Real.sqrt (Φ.size : ℝ) := by linarith
              _ ≤ 480 * (3 * (Φ.size : ℝ)) * Real.sqrt (Φ.size : ℝ) := by nlinarith
              _ = 1440 * (Φ.size : ℝ) * Real.sqrt (Φ.size : ℝ) := by ring
          have hn4_le : (n : ℝ) ^ 4 ≤ (1440 : ℝ) ^ 2 * (Φ.size : ℝ) ^ 3 := by
            have h1 : ((n : ℝ) ^ 2) ^ 2 ≤
                (1440 * (Φ.size : ℝ) * Real.sqrt (Φ.size : ℝ)) ^ 2 := by nlinarith
            have h2 : (1440 * (Φ.size : ℝ) * Real.sqrt (Φ.size : ℝ)) ^ 2 =
                (1440 : ℝ) ^ 2 * (Φ.size : ℝ) ^ 3 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hsR_pos.le]; ring
            linarith
          have hc3 : ((1 / 100000 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 ≤ (Φ.size : ℝ) ^ 3 := by
            rw [mul_pow]
            have hrp : ((n : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
              norm_num
            rw [hrp]
            have hconst : (1 / 100000 : ℝ) ^ 3 * (1440 : ℝ) ^ 2 ≤ 1 := by norm_num
            calc (1 / 100000 : ℝ) ^ 3 * (n : ℝ) ^ 4
                ≤ (1 / 100000 : ℝ) ^ 3 * ((1440 : ℝ) ^ 2 * (Φ.size : ℝ) ^ 3) := by gcongr
              _ = ((1 / 100000 : ℝ) ^ 3 * (1440 : ℝ) ^ 2) * (Φ.size : ℝ) ^ 3 := by ring
              _ ≤ 1 * (Φ.size : ℝ) ^ 3 := by gcongr
              _ = (Φ.size : ℝ) ^ 3 := one_mul _
          by_contra hlt
          push Not at hlt
          have hlt3 : (Φ.size : ℝ) ^ 3 <
              ((1 / 100000 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 :=
            pow_lt_pow_left₀ hlt hsR_pos.le (by norm_num)
          linarith

/-- Helper: `4 * (32 * Nat.log 2 n + 48) < n` for all `n ≥ 4096`. -/
private lemma four_mul_forest_sep_lt {n : ℕ} (hn : 4096 ≤ n) :
    4 * (32 * Nat.log 2 n + 48) < n := by
  have hlog : 12 ≤ Nat.log 2 n := by
    have : 2 ^ 12 ≤ n := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hpow : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have haux : ∀ k : ℕ, 12 ≤ k → 4 * (32 * k + 48) < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]; omega
  exact lt_of_lt_of_le (haux _ hlog) hpow

/-- **`Theorem multiop-for` (`multi-op.tex:110-121`, `intro.tex:124-127`)**: for every field `F`,
there exists a universal constant `c > 0` such that for every `n` and every totally regular
`n × n` matrix `M` over `F`, `c * n² / log n ≤ L(M x)`. -/
theorem multi_output_formula_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F), IsTotallyRegular M →
      c * (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ (multiFormulaSize (linearTransform M) : ℝ) := by
  classical
  refine ⟨1 / (4096 ^ 2 : ℝ), by positivity, fun n M hTR => ?_⟩
  let Sset : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.ComputesTuple (linearTransform M)}
  have hne : Sset.Nonempty := by
    obtain ⟨Φ, _, hfi, hF, _, hcomp⟩ := exists_multi_formula_linearTransform M
    exact ⟨Φ.size, Φ, rfl, hfi, hF, hcomp⟩
  obtain ⟨Φ, hsz, _, hF, hcomp⟩ := Nat.sInf_mem hne
  have hEq : multiFormulaSize (linearTransform M) = Φ.size := hsz.symm
  rw [hEq]
  obtain ⟨out, hout⟩ := (Φ.computesTuple_iff _).mp hcomp
  have hout_inj := out_injective_of_isTotallyRegular hTR Φ out hout
  have hs_ge_n : n ≤ Φ.size := by
    have h1 := Fintype.card_le_of_injective out hout_inj
    simpa using h1
  by_cases hn2 : n < 2
  · have hlog0 : Real.log (n : ℝ) = 0 := by
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    rw [hlog0, div_zero]
    exact Nat.cast_nonneg _
  · push Not at hn2
    have hn_pos : 0 < n := by omega
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    by_cases hn4096 : n < 4096
    · have hn_le : (n : ℝ) ≤ 4096 := by exact_mod_cast hn4096.le
      have h1 : (2 : ℝ) ≤ (Φ.size : ℝ) := by exact_mod_cast (show 2 ≤ Φ.size by omega)
      rw [div_le_iff₀ hlog_pos]
      have hsq : (n : ℝ) ^ 2 ≤ 4096 ^ 2 := by nlinarith
      calc (1 / (4096 ^ 2 : ℝ)) * (n : ℝ) ^ 2
          ≤ (1 / (4096 ^ 2 : ℝ)) * (4096 ^ 2 : ℝ) := by gcongr
        _ = 1 := by norm_num
        _ = 2 * (1 / 2) := by norm_num
        _ ≤ (Φ.size : ℝ) * Real.log (n : ℝ) := by nlinarith
    · push Not at hn4096
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by
          have : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4096
          linarith
        have hlp : (2 : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
          have h := Real.log_le_log (by positivity) h4
          simpa [Real.log_pow] using h
        linarith
      by_cases hbig : n * n / 4 ≤ Φ.size
      · have hbigR : ((n : ℝ) ^ 2 - 4) / 4 ≤ (Φ.size : ℝ) := by
          have : n * n ≤ 4 * Φ.size + 3 := by omega
          have hR : (n : ℝ) * (n : ℝ) ≤ 4 * (Φ.size : ℝ) + 3 := by exact_mod_cast this
          nlinarith
        have hn_ge : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4096
        rw [div_le_iff₀ hlog_pos]
        nlinarith
      · push Not at hbig
        let p : ℕ := 2 * Φ.size / n + 1
        have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
        have hp_le_n : p ≤ n := by
          have hdiv : 2 * Φ.size / n < n := by
            rw [Nat.div_lt_iff_lt_mul hn_pos]
            have : 4 * Φ.size < n * n := by omega
            omega
          dsimp [p]; omega
        let V' : Finset (Fin Φ.size) := Finset.univ.image out
        have hV'_card : V'.card = n := by
          rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ, Fintype.card_fin]
        obtain ⟨part, sep, hdisj, hcov, hbal, hseps⟩ :=
          forest_partition Φ.underlyingGraph (Φ.isFormula_iff.mp hF) V' p hp1
            (by rw [hV'_card]; exact hp_le_n)
        obtain ⟨i, hi_card⟩ := exists_part_card_le_div hp1 part hdisj hcov
        have hP_small : 2 * (part i).card < n := by
          have hp_gt : 2 * Φ.size < p * n := by
            have := Nat.lt_mul_div_succ (2 * Φ.size) hn_pos
            dsimp [p]; linarith
          nlinarith
        have hsep_nat : (sep i).card ≤ 32 * Nat.log 2 n + 48 := by
          have := (hseps i).1
          rwa [hV'_card] at this
        have hS_small : 4 * (sep i).card < n :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 4 hsep_nat) (four_mul_forest_sep_lt hn4096)
        have hout_le := outputs_in_part_le_two_mul_sep hTR Φ out hout (part i) (sep i)
          hP_small hS_small (hseps i).2
        have hbal_lo := (hbal i).1
        rw [hV'_card] at hbal_lo
        have hnatlog_le : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
          have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hlog_pow : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            rw [← Real.log_pow]
            exact Real.log_le_log (by positivity) hpow
          nlinarith
        have hsep_leR : ((sep i).card : ℝ) ≤ 112 * Real.log (n : ℝ) := by
          have h1 : ((sep i).card : ℝ) ≤ 32 * ((Nat.log 2 n : ℕ) : ℝ) + 48 := by
            exact_mod_cast hsep_nat
          linarith
        have hout_leR : ((V' ∩ part i).card : ℝ) ≤ 2 * ((sep i).card : ℝ) := by
          exact_mod_cast hout_le
        have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_le : (n : ℝ) ≤ 672 * (p : ℝ) * Real.log (n : ℝ) := by
          have h1 : (n : ℝ) / (3 * (p : ℝ)) ≤ 224 * Real.log (n : ℝ) := by linarith
          rw [div_le_iff₀ (by positivity)] at h1
          linarith
        have hp_le_3s : (p : ℝ) * (n : ℝ) ≤ 3 * (Φ.size : ℝ) := by
          have hnat : p * n ≤ 3 * Φ.size := by
            have hdiv : (2 * Φ.size / n) * n ≤ 2 * Φ.size := Nat.div_mul_le_self _ _
            dsimp [p]; nlinarith
          exact_mod_cast hnat
        have hn2_le : (n : ℝ) ^ 2 ≤ 2016 * (Φ.size : ℝ) * Real.log (n : ℝ) := by
          calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
            _ ≤ (672 * (p : ℝ) * Real.log (n : ℝ)) * (n : ℝ) := by nlinarith
            _ = 672 * ((p : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by ring
            _ ≤ 672 * (3 * (Φ.size : ℝ)) * Real.log (n : ℝ) := by nlinarith
            _ = 2016 * (Φ.size : ℝ) * Real.log (n : ℝ) := by ring
        rw [div_le_iff₀ hlog_pos]
        have hconst : (1 / (4096 ^ 2 : ℝ)) * 2016 ≤ 1 := by norm_num
        nlinarith

end MultiOutput

end Papers.arxiv_2509_11322
