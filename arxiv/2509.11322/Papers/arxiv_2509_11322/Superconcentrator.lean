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

import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Totally Regular Matrices, Valiant–Strassen Weighting, and Finite-Field High-Rank Matrices

This module proves the algebraic and combinatorial matrix-existence theorems used across Sections 3
and 4 of the paper:

## Main results

* `exists_totallyRegular_cauchy`: explicit Cauchy totally regular `n × n` matrices over any
  infinite field `F` (`planar-circuit.tex:171-175`, built on `Matrix.isTotallyRegular_cauchy`).
* `exists_totallyRegular_weight_of_superconcentrator`: `Lemma lem:weight-fn`
  (`planar-circuit.tex:181-184`, Valiant–Strassen) — over any infinite field `F`, every
  `n`-superconcentrator admits edge weights whose transfer matrix is totally regular.
* `exists_approx_totallyRegular_finiteField`: `Theorem lem:approx-totally-regular`
  (`ro-planar-circuits.tex:51-53`) — for any prime `p ≥ 17`, `q = p²`, finite field `F` of
  cardinality `q`, and sufficiently large `n`, there exists an `n × n` matrix over `F` every
  `⌊n / 13⌋ × ⌊n / 13⌋` submatrix of which has rank at least `⌊n / 27⌋` (`Ω(n)`).
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Matrix Finset

/-! ### 1. Multivariate Polynomial Non-Vanishing Over Infinite Fields -/

section MvPolyNonVanishing

universe u

/-- Every nonzero multivariate polynomial in finitely many variables over an infinite integral
domain takes a nonzero value at some evaluation point. -/
theorem mvPolynomial_exists_eval_ne_zero {F : Type*} [CommRing F] [IsDomain F] [Infinite F]
    {σ : Type u} [Finite σ] {p : MvPolynomial σ F} (hp : p ≠ 0) :
    ∃ x : σ → F, MvPolynomial.eval x p ≠ 0 := by
  classical
  have hmain : ∀ m : ℕ, ∀ {τ : Type u} [Fintype τ] {q : MvPolynomial τ F},
      q ≠ 0 → Fintype.card τ = m → ∃ x : τ → F, MvPolynomial.eval x q ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro τ _ q hq hcard
      have : IsEmpty τ := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨IsEmpty.elim ‹IsEmpty τ›, ?_⟩
      intro h0
      apply hq
      ext d
      have hd0 : d = 0 := Finsupp.ext fun t => IsEmpty.elim ‹IsEmpty τ› t
      subst hd0
      have hev : MvPolynomial.eval (IsEmpty.elim ‹IsEmpty τ›) q = q.coeff 0 := by
        rw [MvPolynomial.eval_eq']
        by_cases h0s : (0 : τ →₀ ℕ) ∈ q.support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb0; exact absurd (Finsupp.ext fun t => IsEmpty.elim ‹IsEmpty τ› t) hb0
          · intro hnot; exact absurd h0s hnot
        · rw [MvPolynomial.notMem_support_iff.mp h0s]
          exact Finset.sum_eq_zero fun b hb =>
            absurd ((Finsupp.ext fun t => IsEmpty.elim ‹IsEmpty τ› t : b = 0) ▸ hb) h0s
      exact hev.symm.trans (by rw [h0]; simp)
    | succ m ih =>
      intro τ _ q hq hcard
      have hpos : 0 < Fintype.card τ := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      let e : τ ≃ Option {s : τ // s ≠ v} := (Equiv.optionSubtypeNe v).symm
      let q' : Polynomial (MvPolynomial {s : τ // s ≠ v} F) :=
        MvPolynomial.optionEquivLeft F {s : τ // s ≠ v} (MvPolynomial.rename e q)
      have hq'_ne : q' ≠ 0 := by
        intro hq0
        apply hq
        have h1 : MvPolynomial.rename e q = 0 :=
          (MvPolynomial.optionEquivLeft F {s : τ // s ≠ v}).injective (by simpa [q'] using hq0)
        exact (MvPolynomial.rename_injective e e.injective) (by simpa using h1)
      obtain ⟨d, hd⟩ : ∃ d : ℕ, q'.coeff d ≠ 0 := by
        by_contra h
        push Not at h
        apply hq'_ne
        exact AddMonoidAlgebra.ext (Finsupp.ext fun d => by
          simpa [Polynomial.coeff_zero] using h d)
      have hsub_card : Fintype.card {s : τ // s ≠ v} = m := by
        have := Fintype.card_congr e
        rw [hcard, Fintype.card_option] at this
        omega
      obtain ⟨y, hy⟩ := ih hd hsub_card
      let r : Polynomial F := q'.map (MvPolynomial.eval y)
      have hr_ne : r ≠ 0 := by
        intro hr0
        have hc := congrArg (fun poly : Polynomial F => poly.coeff d) hr0
        simp only [r, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hy hc
      obtain ⟨a, ha⟩ : ∃ a : F, r.eval a ≠ 0 := by
        obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset r.roots.toFinset
        refine ⟨a, fun h0 => ha ?_⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr h0)
      refine ⟨fun s => if hs : s = v then a else y ⟨s, hs⟩, ?_⟩
      have heval_opt : ∀ f : MvPolynomial (Option {s : τ // s ≠ v}) F,
          MvPolynomial.eval (Option.elim' a y) f =
            Polynomial.eval₂ (MvPolynomial.eval y) a
              (MvPolynomial.optionEquivLeft F {s : τ // s ≠ v} f) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp [MvPolynomial.optionEquivLeft_C]
        | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X f₁ z ih₁ =>
          rw [map_mul, map_mul, Polynomial.eval₂_mul, ih₁]
          congr 1
          cases z with
          | none => simp [MvPolynomial.optionEquivLeft_X_none]
          | some s => simp [MvPolynomial.optionEquivLeft_X_some]
      have heval :
          MvPolynomial.eval (fun s => if hs : s = v then a else y ⟨s, hs⟩) q = r.eval a := by
        have h1 : MvPolynomial.eval (fun s => if hs : s = v then a else y ⟨s, hs⟩) q =
            MvPolynomial.eval (Option.elim' a y) (MvPolynomial.rename e q) := by
          rw [MvPolynomial.eval_rename]
          refine congrArg (fun f => MvPolynomial.eval f q) (funext fun s => ?_)
          by_cases hs : s = v
          · subst hs
            simp only [Function.comp_apply, dite_true, e]
            have : (Equiv.optionSubtypeNe s).symm s = none :=
              (Equiv.optionSubtypeNe s).symm_apply_eq.mpr rfl
            rw [this]; rfl
          · simp only [Function.comp_apply, hs, ↓reduceDIte, e]
            have : (Equiv.optionSubtypeNe v).symm s = some ⟨s, hs⟩ :=
              (Equiv.optionSubtypeNe v).symm_apply_eq.mpr rfl
            rw [this]; rfl
        rw [h1, heval_opt, Polynomial.eval_map]
      rw [heval]
      exact ha
  let _ : Fintype σ := Fintype.ofFinite σ
  exact hmain (Fintype.card σ) hp rfl

end MvPolyNonVanishing

/-! ### 2. Explicit Cauchy Totally Regular Matrices Over Infinite Fields -/

section CauchyMatrices

/-- Explicit `n × n` Cauchy matrix over any infinite field `F` (`planar-circuit.tex:171-175`),
constructed via `Infinite.natEmbedding F` and `Matrix.cauchy`. -/
noncomputable def infiniteFieldCauchyMatrix (F : Type*) [Field F] [Infinite F] (n : ℕ) :
    Matrix (Fin n) (Fin n) F :=
  let emb := Infinite.natEmbedding F
  Matrix.cauchy (fun i : Fin n => emb i.val) (fun j : Fin n => emb (n + j.val))

/-- Over any infinite field `F`, `infiniteFieldCauchyMatrix F n` is totally regular
(`planar-circuit.tex:171-175`). -/
theorem isTotallyRegular_infiniteFieldCauchyMatrix (F : Type*) [Field F] [Infinite F] (n : ℕ) :
    IsTotallyRegular (infiniteFieldCauchyMatrix F n) := by
  let emb := Infinite.natEmbedding F
  have htr : (infiniteFieldCauchyMatrix F n).IsTotallyRegular :=
    Matrix.isTotallyRegular_cauchy
      (fun a b h => Fin.ext (emb.injective h))
      (fun a b h => Fin.ext (by have := emb.injective h; omega))
      (fun i j h => by have := emb.injective h; omega)
  intro k r c hr hc
  exact htr k r c hr hc

end CauchyMatrices

/-! ### 3. Lemma `lem:weight-fn` (`planar-circuit.tex:181-184`): Valiant–Strassen Weighting -/

section ValiantStrassen

/-- Helper: `MvPolynomial.eval w` commutes with `Superconcentrator.evalLinear` on the symbolic
edge-weight assignment `fun u v => X (u, v)`. -/
private lemma eval_evalLinear_symbolic {F : Type*} [CommRing F] {n : ℕ}
    (G : Superconcentrator n) (w : Fin G.numVerts × Fin G.numVerts → F)
    (v : Fin G.numVerts) (j : Fin n) :
    MvPolynomial.eval w (G.evalLinear (fun a b => MvPolynomial.X (a, b)) v j) =
      G.evalLinear (fun a b => w (a, b)) v j := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hin : ∃ i : Fin n, G.inputs i = v
    · obtain ⟨i, rfl⟩ := hin
      rw [G.evalLinear_input, G.evalLinear_input]
      split_ifs <;> simp
    · push Not at hin
      rw [G.evalLinear_not_input _ hin, G.evalLinear_not_input _ hin, map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hlt : u.val < m := hv ▸ G.acyclic u v (G.mem_inEdges_iff.mp hu)
      rw [map_mul, MvPolynomial.eval_X, ih u.val hlt u rfl]

/-- Given `k` pairwise vertex-disjoint directed paths in a superconcentrator `G` from inputs `c`
to outputs `r`, setting weight `1` on all path edges and `0` elsewhere produces a permutation
submatrix of `G.transferMatrix`, whose determinant is `±1 ≠ 0`. -/
private lemma exists_weight_submatrix_det_ne_zero {F : Type*} [Field F] {n k : ℕ}
    (G : Superconcentrator n) (r c : Fin k → Fin n)
    (hr : Function.Injective r) (hc : Function.Injective c) :
    ∃ w : Fin G.numVerts × Fin G.numVerts → F,
      ((G.transferMatrix (fun a b => w (a, b))).submatrix r c).det ≠ 0 := by
  classical
  let A : Finset (Fin n) := Finset.univ.image c
  let B : Finset (Fin n) := Finset.univ.image r
  have hA : A.card = k := by rw [Finset.card_image_of_injective _ hc, Finset.card_fin]
  have hB : B.card = k := by rw [Finset.card_image_of_injective _ hr, Finset.card_fin]
  obtain ⟨P, hP, hdisj⟩ := G.concentrates k A B hA hB
  -- Extract the unique start `a_t ∈ A` and end `b_t ∈ B` of each path `P t`.
  have hP_start_end : ∀ t : Fin k, ∃ p q : Fin k,
      G.toDigraph.IsDipath (G.inputs (c p)) (G.outputs (r q)) (P t) := by
    intro t
    obtain ⟨a, haA, b, hbB, hdip⟩ := hP t
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp haA
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hbB
    exact ⟨p, q, hdip⟩
  choose pIdx qIdx hdip using hP_start_end
  -- Show `pIdx` and `qIdx` are bijections `Fin k → Fin k` (by vertex-disjointness of `P`).
  have hp_inj : Function.Injective pIdx := by
    intro t₁ t₂ h
    by_contra hne
    have hm1 : G.inputs (c (pIdx t₁)) ∈ P t₁ := List.mem_of_head? (hdip t₁).2.1
    have hm2 : G.inputs (c (pIdx t₂)) ∈ P t₂ := List.mem_of_head? (hdip t₂).2.1
    exact hdisj hne hm1 (h ▸ hm2)
  have hq_inj : Function.Injective qIdx := by
    intro t₁ t₂ h
    by_contra hne
    have hm1 : G.outputs (r (qIdx t₁)) ∈ P t₁ := List.mem_of_getLast? (hdip t₁).2.2.1
    have hm2 : G.outputs (r (qIdx t₂)) ∈ P t₂ := List.mem_of_getLast? (hdip t₂).2.2.1
    exact hdisj hne hm1 (h ▸ hm2)
  let eP : Fin k ≃ Fin k := Equiv.ofBijective pIdx (Finite.injective_iff_bijective.mp hp_inj)
  let eQ : Fin k ≃ Fin k := Equiv.ofBijective qIdx (Finite.injective_iff_bijective.mp hq_inj)
  -- Define concrete `0/1` weights supported strictly on the arcs `(u, v)` appearing consecutively
  -- in some path `P t`.
  let isPathArc (u v : Fin G.numVerts) : Prop :=
    ∃ t : Fin k, (u, v) ∈ (P t).zip (P t).tail
  let w : Fin G.numVerts × Fin G.numVerts → F :=
    fun e => if isPathArc e.1 e.2 then 1 else 0
  -- Key property: every vertex `v` belongs to AT MOST ONE path `P t`, and if `v ∈ P t` is not
  -- the head of `P t`, it has a UNIQUE incoming path arc `(u, v)` (its predecessor in `P t`)!
  have hpath_arc_mem : ∀ t u v, (u, v) ∈ (P t).zip (P t).tail → u ∈ P t ∧ v ∈ P t := by
    intro t u v h
    exact ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩
  have hpath_arc_adj : ∀ t u v, (u, v) ∈ (P t).zip (P t).tail → v ∈ G.outEdges u := by
    intro t u v h
    exact (Digraph.isChain_iff_forall_mem_zip_tail.mp (hdip t).2.2.2) (u, v) h
  -- Uniqueness of predecessor in a duplicate-free list `L`!
  have hpred_uniq : ∀ (L : List (Fin G.numVerts)), L.Nodup →
      ∀ u₁ u₂ v, (u₁, v) ∈ L.zip L.tail → (u₂, v) ∈ L.zip L.tail → u₁ = u₂ := by
    intro L hnd u₁ u₂ v h1 h2
    obtain ⟨i₁, hi₁, heq₁⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨i₂, hi₂, heq₂⟩ := List.mem_iff_getElem.mp h2
    simp only [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ 1)] at hi₁ hi₂
    simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at heq₁ heq₂
    have hi_eq : i₁ + 1 = i₂ + 1 :=
      (List.Nodup.getElem_inj_iff hnd).mp (heq₁.2.trans heq₂.2.symm)
    have : i₁ = i₂ := by omega
    subst this
    exact heq₁.1.symm.trans heq₂.1
  -- Existence of predecessor for any non-head member of `L`!
  have hex_pred : ∀ (L : List (Fin G.numVerts)) (v : Fin G.numVerts),
      v ∈ L → L.head? ≠ some v → ∃ u, (u, v) ∈ L.zip L.tail := by
    intro L v hv hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    cases i with
    | zero =>
      exfalso; apply hne
      cases L with
      | nil => simp at hi
      | cons a t => rfl
    | succ j =>
      refine ⟨L[j]'(by omega), List.mem_iff_getElem.mpr ⟨j, ?_, ?_⟩⟩
      · simp only [List.length_zip, List.length_tail]; omega
      · simp
  -- Prove by strong induction on `v.val`:
  --  (1) if `v ∈ P t`, then `G.evalLinear w v j = if j = c (pIdx t) then 1 else 0`;
  --  (2) if `∀ t, v ∉ P t` and `∀ i, G.inputs i ≠ v`, then `G.evalLinear w v j = 0`!
  have heval_node : ∀ m : ℕ, ∀ v : Fin G.numVerts, v.val < m → ∀ j : Fin n,
      (∀ t : Fin k, v ∈ P t → G.evalLinear (fun a b => w (a, b)) v j =
        if j = c (pIdx t) then 1 else 0) ∧
      ((∀ t : Fin k, v ∉ P t) → (∀ i : Fin n, G.inputs i ≠ v) →
        G.evalLinear (fun a b => w (a, b)) v j = 0) := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv j
      constructor
      · intro t hvt
        by_cases hhead : (P t).head? = some v
        · have hv_eq : v = G.inputs (c (pIdx t)) :=
            Option.some.inj (hhead.symm.trans (hdip t).2.1)
          rw [hv_eq, G.evalLinear_input]
        · have hv_not_in : ∀ i : Fin n, G.inputs i ≠ v := by
            intro i hi
            obtain ⟨u, huv⟩ := hex_pred (P t) v hvt hhead
            exact G.inputs_indeg_zero i u (hi ▸ hpath_arc_adj t u v huv)
          obtain ⟨u, huv⟩ := hex_pred (P t) v hvt hhead
          have hu_in_edges : u ∈ G.inEdges v := G.mem_inEdges_iff.mpr (hpath_arc_adj t u v huv)
          rw [G.evalLinear_not_input _ hv_not_in, Finset.sum_eq_single u]
          · have hw1 : w (u, v) = 1 := ite_eq_left ⟨t, huv⟩
            have hult : u.val < m := by have := G.acyclic u v (hpath_arc_adj t u v huv); omega
            rw [hw1, one_mul, (ih u hult j).1 t (hpath_arc_mem t u v huv).1]
          · intro u' _ hu'ne
            have hnot : ¬ isPathArc u' v := by
              rintro ⟨t', ht'⟩
              have ht'_eq : t' = t := by
                by_contra hne
                exact hdisj hne (hpath_arc_mem t' u' v ht').2 hvt
              subst ht'_eq
              exact hu'ne (hpred_uniq (P t') (hdip t').1 u' u v ht' huv)
            simp [w, hnot]
          · intro hnot; exact absurd hu_in_edges hnot
      · intro hnotP hnotIn
        rw [G.evalLinear_not_input _ hnotIn]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hnot : ¬ isPathArc u v := fun ⟨t, ht⟩ => hnotP t (hpath_arc_mem t u v ht).2
        simp [w, hnot]
  -- Evaluate `(G.transferMatrix w).submatrix r c` at `(i, j)`: equals `1` iff
  -- `eQ.symm i = eP.symm j`!
  let σ : Equiv.Perm (Fin k) := eQ.symm.trans eP
  have hmat : (G.transferMatrix (fun a b => w (a, b))).submatrix r c =
      Matrix.of fun i j : Fin k => if j = σ i then (1 : F) else 0 := by
    ext i j
    simp only [Matrix.submatrix_apply, G.transferMatrix_apply, Matrix.of_apply]
    let t : Fin k := eQ.symm i
    have hqt : qIdx t = i := eQ.apply_symm_apply i
    have hout_mem : G.outputs (r i) ∈ P t := hqt ▸ List.mem_of_getLast? (hdip t).2.2.1
    rw [(heval_node G.numVerts (G.outputs (r i)) (G.outputs (r i)).isLt (c j)).1 t hout_mem]
    have hiff : c j = c (pIdx t) ↔ j = σ i := by
      rw [hc.eq_iff]
      rfl
    simp [hiff]
  refine ⟨w, ?_⟩
  rw [hmat]
  -- Determinant of a permutation matrix `fun i j => if j = σ i then 1 else 0` is `σ.sign ≠ 0`!
  have hperm : (Matrix.of fun i j : Fin k => if j = σ i then (1 : F) else 0) =
      (1 : Matrix (Fin k) (Fin k) F).submatrix σ id := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [hperm, Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- `Lemma lem:weight-fn` (`planar-circuit.tex:181-184`, Valiant–Strassen): over any infinite field
`F`, for every `n`-superconcentrator `G`, there exists an edge weight function `w` such that the
transfer matrix `G.transferMatrix w` is totally regular. -/
theorem exists_totallyRegular_weight_of_superconcentrator {F : Type*} [Field F] [Infinite F]
    {n : ℕ} (G : Superconcentrator n) :
    ∃ w : Fin G.numVerts → Fin G.numVerts → F, IsTotallyRegular (G.transferMatrix w) := by
  classical
  let E := Fin G.numVerts × Fin G.numVerts
  let W : Fin G.numVerts → Fin G.numVerts → MvPolynomial E F := fun a b => MvPolynomial.X (a, b)
  let M_sym : Matrix (Fin n) (Fin n) (MvPolynomial E F) := G.transferMatrix W
  -- Index all triples `(k, r, c)` with `k ≤ n` and injective `r, c : Fin k → Fin n`.
  let Idx := Σ k : Fin (n + 1), {r : Fin k.val → Fin n // Function.Injective r} ×
    {c : Fin k.val → Fin n // Function.Injective c}
  let polyOf (idx : Idx) : MvPolynomial E F :=
    (M_sym.submatrix idx.2.1.val idx.2.2.val).det
  have hpoly_ne : ∀ idx : Idx, polyOf idx ≠ 0 := by
    rintro ⟨⟨k, hk⟩, ⟨r, hr⟩, ⟨c, hc⟩⟩ hzero
    obtain ⟨w, hdet⟩ := exists_weight_submatrix_det_ne_zero (F := F) G r c hr hc
    have heval_mat : (M_sym.submatrix r c).map (MvPolynomial.eval w) =
        (G.transferMatrix (fun a b => w (a, b))).submatrix r c := by
      ext i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, M_sym, G.transferMatrix_apply]
      exact eval_evalLinear_symbolic G w (G.outputs (r i)) (c j)
    have hdet0 : ((G.transferMatrix (fun a b => w (a, b))).submatrix r c).det = 0 := by
      rw [← heval_mat]
      have hmd : ((M_sym.submatrix r c).map (MvPolynomial.eval w)).det =
          MvPolynomial.eval w (M_sym.submatrix r c).det :=
        (RingHom.map_det (MvPolynomial.eval w) (M_sym.submatrix r c)).symm
      rw [hmd]
      change MvPolynomial.eval w (polyOf ⟨⟨k, hk⟩, ⟨r, hr⟩, ⟨c, hc⟩⟩) = 0
      rw [hzero, map_zero]
    exact hdet hdet0
  let Q : MvPolynomial E F := ∏ idx : Idx, polyOf idx
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun idx _ => hpoly_ne idx
  obtain ⟨w, hw⟩ := mvPolynomial_exists_eval_ne_zero hQ_ne
  refine ⟨fun a b => w (a, b), fun k r c hr hc => ?_⟩
  have hk : k ≤ n := by
    have := Fintype.card_le_of_injective r hr
    simpa using this
  let idx : Idx := ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨r, hr⟩, ⟨c, hc⟩⟩
  have hne : MvPolynomial.eval w (polyOf idx) ≠ 0 := by
    intro h0
    apply hw
    rw [show MvPolynomial.eval w Q = ∏ x : Idx, MvPolynomial.eval w (polyOf x) from map_prod _ _ _]
    exact Finset.prod_eq_zero (Finset.mem_univ idx) h0
  have heval_mat : (M_sym.submatrix r c).map (MvPolynomial.eval w) =
      (G.transferMatrix (fun a b => w (a, b))).submatrix r c := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, M_sym, G.transferMatrix_apply]
    exact eval_evalLinear_symbolic G w (G.outputs (r i)) (c j)
  rw [← heval_mat]
  have hmd : ((M_sym.submatrix r c).map (MvPolynomial.eval w)).det =
      MvPolynomial.eval w (M_sym.submatrix r c).det :=
    (RingHom.map_det (MvPolynomial.eval w) (M_sym.submatrix r c)).symm
  rw [hmd]
  exact hne

end ValiantStrassen

/-! ### 4. Theorem `lem:approx-totally-regular` (`ro-planar-circuits.tex:51-53`) -/

section ApproxTotallyRegular

/-- Every `k × k` matrix of rank at most `r` factors as `B * C` for `B : Matrix (Fin k) (Fin r) F`
and `C : Matrix (Fin r) (Fin k) F`. -/
private lemma exists_mul_factor_of_rank_le {F : Type*} [Field F] {k r : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (hr : A.rank ≤ r) :
    ∃ (B : Matrix (Fin k) (Fin r) F) (C : Matrix (Fin r) (Fin k) F), A = B * C := by
  classical
  let R := LinearMap.range A.mulVecLin
  have hdim : Module.finrank F R ≤ r := hr
  let b := Module.finBasis F R
  let f : Fin r → (Fin k → F) := fun t =>
    if ht : t.val < Module.finrank F R then (b ⟨t.val, ht⟩).val else 0
  let B : Matrix (Fin k) (Fin r) F := Matrix.of fun i t => f t i
  have hcol_mem : ∀ j : Fin k, (fun i => A i j) ∈ R := by
    intro j
    refine ⟨Pi.single j 1, funext fun i => ?_⟩
    change ∑ x : Fin k, A i x * (Pi.single j (1 : F) : Fin k → F) x = A i j
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  let C : Matrix (Fin r) (Fin k) F := Matrix.of fun t j =>
    if ht : t.val < Module.finrank F R then
      b.repr ⟨fun i => A i j, hcol_mem j⟩ ⟨t.val, ht⟩
    else 0
  refine ⟨B, C, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, B, C, Matrix.of_apply]
  have hrepr := b.sum_repr ⟨fun i => A i j, hcol_mem j⟩
  have hval := congrArg (fun v : R => v.val i) hrepr
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hval
  rw [← hval]
  symm
  let e : Fin (Module.finrank F R) ↪ Fin r := Fin.castLEEmb hdim
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [e, Fin.castLEEmb_apply, Fin.val_castLE, f, dite_eq_left t.isLt]
    rw [mul_comm]
  · intro t _ hnot
    have hge : ¬ t.val < Module.finrank F R := by
      intro hlt
      exact hnot (Finset.mem_map.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [f, hge]

/-- `Theorem lem:approx-totally-regular` (`ro-planar-circuits.tex:51-53`): for any prime `p ≥ 17`,
`q = p²`, finite field `F` of cardinality `q`, and every `n ≥ 5000`, there exists an `n × n`
matrix `M` over `F` such that every `⌊n / 13⌋ × ⌊n / 13⌋` submatrix of `M` has rank at least
`⌊n / 27⌋` (`Ω(n)`). -/
theorem exists_approx_totallyRegular_finiteField {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (_hp : Nat.Prime p) (hp17 : 17 ≤ p) (hq : Fintype.card F = p ^ 2)
    {n : ℕ} (hn : 5000 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) F,
      ∀ (r c : Fin (n / 13) → Fin n), Function.Injective r → Function.Injective c →
        n / 27 ≤ (M.submatrix r c).rank := by
  classical
  let q := Fintype.card F
  have hq_ge : 2 ^ 8 ≤ q := by
    have : 17 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp17 2
    dsimp [q]; omega
  let k := n / 13
  let r := n / 27
  -- Count matrices in `Matrix (Fin n) (Fin n) F` that have SOME `k × k` submatrix (indexed by
  -- strictly increasing `Fin k → Fin n`, equivalently `Finset (Fin n)` of card `k`!) of rank
  -- `≤ r - 1`!
  let BadPair (R C : Finset (Fin n)) : Finset (Matrix (Fin n) (Fin n) F) :=
    Finset.univ.filter fun M =>
      ∃ (eR : Fin k ≃ R) (eC : Fin k ≃ C),
        (M.submatrix (fun i => (eR i).val) (fun j => (eC j).val)).rank < r
  -- For any fixed `R, C : Finset (Fin n)` of card `k`, bound `(BadPair R C).card`!
  have hbad_pair_le : ∀ (R C : Finset (Fin n)), R.card = k → C.card = k →
      (BadPair R C).card ≤ q ^ (n * n - k * k + 2 * k * r) := by
    intro R C hR hC
    let eR : Fin k ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR])).symm
    let eC : Fin k ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC])).symm
    -- Every `M ∈ BadPair R C` has `(M.submatrix eR eC).rank ≤ r`, hence factors as `B * C'` on
    -- `R × C`, while the remaining `n * n - k * k` entries are arbitrary!
    let Out := {p : Fin n × Fin n // p.1 ∉ R ∨ p.2 ∉ C}
    have hOut_card : Fintype.card Out = n * n - k * k := by
      have hcompl : Fintype.card {p : Fin n × Fin n // p.1 ∈ R ∧ p.2 ∈ C} = k * k := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ R ∧ p.2 ∈ C) = R ×ˢ C := by
          ext ⟨a, b⟩; simp
        rw [heq, Finset.card_product, hR, hC]
      have htot := Fintype.card_subtype_compl (fun p : Fin n × Fin n => p.1 ∈ R ∧ p.2 ∈ C)
      have heqOut : Fintype.card Out =
          Fintype.card {p : Fin n × Fin n // ¬ (p.1 ∈ R ∧ p.2 ∈ C)} := by
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun p => ?_)
        tauto
      rw [heqOut, htot, hcompl]
      simp [Fintype.card_prod]
    let Dom := (Matrix (Fin k) (Fin r) F × Matrix (Fin r) (Fin k) F) × (Out → F)
    let build (x : Dom) : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun a b =>
        if h : a ∈ R ∧ b ∈ C then (x.1.1 * x.1.2) (eR.symm ⟨a, h.1⟩) (eC.symm ⟨b, h.2⟩)
        else x.2 ⟨(a, b), by tauto⟩
    have hsub : BadPair R C ⊆ Finset.univ.image build := by
      intro M hM
      obtain ⟨eR', eC', hrank'⟩ := (Finset.mem_filter.mp hM).2
      -- Rank is invariant under row/column permutations `eR'.symm ∘ eR` and `eC'.symm ∘ eC`!
      have hrank : (M.submatrix (fun i => (eR i).val) (fun j => (eC j).val)).rank ≤ r := by
        let σR : Equiv.Perm (Fin k) := eR.trans eR'.symm
        let σC : Equiv.Perm (Fin k) := eC.trans eC'.symm
        have heq : M.submatrix (fun i => (eR i).val) (fun j => (eC j).val) =
            (M.submatrix (fun i => (eR' i).val) (fun j => (eC' j).val)).submatrix σR σC := by
          ext i j; simp [σR, σC]
        rw [heq]
        have hle := Matrix.rank_submatrix_le (M.submatrix (fun i => (eR' i).val)
          (fun j => (eC' j).val)) σR σC
        omega
      obtain ⟨B, C', hBC⟩ := exists_mul_factor_of_rank_le _ hrank
      refine Finset.mem_image.mpr ⟨((B, C'), fun p => M p.val.1 p.val.2), Finset.mem_univ _, ?_⟩
      ext a b
      simp only [build, Matrix.of_apply]
      split_ifs with h
      · have hval := congrFun (congrFun hBC (eR.symm ⟨a, h.1⟩)) (eC.symm ⟨b, h.2⟩)
        simpa [Matrix.submatrix_apply] using hval.symm
      · rfl
    calc (BadPair R C).card
        ≤ (Finset.univ.image build).card := Finset.card_le_card hsub
      _ ≤ Fintype.card Dom := Finset.card_image_le.trans (by simp)
      _ = q ^ (n * n - k * k + 2 * k * r) := by
          have hcard_mat : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) F) = q ^ (a * b) := by
            intro a b
            change Fintype.card (Fin a → Fin b → F) = q ^ (a * b)
            rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
              Nat.mul_comm]
          dsimp only [Dom]
          rw [Fintype.card_prod, Fintype.card_prod, hcard_mat k r, hcard_mat r k,
            Fintype.card_fun, hOut_card, ← pow_add, ← pow_add]
          congr 1
          ring
  -- Sum over all pairs `(R, C)` of `k`-element subsets of `Fin n`!
  let Pairs := (Finset.powersetCard k (Finset.univ : Finset (Fin n))) ×ˢ
    (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
  let AllBad : Finset (Matrix (Fin n) (Fin n) F) :=
    Pairs.biUnion fun p => BadPair p.1 p.2
  have hPairs_card : Pairs.card ≤ 2 ^ (2 * n) := by
    rw [Finset.card_product]
    have h1 : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card ≤ 2 ^ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
              Finset.card_le_card fun x hx =>
                Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hx).1
        _ = 2 ^ n := by simp
    calc _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h1 h1
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  have hAllBad_lt : AllBad.card < Fintype.card (Matrix (Fin n) (Fin n) F) := by
    have hcard_tot : Fintype.card (Matrix (Fin n) (Fin n) F) = q ^ (n * n) := by
      change Fintype.card (Fin n → Fin n → F) = q ^ (n * n)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [hcard_tot]
    have hk_le_n : k * k ≤ n * n := Nat.mul_le_mul (Nat.div_le_self n 13) (Nat.div_le_self n 13)
    have hgap : n < 4 * (k * k - 2 * k * r) := by
      have hk_lo : 13 * k + 12 ≥ n := by dsimp [k]; omega
      have hr_hi : 27 * r ≤ n := by dsimp [r]; omega
      have hdiff : 351 * (k - 2 * r) + 351 ≥ n := by
        have : 351 * k ≥ 27 * (n - 12) := by omega
        have : 351 * (2 * r) ≤ 26 * n := by omega
        omega
      have hk_ge : 384 ≤ k := by dsimp [k]; omega
      have hkr_ge : 14 ≤ k - 2 * r := by
        dsimp [k, r]; omega
      have hmul : k * (k - 2 * r) = k * k - 2 * k * r := by
        rw [Nat.mul_sub, show k * (2 * r) = 2 * k * r by ring]
      have hprod : 384 * (k - 2 * r) ≤ k * (k - 2 * r) := Nat.mul_le_mul_right _ hk_ge
      nlinarith
    have h2kr_lt : 2 * k * r < k * k := by omega
    have hpow_strict : 2 ^ (2 * n) < q ^ (k * k - 2 * k * r) := by
      calc 2 ^ (2 * n) < 2 ^ (8 * (k * k - 2 * k * r)) :=
            Nat.pow_lt_pow_right (by decide) (by omega)
        _ = (2 ^ 8) ^ (k * k - 2 * k * r) := by rw [pow_mul]
        _ ≤ q ^ (k * k - 2 * k * r) := Nat.pow_le_pow_left hq_ge _
    have hexp_eq : (n * n - k * k + 2 * k * r) + (k * k - 2 * k * r) = n * n := by omega
    calc AllBad.card
        ≤ ∑ p ∈ Pairs, (BadPair p.1 p.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, q ^ (n * n - k * k + 2 * k * r) :=
          Finset.sum_le_sum fun p hp => by
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact hbad_pair_le p.1 p.2 (Finset.mem_powersetCard.mp h1).2
              (Finset.mem_powersetCard.mp h2).2
      _ = Pairs.card * q ^ (n * n - k * k + 2 * k * r) := by simp
      _ ≤ 2 ^ (2 * n) * q ^ (n * n - k * k + 2 * k * r) := Nat.mul_le_mul_right _ hPairs_card
      _ < q ^ (k * k - 2 * k * r) * q ^ (n * n - k * k + 2 * k * r) :=
          Nat.mul_lt_mul_of_pos_right hpow_strict (Nat.pow_pos (by omega))
      _ = q ^ (n * n) := by rw [← pow_add, Nat.add_comm, hexp_eq]
  obtain ⟨M, hM_not⟩ : ∃ M : Matrix (Fin n) (Fin n) F, M ∉ AllBad := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card (Matrix (Fin n) (Fin n) F) ≤ AllBad.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun M _ => hall M
    omega
  refine ⟨M, fun rIdx cIdx hr_inj hc_inj => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hM_not
  let R := Finset.univ.image rIdx
  let C := Finset.univ.image cIdx
  have hR : R.card = k := by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hC : C.card = k := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
  refine Finset.mem_biUnion.mpr ⟨(R, C), Finset.mem_product.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR⟩,
     Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hC⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  let eR : Fin k ≃ R := Equiv.ofBijective
    (fun i => ⟨rIdx i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hr_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
  let eC : Fin k ≃ C := Equiv.ofBijective
    (fun j => ⟨cIdx j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hc_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨j, rfl⟩⟩
  exact ⟨eR, eC, hlt⟩

end ApproxTotallyRegular

end Papers.arxiv_2509_11322
