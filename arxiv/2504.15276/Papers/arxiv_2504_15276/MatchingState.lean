module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.Defs
import Mathlib.Analysis.Matrix.Order

/-!
# Tensor-Product Matching States

This module constructs multi-qubit density matrices that place 2-qubit density matrices on the
edges of a graph matching `M` and 1-qubit density matrices on unmatched vertices, and proves the
exact trace formulas on matched and unmatched edges used by `MATCH` (§2.3) and `PMATCH` (§3.2,
Lemma 5 of `arXiv:2504.15276`).

## Main definitions

* `edgeEndpoints`, `edgeFst`, `edgeSnd`: canonical ordered endpoints of a non-diagonal `Sym2 V`.
* `unmatchedVertices`: vertices not incident to any edge in a matching `M`.
* `matchingState`: `n`-qubit tensor-product state on matched edges and unmatched vertices.
* `matchingMarginal`: single-qubit reduced density matrix at a vertex `v`.

## Main results

* `matchingState_isDensityMatrix`: `matchingState` is a valid density matrix.
* `trace_embed2_matchingState_mem`: expectation value on a matched edge `{i, j} ∈ M`.
* `trace_embed2_matchingState_notMem`: expectation value on an unmatched edge `{i, j} ∉ M`.
-/

public section

open Matrix Finset Complex
open scoped Kronecker ComplexOrder

namespace Papers.arxiv_2504_15276

section EdgeEndpoints

variable {V : Type*}

/-- Canonical ordered pair of endpoints `(u, v)` for a non-diagonal edge `e = {u, v}`. -/
noncomputable def edgeEndpoints (e : Sym2 V) (he : ¬e.IsDiag) :
    {p : V × V // s(p.1, p.2) = e ∧ p.1 ≠ p.2} :=
  have hex : ∃ p : V × V, s(p.1, p.2) = e ∧ p.1 ≠ p.2 := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl, Sym2.mk_isDiag_iff.not.mp he⟩
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- First canonical endpoint of a non-diagonal edge `e`. -/
noncomputable def edgeFst (e : Sym2 V) (he : ¬e.IsDiag) : V :=
  (edgeEndpoints e he).1.1

/-- Second canonical endpoint of a non-diagonal edge `e`. -/
noncomputable def edgeSnd (e : Sym2 V) (he : ¬e.IsDiag) : V :=
  (edgeEndpoints e he).1.2

/-- The canonical endpoints of a non-diagonal edge are distinct. -/
theorem edgeFst_ne_edgeSnd (e : Sym2 V) (he : ¬e.IsDiag) : edgeFst e he ≠ edgeSnd e he :=
  (edgeEndpoints e he).2.2

/-- The unordered pair of canonical endpoints recovers `e`. -/
theorem mk_edgeFst_edgeSnd (e : Sym2 V) (he : ¬e.IsDiag) : s(edgeFst e he, edgeSnd e he) = e :=
  (edgeEndpoints e he).2.1

/-- The first canonical endpoint belongs to `e`. -/
theorem edgeFst_mem (e : Sym2 V) (he : ¬e.IsDiag) : edgeFst e he ∈ e := by
  set a := edgeFst e he
  set b := edgeSnd e he
  have h : s(a, b) = e := mk_edgeFst_edgeSnd e he
  rw [← h]
  exact Sym2.mem_mk_left a b

/-- The second canonical endpoint belongs to `e`. -/
theorem edgeSnd_mem (e : Sym2 V) (he : ¬e.IsDiag) : edgeSnd e he ∈ e := by
  set a := edgeFst e he
  set b := edgeSnd e he
  have h : s(a, b) = e := mk_edgeFst_edgeSnd e he
  rw [← h]
  exact Sym2.mem_mk_right a b

end EdgeEndpoints

section MatchingState

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices unmatched by a matching set `M`. -/
def unmatchedVertices (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∀ e ∈ M, v ∉ e

/-- The `n`-qubit tensor-product state placing 2-qubit states `pair e` on matched edges `e ∈ M`
and 1-qubit states `single v` on unmatched vertices `v ∉ V(M)`. -/
noncomputable def matchingState {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun σ τ =>
    (∏ e ∈ M.attach,
      pair e.1 e.2
        (σ (edgeFst e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))),
         σ (edgeSnd e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))))
        (τ (edgeFst e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))),
         τ (edgeSnd e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))))) *
    (∏ v ∈ unmatchedVertices M, single v (σ v) (τ v))

/-- Equivalence splitting `V → Fin 2` into matched edge pairs and unmatched singletons. -/
private noncomputable def matchingConfigEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M) :
    (V → Fin 2) ≃ ({e // e ∈ M} → Fin 2 × Fin 2) × ({v // v ∈ unmatchedVertices M} → Fin 2) := by
  classical
  refine
    { toFun := fun σ =>
        (fun e => (σ (edgeFst e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))),
                   σ (edgeSnd e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2)))),
         fun v => σ v.1)
      invFun := fun p v =>
        if hv : ∃ e ∈ M, v ∈ e then
          let e := Classical.choose hv
          let he : e ∈ M := (Classical.choose_spec hv).1
          if v = edgeFst e (G.not_isDiag_of_mem_edgeFinset (hM.1 he)) then
            (p.1 ⟨e, he⟩).1
          else
            (p.1 ⟨e, he⟩).2
        else
          p.2 ⟨v, mem_filter.mpr ⟨mem_univ v, fun e he hve => hv ⟨e, he, hve⟩⟩⟩
      left_inv := fun σ => by
        funext v
        dsimp only
        by_cases hv : ∃ e ∈ M, v ∈ e
        · rw [dite_eq_left hv]
          set e := Classical.choose hv
          have he : e ∈ M := (Classical.choose_spec hv).1
          have hve : v ∈ e := (Classical.choose_spec hv).2
          have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
          have hve' : v = edgeFst e hnd ∨ v = edgeSnd e hnd := by
            have hmk := mk_edgeFst_edgeSnd e hnd
            rw [← hmk, Sym2.mem_iff] at hve
            exact hve
          by_cases h1 : v = edgeFst e hnd
          · rw [ite_eq_left h1]; exact congrArg σ h1.symm
          · have h2 : v = edgeSnd e hnd := hve'.resolve_left h1
            rw [ite_eq_right h1]; exact congrArg σ h2.symm
        · rw [dite_eq_right hv]
      right_inv := fun p => by
        refine Prod.ext (funext fun e => Prod.ext ?_ ?_) (funext fun v => ?_)
        · dsimp only
          have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 e.2)
          set u := edgeFst e.1 hnd
          have hv : ∃ e' ∈ M, u ∈ e' := ⟨e.1, e.2, edgeFst_mem e.1 hnd⟩
          rw [dite_eq_left hv]
          set e' := Classical.choose hv
          have he' : e' ∈ M := (Classical.choose_spec hv).1
          have hue' : u ∈ e' := (Classical.choose_spec hv).2
          have heq : e' = e.1 := by
            by_contra hne
            exact hM.2 e' he' e.1 e.2 hne u ⟨hue', edgeFst_mem e.1 hnd⟩
          have hsub : (⟨e', he'⟩ : {x // x ∈ M}) = e := Subtype.ext heq
          have hfst : u = edgeFst e' (G.not_isDiag_of_mem_edgeFinset (hM.1 he')) := by
            change edgeFst e.1 hnd = _; congr 1; exact heq.symm
          rw [ite_eq_left hfst, hsub]
        · dsimp only
          have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 e.2)
          set u := edgeSnd e.1 hnd
          have hv : ∃ e' ∈ M, u ∈ e' := ⟨e.1, e.2, edgeSnd_mem e.1 hnd⟩
          rw [dite_eq_left hv]
          set e' := Classical.choose hv
          have he' : e' ∈ M := (Classical.choose_spec hv).1
          have hue' : u ∈ e' := (Classical.choose_spec hv).2
          have heq : e' = e.1 := by
            by_contra hne
            exact hM.2 e' he' e.1 e.2 hne u ⟨hue', edgeSnd_mem e.1 hnd⟩
          have hsub : (⟨e', he'⟩ : {x // x ∈ M}) = e := Subtype.ext heq
          have hne : u ≠ edgeFst e' (G.not_isDiag_of_mem_edgeFinset (hM.1 he')) := by
            intro h
            have hfst : edgeFst e' (G.not_isDiag_of_mem_edgeFinset (hM.1 he')) =
                edgeFst e.1 hnd := by
              congr 1
            exact (edgeFst_ne_edgeSnd e.1 hnd).symm (h.trans hfst)
          rw [ite_eq_right hne, hsub]
        · dsimp only
          have hnv : ¬∃ e ∈ M, v.1 ∈ e := by
            rintro ⟨e, he, hve⟩
            exact (mem_filter.mp v.2).2 e he hve
          rw [dite_eq_right hnv] }

/-- A pointwise product of PSD matrices indexed by a finite type is PSD. -/
private theorem posSemidef_piProd {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)]
    (A : ∀ i, Matrix (α i) (α i) ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (Matrix.of fun (σ τ : ∀ i, α i) => ∏ i, A i (σ i) (τ i)).PosSemidef := by
  classical
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  have hfac : ∀ i, ∃ B : Matrix (α i) (α i) ℂ, A i = Bᴴ * B := fun i => by
    let hH := (hA i).isHermitian
    let D : Matrix (α i) (α i) ℂ := diagonal fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)
    let U : Matrix (α i) (α i) ℂ := hH.eigenvectorUnitary
    refine ⟨D * Uᴴ, ?_⟩
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ]
    have hD : Dᴴ * D = diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
      ext k l
      by_cases hkl : k = l
      · subst hkl
        simp only [D, Matrix.mul_apply, conjTranspose_apply, diagonal_apply,
          Complex.star_def, Complex.conj_ofReal, mul_ite, mul_zero,
          Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ((hA i).eigenvalues_nonneg k)]
      · simp only [D, Matrix.mul_apply, conjTranspose_apply, diagonal_apply, hkl, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hmk : m = k
        · subst hmk; rw [ite_eq_left rfl, ite_eq_right hkl, mul_zero]
        · rw [ite_eq_right hmk, star_zero, zero_mul]
    rw [hD]
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      Matrix.mul_assoc] using hH.spectral_theorem
  choose B hB using hfac
  let C : Matrix (∀ i, α i) (∀ i, α i) ℂ := fun γ σ => ∏ i, B i (γ i) (σ i)
  have heq : Matrix.of (fun (σ τ : ∀ i, α i) => ∏ i, A i (σ i) (τ i)) = Cᴴ * C := by
    ext σ τ
    simp only [Matrix.of_apply]
    conv_lhs =>
      arg 2; ext i; rw [hB i, Matrix.mul_apply]
    rw [Fintype.prod_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [C, conjTranspose_apply, Finset.prod_mul_distrib]
    congr 1
    exact (star_prod Finset.univ fun i => B i (γ i) (σ i)).symm
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self C

/-- Trace of a pointwise product of matrices equals the product of traces. -/
private theorem trace_piProd {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (A : ∀ i, Matrix (α i) (α i) ℂ) :
    (Matrix.of fun (σ τ : ∀ i, α i) => ∏ i, A i (σ i) (τ i)).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact (Fintype.prod_sum (fun i k => A i k k)).symm

/-- `matchingState` is a valid `n`-qubit density matrix whenever all factor states are. -/
theorem matchingState_isDensityMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hsingle : ∀ v ∈ unmatchedVertices M, Cslib.Quantum.IsDensityMatrix (single v))
    (hpair : ∀ e (he : e ∈ M), Cslib.Quantum.IsDensityMatrix (pair e he)) :
    Cslib.Quantum.IsDensityMatrix (matchingState M hM single pair) := by
  let e := matchingConfigEquiv M hM
  let A_pair : Matrix ({x // x ∈ M} → Fin 2 × Fin 2) ({x // x ∈ M} → Fin 2 × Fin 2) ℂ :=
    Matrix.of fun σ τ => ∏ x : {x // x ∈ M}, pair x.1 x.2 (σ x) (τ x)
  let A_sing : Matrix ({v // v ∈ unmatchedVertices M} → Fin 2)
      ({v // v ∈ unmatchedVertices M} → Fin 2) ℂ :=
    Matrix.of fun σ τ => ∏ v : {v // v ∈ unmatchedVertices M}, single v.1 (σ v) (τ v)
  have hsub : matchingState M hM single pair = (A_pair ⊗ₖ A_sing).submatrix e e := by
    ext σ τ
    simp only [matchingState, submatrix_apply, kroneckerMap_apply, A_pair, A_sing,
      Matrix.of_apply, e, matchingConfigEquiv, Equiv.coe_fn_mk]
    congr 1
    · exact (Finset.prod_coe_sort (unmatchedVertices M) (fun v => single v (σ v) (τ v))).symm
  have hpsd_pair : A_pair.PosSemidef :=
    posSemidef_piProd (fun x : {x // x ∈ M} => pair x.1 x.2) fun x => (hpair x.1 x.2).posSemidef
  have hpsd_sing : A_sing.PosSemidef :=
    posSemidef_piProd (fun v : {v // v ∈ unmatchedVertices M} => single v.1)
      fun v => (hsingle v.1 v.2).posSemidef
  have htr_pair : A_pair.trace = 1 := by
    rw [trace_piProd]
    exact Finset.prod_eq_one fun x _ => (hpair x.1 x.2).trace_eq_one
  have htr_sing : A_sing.trace = 1 := by
    rw [trace_piProd]
    exact Finset.prod_eq_one fun v _ => (hsingle v.1 v.2).trace_eq_one
  refine ⟨?_, ?_⟩
  · rw [hsub]
    exact (hpsd_pair.kronecker hpsd_sing).submatrix e
  · rw [hsub]
    have htr_sub : ((A_pair ⊗ₖ A_sing).submatrix e e).trace = (A_pair ⊗ₖ A_sing).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun x => (A_pair ⊗ₖ A_sing) x x)
    rw [htr_sub, Matrix.trace_kronecker, htr_pair, htr_sing, mul_one]

/-- The 1-qubit reduced density matrix at vertex `v` of `matchingState`. -/
noncomputable def matchingMarginal {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (v : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  if hv : ∃ e ∈ M, v ∈ e then
    let e := Classical.choose hv
    let he : e ∈ M := (Classical.choose_spec hv).1
    if v = edgeFst e (G.not_isDiag_of_mem_edgeFinset (hM.1 he)) then
      Cslib.Quantum.partialTraceRight (pair e he)
    else
      Cslib.Quantum.partialTraceLeft (pair e he)
  else
    single v

/-- On the first canonical endpoint of `e ∈ M`, `matchingMarginal` equals `partialTraceRight`. -/
theorem matchingMarginal_eq_partialTraceRight {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {e : Sym2 V} (he : e ∈ M) :
    matchingMarginal M hM single pair
        (edgeFst e (G.not_isDiag_of_mem_edgeFinset (hM.1 he))) =
      Cslib.Quantum.partialTraceRight (pair e he) := by
  classical
  have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
  have hv : ∃ e' ∈ M, edgeFst e hnd ∈ e' := ⟨e, he, edgeFst_mem e hnd⟩
  unfold matchingMarginal
  rw [dite_eq_left hv]
  have heq : Classical.choose hv = e := by
    by_contra hne
    exact hM.2 (Classical.choose hv) (Classical.choose_spec hv).1 e he hne (edgeFst e hnd)
      ⟨(Classical.choose_spec hv).2, edgeFst_mem e hnd⟩
  have hsub : (⟨Classical.choose hv, (Classical.choose_spec hv).1⟩ : {x // x ∈ M}) = ⟨e, he⟩ :=
    Subtype.ext heq
  simp only [heq, ↓reduceIte]
  exact congrArg (fun p : {x // x ∈ M} => Cslib.Quantum.partialTraceRight (pair p.1 p.2)) hsub

/-- On the second canonical endpoint of `e ∈ M`, `matchingMarginal` equals `partialTraceLeft`. -/
theorem matchingMarginal_eq_partialTraceLeft {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {e : Sym2 V} (he : e ∈ M) :
    matchingMarginal M hM single pair
        (edgeSnd e (G.not_isDiag_of_mem_edgeFinset (hM.1 he))) =
      Cslib.Quantum.partialTraceLeft (pair e he) := by
  classical
  have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
  have hv : ∃ e' ∈ M, edgeSnd e hnd ∈ e' := ⟨e, he, edgeSnd_mem e hnd⟩
  unfold matchingMarginal
  rw [dite_eq_left hv]
  have heq : Classical.choose hv = e := by
    by_contra hne
    exact hM.2 (Classical.choose hv) (Classical.choose_spec hv).1 e he hne (edgeSnd e hnd)
      ⟨(Classical.choose_spec hv).2, edgeSnd_mem e hnd⟩
  have hsub : (⟨Classical.choose hv, (Classical.choose_spec hv).1⟩ : {x // x ∈ M}) = ⟨e, he⟩ :=
    Subtype.ext heq
  simp only [heq, (edgeFst_ne_edgeSnd e hnd).symm, ↓reduceIte]
  exact congrArg (fun p : {x // x ∈ M} => Cslib.Quantum.partialTraceLeft (pair p.1 p.2)) hsub

/-- On an unmatched vertex `v`, `matchingMarginal` equals `single v`. -/
theorem matchingMarginal_eq_single {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {v : V} (hv : ∀ e ∈ M, v ∉ e) :
    matchingMarginal M hM single pair v = single v := by
  have hnot : ¬∃ e ∈ M, v ∈ e := fun ⟨e, he, hve⟩ => hv e he hve
  unfold matchingMarginal
  rw [dite_eq_right hnot]

/-- Expectation of a swap-invariant 2-qubit term on a matched edge `e = {i, j} ∈ M`. -/
theorem trace_embed2_matchingState_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hsingle : ∀ v ∈ unmatchedVertices M, (single v).trace = 1)
    (hpair : ∀ e (he : e ∈ M), (pair e he).trace = 1)
    {i j : V} (hij : i ≠ j) (hmem : s(i, j) ∈ M)
    (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hswap : ∀ a b c d, B (b, a) (d, c) = B (a, b) (c, d)) :
    (embed2 hij B * matchingState M hM single pair).trace =
      (B * pair s(i, j) hmem).trace := by
  classical
  let e₀ : {x // x ∈ M} := ⟨s(i, j), hmem⟩
  let hnd₀ := G.not_isDiag_of_mem_edgeFinset (hM.1 hmem)
  let eqv := matchingConfigEquiv M hM
  let eqvE : ({x // x ∈ M} → Fin 2 × Fin 2) ≃
      (Fin 2 × Fin 2) × ({x : {x // x ∈ M} // x ≠ e₀} → Fin 2 × Fin 2) :=
    Equiv.piSplitAt e₀ (fun _ => Fin 2 × Fin 2)
  let eqvTot : (V → Fin 2) ≃
      (Fin 2 × Fin 2) ×
      (({x : {x // x ∈ M} // x ≠ e₀} → Fin 2 × Fin 2) ×
        ({v // v ∈ unmatchedVertices M} → Fin 2)) :=
    eqv.trans ((Equiv.prodCongrLeft (fun _ => eqvE)).trans (Equiv.prodAssoc _ _ _))
  have hpair_eq : (edgeFst s(i, j) hnd₀ = i ∧ edgeSnd s(i, j) hnd₀ = j) ∨
      (edgeFst s(i, j) hnd₀ = j ∧ edgeSnd s(i, j) hnd₀ = i) :=
    Sym2.eq_iff.mp (mk_edgeFst_edgeSnd s(i, j) hnd₀)
  have hB_eval : ∀ σ τ : V → Fin 2,
      embed2 hij B σ τ =
        if (eqvTot σ).2 = (eqvTot τ).2 then B (eqvTot σ).1 (eqvTot τ).1 else 0 := by
    intro σ τ
    have hcond : (∀ v, v ≠ i → v ≠ j → σ v = τ v) ↔ (eqvTot σ).2 = (eqvTot τ).2 := by
      constructor
      · intro h
        refine Prod.ext (funext fun x => ?_) (funext fun v => ?_)
        · have hxne : x.1.1 ≠ s(i, j) := fun heq => x.2 (Subtype.ext heq)
          have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 x.1.2)
          have h1i : edgeFst x.1.1 hnd ≠ i := fun h1 =>
            hM.2 x.1.1 x.1.2 s(i, j) hmem hxne i
              ⟨h1 ▸ edgeFst_mem x.1.1 hnd, Sym2.mem_mk_left i j⟩
          have h1j : edgeFst x.1.1 hnd ≠ j := fun h1 =>
            hM.2 x.1.1 x.1.2 s(i, j) hmem hxne j
              ⟨h1 ▸ edgeFst_mem x.1.1 hnd, Sym2.mem_mk_right i j⟩
          have h2i : edgeSnd x.1.1 hnd ≠ i := fun h1 =>
            hM.2 x.1.1 x.1.2 s(i, j) hmem hxne i
              ⟨h1 ▸ edgeSnd_mem x.1.1 hnd, Sym2.mem_mk_left i j⟩
          have h2j : edgeSnd x.1.1 hnd ≠ j := fun h1 =>
            hM.2 x.1.1 x.1.2 s(i, j) hmem hxne j
              ⟨h1 ▸ edgeSnd_mem x.1.1 hnd, Sym2.mem_mk_right i j⟩
          exact Prod.ext (h _ h1i h1j) (h _ h2i h2j)
        · have hvi : v.1 ≠ i := fun h1 =>
            (mem_filter.mp v.2).2 s(i, j) hmem (h1 ▸ Sym2.mem_mk_left i j)
          have hvj : v.1 ≠ j := fun h1 =>
            (mem_filter.mp v.2).2 s(i, j) hmem (h1 ▸ Sym2.mem_mk_right i j)
          exact h _ hvi hvj
      · intro h v hvi hvj
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        by_cases hmv : ∃ e ∈ M, v ∈ e
        · obtain ⟨e, he, hve⟩ := hmv
          have hne : e ≠ s(i, j) := by
            intro heq; subst heq
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact hvi rfl
            · exact hvj rfl
          have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
          have hpair_x := congrFun h1 ⟨⟨e, he⟩, fun hsub => hne (congrArg Subtype.val hsub)⟩
          rw [← mk_edgeFst_edgeSnd e hnd, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact congrArg Prod.fst hpair_x
          · exact congrArg Prod.snd hpair_x
        · push Not at hmv
          exact congrFun h2 ⟨v, mem_filter.mpr ⟨mem_univ v, hmv⟩⟩
    simp only [embed2_entry, hcond]
    split_ifs
    · rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [eqvTot, eqv, eqvE, matchingConfigEquiv, e₀, h1, h2]
      · simp only [eqvTot, eqv, eqvE, matchingConfigEquiv, Equiv.trans_apply,
          Equiv.prodCongrLeft_apply, Equiv.prodAssoc_apply, Equiv.coe_fn_mk,
          Equiv.piSplitAt_apply, e₀, h1, h2]
        exact (hswap _ _ _ _).symm
    · rfl
  let R : Matrix
      (({x : {x // x ∈ M} // x ≠ e₀} → Fin 2 × Fin 2) ×
        ({v // v ∈ unmatchedVertices M} → Fin 2))
      (({x : {x // x ∈ M} // x ≠ e₀} → Fin 2 × Fin 2) ×
        ({v // v ∈ unmatchedVertices M} → Fin 2))
      ℂ :=
    (Matrix.of fun σ τ => ∏ x : {x : {x // x ∈ M} // x ≠ e₀}, pair x.1.1 x.1.2 (σ x) (τ x)) ⊗ₖ
    (Matrix.of fun σ τ => ∏ v : {v // v ∈ unmatchedVertices M}, single v.1 (σ v) (τ v))
  have hE_eq : embed2 hij B = (B ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix eqvTot eqvTot := by
    ext σ τ
    rw [hB_eval]
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hM_eq : matchingState M hM single pair =
      (pair s(i, j) hmem ⊗ₖ R).submatrix eqvTot eqvTot := by
    ext σ τ
    simp only [matchingState, submatrix_apply, kroneckerMap_apply, R, Matrix.of_apply]
    rw [← mul_assoc]
    congr 1
    · rw [← Finset.mul_prod_erase M.attach _ (Finset.mem_attach M e₀)]
      congr 1
      refine (Finset.prod_nbij (fun x : {x : {x // x ∈ M} // x ≠ e₀} => x.1)
        (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_attach M x.1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => by simp [eqvTot, eqv, eqvE, matchingConfigEquiv])).symm
    · exact (Finset.prod_coe_sort (unmatchedVertices M) (fun v => single v (σ v) (τ v))).symm
  rw [hE_eq, hM_eq]
  have hmul_sub : ((B ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix eqvTot eqvTot *
      (pair s(i, j) hmem ⊗ₖ R).submatrix eqvTot eqvTot) =
      ((B ⊗ₖ (1 : Matrix _ _ ℂ)) * (pair s(i, j) hmem ⊗ₖ R)).submatrix eqvTot eqvTot := by
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp eqvTot fun x => (B ⊗ₖ (1 : Matrix _ _ ℂ)) (eqvTot σ) x *
      (pair s(i, j) hmem ⊗ₖ R) x (eqvTot τ)
  have htr_sub : ∀ X : Matrix _ _ ℂ, (X.submatrix eqvTot eqvTot).trace = X.trace := fun X => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp eqvTot (fun x => X x x)
  rw [hmul_sub, htr_sub, ← mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker]
  have htrR : R.trace = 1 := by
    simp only [R, Matrix.trace_kronecker, trace_piProd]
    rw [Finset.prod_eq_one fun x _ => hpair x.1.1 x.1.2,
      Finset.prod_eq_one fun v _ => hsingle v.1 v.2, mul_one]
  rw [htrR, mul_one]

/-- Expectation of a 2-qubit term on an unmatched edge `{i, j} ∉ M` equals the trace against the
product of the two single-qubit marginals `matchingMarginal i ⊗ₖ matchingMarginal j`. -/
theorem trace_embed2_matchingState_notMem {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (single : V → Matrix (Fin 2) (Fin 2) ℂ)
    (pair : ∀ e ∈ M, Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hsingle : ∀ v ∈ unmatchedVertices M, (single v).trace = 1)
    (hpair : ∀ e (he : e ∈ M), (pair e he).trace = 1)
    {i j : V} (hij : i ≠ j) (hnot : s(i, j) ∉ M)
    (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (embed2 hij B * matchingState M hM single pair).trace =
      (B * (matchingMarginal M hM single pair i ⊗ₖ
        matchingMarginal M hM single pair j)).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embed2_entry]
  have hinner : ∀ σ : V → Fin 2,
      ∑ τ : V → Fin 2,
        (if ∀ v, v ≠ i → v ≠ j → σ v = τ v then B (σ i, σ j) (τ i, τ j) else 0) *
        matchingState M hM single pair τ σ =
      ∑ a : Fin 2, ∑ b : Fin 2,
        B (σ i, σ j) (a, b) *
        matchingState M hM single pair (Function.update (Function.update σ i a) j b) σ := by
    intro σ
    let f : Fin 2 × Fin 2 → (V → Fin 2) := fun p => Function.update (Function.update σ i p.1) j p.2
    have hfinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
      have h2 := congrFun heq j
      have h1 := congrFun heq i
      simp only [f, Function.update_self, Function.update_of_ne hij] at h1 h2
      exact Prod.ext h1 h2
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (subset_univ _)]
    · rw [Finset.sum_image (fun p₁ _ p₂ _ h => hfinj h), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hcond : ∀ v, v ≠ i → v ≠ j → σ v = f (a, b) v := fun v hvi hvj => by
        simp [f, Function.update_of_ne hvi, Function.update_of_ne hvj]
      rw [ite_eq_left hcond]
      simp [f, Function.update_of_ne hij]
    · intro τ _ hnotimg
      have hcond : ¬∀ v, v ≠ i → v ≠ j → σ v = τ v := by
        intro hc
        apply hnotimg
        refine mem_image.mpr ⟨(τ i, τ j), mem_univ _, ?_⟩
        ext v
        by_cases hvj : v = j
        · subst hvj; simp [f]
        · by_cases hvi : v = i
          · subst hvi; simp [f, Function.update_of_ne hij]
          · simp [f, Function.update_of_ne hvi, Function.update_of_ne hvj, hc v hvi hvj]
      rw [ite_eq_right hcond, zero_mul]
  simp_rw [hinner]
  have hsplit :
      ∑ σ : V → Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        B (σ i, σ j) (a, b) *
        matchingState M hM single pair (Function.update (Function.update σ i a) j b) σ =
      ∑ c : Fin 2, ∑ d : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        B (c, d) (a, b) *
        ∑ σ ∈ Finset.univ.filter (fun σ : V → Fin 2 => σ i = c ∧ σ j = d),
          matchingState M hM single pair (Function.update (Function.update σ i a) j b) σ := by
    have h1 : ∀ σ : V → Fin 2,
        ∑ a : Fin 2, ∑ b : Fin 2,
          B (σ i, σ j) (a, b) *
          matchingState M hM single pair (Function.update (Function.update σ i a) j b) σ =
        ∑ c : Fin 2, ∑ d : Fin 2,
          if σ i = c ∧ σ j = d then
            ∑ a : Fin 2, ∑ b : Fin 2,
              B (c, d) (a, b) *
              matchingState M hM single pair (Function.update (Function.update σ i a) j b) σ
          else 0 := by
      intro σ
      symm
      rw [Finset.sum_eq_single (σ i)]
      · rw [Finset.sum_eq_single (σ j)]
        · simp
        · intro d _ hd; rw [ite_eq_right (fun h => hd h.2.symm)]
        · intro h; exact absurd (mem_univ _) h
      · intro c _ hc
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [ite_eq_right (fun h => hc h.1.symm)]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hsplit]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  let eqv := matchingConfigEquiv M hM
  let valAt (v : V) (x : Fin 2) : Fin 2 :=
    if v = j then b else if v = i then a else x
  let okE (e : {x // x ∈ M}) (p : Fin 2 × Fin 2) : Prop :=
    let hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 e.2)
    (edgeFst e.1 hnd = i → p.1 = c) ∧ (edgeFst e.1 hnd = j → p.1 = d) ∧
    (edgeSnd e.1 hnd = i → p.2 = c) ∧ (edgeSnd e.1 hnd = j → p.2 = d)
  let okV (v : {v // v ∈ unmatchedVertices M}) (x : Fin 2) : Prop :=
    (v.1 = i → x = c) ∧ (v.1 = j → x = d)
  let facE (e : {x // x ∈ M}) (p : Fin 2 × Fin 2) : ℂ :=
    let hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 e.2)
    if okE e p then
      pair e.1 e.2 (valAt (edgeFst e.1 hnd) p.1, valAt (edgeSnd e.1 hnd) p.2) p
    else 0
  let facV (v : {v // v ∈ unmatchedVertices M}) (x : Fin 2) : ℂ :=
    if okV v x then single v.1 (valAt v.1 x) x else 0
  have hsum_eq :
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Fin 2 => σ i = c ∧ σ j = d),
        matchingState M hM single pair (Function.update (Function.update σ i a) j b) σ =
      (∏ e : {x // x ∈ M}, ∑ p : Fin 2 × Fin 2, facE e p) *
      (∏ v : {v // v ∈ unmatchedVertices M}, ∑ x : Fin 2, facV v x) := by
    rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv eqv _ _ fun σ => ?_
    have hcond : (σ i = c ∧ σ j = d) ↔
        (∀ e : {x // x ∈ M}, okE e ((eqv σ).1 e)) ∧
        (∀ v : {v // v ∈ unmatchedVertices M}, okV v ((eqv σ).2 v)) := by
      constructor
      · rintro ⟨hi, hj⟩
        refine ⟨fun e => ⟨?_, ?_, ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩ <;>
          intro h <;> simp [eqv, matchingConfigEquiv, h, hi, hj]
      · rintro ⟨hE, hV⟩
        have getv : ∀ w : V, (w = i → σ w = c) ∧ (w = j → σ w = d) := fun w => by
          by_cases hw : ∃ e ∈ M, w ∈ e
          · obtain ⟨e, he, hwe⟩ := hw
            have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
            have hmem' := hwe
            rw [← mk_edgeFst_edgeSnd e hnd, Sym2.mem_iff] at hmem'
            have hEe := hE ⟨e, he⟩
            rcases hmem' with rfl | rfl
            · exact ⟨fun h => hEe.1 h, fun h => hEe.2.1 h⟩
            · exact ⟨fun h => hEe.2.2.1 h, fun h => hEe.2.2.2 h⟩
          · push Not at hw
            exact hV ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
        exact ⟨(getv i).1 rfl, (getv j).2 rfl⟩
    by_cases hσ : σ i = c ∧ σ j = d
    · rw [ite_eq_left hσ]
      obtain ⟨hE, hV⟩ := hcond.mp hσ
      simp only [matchingState]
      congr 1
      · refine Finset.prod_congr rfl fun e _ => ?_
        have hfe : facE e ((eqv σ).1 e) =
            pair e.1 e.2
              (valAt (edgeFst e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))) ((eqv σ).1 e).1,
               valAt (edgeSnd e.1 (G.not_isDiag_of_mem_edgeFinset (hM.1 e.2))) ((eqv σ).1 e).2)
              ((eqv σ).1 e) := ite_eq_left (hE e)
        rw [hfe]
        simp only [eqv, matchingConfigEquiv, Equiv.coe_fn_mk]
        congr 1
        refine Prod.ext ?_ ?_ <;>
          simp only [valAt, Function.update_apply]
      · rw [← Finset.prod_coe_sort (unmatchedVertices M)
          (fun v => single v (Function.update (Function.update σ i a) j b v) (σ v))]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hfv : facV v ((eqv σ).2 v) =
            single v.1 (valAt v.1 ((eqv σ).2 v)) ((eqv σ).2 v) := ite_eq_left (hV v)
        rw [hfv]
        simp only [eqv, matchingConfigEquiv, Equiv.coe_fn_mk]
        congr 1
        simp only [valAt, Function.update_apply]
    · rw [ite_eq_right hσ]
      have hnot_all := mt hcond.mpr hσ
      rw [not_and_or] at hnot_all
      rcases hnot_all with hnotE | hnotV
      · push Not at hnotE
        obtain ⟨e, he⟩ := hnotE
        rw [Finset.prod_eq_zero (mem_univ e) (by simp [facE, he]), zero_mul]
      · push Not at hnotV
        obtain ⟨v, hv⟩ := hnotV
        rw [Finset.prod_eq_zero (mem_univ v) (by simp [facV, hv]), mul_zero]
  rw [hsum_eq]
  have hE_val : ∀ e : {x // x ∈ M},
      ∑ p : Fin 2 × Fin 2, facE e p =
        if i ∈ e.1 then matchingMarginal M hM single pair i a c
        else if j ∈ e.1 then matchingMarginal M hM single pair j b d
        else 1 := by
    intro e
    have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 e.2)
    have hnot_both : ¬(i ∈ e.1 ∧ j ∈ e.1) := by
      rintro ⟨hi, hj⟩
      have heq : e.1 = s(i, j) := by
        rw [← mk_edgeFst_edgeSnd e.1 hnd] at hi hj ⊢
        rcases Sym2.mem_iff.mp hi with h1 | h1 <;> rcases Sym2.mem_iff.mp hj with h2 | h2
        · exact absurd (h1.trans h2.symm) hij
        · rw [← h1, ← h2]
        · rw [← h1, ← h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) hij
      exact hnot (heq ▸ e.2)
    have hmarg_at : ∀ (w : V) (hw : w ∈ e.1),
        matchingMarginal M hM single pair w =
          if w = edgeFst e.1 hnd then Cslib.Quantum.partialTraceRight (pair e.1 e.2)
          else Cslib.Quantum.partialTraceLeft (pair e.1 e.2) := by
      intro w hw
      have hex : ∃ e' ∈ M, w ∈ e' := ⟨e.1, e.2, hw⟩
      simp only [matchingMarginal, dite_eq_left hex]
      set e' := Classical.choose hex
      have he' : e' ∈ M := (Classical.choose_spec hex).1
      have hwe' : w ∈ e' := (Classical.choose_spec hex).2
      have heq : e' = e.1 := by
        by_contra hne
        exact hM.2 e' he' e.1 e.2 hne w ⟨hwe', hw⟩
      have hcong : ∀ (a b : Sym2 V) (ha : a ∈ M) (hb : b ∈ M), a = b →
          (if w = edgeFst a (G.not_isDiag_of_mem_edgeFinset (hM.1 ha)) then
            Cslib.Quantum.partialTraceRight (pair a ha)
          else Cslib.Quantum.partialTraceLeft (pair a ha)) =
          (if w = edgeFst b (G.not_isDiag_of_mem_edgeFinset (hM.1 hb)) then
            Cslib.Quantum.partialTraceRight (pair b hb)
          else Cslib.Quantum.partialTraceLeft (pair b hb)) := by
        rintro a _ ha _ rfl; rfl
      exact hcong e' e.1 he' e.2 heq
    by_cases hi : i ∈ e.1
    · have hj : j ∉ e.1 := fun hj => hnot_both ⟨hi, hj⟩
      have h1j : edgeFst e.1 hnd ≠ j := fun h => hj (h ▸ edgeFst_mem e.1 hnd)
      have h2j : edgeSnd e.1 hnd ≠ j := fun h => hj (h ▸ edgeSnd_mem e.1 hnd)
      rw [ite_eq_left hi, hmarg_at i hi]
      have hi' := hi
      rw [← mk_edgeFst_edgeSnd e.1 hnd, Sym2.mem_iff] at hi'
      rcases hi' with h1i | h2i
      · have h2i_ne : edgeSnd e.1 hnd ≠ i := fun h =>
          edgeFst_ne_edgeSnd e.1 hnd (h1i.symm.trans h.symm)
        rw [ite_eq_left h1i, Cslib.Quantum.partialTraceRight_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [facE, okE, valAt, h1i.symm, h2i_ne, h2j, hij]
        · intro x _ hx
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnok : ¬okE e (x, k) := fun h => hx (h.1 h1i.symm)
          simp [facE, hnok]
        · intro h; exact absurd (mem_univ _) h
      · have h1i_ne : edgeFst e.1 hnd ≠ i := fun h =>
          edgeFst_ne_edgeSnd e.1 hnd (h.trans h2i)
        rw [ite_eq_right h1i_ne.symm, Cslib.Quantum.partialTraceLeft_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single c]
        · simp [facE, okE, valAt, h1i_ne, h1j, h2i.symm, hij]
        · intro x _ hx
          have hnok : ¬okE e (k, x) := fun h => hx (h.2.2.1 h2i.symm)
          simp [facE, hnok]
        · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right hi]
      have h1i : edgeFst e.1 hnd ≠ i := fun h => hi (h ▸ edgeFst_mem e.1 hnd)
      have h2i : edgeSnd e.1 hnd ≠ i := fun h => hi (h ▸ edgeSnd_mem e.1 hnd)
      by_cases hj : j ∈ e.1
      · rw [ite_eq_left hj, hmarg_at j hj]
        have hj' := hj
        rw [← mk_edgeFst_edgeSnd e.1 hnd, Sym2.mem_iff] at hj'
        rcases hj' with h1j | h2j
        · have h2j_ne : edgeSnd e.1 hnd ≠ j := fun h =>
            edgeFst_ne_edgeSnd e.1 hnd (h1j.symm.trans h.symm)
          rw [ite_eq_left h1j, Cslib.Quantum.partialTraceRight_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single d]
          · refine Finset.sum_congr rfl fun k _ => ?_
            simp [facE, okE, valAt, h1j.symm, h2i, h2j_ne, hij.symm]
          · intro x _ hx
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnok : ¬okE e (x, k) := fun h => hx (h.2.1 h1j.symm)
            simp [facE, hnok]
          · intro h; exact absurd (mem_univ _) h
        · have h1j_ne : edgeFst e.1 hnd ≠ j := fun h =>
            edgeFst_ne_edgeSnd e.1 hnd (h.trans h2j)
          rw [ite_eq_right h1j_ne.symm, Cslib.Quantum.partialTraceLeft_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single d]
          · simp [facE, okE, valAt, h1i, h1j_ne, h2j.symm, hij.symm]
          · intro x _ hx
            have hnok : ¬okE e (k, x) := fun h => hx (h.2.2.2 h2j.symm)
            simp [facE, hnok]
          · intro h; exact absurd (mem_univ _) h
      · rw [ite_eq_right hj]
        have h1j : edgeFst e.1 hnd ≠ j := fun h => hj (h ▸ edgeFst_mem e.1 hnd)
        have h2j : edgeSnd e.1 hnd ≠ j := fun h => hj (h ▸ edgeSnd_mem e.1 hnd)
        have hsum : ∑ p : Fin 2 × Fin 2, facE e p = (pair e.1 e.2).trace := by
          simp only [Matrix.trace, Matrix.diag_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [facE, okE, valAt, h1i, h1j, h2i, h2j]
        rw [hsum, hpair e.1 e.2]
  have hV_val : ∀ v : {v // v ∈ unmatchedVertices M},
      ∑ x : Fin 2, facV v x =
        if v.1 = i then matchingMarginal M hM single pair i a c
        else if v.1 = j then matchingMarginal M hM single pair j b d
        else 1 := by
    intro v
    have hnv : ¬∃ e ∈ M, v.1 ∈ e := by
      rintro ⟨e, he, hve⟩; exact (mem_filter.mp v.2).2 e he hve
    by_cases hvi : v.1 = i
    · have hni : ¬∃ e ∈ M, i ∈ e := hvi ▸ hnv
      rw [ite_eq_left hvi, Finset.sum_eq_single c]
      · simp [facV, okV, valAt, matchingMarginal, hvi, hni, hij]
      · intro x _ hx
        have hnok : ¬okV v x := fun h => hx (h.1 hvi)
        simp [facV, hnok]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right hvi]
      by_cases hvj : v.1 = j
      · have hnj : ¬∃ e ∈ M, j ∈ e := hvj ▸ hnv
        rw [ite_eq_left hvj, Finset.sum_eq_single d]
        · simp [facV, okV, valAt, matchingMarginal, hvj, hnj, hij.symm]
        · intro x _ hx
          have hnok : ¬okV v x := fun h => hx (h.2 hvj)
          simp [facV, hnok]
        · intro h; exact absurd (mem_univ _) h
      · rw [ite_eq_right hvj]
        have hsum : ∑ x : Fin 2, facV v x = (single v.1).trace := by
          simp only [Matrix.trace, Matrix.diag_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [facV, okV, valAt, hvi, hvj]
        rw [hsum, hsingle v.1 v.2]
  simp_rw [hE_val, hV_val]
  let mi := matchingMarginal M hM single pair i a c
  let mj := matchingMarginal M hM single pair j b d
  change (∏ e : {x // x ∈ M}, if i ∈ e.1 then mi else if j ∈ e.1 then mj else 1) *
    (∏ v : {v // v ∈ unmatchedVertices M}, if v.1 = i then mi else if v.1 = j then mj else 1) =
    mi * mj
  have huniqE : ∀ w (e₁ e₂ : {x // x ∈ M}), w ∈ e₁.1 → w ∈ e₂.1 → e₁ = e₂ := by
    intro w e₁ e₂ h₁ h₂
    by_contra hne
    exact hM.2 e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h)) w ⟨h₁, h₂⟩
  by_cases hiM : ∃ e ∈ M, i ∈ e
  · obtain ⟨ei, hei, hiei⟩ := hiM
    have hi_unm : ∀ v : {v // v ∈ unmatchedVertices M}, v.1 ≠ i := fun v h =>
      (mem_filter.mp v.2).2 ei hei (h ▸ hiei)
    by_cases hjM : ∃ e ∈ M, j ∈ e
    · obtain ⟨ej, hej, hjej⟩ := hjM
      have hj_unm : ∀ v : {v // v ∈ unmatchedVertices M}, v.1 ≠ j := fun v h =>
        (mem_filter.mp v.2).2 ej hej (h ▸ hjej)
      have hne_ij : (⟨ei, hei⟩ : {x // x ∈ M}) ≠ ⟨ej, hej⟩ := by
        intro heq
        have heq' : ei = ej := congrArg Subtype.val heq
        have hj_ei : j ∈ ei := heq'.symm ▸ hjej
        have heq_s : ei = s(i, j) := by
          have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 hei)
          rw [← mk_edgeFst_edgeSnd ei hnd] at hiei hj_ei ⊢
          rcases Sym2.mem_iff.mp hiei with h1 | h1 <;> rcases Sym2.mem_iff.mp hj_ei with h2 | h2
          · exact absurd (h1.trans h2.symm) hij
          · rw [← h1, ← h2]
          · rw [← h1, ← h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hij
        exact hnot (heq_s ▸ hei)
      have hV1 : ∏ v : {v // v ∈ unmatchedVertices M},
          (if v.1 = i then mi else if v.1 = j then mj else 1) = 1 :=
        Finset.prod_eq_one fun v _ => by simp [hi_unm v, hj_unm v]
      rw [hV1, mul_one, ← Finset.mul_prod_erase _ _ (mem_univ (⟨ei, hei⟩ : {x // x ∈ M}))]
      rw [ite_eq_left hiei]
      congr 1
      rw [Finset.prod_eq_single (⟨ej, hej⟩ : {x // x ∈ M})]
      · have hni : i ∉ ej := fun h => hne_ij (huniqE i ⟨ei, hei⟩ ⟨ej, hej⟩ hiei h)
        simp [hni, hjej]
      · intro e he hne
        have hne_i : e ≠ ⟨ei, hei⟩ := (mem_erase.mp he).1
        have hni : i ∉ e.1 := fun h => hne_i (huniqE i e ⟨ei, hei⟩ h hiei)
        have hnj : j ∉ e.1 := fun h => hne (huniqE j e ⟨ej, hej⟩ h hjej)
        simp [hni, hnj]
      · intro h; exact absurd (mem_erase.mpr ⟨hne_ij.symm, mem_univ _⟩) h
    · push Not at hjM
      have hj_mem : j ∈ unmatchedVertices M := mem_filter.mpr ⟨mem_univ j, hjM⟩
      have hE : ∏ e : {x // x ∈ M}, (if i ∈ e.1 then mi else if j ∈ e.1 then mj else 1) = mi := by
        rw [Finset.prod_eq_single (⟨ei, hei⟩ : {x // x ∈ M})]
        · simp [hiei]
        · intro e _ hne
          have hni : i ∉ e.1 := fun h => hne (huniqE i e ⟨ei, hei⟩ h hiei)
          simp [hni, hjM e.1 e.2]
        · intro h; exact absurd (mem_univ _) h
      have hV : ∏ v : {v // v ∈ unmatchedVertices M},
          (if v.1 = i then mi else if v.1 = j then mj else 1) = mj := by
        rw [Finset.prod_eq_single (⟨j, hj_mem⟩ : {v // v ∈ unmatchedVertices M})]
        · simp [hij.symm]
        · intro v _ hne
          have hvj : v.1 ≠ j := fun h => hne (Subtype.ext h)
          simp [hi_unm v, hvj]
        · intro h; exact absurd (mem_univ _) h
      rw [hE, hV]
  · push Not at hiM
    have hi_mem : i ∈ unmatchedVertices M := mem_filter.mpr ⟨mem_univ i, hiM⟩
    by_cases hjM : ∃ e ∈ M, j ∈ e
    · obtain ⟨ej, hej, hjej⟩ := hjM
      have hj_unm : ∀ v : {v // v ∈ unmatchedVertices M}, v.1 ≠ j := fun v h =>
        (mem_filter.mp v.2).2 ej hej (h ▸ hjej)
      have hE : ∏ e : {x // x ∈ M}, (if i ∈ e.1 then mi else if j ∈ e.1 then mj else 1) = mj := by
        rw [Finset.prod_eq_single (⟨ej, hej⟩ : {x // x ∈ M})]
        · simp [hiM ej hej, hjej]
        · intro e _ hne
          have hnj : j ∉ e.1 := fun h => hne (huniqE j e ⟨ej, hej⟩ h hjej)
          simp [hiM e.1 e.2, hnj]
        · intro h; exact absurd (mem_univ _) h
      have hV : ∏ v : {v // v ∈ unmatchedVertices M},
          (if v.1 = i then mi else if v.1 = j then mj else 1) = mi := by
        rw [Finset.prod_eq_single (⟨i, hi_mem⟩ : {v // v ∈ unmatchedVertices M})]
        · simp
        · intro v _ hne
          have hvi : v.1 ≠ i := fun h => hne (Subtype.ext h)
          simp [hvi, hj_unm v]
        · intro h; exact absurd (mem_univ _) h
      rw [hE, hV, mul_comm]
    · push Not at hjM
      have hj_mem : j ∈ unmatchedVertices M := mem_filter.mpr ⟨mem_univ j, hjM⟩
      have hE1 : ∏ e : {x // x ∈ M}, (if i ∈ e.1 then mi else if j ∈ e.1 then mj else 1) = 1 :=
        Finset.prod_eq_one fun e _ => by simp [hiM e.1 e.2, hjM e.1 e.2]
      rw [hE1, one_mul,
        ← Finset.mul_prod_erase _ _ (mem_univ (⟨i, hi_mem⟩ : {v // v ∈ unmatchedVertices M}))]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.prod_eq_single (⟨j, hj_mem⟩ : {v // v ∈ unmatchedVertices M})]
      · simp [hij.symm]
      · intro v hv hne
        have hvi : v.1 ≠ i := fun h => (mem_erase.mp hv).1 (Subtype.ext h)
        have hvj : v.1 ≠ j := fun h => hne (Subtype.ext h)
        simp [hvi, hvj]
      · intro h
        exact absurd (mem_erase.mpr ⟨fun heq => hij (congrArg Subtype.val heq).symm, mem_univ _⟩) h

end MatchingState

end Papers.arxiv_2504_15276
