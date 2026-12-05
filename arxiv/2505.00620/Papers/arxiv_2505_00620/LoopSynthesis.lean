module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdenebayar Bayarmagnai, Fatemeh Mohammadi,
   Rémi Prébet, "Beyond Affine Loops: A Geometric Approach to Program Synthesis",
   arXiv:2505.00620 (v1), https://arxiv.org/abs/2505.00620v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00620.InvariantSet

import Mathlib.Tactic.NormNum

/-!
# From Polynomial Loops to Polynomial Systems and Loop Synthesis

This module formalizes the reduction from guarded polynomial loop synthesis to forward-invariant
sets of affine algebraic varieties and proves the correctness of the `GenerateLoops` synthesis
procedure from Section 3 of Bayarmagnai, Mohammadi, and Prébet (`arXiv:2505.00620v1`).

## Main declarations

- `Papers.arxiv_2505_00620.guardExtPoint`, `Papers.arxiv_2505_00620.guardExtMap`,
  `Papers.arxiv_2505_00620.guardExtPoly`, and `Papers.arxiv_2505_00620.guardGen`:
  guard-extended coordinates $(\mathbf{x}, z)$ on `Option σ`, the guard-extended dynamical map
  $G_h(\mathbf{x}, z) = (\Phi(\mathbf{x}), z h(\mathbf{x}))$, its iterate formula, and guarded
  invariant generators $z g(\mathbf{x})$.
- `Papers.arxiv_2505_00620.mem_invariantIdeal_iff_mem_invariantSet_singleton` and
  `Papers.arxiv_2505_00620.range_subset_invariantIdeal_iff_mem_invariantSet`:
  single-polynomial and multi-polynomial invariant testing via membership of $(\mathbf{a}, 1)$
  in $S_{(G_h, \mathbf{V}(z g_1, \dots, z g_m))}$.
- `Papers.arxiv_2505_00620.synthBasePoly`, `Papers.arxiv_2505_00620.synthExtPoly`,
  `Papers.arxiv_2505_00620.synthTargetGen`,
  `Papers.arxiv_2505_00620.coeffVariety_eq_setOf_mem_invariantSet`, and
  `Papers.arxiv_2505_00620.isAlgebraicVariety_coeffVariety`:
  symbolic parameter-extended map $G_{\mathbf{y}, h}(\mathbf{x}, \mathbf{y}, z)$, characterization
  of $\mathscr{C}(\mathbf{a}, h, \mathbf{f}; \mathbf{g})$ via $S_{(G_{\mathbf{y}, h}, X)}$, and
  proof that $\mathscr{C}(\mathbf{a}, h, \mathbf{f}; \mathbf{g})$ is an affine algebraic variety.
- `Papers.arxiv_2505_00620.specSubst`, `Papers.arxiv_2505_00620.generateLoopsAlg`,
  `Papers.arxiv_2505_00620.generateLoopsAlgQ`, and
  `Papers.arxiv_2505_00620.zeroLocus_generateLoopsAlg`:
  initial-state specialization $(\mathbf{x}, \mathbf{y}, z) \mapsto (\mathbf{a}, \mathbf{y}, 1)$,
  the `GenerateLoops` synthesis algorithm, and its soundness and completeness theorems.
- `Papers.arxiv_2505_00620.guarded_synthesis_nonvacuous`:
  concrete halting guarded synthesis witness demonstrating non-vacuity of non-unit guards.

## Source correspondence

- `arXiv.tex`, lines 409, 414 (`[bayarmagnai2024algebraic, Proposition 2.7]`):
  `mem_invariantIdeal_iff_mem_invariantSet_singleton`.
- `arXiv.tex`, lines 410–418 (`\label{prop:invarianttest}`, `arXiv:2505.00620v1`):
  `range_subset_invariantIdeal_iff_mem_invariantSet` and `invariantTest_complex`.
- `arXiv.tex`, lines 423–437 (`\label{prop:loopgenerator}`, `arXiv:2505.00620v1`):
  `card_synthVar`, `synthBasePoly`, `synthExtPoly`, `synthTargetGen`,
  `polyEvalMap_synthBasePoly_iterate`, `coeffVariety_eq_setOf_mem_invariantSet`,
  `coeffVariety_eq_setOf_mem_invariantSet_complex`, and `isAlgebraicVariety_coeffVariety`.
- `arXiv.tex`, lines 443–464 (`\label{algo:generateloops}`, `arXiv:2505.00620v1`):
  `specSubst`, `generateLoopsAlg`, `generateLoopsAlgQ`, `zeroLocus_generateLoopsAlg`,
  `zeroLocus_generateLoopsAlgQ`, and `zeroLocus_generateLoopsAlg_complex_guard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00620

noncomputable section

/-! ### Guard-extended coordinates, maps, and generators -/

section GuardExtension

/-- Extends a state vector `x : σ → K` by a scalar guard coordinate `z : K` on `Option σ`,
mapping `some i` to `x i` and `none` to `z`. -/
def guardExtPoint {K σ : Type*} (x : σ → K) (z : K) : Option σ → K
  | some i => x i
  | none => z

/-- Unfolded characterization of `guardExtPoint` via `Option.elim'`. -/
theorem guardExtPoint_def {K σ : Type*} (x : σ → K) (z : K) :
    guardExtPoint x z = fun o ↦ Option.casesOn o z x := by
  funext o
  cases o <;> rfl

/-- On state coordinates `some i`, `guardExtPoint x z` evaluates to `x i`. -/
@[simp]
theorem guardExtPoint_some {K σ : Type*} (x : σ → K) (z : K) (i : σ) :
    guardExtPoint x z (some i) = x i := by
  rfl

/-- On the guard coordinate `none`, `guardExtPoint x z` evaluates to `z`. -/
@[simp]
theorem guardExtPoint_none {K σ : Type*} (x : σ → K) (z : K) :
    guardExtPoint x z none = z := by
  rfl

/-- Precomposing `guardExtPoint x z` with `some` recovers the state vector `x`. -/
@[simp]
theorem guardExtPoint_comp_some {K σ : Type*} (x : σ → K) (z : K) :
    guardExtPoint x z ∘ some = x := by
  rfl

/-- Guard-extended dynamical map $G_h(\mathbf{x}, z) = (\Phi(\mathbf{x}), z \cdot h(\mathbf{x}))$
on `Option σ → K` associated with a guard polynomial `h` and state-update map `Φ`. -/
def guardExtMap {K σ : Type*} [CommSemiring K] (h : MvPolynomial σ K)
    (Φ : (σ → K) → (σ → K)) (xz : Option σ → K) : Option σ → K :=
  guardExtPoint (Φ (xz ∘ some)) (xz none * MvPolynomial.eval (xz ∘ some) h)

/-- Unfolded characterization of `guardExtMap`. -/
theorem guardExtMap_def {K σ : Type*} [CommSemiring K] (h : MvPolynomial σ K)
    (Φ : (σ → K) → (σ → K)) (xz : Option σ → K) :
    guardExtMap h Φ xz =
      guardExtPoint (Φ (xz ∘ some)) (xz none * MvPolynomial.eval (xz ∘ some) h) := by
  rfl

/-- On state coordinates `some i`, `guardExtMap h Φ` applies `Φ` to the state component. -/
@[simp]
theorem guardExtMap_some {K σ : Type*} [CommSemiring K] (h : MvPolynomial σ K)
    (Φ : (σ → K) → (σ → K)) (xz : Option σ → K) (i : σ) :
    guardExtMap h Φ xz (some i) = Φ (xz ∘ some) i := by
  rfl

/-- On the guard coordinate `none`, `guardExtMap h Φ` multiplies `xz none` by `h(xz ∘ some)`. -/
@[simp]
theorem guardExtMap_none {K σ : Type*} [CommSemiring K] (h : MvPolynomial σ K)
    (Φ : (σ → K) → (σ → K)) (xz : Option σ → K) :
    guardExtMap h Φ xz none = xz none * MvPolynomial.eval (xz ∘ some) h := by
  rfl

/-- Action of `guardExtMap h Φ` on an explicit extended point `guardExtPoint x z`. -/
theorem guardExtMap_guardExtPoint {K σ : Type*} [CommSemiring K] (h : MvPolynomial σ K)
    (Φ : (σ → K) → (σ → K)) (x : σ → K) (z : K) :
    guardExtMap h Φ (guardExtPoint x z) =
      guardExtPoint (Φ x) (z * MvPolynomial.eval x h) := by
  rfl

/-- Closed-form $m$-fold iterate of `guardExtMap h Φ` on `guardExtPoint a z₀`: the state evolves
along `Φ^[m] a` while the guard coordinate accumulates the product of prior guard evaluations. -/
theorem guardExtMap_iterate {K σ : Type*} [CommSemiring K] (h : MvPolynomial σ K)
    (Φ : (σ → K) → (σ → K)) (a : σ → K) (z₀ : K) (m : ℕ) :
    ((guardExtMap h Φ)^[m]) (guardExtPoint a z₀) =
      guardExtPoint ((Φ^[m]) a)
        (z₀ * ∏ l ∈ Finset.range m, MvPolynomial.eval ((Φ^[l]) a) h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, guardExtMap_guardExtPoint,
      Function.iterate_succ_apply', Finset.prod_range_succ, mul_assoc]

/-- Symbolic polynomial tuple representing $G_h(\mathbf{x}, z) = (F(\mathbf{x}), z h(\mathbf{x}))$
in `MvPolynomial (Option σ) k`. -/
def guardExtPoly {k σ : Type*} [CommSemiring k] (h : MvPolynomial σ k)
    (F : σ → MvPolynomial σ k) : Option σ → MvPolynomial (Option σ) k
  | some i => MvPolynomial.rename some (F i)
  | none => MvPolynomial.X none * MvPolynomial.rename some h

/-- Unfolded characterization of `guardExtPoly`. -/
theorem guardExtPoly_def {k σ : Type*} [CommSemiring k] (h : MvPolynomial σ k)
    (F : σ → MvPolynomial σ k) :
    guardExtPoly h F = fun o ↦
      Option.casesOn o (MvPolynomial.X none * MvPolynomial.rename some h)
        (fun i ↦ MvPolynomial.rename some (F i)) := by
  funext o
  cases o <;> rfl

/-- State coordinate `some i` of `guardExtPoly h F`. -/
@[simp]
theorem guardExtPoly_some {k σ : Type*} [CommSemiring k] (h : MvPolynomial σ k)
    (F : σ → MvPolynomial σ k) (i : σ) :
    guardExtPoly h F (some i) = MvPolynomial.rename some (F i) := by
  rfl

/-- Guard coordinate `none` of `guardExtPoly h F`. -/
@[simp]
theorem guardExtPoly_none {k σ : Type*} [CommSemiring k] (h : MvPolynomial σ k)
    (F : σ → MvPolynomial σ k) :
    guardExtPoly h F none = MvPolynomial.X none * MvPolynomial.rename some h := by
  rfl

/-- Evaluating `guardExtPoly h F` over an algebra `K` yields the guard-extended map associated
with `MvPolynomial.map (algebraMap k K) h` and `polyEvalMap K F`. -/
theorem polyEvalMap_guardExtPoly (K : Type*) {k σ : Type*} [CommSemiring k] [CommSemiring K]
    [Algebra k K] (h : MvPolynomial σ k) (F : σ → MvPolynomial σ k) :
    polyEvalMap K (guardExtPoly h F) =
      guardExtMap (MvPolynomial.map (algebraMap k K) h) (polyEvalMap K F) := by
  funext xz o
  cases o with
  | some i =>
    simp [MvPolynomial.aeval_rename]
  | none =>
    simp [MvPolynomial.aeval_rename, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]

/-- Same-ring specialization of `polyEvalMap_guardExtPoly`. -/
theorem polyEvalMap_guardExtPoly_self {K σ : Type*} [CommSemiring K]
    (h : MvPolynomial σ K) (F : σ → MvPolynomial σ K) :
    polyEvalMap K (guardExtPoly h F) = guardExtMap h (polyEvalMap K F) := by
  simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using polyEvalMap_guardExtPoly K h F

/-- If `Φ` is a polynomial self-map on `σ → K`, then `guardExtMap h Φ` is a polynomial self-map
on `Option σ → K`. -/
theorem IsPolynomialMap.guardExtMap {K σ : Type*} [CommSemiring K]
    {Φ : (σ → K) → (σ → K)} (hΦ : IsPolynomialMap Φ) (h : MvPolynomial σ K) :
    IsPolynomialMap (guardExtMap h Φ) := by
  rw [isPolynomialMap_def] at hΦ ⊢
  obtain ⟨F, rfl⟩ := hΦ
  exact ⟨guardExtPoly h F, (polyEvalMap_guardExtPoly_self h F).symm⟩

/-- Guarded polynomial generator $z \cdot g(\mathbf{x})$ in `MvPolynomial (Option σ) k`. -/
def guardGen {k σ : Type*} [CommSemiring k] (g : MvPolynomial σ k) :
    MvPolynomial (Option σ) k :=
  MvPolynomial.X none * MvPolynomial.rename some g

/-- Unfolded characterization of `guardGen`. -/
theorem guardGen_def {k σ : Type*} [CommSemiring k] (g : MvPolynomial σ k) :
    guardGen g = MvPolynomial.X none * MvPolynomial.rename some g := by
  rfl

/-- Evaluating `guardGen g` at `guardExtPoint x z` in an algebra `K` yields `z * aeval x g`. -/
@[simp]
theorem aeval_guardExtPoint_guardGen {k K σ : Type*} [CommSemiring k] [CommSemiring K]
    [Algebra k K] (x : σ → K) (z : K) (g : MvPolynomial σ k) :
    MvPolynomial.aeval (guardExtPoint x z) (guardGen g) = z * MvPolynomial.aeval x g := by
  simp [guardGen_def, MvPolynomial.aeval_rename]

/-- Same-ring specialization of `aeval_guardExtPoint_guardGen`. -/
@[simp]
theorem eval_guardExtPoint_guardGen {K σ : Type*} [CommSemiring K]
    (x : σ → K) (z : K) (g : MvPolynomial σ K) :
    MvPolynomial.eval (guardExtPoint x z) (guardGen g) = z * MvPolynomial.eval x g := by
  simp [guardGen_def, MvPolynomial.eval_rename]

end GuardExtension

/-! ### Invariant testing via forward-invariant sets -/

section InvariantTesting

private lemma polynomialLoop_evalUpdate_eq {K σ : Type*} [CommSemiring K]
    (L : PolynomialLoop K σ) :
    L.evalUpdate = polyEvalMap K L.update := by
  ext x i
  simp

/-- Single-polynomial invariant criterion: over a field `K`, a polynomial `g` lies in the
invariant ideal of a polynomial loop `L` if and only if `(L.init, 1)` lies in the forward-invariant
set of `zeroLocus K (Ideal.span {guardGen g})` under `guardExtMap L.guard L.evalUpdate`. -/
theorem mem_invariantIdeal_iff_mem_invariantSet_singleton {K σ : Type*} [Field K]
    (L : PolynomialLoop K σ) (g : MvPolynomial σ K) :
    g ∈ invariantIdeal L ↔
      guardExtPoint L.init 1 ∈
        invariantSet (guardExtMap L.guard L.evalUpdate)
          (MvPolynomial.zeroLocus K (Ideal.span {guardGen g})) := by
  rw [mem_invariantIdeal_iff, isLoopInvariant_iff_forall_guard, mem_invariantSet_iff]
  refine forall_congr' fun m ↦ ?_
  rw [guardExtMap_iterate, one_mul, ← L.orbit_def, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, MvPolynomial.aeval_eq_eval,
    eval_guardExtPoint_guardGen, ← L.orbit_def]
  constructor
  · intro hm
    by_cases hall : ∀ l < m, MvPolynomial.eval (L.orbit l) L.guard ≠ 0
    · exact mul_eq_zero.mpr (Or.inr (hm hall))
    · push Not at hall
      obtain ⟨l, hlm, hzero⟩ := hall
      refine mul_eq_zero.mpr (Or.inl ?_)
      exact Finset.prod_eq_zero (f := fun j ↦ MvPolynomial.eval (L.orbit j) L.guard)
        (Finset.mem_range.mpr hlm) hzero
  · intro hprod hall
    have hne : (∏ l ∈ Finset.range m, MvPolynomial.eval (L.orbit l) L.guard) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦ hall l (Finset.mem_range.mp hl)
    exact (mul_eq_zero.mp hprod).resolve_left hne

private lemma zeroLocus_span_range_eq_iInter {K σ ι : Type*} [Field K]
    (p : ι → MvPolynomial σ K) :
    MvPolynomial.zeroLocus K (Ideal.span (Set.range p)) =
      ⋂ i : ι, MvPolynomial.zeroLocus K (Ideal.span {p i}) := by
  rw [Ideal.span_range_eq_iSup]
  exact MvPolynomial.zeroLocus_vanishingIdeal_galoisConnection.l_iSup

/-- Multi-polynomial invariant test: over a field `K`, all polynomials `g 0, ..., g (m - 1)` lie in
the invariant ideal of `{ init := a, guard := h, update := F }` if and only if `guardExtPoint a 1`
lies in the forward-invariant set of the common zero locus of `z * g k` under
`guardExtMap h (polyEvalMap K F)`. -/
theorem range_subset_invariantIdeal_iff_mem_invariantSet {K σ : Type*} [Field K] {m : ℕ}
    (a : σ → K) (h : MvPolynomial σ K) (F : σ → MvPolynomial σ K)
    (g : Fin m → MvPolynomial σ K) :
    Set.range g ⊆ (invariantIdeal { init := a, guard := h, update := F } : Set _) ↔
      guardExtPoint a 1 ∈
        invariantSet (guardExtMap h (polyEvalMap K F))
          (MvPolynomial.zeroLocus K (Ideal.span (Set.range fun k ↦ guardGen (g k)))) := by
  rw [zeroLocus_span_range_eq_iInter, invariantSet_iInter, Set.mem_iInter, Set.range_subset_iff]
  refine forall_congr' fun k ↦ ?_
  have hsingle := mem_invariantIdeal_iff_mem_invariantSet_singleton
    { init := a, guard := h, update := F } (g k)
  simpa only [SetLike.mem_coe, polynomialLoop_evalUpdate_eq] using hsingle

/-- Complex affine specialization of `range_subset_invariantIdeal_iff_mem_invariantSet` on
`Fin n → ℂ`. -/
theorem invariantTest_complex {n m : ℕ} (a : Fin n → ℂ) (h : MvPolynomial (Fin n) ℂ)
    (F : Fin n → MvPolynomial (Fin n) ℂ) (g : Fin m → MvPolynomial (Fin n) ℂ) :
    Set.range g ⊆ (invariantIdeal { init := a, guard := h, update := F } : Set _) ↔
      guardExtPoint a 1 ∈
        invariantSet (guardExtMap h (polyEvalMap ℂ F))
          (MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range fun k ↦ guardGen (g k)))) :=
  range_subset_invariantIdeal_iff_mem_invariantSet a h F g

end InvariantTesting

/-! ### Parameter-extended synthesis map and coefficient varieties -/

section LoopGenerator

/-- Total variable count $n + \sum_{i=1}^n l_i + 1$ of the extended synthesis coordinate type
`Option (Fin n ⊕ ParamIdx l)`. -/
theorem card_synthVar {n : ℕ} (l : Fin n → ℕ) :
    Fintype.card (Option (Fin n ⊕ ParamIdx l)) = n + (∑ i : Fin n, l i) + 1 := by
  simp

/-- Symbolic state-and-parameter update tuple
$G_{\mathbf{y}}(\mathbf{x}, \mathbf{y}) = (\sum_j y_{1,j} f_{1,j}(\mathbf{x}), \dots,
\sum_j y_{n,j} f_{n,j}(\mathbf{x}), \mathbf{y})$ in `MvPolynomial (Fin n ⊕ ParamIdx l) k`. -/
def synthBasePoly {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k) :
    Fin n ⊕ ParamIdx l → MvPolynomial (Fin n ⊕ ParamIdx l) k
  | Sum.inl i =>
      ∑ j : Fin (l i),
        MvPolynomial.X (Sum.inr ⟨i, j⟩) * MvPolynomial.rename Sum.inl (f i j)
  | Sum.inr p => MvPolynomial.X (Sum.inr p)

/-- Unfolded characterization of `synthBasePoly`. -/
theorem synthBasePoly_def {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k) :
    synthBasePoly f = fun s ↦
      Sum.casesOn s
        (fun i ↦ ∑ j : Fin (l i),
          MvPolynomial.X (Sum.inr ⟨i, j⟩) * MvPolynomial.rename Sum.inl (f i j))
        (fun p ↦ MvPolynomial.X (Sum.inr p)) := by
  funext s
  cases s <;> rfl

/-- State coordinate `Sum.inl i` of `synthBasePoly f`. -/
@[simp]
theorem synthBasePoly_inl {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k) (i : Fin n) :
    synthBasePoly f (Sum.inl i) =
      ∑ j : Fin (l i),
        MvPolynomial.X (Sum.inr ⟨i, j⟩) * MvPolynomial.rename Sum.inl (f i j) := by
  rfl

/-- Parameter coordinate `Sum.inr p` of `synthBasePoly f`. -/
@[simp]
theorem synthBasePoly_inr {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k) (p : ParamIdx l) :
    synthBasePoly f (Sum.inr p) = MvPolynomial.X (Sum.inr p) := by
  rfl

/-- Guard-and-parameter extended polynomial tuple
$G_{\mathbf{y}, h}(\mathbf{x}, \mathbf{y}, z) = (G_{\mathbf{y}}(\mathbf{x}, \mathbf{y}),
z h(\mathbf{x}))$ in `MvPolynomial (Option (Fin n ⊕ ParamIdx l)) k`. -/
def synthExtPoly {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (h : MvPolynomial (Fin n) k)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k) :
    Option (Fin n ⊕ ParamIdx l) → MvPolynomial (Option (Fin n ⊕ ParamIdx l)) k :=
  guardExtPoly (MvPolynomial.rename Sum.inl h) (synthBasePoly f)

/-- Unfolded characterization of `synthExtPoly`. -/
theorem synthExtPoly_def {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (h : MvPolynomial (Fin n) k)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k) :
    synthExtPoly h f = guardExtPoly (MvPolynomial.rename Sum.inl h) (synthBasePoly f) := by
  rfl

/-- Lifted guarded invariant generator $z \cdot g(\mathbf{x})$ inside
`MvPolynomial (Option (Fin n ⊕ ParamIdx l)) k`. -/
def synthTargetGen {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (g : MvPolynomial (Fin n) k) : MvPolynomial (Option (Fin n ⊕ ParamIdx l)) k :=
  guardGen (MvPolynomial.rename (σ := Fin n) (τ := Fin n ⊕ ParamIdx l) Sum.inl g)

/-- Unfolded characterization of `synthTargetGen`. -/
theorem synthTargetGen_def {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (g : MvPolynomial (Fin n) k) :
    synthTargetGen (l := l) g =
      guardGen (MvPolynomial.rename (σ := Fin n) (τ := Fin n ⊕ ParamIdx l) Sum.inl g) := by
  rfl

/-- Evaluating `synthTargetGen g` at `guardExtPoint (Sum.elim x b) z` yields `z * aeval x g`. -/
@[simp]
theorem aeval_guardExtPoint_synthTargetGen {k K : Type*} [CommSemiring k] [CommSemiring K]
    [Algebra k K] {n : ℕ} {l : Fin n → ℕ} (x : Fin n → K) (b : ParamIdx l → K) (z : K)
    (g : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval (guardExtPoint (Sum.elim x b) z) (synthTargetGen g) =
      z * MvPolynomial.aeval x g := by
  simp [synthTargetGen_def, MvPolynomial.aeval_rename]

/-- One-step evaluation of `synthBasePoly f` over an algebra `K` on `Sum.elim x b`: the state
updates via `structuredMap` while the parameter vector `b` remains fixed. -/
theorem polyEvalMap_synthBasePoly_sumElim (K : Type*) {k : Type*} [CommSemiring k]
    [CommSemiring K] [Algebra k K] {n : ℕ} {l : Fin n → ℕ}
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k)
    (x : Fin n → K) (b : ParamIdx l → K) :
    polyEvalMap K (synthBasePoly f) (Sum.elim x b) =
      Sum.elim (structuredMap (fun i j ↦ MvPolynomial.map (algebraMap k K) (f i j)) b x) b := by
  funext s
  cases s with
  | inl i =>
    simp [MvPolynomial.aeval_rename, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  | inr p =>
    simp

/-- Same-ring one-step evaluation of `synthBasePoly f` on `Sum.elim x b`. -/
theorem polyEvalMap_synthBasePoly_self_sumElim {K : Type*} [CommSemiring K] {n : ℕ}
    {l : Fin n → ℕ} (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (x : Fin n → K) (b : ParamIdx l → K) :
    polyEvalMap K (synthBasePoly f) (Sum.elim x b) = Sum.elim (structuredMap f b x) b := by
  simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using
    polyEvalMap_synthBasePoly_sumElim K f x b

/-- Iterating `polyEvalMap K (synthBasePoly f)` `N` times on `Sum.elim x b` evolves the state
along `(structuredMap f b)^[N] x` while preserving the parameter vector `b`. -/
theorem polyEvalMap_synthBasePoly_iterate {K : Type*} [CommSemiring K] {n : ℕ} {l : Fin n → ℕ}
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (x : Fin n → K) (b : ParamIdx l → K) (N : ℕ) :
    ((polyEvalMap K (synthBasePoly f))^[N]) (Sum.elim x b) =
      Sum.elim (((structuredMap f b)^[N]) x) b := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, polyEvalMap_synthBasePoly_self_sumElim,
      Function.iterate_succ_apply']

/-- General `k`-algebra iterate formula for `polyEvalMap K (synthBasePoly f)` on `Sum.elim x b`. -/
theorem polyEvalMap_synthBasePoly_algebraMap_iterate (K : Type*) {k : Type*} [CommSemiring k]
    [CommSemiring K] [Algebra k K] {n : ℕ} {l : Fin n → ℕ}
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k)
    (x : Fin n → K) (b : ParamIdx l → K) (N : ℕ) :
    ((polyEvalMap K (synthBasePoly f))^[N]) (Sum.elim x b) =
      Sum.elim
        (((structuredMap (fun i j ↦ MvPolynomial.map (algebraMap k K) (f i j)) b)^[N]) x) b := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, polyEvalMap_synthBasePoly_sumElim,
      Function.iterate_succ_apply']

/-- A polynomial `p` in the state variables `Fin n` is an invariant of `structuredLoop a h f b`
if and only if its lift `MvPolynomial.rename Sum.inl p` is an invariant of the parameter-extended
loop with initial state `Sum.elim a b`, guard `rename Sum.inl h`, and update `synthBasePoly f`. -/
theorem rename_inl_mem_invariantIdeal_synthBasePoly_iff {K : Type*} [CommSemiring K] {n : ℕ}
    {l : Fin n → ℕ} (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K) (b : ParamIdx l → K)
    (p : MvPolynomial (Fin n) K) :
    MvPolynomial.rename Sum.inl p ∈
        invariantIdeal
          { init := Sum.elim a b
            guard := MvPolynomial.rename Sum.inl h
            update := synthBasePoly f } ↔
      p ∈ invariantIdeal (structuredLoop a h f b) := by
  rw [mem_invariantIdeal_iff, mem_invariantIdeal_iff, isLoopInvariant_iff_forall_guard,
    isLoopInvariant_iff_forall_guard]
  have horb : ∀ j : ℕ,
      ({ init := Sum.elim a b
         guard := MvPolynomial.rename Sum.inl h
         update := synthBasePoly f } : PolynomialLoop K (Fin n ⊕ ParamIdx l)).orbit j =
        Sum.elim ((structuredLoop a h f b).orbit j) b := fun j ↦ by
    rw [PolynomialLoop.orbit_def, polynomialLoop_evalUpdate_eq, polyEvalMap_synthBasePoly_iterate,
      PolynomialLoop.orbit_def, structuredLoop_evalUpdate, structuredLoop_init]
  refine forall_congr' fun m ↦ ?_
  simp [horb, MvPolynomial.eval_rename]

/-- Invariant-set characterization of the structured loop coefficient set: over a field `K`, a
parameter vector `b` belongs to `coeffVariety a h f g` if and only if
`guardExtPoint (Sum.elim a b) 1` lies in the forward-invariant set of the common zero locus of
`synthTargetGen (g r)` under `polyEvalMap K (synthExtPoly h f)`. -/
theorem coeffVariety_eq_setOf_mem_invariantSet {K : Type*} [Field K] {n m : ℕ}
    {l : Fin n → ℕ} (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (g : Fin m → MvPolynomial (Fin n) K) :
    coeffVariety a h f g =
      {b : ParamIdx l → K |
        guardExtPoint (Sum.elim a b) 1 ∈
          invariantSet (polyEvalMap K (synthExtPoly h f))
            (MvPolynomial.zeroLocus K
              (Ideal.span (Set.range fun r ↦ synthTargetGen (g r))))} := by
  ext b
  rw [mem_coeffVariety_iff, Set.mem_ofPred_eq, synthExtPoly_def, polyEvalMap_guardExtPoly_self]
  have htest := range_subset_invariantIdeal_iff_mem_invariantSet
    (Sum.elim a b) (MvPolynomial.rename (τ := Fin n ⊕ ParamIdx l) Sum.inl h) (synthBasePoly f)
    (fun r ↦ MvPolynomial.rename (τ := Fin n ⊕ ParamIdx l) Sum.inl (g r))
  simp only [Set.range_subset_iff, SetLike.mem_coe, ← synthTargetGen_def] at htest
  rw [← htest]
  exact forall_congr' fun r ↦ (rename_inl_mem_invariantIdeal_synthBasePoly_iff a h f b (g r)).symm

/-- Complex affine specialization of `coeffVariety_eq_setOf_mem_invariantSet`. -/
theorem coeffVariety_eq_setOf_mem_invariantSet_complex {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → ℂ) (h : MvPolynomial (Fin n) ℂ)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) ℂ)
    (g : Fin m → MvPolynomial (Fin n) ℂ) :
    coeffVariety a h f g =
      {b : ParamIdx l → ℂ |
        guardExtPoint (Sum.elim a b) 1 ∈
          invariantSet (polyEvalMap ℂ (synthExtPoly h f))
            (MvPolynomial.zeroLocus ℂ
              (Ideal.span (Set.range fun r ↦ synthTargetGen (g r))))} :=
  coeffVariety_eq_setOf_mem_invariantSet a h f g

end LoopGenerator

/-! ### Initial-state specialization, algebraic variety theorem, and `GenerateLoops` -/

section GenerateLoops

/-- Specialization substitution $(\mathbf{x}, \mathbf{y}, z) \mapsto (\mathbf{a}, \mathbf{y}, 1)$
mapping `some (Sum.inl i)` to `C (a i)`, `some (Sum.inr p)` to `X p`, and `none` to `1`. -/
def specSubst {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (a : Fin n → k) : Option (Fin n ⊕ ParamIdx l) → MvPolynomial (ParamIdx l) k
  | some (Sum.inl i) => MvPolynomial.C (a i)
  | some (Sum.inr p) => MvPolynomial.X p
  | none => 1

/-- Unfolded characterization of `specSubst`. -/
theorem specSubst_def {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (a : Fin n → k) :
    specSubst (l := l) a = fun o ↦
      Option.casesOn o 1 fun s ↦
        Sum.casesOn s (fun i ↦ MvPolynomial.C (a i)) (fun p ↦ MvPolynomial.X p) := by
  funext o
  rcases o with (_ | (i | p)) <;> rfl

/-- State coordinate `some (Sum.inl i)` of `specSubst a` is the constant polynomial `C (a i)`. -/
@[simp]
theorem specSubst_some_inl {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (a : Fin n → k) (i : Fin n) :
    specSubst (l := l) a (some (Sum.inl i)) = MvPolynomial.C (a i) := by
  rfl

/-- Parameter coordinate `some (Sum.inr p)` of `specSubst a` is the variable `X p`. -/
@[simp]
theorem specSubst_some_inr {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (a : Fin n → k) (p : ParamIdx l) :
    specSubst a (some (Sum.inr p)) = MvPolynomial.X p := by
  rfl

/-- Guard coordinate `none` of `specSubst a` is `1`. -/
@[simp]
theorem specSubst_none {k : Type*} [CommSemiring k] {n : ℕ} {l : Fin n → ℕ}
    (a : Fin n → k) :
    specSubst (l := l) a none = 1 := by
  rfl

/-- Evaluating a specialized polynomial `bind₁ (specSubst a) Q` at `b` equals evaluating `Q` at
`guardExtPoint (Sum.elim (algebraMap k K ∘ a) b) 1`. -/
@[simp]
theorem aeval_bind₁_specSubst {k K : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
    {n : ℕ} {l : Fin n → ℕ} (a : Fin n → k) (b : ParamIdx l → K)
    (Q : MvPolynomial (Option (Fin n ⊕ ParamIdx l)) k) :
    MvPolynomial.aeval b (MvPolynomial.bind₁ (specSubst a) Q) =
      MvPolynomial.aeval (guardExtPoint (Sum.elim (fun i ↦ algebraMap k K (a i)) b) 1) Q := by
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext o
  rcases o with (_ | (i | p)) <;> simp

/-- Pulling back the `K`-zero locus of an ideal `J` along `b ↦ guardExtPoint (Sum.elim a b) 1`
coincides with the `K`-zero locus of `Ideal.map (MvPolynomial.bind₁ (specSubst a)) J`. -/
theorem zeroLocus_map_bind₁_specSubst (K : Type*) {k : Type*} [Field k] [Field K]
    [Algebra k K] {n : ℕ} {l : Fin n → ℕ} (a : Fin n → k)
    (J : Ideal (MvPolynomial (Option (Fin n ⊕ ParamIdx l)) k)) :
    MvPolynomial.zeroLocus K (Ideal.map (MvPolynomial.bind₁ (specSubst a)) J) =
      {b : ParamIdx l → K |
        guardExtPoint (Sum.elim (fun i ↦ algebraMap k K (a i)) b) 1 ∈
          MvPolynomial.zeroLocus K J} := by
  ext b
  change b ∈ MvPolynomial.zeroLocus K _ ↔
    guardExtPoint (Sum.elim (fun i ↦ algebraMap k K (a i)) b) 1 ∈ MvPolynomial.zeroLocus K J
  rw [← Set.singleton_subset_iff, ← Set.singleton_subset_iff,
    MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal,
    MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal, Ideal.map_le_iff_le_comap]
  refine ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · simpa only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      aeval_bind₁_specSubst] using h hQ
  · simpa only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      aeval_bind₁_specSubst] using h hQ

/-- Over any field `K`, the coefficient set `coeffVariety a h f g` is an affine algebraic variety:
its defining ideal is obtained by substituting `x = a` and `z = 1` via `specSubst a` into a
defining ideal of the parameter-extended forward-invariant set. -/
theorem isAlgebraicVariety_coeffVariety {K : Type*} [Field K] {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (g : Fin m → MvPolynomial (Fin n) K) :
    IsAlgebraicVariety (coeffVariety a h f g) := by
  have hinv :
      IsAlgebraicVariety
        (invariantSet (polyEvalMap K (synthExtPoly h f))
          (MvPolynomial.zeroLocus K (Ideal.span (Set.range fun r ↦ synthTargetGen (g r))))) :=
    isAlgebraicVariety_invariantSet
      (isAlgebraicVariety_zeroLocus _) (isPolynomialMap_polyEvalMap _)
  rw [isAlgebraicVariety_def] at hinv ⊢
  obtain ⟨J, hJ⟩ := hinv
  refine ⟨Ideal.map (MvPolynomial.bind₁ (specSubst a)) J, ?_⟩
  rw [coeffVariety_eq_setOf_mem_invariantSet, hJ, zeroLocus_map_bind₁_specSubst]
  rfl

/-- Symbolic loop-synthesis procedure `GenerateLoops`: computes defining polynomials for the
structured coefficient variety by running `invariantSetAlg` on `(z g_1, ..., z g_m)` and
`synthExtPoly h f`, then substituting `(x, y, z) ↦ (a, y, 1)` via `specSubst a`. -/
def generateLoopsAlg {k : Type*} [CommRing k] [IsNoetherianRing k] {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → k) (h : MvPolynomial (Fin n) k)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k)
    (g : Fin m → MvPolynomial (Fin n) k) : Finset (MvPolynomial (ParamIdx l) k) := by
  classical
  exact (invariantSetAlg (List.ofFn fun r ↦ synthTargetGen (g r)) (synthExtPoly h f)).image
    (MvPolynomial.bind₁ (specSubst a))

/-- Underlying set of polynomials produced by `generateLoopsAlg`. -/
@[simp]
theorem coe_generateLoopsAlg {k : Type*} [CommRing k] [IsNoetherianRing k] {n m : ℕ}
    {l : Fin n → ℕ} (a : Fin n → k) (h : MvPolynomial (Fin n) k)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k)
    (g : Fin m → MvPolynomial (Fin n) k) :
    (generateLoopsAlg a h f g : Set (MvPolynomial (ParamIdx l) k)) =
      MvPolynomial.bind₁ (specSubst a) ''
        (invariantSetAlg (List.ofFn fun r ↦ synthTargetGen (g r)) (synthExtPoly h f) :
          Set (MvPolynomial (Option (Fin n ⊕ ParamIdx l)) k)) := by
  classical
  unfold generateLoopsAlg
  exact Finset.coe_image

/-- Membership characterization for `generateLoopsAlg`. -/
theorem mem_generateLoopsAlg_iff {k : Type*} [CommRing k] [IsNoetherianRing k] {n m : ℕ}
    {l : Fin n → ℕ} {a : Fin n → k} {h : MvPolynomial (Fin n) k}
    {f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k}
    {g : Fin m → MvPolynomial (Fin n) k} {P : MvPolynomial (ParamIdx l) k} :
    P ∈ generateLoopsAlg a h f g ↔
      ∃ Q ∈ invariantSetAlg (List.ofFn fun r ↦ synthTargetGen (g r)) (synthExtPoly h f),
        MvPolynomial.bind₁ (specSubst a) Q = P := by
  rw [← Finset.mem_coe, coe_generateLoopsAlg, Set.mem_image]
  simp only [Finset.mem_coe]

/-- Rational-input specialization of `generateLoopsAlg`. -/
def generateLoopsAlgQ {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → ℚ) (h : MvPolynomial (Fin n) ℚ)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) ℚ)
    (g : Fin m → MvPolynomial (Fin n) ℚ) : Finset (MvPolynomial (ParamIdx l) ℚ) :=
  generateLoopsAlg a h f g

/-- Unfolded characterization of `generateLoopsAlgQ`. -/
theorem generateLoopsAlgQ_def {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → ℚ) (h : MvPolynomial (Fin n) ℚ)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) ℚ)
    (g : Fin m → MvPolynomial (Fin n) ℚ) :
    generateLoopsAlgQ a h f g = generateLoopsAlg a h f g := by
  rfl

private lemma map_synthExtPoly {k K : Type*} [CommSemiring k] [CommSemiring K]
    (φ : k →+* K) {n : ℕ} {l : Fin n → ℕ}
    (h : MvPolynomial (Fin n) k)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k) :
    (fun o ↦ MvPolynomial.map φ (synthExtPoly h f o)) =
      synthExtPoly (MvPolynomial.map φ h) (fun i j ↦ MvPolynomial.map φ (f i j)) := by
  funext o
  rcases o with (_ | (i | p))
  · simp [synthExtPoly_def, MvPolynomial.map_rename]
  · simp [synthExtPoly_def, map_sum, MvPolynomial.map_rename]
  · simp [synthExtPoly_def]

private lemma map_synthTargetGen {k K : Type*} [CommSemiring k] [CommSemiring K]
    (φ : k →+* K) {n : ℕ} {l : Fin n → ℕ} (g : MvPolynomial (Fin n) k) :
    MvPolynomial.map φ (synthTargetGen (l := l) g) =
      synthTargetGen (l := l) (MvPolynomial.map φ g) := by
  simp [synthTargetGen_def, guardGen_def, MvPolynomial.map_rename]

/-- Soundness and completeness of `generateLoopsAlg` over any algebraically closed extension field
`K` of `k`: the `K`-zero locus of the polynomial set returned by `generateLoopsAlg a h f g` equals
the coefficient variety of the base-changed inputs over `K`. -/
theorem zeroLocus_generateLoopsAlg (K : Type*) {k : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → k) (h : MvPolynomial (Fin n) k)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) k)
    (g : Fin m → MvPolynomial (Fin n) k) :
    MvPolynomial.zeroLocus K
        (Ideal.span (generateLoopsAlg a h f g : Set (MvPolynomial (ParamIdx l) k))) =
      coeffVariety (fun i ↦ algebraMap k K (a i))
        (MvPolynomial.map (algebraMap k K) h)
        (fun i j ↦ MvPolynomial.map (algebraMap k K) (f i j))
        (fun r ↦ MvPolynomial.map (algebraMap k K) (g r)) := by
  rw [coe_generateLoopsAlg, ← Ideal.map_span, zeroLocus_map_bind₁_specSubst,
    zeroLocus_invariantSetAlg, coeffVariety_eq_setOf_mem_invariantSet]
  have hmap :
      polyEvalMap K (synthExtPoly h f) =
        polyEvalMap K
          (synthExtPoly (MvPolynomial.map (algebraMap k K) h)
            (fun i j ↦ MvPolynomial.map (algebraMap k K) (f i j))) := by
    rw [← polyEvalMap_map_algebraMap (K := K) (synthExtPoly h f),
      map_synthExtPoly (algebraMap k K) h f]
  have hzl :
      MvPolynomial.zeroLocus K
          (Ideal.span {p | p ∈ List.ofFn fun r ↦ synthTargetGen (l := l) (g r)}) =
        MvPolynomial.zeroLocus K
          (Ideal.span
            (Set.range fun r ↦
              synthTargetGen (l := l) (MvPolynomial.map (algebraMap k K) (g r)))) := by
    ext xz
    simp [MvPolynomial.zeroLocus_span, List.mem_ofFn, ← map_synthTargetGen,
      ← MvPolynomial.aeval_def]
  rw [hmap, hzl]

/-- Complex correctness of `generateLoopsAlgQ` on rational inputs `(a, h, f, g)`. -/
theorem zeroLocus_generateLoopsAlgQ {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → ℚ) (h : MvPolynomial (Fin n) ℚ)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) ℚ)
    (g : Fin m → MvPolynomial (Fin n) ℚ) :
    MvPolynomial.zeroLocus ℂ
        (Ideal.span (generateLoopsAlgQ a h f g : Set (MvPolynomial (ParamIdx l) ℚ))) =
      coeffVariety (fun i ↦ algebraMap ℚ ℂ (a i))
        (MvPolynomial.map (algebraMap ℚ ℂ) h)
        (fun i j ↦ MvPolynomial.map (algebraMap ℚ ℂ) (f i j))
        (fun r ↦ MvPolynomial.map (algebraMap ℚ ℂ) (g r)) :=
  zeroLocus_generateLoopsAlg ℂ a h f g

/-- Complex-guard correctness of `generateLoopsAlg`: for a complex guard polynomial `h` together
with rational initial state `a`, template `f`, and target invariants `g` lifted to `ℂ`, the complex
zero locus of `generateLoopsAlg` equals `coeffVariety`. -/
theorem zeroLocus_generateLoopsAlg_complex_guard {n m : ℕ} {l : Fin n → ℕ}
    (a : Fin n → ℚ) (h : MvPolynomial (Fin n) ℂ)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) ℚ)
    (g : Fin m → MvPolynomial (Fin n) ℚ) :
    MvPolynomial.zeroLocus ℂ
        (Ideal.span
          (generateLoopsAlg (fun i ↦ algebraMap ℚ ℂ (a i)) h
            (fun i j ↦ MvPolynomial.map (algebraMap ℚ ℂ) (f i j))
            (fun r ↦ MvPolynomial.map (algebraMap ℚ ℂ) (g r)) :
            Set (MvPolynomial (ParamIdx l) ℂ))) =
      coeffVariety (fun i ↦ algebraMap ℚ ℂ (a i)) h
        (fun i j ↦ MvPolynomial.map (algebraMap ℚ ℂ) (f i j))
        (fun r ↦ MvPolynomial.map (algebraMap ℚ ℂ) (g r)) := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.map_id] using
    zeroLocus_generateLoopsAlg ℂ (fun i ↦ algebraMap ℚ ℂ (a i)) h
      (fun i j ↦ MvPolynomial.map (algebraMap ℚ ℂ) (f i j))
      (fun r ↦ MvPolynomial.map (algebraMap ℚ ℂ) (g r))

end GenerateLoops

/-! ### Intended-domain non-vacuity of guarded loop synthesis -/

section GuardedNonVacuity

/-- Support size `l = (1)` for the one-variable guarded synthesis witness. -/
abbrev guardedExampleSupport : Fin 1 → ℕ :=
  fun _ ↦ 1

/-- Initial state `a = (0)` over `ℚ` for the guarded synthesis witness. -/
def guardedExampleInit : Fin 1 → ℚ :=
  ![0]

/-- Halting guard polynomial `h(x₁) = x₁ - 1` over `ℚ`. -/
def guardedExampleGuard : MvPolynomial (Fin 1) ℚ :=
  MvPolynomial.X 0 - 1

/-- One-term template `f₁,₁(x₁) = x₁ + 1` over `ℚ`, giving `F_b(x₁) = b (x₁ + 1)`. -/
def guardedExampleTemplate :
    (i : Fin 1) → Fin (guardedExampleSupport i) → MvPolynomial (Fin 1) ℚ :=
  fun i _ ↦ MvPolynomial.X i + 1

/-- Target invariant `g₁(x₁) = x₁ (x₁ - 1)` over `ℚ`. -/
def guardedExampleInv : Fin 1 → MvPolynomial (Fin 1) ℚ :=
  ![MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)]

/-- Concrete non-vacuity of guarded synthesis over `ℂ`: for `a = (0)`, guard `h(x₁) = x₁ - 1`,
template `F_b(x₁) = b(x₁ + 1)`, and target invariant `g(x₁) = x₁(x₁ - 1)`:
1. `b = 1` lies in the guarded `coeffVariety` (and in the complex zero locus of
   `generateLoopsAlgQ`), because the loop visits `0` and halts at `1` where `h(1) = 0`;
2. `b = 1` does not lie in the unguarded `coeffVariety` (`guard = 1`), because step `2` of the
   unguarded orbit reaches `2` where `g(2) = 2 ≠ 0`;
3. `b = 2` does not lie in the guarded `coeffVariety` (nor in the complex zero locus of
   `generateLoopsAlgQ`), because `h(0) = -1 ≠ 0` while step `1` reaches `2` with `g(2) = 2 ≠ 0`. -/
theorem guarded_synthesis_nonvacuous :
    let aC : Fin 1 → ℂ := fun i ↦ algebraMap ℚ ℂ (guardedExampleInit i)
    let hC : MvPolynomial (Fin 1) ℂ := MvPolynomial.map (algebraMap ℚ ℂ) guardedExampleGuard
    let fC : (i : Fin 1) → Fin (guardedExampleSupport i) → MvPolynomial (Fin 1) ℂ :=
      fun i j ↦ MvPolynomial.map (algebraMap ℚ ℂ) (guardedExampleTemplate i j)
    let gC : Fin 1 → MvPolynomial (Fin 1) ℂ :=
      fun r ↦ MvPolynomial.map (algebraMap ℚ ℂ) (guardedExampleInv r)
    let b₁ : ParamIdx guardedExampleSupport → ℂ := fun _ ↦ 1
    let b₂ : ParamIdx guardedExampleSupport → ℂ := fun _ ↦ 2
    b₁ ∈ coeffVariety aC hC fC gC ∧
      b₁ ∉ coeffVariety aC 1 fC gC ∧
      b₂ ∉ coeffVariety aC hC fC gC ∧
      b₁ ∈ MvPolynomial.zeroLocus ℂ
        (Ideal.span
          (generateLoopsAlgQ guardedExampleInit guardedExampleGuard guardedExampleTemplate
            guardedExampleInv : Set (MvPolynomial (ParamIdx guardedExampleSupport) ℚ))) ∧
      b₂ ∉ MvPolynomial.zeroLocus ℂ
        (Ideal.span
          (generateLoopsAlgQ guardedExampleInit guardedExampleGuard guardedExampleTemplate
            guardedExampleInv : Set (MvPolynomial (ParamIdx guardedExampleSupport) ℚ))) := by
  intro aC hC fC gC b₁ b₂
  have ha0 : aC 0 = 0 := by
    simp [aC, guardedExampleInit]
  have hf00 : fC 0 0 = MvPolynomial.X 0 + 1 := by
    simp [fC, guardedExampleTemplate]
  have hhC : hC = MvPolynomial.X 0 - 1 := by
    simp [hC, guardedExampleGuard]
  have hg0 : gC 0 = MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) := by
    simp [gC, guardedExampleInv]
  have hstep1_b1 : (structuredLoop aC hC fC b₁).orbit 1 0 = 1 := by
    rw [PolynomialLoop.orbit_succ _ 0, PolynomialLoop.orbit_zero]
    simp only [structuredLoop_init, structuredLoop_evalUpdate, structuredMap_apply,
      Fin.sum_univ_one, b₁, hf00, map_add, map_one, MvPolynomial.eval_X, ha0]
    norm_num
  have hstep1_ung : (structuredLoop aC 1 fC b₁).orbit 1 0 = 1 := by
    rw [PolynomialLoop.orbit_succ _ 0, PolynomialLoop.orbit_zero]
    simp only [structuredLoop_init, structuredLoop_evalUpdate, structuredMap_apply,
      Fin.sum_univ_one, b₁, hf00, map_add, map_one, MvPolynomial.eval_X, ha0]
    norm_num
  have hstep2_ung : (structuredLoop aC 1 fC b₁).orbit 2 0 = 2 := by
    rw [PolynomialLoop.orbit_succ _ 1]
    simp only [structuredLoop_evalUpdate, structuredMap_apply, Fin.sum_univ_one, b₁, hf00,
      map_add, map_one, MvPolynomial.eval_X, hstep1_ung]
    norm_num
  have hstep1_b2 : (structuredLoop aC hC fC b₂).orbit 1 0 = 2 := by
    rw [PolynomialLoop.orbit_succ _ 0, PolynomialLoop.orbit_zero]
    simp only [structuredLoop_init, structuredLoop_evalUpdate, structuredMap_apply,
      Fin.sum_univ_one, b₂, hf00, map_add, map_one, MvPolynomial.eval_X, ha0]
    norm_num
  have hb1_mem : b₁ ∈ coeffVariety aC hC fC gC := by
    rw [mem_coeffVariety_iff]
    intro r
    rw [Fin.eq_zero r, mem_invariantIdeal_iff, isLoopInvariant_def]
    right
    refine ⟨1, ?_, ?_, fun l hl ↦ ?_⟩
    · rw [hg0]
      simp only [map_mul, map_sub, map_one, MvPolynomial.eval_X, hstep1_b1]
      norm_num
    · rw [structuredLoop_guard]
      nth_rw 2 [hhC]
      simp only [map_sub, map_one, MvPolynomial.eval_X, hstep1_b1]
      norm_num
    · obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
      simp [hg0, hhC, ha0]
  have hb1_not_ung : b₁ ∉ coeffVariety aC 1 fC gC := by
    rw [mem_coeffVariety_iff]
    intro hall
    have hinv := hall 0
    rw [mem_invariantIdeal_iff, isLoopInvariant_iff_forall_guard] at hinv
    have hev := hinv 2 fun l _ ↦ by simp
    rw [hg0] at hev
    simp only [map_mul, map_sub, map_one, MvPolynomial.eval_X, hstep2_ung] at hev
    norm_num at hev
  have hb2_not_mem : b₂ ∉ coeffVariety aC hC fC gC := by
    rw [mem_coeffVariety_iff]
    intro hall
    have hinv := hall 0
    rw [mem_invariantIdeal_iff, isLoopInvariant_iff_forall_guard] at hinv
    have hev := hinv 1 fun l hl ↦ by
      obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
      simp [hhC, ha0]
    rw [hg0] at hev
    simp only [map_mul, map_sub, map_one, MvPolynomial.eval_X, hstep1_b2] at hev
    norm_num at hev
  have hzl := zeroLocus_generateLoopsAlgQ guardedExampleInit guardedExampleGuard
    guardedExampleTemplate guardedExampleInv
  exact ⟨hb1_mem, hb1_not_ung, hb2_not_mem, hzl.symm ▸ hb1_mem, hzl.symm ▸ hb2_not_mem⟩

end GuardedNonVacuity

end

end Papers.arxiv_2505_00620
