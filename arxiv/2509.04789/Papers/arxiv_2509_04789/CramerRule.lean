module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sudip Bera, "A graph-theoretic proof of Cramer's rule", arXiv:2509.04789 (v1),
https://arxiv.org/abs/2509.04789v1 (DOI: 10.22049/cco.2025.30706.2586). Original paper copyright (c)
2025 Sudip Bera, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2509_04789.PathSystems
public import Papers.arxiv_2509_04789.CramerDigraph

/-!
# Graph-Theoretic Proof of Cramer's Rule and Worked `3 × 3` Example

This module completes the formalization of Sudip Bera's combinatorial proof of Cramer's rule
(`arXiv:2509.04789v1`), all within `namespace Papers.arxiv_2509_04789`:

1. **Vertex-disjoint path-system bijection between $\Gamma \setminus \{X\}$ and $\Gamma$**:
   - `extendPathTuple` and `extendSignedPathTuple` lift a path system $\mathcal{P}$ from
     `cramerInducedDigraph n` ($\Gamma \setminus \{X\}$) to `cramerDigraph n` ($\Gamma$) and
     append the sink arc $\overrightarrow{B_i X}$ to the path terminating at $B_i$ (the component
     indexed by $r = \sigma^{-1}(i)$).
   - `isNonIntersecting_extendPathTuple` and `eq_extendPathTuple_of_isNonIntersecting` prove that
     extension preserves vertex-disjointness and that every vertex-disjoint path system in $\Gamma$
     from $A = \{A_1, \dots, A_n\}$ to $B = \{B_1, \dots, B_{i-1}, X, B_{i+1}, \dots, B_n\}$ arises
     uniquely in this way, yielding the explicit bijection `vdCramerEquiv`.
   - `sign_vdCramerEquiv`, `pathTupleWeight_vdCramerEquiv`, and
     `sum_vdPathSystem_cramerDigraph_eq_mul` establish $\mathrm{sgn}(\bar{\mathcal{P}}) =
     \mathrm{sgn}(\mathcal{P})$, $w(\bar{\mathcal{P}}) = x_i w(\mathcal{P})$, and the weighted
     sum identity over $VD(\Gamma)$ and $VD(\Gamma \setminus \{X\})$.
2. **Cramer's rule**:
   - `det_updateCol_eq_mul_det` proves $\det(A_i) = x_i \det(A)$ for any linear system
     $A *ᵥ x = b$ over any commutative ring `R`.
   - `cramers_rule` proves $x_i = \det(A_i) / \det(A)$ over any field `K` when $\det(A) \neq 0$.
3. **Worked `n = 3`, `i = 1` example and non-vacuity check**:
   - `example_dim3_sum_vdPathSystem` and `example_dim3_det_updateCol_eq_mul_det` formalize the
     $n = 3$, $i = 1$ demonstration for $\det(A_1) = x_1 \det(A)$.
   - `exists_nondegenerate_cramers_rule_dim3` exhibits a concrete non-diagonal invertible `3 × 3`
     system over `ℚ` satisfying `A *ᵥ x = b` and `A.det ≠ 0`.

## Main declarations

* `Papers.arxiv_2509_04789.extendPathTuple`,
  `Papers.arxiv_2509_04789.extendSignedPathTuple`,
  `Papers.arxiv_2509_04789.vdCramerEquiv`
* `Papers.arxiv_2509_04789.sum_vdPathSystem_cramerDigraph_eq_mul`
* `Papers.arxiv_2509_04789.det_updateCol_eq_mul_det`,
  `Papers.arxiv_2509_04789.cramers_rule`
* `Papers.arxiv_2509_04789.example_dim3_sum_vdPathSystem`,
  `Papers.arxiv_2509_04789.example_dim3_det_updateCol_eq_mul_det`,
  `Papers.arxiv_2509_04789.exists_nondegenerate_cramers_rule_dim3`

## Source correspondence

* Sudip Bera, *A graph-theoretic proof of Cramer's rule*, `arXiv:2509.04789v1`
  (`Cramers-1.tex`):
  * Proof of Cramer's rule, vertex-disjoint bijection between $VD(\Gamma \setminus \{X\})$ and
    $VD(\Gamma)$, sign and weight relations, and sum factorization (lines 241–245):
    `canonicalInducedPathTuple`, `extendPathTuple`, `extendSignedPathTuple`,
    `isNonIntersecting_extendPathTuple`, `eq_extendPathTuple_of_isNonIntersecting`, `vdCramerEquiv`,
    `sign_vdCramerEquiv`, `pathTupleWeight_vdCramerEquiv`,
    `sum_vdPathSystem_cramerDigraph_eq_mul`.
  * Proof objective $x_i \det(A) = \det(A_i)$ (lines 200, 244–245) and Theorem (Cramer's rule,
    lines 86–91): `det_updateCol_eq_mul_det`, `cramers_rule`.
  * Example ($n = 3$, $i = 1$) and Figure 2 (`\label{fig:cramer}`, lines 249–339):
    `example_dim3_sum_vdPathSystem`, `example_dim3_det_updateCol_eq_mul_det`,
    `exists_nondegenerate_cramers_rule_dim3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_04789

open Finset TauCeti

open scoped Matrix

/-! ### Bijection between vertex-disjoint path systems of `Γ \ {X}` and `Γ` -/

section VertexDisjointBijection

/-- Canonical `n`-tuple of single-arc walks `r ↦ cramerInducedEdge r (σ r)` in
`cramerInducedDigraph n` for a permutation `σ : Equiv.Perm (Fin n)`. -/
def canonicalInducedPathTuple (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ :=
  fun r ↦ cramerInducedEdge r (σ r)

theorem canonicalInducedPathTuple_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    canonicalInducedPathTuple n σ = fun r ↦ cramerInducedEdge r (σ r) := by rfl

@[simp, grind =]
theorem canonicalInducedPathTuple_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    canonicalInducedPathTuple n σ r = cramerInducedEdge r (σ r) := by rfl

/-- Every `PathTuple` in `cramerInducedDigraph n` from `cramerInducedInitial n` to
`cramerInducedTerminal n` equals `canonicalInducedPathTuple n σ`. -/
theorem eq_canonicalInducedPathTuple {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) :
    P = canonicalInducedPathTuple n σ := by
  funext r
  exact eq_cramerInducedEdge r (σ r) (P r)

/-- Every `PathTuple` in `cramerInducedDigraph n` from `cramerInducedInitial n` to
`cramerInducedTerminal n` is vertex-disjoint (`TauCeti.IsNonIntersecting`). -/
theorem isNonIntersecting_cramerInduced {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) :
    IsNonIntersecting P := by
  rw [eq_canonicalInducedPathTuple P, isNonIntersecting_iff]
  intro r₁ r₂ hne
  rw [areVertexDisjoint_iff]
  intro v hv₁ hv₂
  rw [canonicalInducedPathTuple_apply, vertices_cramerInducedEdge] at hv₁ hv₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
  rcases hv₁ with rfl | rfl
  · rcases hv₂ with h | h
    · exact hne (cramerInducedInitial_inj.mp h)
    · exact cramerInducedInitial_ne_cramerInducedTerminal r₁ (σ r₂) h
  · rcases hv₂ with h | h
    · exact cramerInducedTerminal_ne_cramerInducedInitial (σ r₁) r₂ h
    · exact hne (σ.injective (cramerInducedTerminal_inj.mp h))

/-- Lift a directed walk in `cramerInducedDigraph n` between `cramerInducedInitial n r` and
`cramerInducedTerminal n c` to a walk `cramerInitial n r → .mid c` in `cramerDigraph n`. -/
def liftInducedCramerWalk {n : ℕ} {r c : Fin n}
    (p : ArrowWalk (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n r) (cramerInducedTerminal n c)) :
    ArrowWalk (cramerDigraph n).AdjHom (cramerInitial n r) (.mid c) :=
  liftInducedWalk p

theorem liftInducedCramerWalk_def {n : ℕ} {r c : Fin n}
    (p : ArrowWalk (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n r) (cramerInducedTerminal n c)) :
    liftInducedCramerWalk p = liftInducedWalk p := by rfl

@[simp, grind =]
theorem pathWeight_liftInducedCramerWalk {n : ℕ} {R : Type*} [Monoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) {r c : Fin n}
    (p : ArrowWalk (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n r) (cramerInducedTerminal n c)) :
    pathWeight (cramerEdgeWeight A x) (liftInducedCramerWalk p) =
      pathWeight (cramerInducedEdgeWeight A x) p :=
  pathWeight_liftInducedWalk A x p

@[simp, grind =]
theorem vertices_liftInducedCramerWalk {n : ℕ} {r c : Fin n}
    (p : ArrowWalk (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n r) (cramerInducedTerminal n c)) :
    (liftInducedCramerWalk p).vertices = [.source r, .mid c] := by
  have h : (liftInducedCramerWalk p :
      ArrowWalk (cramerDigraph n).AdjHom (.source r) (.mid c)) = cramerEdgeSourceMid r c :=
    eq_cramerEdgeSourceMid r c _
  exact (congrArg (fun (q : ArrowWalk (cramerDigraph n).AdjHom (.source r) (.mid c)) ↦
    q.vertices) h).trans (vertices_cramerEdgeSourceMid r c)

private lemma cramerDigraph_source_mid_subsingleton {n : ℕ} {r c : Fin n}
    (p q : ArrowWalk (cramerDigraph n).AdjHom (cramerInitial n r) (.mid c)) : p = q :=
  (eq_cramerEdgeSourceMid r c p).trans (eq_cramerEdgeSourceMid r c q).symm

/-- Extend a path tuple `P` in `cramerInducedDigraph n` to `cramerDigraph n` with terminal tuple
`cramerTerminal i`: lift each walk `P r` into `cramerDigraph n` and append the sink arc
`cramerEdgeMidSink (σ r)` on the unique index `r` satisfying `σ r = i`. -/
def extendPathTuple {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) :
    PathTuple (cramerDigraph n).AdjHom (cramerInitial n) (cramerTerminal i) σ :=
  fun r ↦
    if h : σ r = i then
      ArrowWalk.castTarget (by rw [h, cramerTerminal_self])
        ((liftInducedCramerWalk (P r)).comp (cramerEdgeMidSink (σ r)))
    else
      ArrowWalk.castTarget (cramerTerminal_of_ne h).symm (liftInducedCramerWalk (P r))

theorem extendPathTuple_apply_eq {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) {r : Fin n} (h : σ r = i) :
    extendPathTuple i P r =
      ArrowWalk.castTarget (by rw [h, cramerTerminal_self])
        ((liftInducedCramerWalk (P r)).comp (cramerEdgeMidSink (σ r))) := by
  simp [extendPathTuple, h]

theorem extendPathTuple_apply_ne {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) {r : Fin n} (h : σ r ≠ i) :
    extendPathTuple i P r =
      ArrowWalk.castTarget (cramerTerminal_of_ne h).symm (liftInducedCramerWalk (P r)) := by
  simp [extendPathTuple, h]

@[simp, grind =]
theorem vertices_extendPathTuple_eq {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) {r : Fin n} (h : σ r = i) :
    (extendPathTuple i P r).vertices = [.source r, .mid i, .sink] := by
  rw [extendPathTuple_apply_eq i P h, ArrowWalk.vertices_castTarget, ArrowWalk.vertices_comp,
    vertices_liftInducedCramerWalk, vertices_cramerEdgeMidSink, h]
  rfl

@[simp, grind =]
theorem vertices_extendPathTuple_ne {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) {r : Fin n} (h : σ r ≠ i) :
    (extendPathTuple i P r).vertices = [.source r, .mid (σ r)] := by
  rw [extendPathTuple_apply_ne i P h, ArrowWalk.vertices_castTarget,
    vertices_liftInducedCramerWalk]

/-- Extending a path tuple `P` from `cramerInducedDigraph n` to `cramerDigraph n` scales its
multiplicative weight by `x i`. -/
@[simp, grind =]
theorem pathTupleWeight_extendPathTuple {n : ℕ} {R : Type*} [CommMonoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) :
    pathTupleWeight (cramerEdgeWeight A x) (extendPathTuple i P) =
      x i * pathTupleWeight (cramerInducedEdgeWeight A x) P := by
  have hfactor : ∀ r : Fin n,
      pathWeight (cramerEdgeWeight A x) (extendPathTuple i P r) =
        pathWeight (cramerInducedEdgeWeight A x) (P r) *
          (if r = σ.symm i then x i else 1) := by
    intro r
    by_cases h : σ r = i
    · have hr : r = σ.symm i := (Equiv.eq_symm_apply σ).mpr h
      have hx : x (σ r) = x i := congrArg x h
      rw [extendPathTuple_apply_eq i P h, pathWeight_castTarget, pathWeight_comp,
        pathWeight_liftInducedCramerWalk, pathWeight_cramerEdgeMidSink, hx,
        ite_eq_left_iff.mpr (fun hne ↦ (hne hr).elim)]
    · have hr : r ≠ σ.symm i := fun h' ↦ h ((Equiv.eq_symm_apply σ).mp h')
      rw [extendPathTuple_apply_ne i P h, pathWeight_castTarget,
        pathWeight_liftInducedCramerWalk, ite_eq_right_iff.mpr (fun h' ↦ (hr h').elim), mul_one]
  simp only [pathTupleWeight_def]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ _)).elim), mul_comm]

/-- For any induced path tuple `P` in `cramerInducedDigraph n`, `extendPathTuple i P` is
vertex-disjoint in `cramerDigraph n`. -/
theorem isNonIntersecting_extendPathTuple {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (P : PathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n) σ) :
    IsNonIntersecting (extendPathTuple i P) := by
  rw [isNonIntersecting_iff]
  intro r₁ r₂ hne
  rw [areVertexDisjoint_iff]
  intro v hv₁ hv₂
  by_cases h₁ : σ r₁ = i
  · have h₂ : σ r₂ ≠ i := fun h₂ ↦ hne (σ.injective (h₁.trans h₂.symm))
    rw [vertices_extendPathTuple_eq i P h₁] at hv₁
    rw [vertices_extendPathTuple_ne i P h₂] at hv₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
    rcases hv₁ with rfl | rfl | rfl
    · rcases hv₂ with h | h
      · exact hne (CramerVertex.source.inj h)
      · nomatch h
    · rcases hv₂ with h | h
      · nomatch h
      · exact h₂ (CramerVertex.mid.inj h).symm
    · rcases hv₂ with h | h <;> nomatch h
  · rw [vertices_extendPathTuple_ne i P h₁] at hv₁
    by_cases h₂ : σ r₂ = i
    · rw [vertices_extendPathTuple_eq i P h₂] at hv₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl
      · rcases hv₂ with h | h | h
        · exact hne (CramerVertex.source.inj h)
        · nomatch h
        · nomatch h
      · rcases hv₂ with h | h | h
        · nomatch h
        · exact h₁ (CramerVertex.mid.inj h)
        · nomatch h
    · rw [vertices_extendPathTuple_ne i P h₂] at hv₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl
      · rcases hv₂ with h | h
        · exact hne (CramerVertex.source.inj h)
        · nomatch h
      · rcases hv₂ with h | h
        · nomatch h
        · exact hne (σ.injective (CramerVertex.mid.inj h))

private lemma arrowWalk_castTarget_eq_iff {V : Type*} {Q : V → V → Type*} {s t₁ t₂ : V}
    (h : t₁ = t₂) (p : ArrowWalk Q s t₂) (q : ArrowWalk Q s t₁) :
    p = ArrowWalk.castTarget h q ↔ ArrowWalk.castTarget h.symm p = q := by
  subst h
  simp [ArrowWalk.castTarget_rfl]

/-- Any vertex-disjoint path tuple `Q` in `cramerDigraph n` from `cramerInitial n` to
`cramerTerminal i` must send the path terminating at `sink` through `mid i`, and therefore equals
`extendPathTuple i (canonicalInducedPathTuple n σ)`. -/
theorem eq_extendPathTuple_of_isNonIntersecting {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    {Q : PathTuple (cramerDigraph n).AdjHom (cramerInitial n) (cramerTerminal i) σ}
    (hQ : IsNonIntersecting Q) :
    Q = extendPathTuple i (canonicalInducedPathTuple n σ) := by
  funext r
  by_cases hr : σ r = i
  · rw [extendPathTuple_apply_eq i _ hr, arrowWalk_castTarget_eq_iff]
    let p : ArrowWalk (cramerDigraph n).AdjHom (.source r) .sink :=
      ArrowWalk.castTarget (by rw [hr, cramerTerminal_self]) (Q r)
    set k : Fin n := (cramerSourceSinkEquiv r).symm p
    have hp : p = cramerTwoStepPath r k := eq_cramerTwoStepPath p
    have hk : k = σ r := by
      by_contra hk
      have hk_ne_i : k ≠ i := hr ▸ hk
      let r' : Fin n := σ.symm k
      have hr'_apply : σ r' = k := σ.apply_symm_apply k
      have hr'_ne_i : σ r' ≠ i := hr'_apply.symm ▸ hk_ne_i
      have hne : r ≠ r' := fun hrr' ↦ hk_ne_i (by simpa [r', hrr'] using hr)
      have hdisj : AreVertexDisjoint (Q r) (Q r') := (isNonIntersecting_iff.mp hQ) hne
      have hmem₁ : CramerVertex.mid k ∈ (Q r).vertices := by
        have hvp : (Q r).vertices = p.vertices := (ArrowWalk.vertices_castTarget _ (Q r)).symm
        rw [hvp, hp, vertices_cramerTwoStepPath]
        simp
      have hmem₂ : CramerVertex.mid k ∈ (Q r').vertices := by
        have hq' :
            (ArrowWalk.castTarget (cramerTerminal_of_ne hr'_ne_i) (Q r') :
              ArrowWalk (cramerDigraph n).AdjHom (.source r') (.mid (σ r'))) =
              cramerEdgeSourceMid r' (σ r') :=
          eq_cramerEdgeSourceMid r' (σ r') _
        have hvq' : (Q r').vertices = [.source r', .mid (σ r')] :=
          (ArrowWalk.vertices_castTarget _ (Q r')).symm.trans
            ((congrArg (fun (w : ArrowWalk (cramerDigraph n).AdjHom (.source r') (.mid (σ r'))) ↦
              w.vertices) hq').trans (vertices_cramerEdgeSourceMid r' (σ r')))
        rw [hvq', hr'_apply]
        simp
      exact (areVertexDisjoint_iff.mp hdisj _ hmem₁) hmem₂
    have hpr : p = cramerTwoStepPath r (σ r) := hp.trans (by rw [hk])
    have hrhs :
        ((liftInducedCramerWalk (canonicalInducedPathTuple n σ r)).comp
            (cramerEdgeMidSink (σ r)) :
          ArrowWalk (cramerDigraph n).AdjHom (.source r) .sink) =
          cramerTwoStepPath r (σ r) := by
      have hmid :
          (liftInducedCramerWalk (canonicalInducedPathTuple n σ r) :
            ArrowWalk (cramerDigraph n).AdjHom (.source r) (.mid (σ r))) =
            cramerEdgeSourceMid r (σ r) :=
        eq_cramerEdgeSourceMid r (σ r) _
      exact (congrArg
        (fun (q : ArrowWalk (cramerDigraph n).AdjHom (.source r) (.mid (σ r))) ↦
          q.comp (cramerEdgeMidSink (σ r))) hmid).trans (cramerTwoStepPath_def r (σ r)).symm
    exact hpr.trans hrhs.symm
  · rw [extendPathTuple_apply_ne i _ hr, arrowWalk_castTarget_eq_iff]
    exact cramerDigraph_source_mid_subsingleton _ _

/-- A path tuple `Q` in `cramerDigraph n` from `cramerInitial n` to `cramerTerminal i` is
vertex-disjoint if and only if it is the extension of `canonicalInducedPathTuple n σ`. -/
theorem isNonIntersecting_cramerDigraph_iff {n : ℕ} (i : Fin n) {σ : Equiv.Perm (Fin n)}
    (Q : PathTuple (cramerDigraph n).AdjHom (cramerInitial n) (cramerTerminal i) σ) :
    IsNonIntersecting Q ↔ Q = extendPathTuple i (canonicalInducedPathTuple n σ) :=
  ⟨eq_extendPathTuple_of_isNonIntersecting i, fun h ↦ by
    rw [h]
    exact isNonIntersecting_extendPathTuple i _⟩

/-- Map signed path systems `(σ, P)` from `cramerInducedDigraph n` to `cramerDigraph n` by
keeping the permutation `σ` and applying `extendPathTuple i P`. -/
@[expose] def extendSignedPathTuple {n : ℕ} (i : Fin n)
    (p : SignedPathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n)) :
    SignedPathTuple (cramerDigraph n).AdjHom (cramerInitial n) (cramerTerminal i) :=
  ⟨p.1, extendPathTuple i p.2⟩

theorem extendSignedPathTuple_def {n : ℕ} (i : Fin n)
    (p : SignedPathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n)) :
    extendSignedPathTuple i p = ⟨p.1, extendPathTuple i p.2⟩ := by rfl

@[simp, grind =]
theorem fst_extendSignedPathTuple {n : ℕ} (i : Fin n)
    (p : SignedPathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n)) :
    (extendSignedPathTuple i p).1 = p.1 := by rfl

@[simp, grind =]
theorem snd_extendSignedPathTuple {n : ℕ} (i : Fin n)
    (p : SignedPathTuple (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n) (cramerInducedTerminal n)) :
    (extendSignedPathTuple i p).2 = extendPathTuple i p.2 := by rfl

/-- `extendSignedPathTuple i` is injective. -/
theorem extendSignedPathTuple_injective {n : ℕ} (i : Fin n) :
    Function.Injective (extendSignedPathTuple (n := n) i) := by
  rintro ⟨σ₁, P₁⟩ ⟨σ₂, P₂⟩ h
  have hfst : σ₁ = σ₂ := congrArg Sigma.fst h
  subst hfst
  rw [eq_canonicalInducedPathTuple P₁, eq_canonicalInducedPathTuple P₂]

/-- Explicit bijection between vertex-disjoint signed path systems in `cramerInducedDigraph n`
(`Γ \ {X}`) and vertex-disjoint signed path systems in `cramerDigraph n` (`Γ`) with terminal
tuple `cramerTerminal i`. -/
noncomputable def vdCramerEquiv {n : ℕ} (i : Fin n) :
    {p // p ∈ digraphVdPathSystemFinset (isAcyclic_cramerInducedDigraph n)
      (cramerInducedInitial n) (cramerInducedTerminal n)} ≃
    {q // q ∈ digraphVdPathSystemFinset (isAcyclic_cramerDigraph n)
      (cramerInitial n) (cramerTerminal i)} where
  toFun p :=
    ⟨extendSignedPathTuple i p.1,
      (mem_digraphVdPathSystemFinset (isAcyclic_cramerDigraph n)).mpr
        (isNonIntersecting_extendPathTuple i p.1.2)⟩
  invFun q :=
    ⟨⟨q.1.1, canonicalInducedPathTuple n q.1.1⟩,
      (mem_digraphVdPathSystemFinset (isAcyclic_cramerInducedDigraph n)).mpr
        (isNonIntersecting_cramerInduced _)⟩
  left_inv p := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    exact (eq_canonicalInducedPathTuple p.1.2).symm
  right_inv q := by
    have hq : IsNonIntersecting q.1.2 :=
      (mem_digraphVdPathSystemFinset (isAcyclic_cramerDigraph n)).mp q.2
    exact Subtype.ext
      (Sigma.ext rfl (heq_of_eq (eq_extendPathTuple_of_isNonIntersecting i hq).symm))

/-- `vdCramerEquiv i` preserves the underlying permutation `σ` and hence its sign `sgn(σ)`. -/
theorem sign_vdCramerEquiv {n : ℕ} (i : Fin n)
    (p : {p // p ∈ digraphVdPathSystemFinset (isAcyclic_cramerInducedDigraph n)
      (cramerInducedInitial n) (cramerInducedTerminal n)}) :
    Equiv.Perm.sign (vdCramerEquiv i p).1.1 = Equiv.Perm.sign p.1.1 := by
  rfl

/-- `vdCramerEquiv i` scales the path-system weight by `x i`. -/
theorem pathTupleWeight_vdCramerEquiv {n : ℕ} {R : Type*} [CommMonoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (i : Fin n)
    (p : {p // p ∈ digraphVdPathSystemFinset (isAcyclic_cramerInducedDigraph n)
      (cramerInducedInitial n) (cramerInducedTerminal n)}) :
    pathTupleWeight (cramerEdgeWeight A x) (vdCramerEquiv i p).1.2 =
      x i * pathTupleWeight (cramerInducedEdgeWeight A x) p.1.2 :=
  pathTupleWeight_extendPathTuple A x i p.1.2

/-- The signed sum of path-system weights over `VD(Γ)` equals `x i` times the signed sum of
path-system weights over `VD(Γ \ {X})`. -/
theorem sum_vdPathSystem_cramerDigraph_eq_mul {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (i : Fin n) :
    (∑ q ∈ digraphVdPathSystemFinset (isAcyclic_cramerDigraph n)
        (cramerInitial n) (cramerTerminal i),
      Equiv.Perm.sign q.1 • pathTupleWeight (cramerEdgeWeight A x) q.2) =
    x i *
      (∑ p ∈ digraphVdPathSystemFinset (isAcyclic_cramerInducedDigraph n)
          (cramerInducedInitial n) (cramerInducedTerminal n),
        Equiv.Perm.sign p.1 • pathTupleWeight (cramerInducedEdgeWeight A x) p.2) := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun p _ ↦ extendSignedPathTuple i p)
    (fun p _ ↦
      (mem_digraphVdPathSystemFinset (isAcyclic_cramerDigraph n)).mpr
        (isNonIntersecting_extendPathTuple i p.2))
    (fun p₁ _ p₂ _ h ↦ extendSignedPathTuple_injective i h)
    (fun q hq ↦ ?_)
    (fun p _ ↦ ?_)
  · refine ⟨⟨q.1, canonicalInducedPathTuple n q.1⟩,
      (mem_digraphVdPathSystemFinset (isAcyclic_cramerInducedDigraph n)).mpr
        (isNonIntersecting_cramerInduced _), ?_⟩
    have hq' : IsNonIntersecting q.2 :=
      (mem_digraphVdPathSystemFinset (isAcyclic_cramerDigraph n)).mp hq
    exact Sigma.ext rfl (heq_of_eq (eq_extendPathTuple_of_isNonIntersecting i hq').symm)
  · change
      x i * Equiv.Perm.sign p.1 • pathTupleWeight (cramerInducedEdgeWeight A x) p.2 =
        Equiv.Perm.sign p.1 • pathTupleWeight (cramerEdgeWeight A x) (extendPathTuple i p.2)
    rw [pathTupleWeight_extendPathTuple, mul_smul_comm]

end VertexDisjointBijection

/-! ### Cramer's rule -/

section CramerRule

/-- Commutative-ring form of Cramer's rule: for any `n × n` matrix `A` over a commutative ring `R`,
solution vector `x`, and right-hand side `b` with `A *ᵥ x = b`, replacing the `i`-th column of `A`
by `b` yields `(A.updateCol i b).det = x i * A.det`. -/
theorem det_updateCol_eq_mul_det {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {x b : Fin n → R} (hAx : A *ᵥ x = b) (i : Fin n) :
    (A.updateCol i b).det = x i * A.det := by
  have hAi :
      digraphPathMatrix (isAcyclic_cramerDigraph n) (cramerEdgeWeight A x)
        (cramerInitial n) (cramerTerminal i) = A.updateCol i b := by
    rw [digraphPathMatrix_def]
    exact cramerPathMatrix_eq_updateCol hAx i
  have hA :
      digraphPathMatrix (isAcyclic_cramerInducedDigraph n) (cramerInducedEdgeWeight A x)
        (cramerInducedInitial n) (cramerInducedTerminal n) = A := by
    rw [digraphPathMatrix_def]
    exact cramerInducedPathMatrix_eq A x
  rw [← hAi, det_digraphPathMatrix_eq_sum_vdPathSystemFinset,
    sum_vdPathSystem_cramerDigraph_eq_mul, ← det_digraphPathMatrix_eq_sum_vdPathSystemFinset, hA]

/-- **Cramer's rule**: for a system of `n` linear equations in `n` unknowns `A *ᵥ x = b` over a
field `K` with `A.det ≠ 0`, each coordinate `x i` equals `(A.updateCol i b).det / A.det`. -/
theorem cramers_rule {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) {x b : Fin n → K} (hAx : A *ᵥ x = b)
    (hdet : A.det ≠ 0) (i : Fin n) :
    x i = (A.updateCol i b).det / A.det :=
  eq_div_of_mul_eq hdet (det_updateCol_eq_mul_det A hAx i).symm

end CramerRule

/-! ### Example (`n = 3`, `i = 1`) and concrete non-vacuity check -/

section Dim3Example

/-- Sum identity over vertex-disjoint path systems in the `n = 3`, `i = 1` (`0 : Fin 3`)
illustration (`cramerDigraph 3` with initial set `{A₁, A₂, A₃}` and terminal set `{X, B₂, B₃}`).
-/
theorem example_dim3_sum_vdPathSystem {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (x : Fin 3 → R) :
    (∑ q ∈ digraphVdPathSystemFinset (isAcyclic_cramerDigraph 3)
        (cramerInitial 3) (cramerTerminal (0 : Fin 3)),
      Equiv.Perm.sign q.1 • pathTupleWeight (cramerEdgeWeight A x) q.2) =
    x 0 *
      (∑ p ∈ digraphVdPathSystemFinset (isAcyclic_cramerInducedDigraph 3)
          (cramerInducedInitial 3) (cramerInducedTerminal 3),
        Equiv.Perm.sign p.1 • pathTupleWeight (cramerInducedEdgeWeight A x) p.2) :=
  sum_vdPathSystem_cramerDigraph_eq_mul A x 0

/-- First-column determinant identity `det(A₁) = x₁ * det(A)` for the `n = 3` linear system
`A *ᵥ x = b` proved from the vertex-disjoint path-system bijection on the 7-vertex digraph
`cramerDigraph 3`. -/
theorem example_dim3_det_updateCol_eq_mul_det {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) {x b : Fin 3 → R} (hAx : A *ᵥ x = b) :
    (A.updateCol 0 b).det = x 0 * A.det :=
  det_updateCol_eq_mul_det A hAx 0

/-- Non-vacuity witness for `cramers_rule` and `example_dim3_det_updateCol_eq_mul_det`: there exists
a non-diagonal `3 × 3` linear system `A *ᵥ x = b` over `ℚ` with `A.det ≠ 0` satisfying Cramer's
formula for all `i : Fin 3`. -/
theorem exists_nondegenerate_cramers_rule_dim3 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (x b : Fin 3 → ℚ),
      A *ᵥ x = b ∧ A.det ≠ 0 ∧ (∀ i : Fin 3, x i = (A.updateCol i b).det / A.det) := by
  let A : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun r c : Fin 3 ↦
      match r.1, c.1 with
      | 0, 0 => 1
      | 0, 1 => 1
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => 1
      | 2, 0 => 1
      | 2, 1 => 0
      | _, _ => 1
  let x : Fin 3 → ℚ := fun k ↦ (k.1 : ℚ) + 1
  let b : Fin 3 → ℚ := A *ᵥ x
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [A]
  refine ⟨A, x, b, rfl, hdet, fun i ↦ cramers_rule A rfl hdet i⟩

end Dim3Example

end Papers.arxiv_2509_04789
