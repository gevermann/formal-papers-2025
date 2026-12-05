module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weixi Chen, Mee Seong Im, Mikhail Khovanov,
   Catherine Lillja, Nicolas Rugo, "Pairs of eventually constant maps and nilpotent pairs",
   arXiv:2512.03367 (v1), https://arxiv.org/abs/2512.03367v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03367.NilpotentPairsAndBalance

/-!
# Quadruple Involution Between Balanced and Unbalanced Nilpotent Quadruples

This module formalizes the mutually inverse bijections $\rho$ and $\rho'$ between nonzero balanced
quadruples $(f, g, v_b, w_b)$ ($v_b \ne 0$) and unbalanced quadruples $(f, g, v_u, w_u)$, and the
resulting decomposition of all balanced quadruples over any field $K$ and $K$-vector spaces $V, W$,
under standard Lean axioms:

- Canonical subtype carriers `BalancedQuadruple`, `NonzeroBalancedQuadruple`, and
  `UnbalancedQuadruple`, with left-right swap equivalences.
- Complement selectors `QuadrupleComplChoice`, cyclic splitting
  $(g \circ f)[v] \simeq_K (K \cdot v) \times (g \circ f)[(g \circ f)(v)]$, and the hyperplane
  $V' = V'' \sqcup T[T v] \sqcup T[g(w)]$ satisfying `IsCompl (K ∙ v) V'`.
- Unified linear-map redefinition `quadrupleRedefineMap` ($f'(v) = w$, $f'|_{V'} = f|_{V'}$),
  nilpotency preservation, iterate and nilpotency-length formulas, $V'_\circ = V'$, and $f'' = f$.
- Mutually inverse bijections `quadrupleRho` ($\rho$) and `quadrupleRhoInv` ($\rho'$), bundled as
  `nonzeroBalancedQuadrupleEquivUnbalancedQuadruple`, plus `balancedQuadrupleEquivSum` and $K^2$
  non-vacuity verification.

## Main declarations

- `Papers.arxiv_2512_03367.BalancedQuadruple`,
  `Papers.arxiv_2512_03367.NonzeroBalancedQuadruple`,
  `Papers.arxiv_2512_03367.UnbalancedQuadruple`
- `Papers.arxiv_2512_03367.QuadrupleComplChoice`,
  `Papers.arxiv_2512_03367.classicalQuadrupleComplChoice`
- `Papers.arxiv_2512_03367.quadrupleCyclicSum`,
  `Papers.arxiv_2512_03367.quadrupleComplSubspace`,
  `Papers.arxiv_2512_03367.quadrupleHyperplane`
- `Papers.arxiv_2512_03367.isCompl_span_singleton_quadrupleHyperplane`,
  `Papers.arxiv_2512_03367.quadrupleRedefineMap`,
  `Papers.arxiv_2512_03367.isNilpotentPair_quadrupleRedefineMap`
- `Papers.arxiv_2512_03367.quadrupleRho`, `Papers.arxiv_2512_03367.quadrupleRhoInv`
- `Papers.arxiv_2512_03367.nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl`,
  `Papers.arxiv_2512_03367.nonzeroBalancedQuadrupleEquivUnbalancedQuadruple`
- `Papers.arxiv_2512_03367.balancedQuadrupleEquivSumOfCompl`,
  `Papers.arxiv_2512_03367.balancedQuadrupleEquivSum`

## Source correspondence

Corresponds to Section 3.3 (`\label{subsection_nilp_pairs_bal_finite_field}`, lines 717--810) and
Figure 3 (`\label{fig_20001}`, `fig_20001.tex`) of
`arXiv:2512.03367v1` (`main.tex`):
- Lemma 3.15 (`\label{lemma_quadruples}`, Equations (5)--(8), Figure 3): `quadrupleRedefineMap`,
  `quadrupleRho`, `quadrupleRhoInv`, `nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl`,
  `nonzeroBalancedQuadrupleEquivUnbalancedQuadruple`.
- Corollary 3.16: `balancedQuadrupleSplitZeroEquiv`,
  `balancedQuadrupleEquivSumOfCompl`, `balancedQuadrupleEquivSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

private lemma end_pow_succ_apply_quad {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = T ((T ^ k) x) := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma end_pow_succ'_apply_quad {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = (T ^ k) (T x) := by
  rw [pow_succ, mul_apply_eq_comp]

private lemma end_pow_add_apply_quad {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (a b : ℕ) (x : V) : (T ^ (a + b)) x = (T ^ a) ((T ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]

/-! ### Quadruple Carriers and Symmetry -/

section QuadrupleCarriers

/-- Quadruples $(f, g, v_b, w_b)$ where $(f, g)$ is nilpotent and $v_b \in V$, $w_b \in W$ are
balanced. -/
abbrev BalancedQuadruple (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :=
  {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
    IsNilpotentPair q.1 q.2.1 ∧ IsBalanced q.1 q.2.1 q.2.2.1 ∧ IsBalanced q.2.1 q.1 q.2.2.2}

/-- Balanced quadruples $(f, g, v_b, w_b)$ satisfying $v_b \ne 0$. -/
abbrev NonzeroBalancedQuadruple (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :=
  {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
    IsNilpotentPair q.1 q.2.1 ∧ q.2.2.1 ≠ 0 ∧ IsBalanced q.1 q.2.1 q.2.2.1 ∧
      IsBalanced q.2.1 q.1 q.2.2.2}

/-- Quadruples $(f, g, v_u, w_u)$ where $(f, g)$ is nilpotent and $v_u \in V$, $w_u \in W$ are
unbalanced. -/
abbrev UnbalancedQuadruple (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :=
  {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
    IsNilpotentPair q.1 q.2.1 ∧ IsUnbalanced q.1 q.2.1 q.2.2.1 ∧ IsUnbalanced q.2.1 q.1 q.2.2.2}

/-- Canonical swap equivalence $(f, g, v_b, w_b) \mapsto (g, f, w_b, v_b)$ on
`BalancedQuadruple`. -/
def balancedQuadrupleSwapEquiv (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : BalancedQuadruple K V W ≃ BalancedQuadruple K W V where
  toFun q := ⟨(q.1.2.1, q.1.1, q.1.2.2.2, q.1.2.2.1), isNilpotentPair_comm.mp q.2.1, q.2.2.2,
    q.2.2.1⟩
  invFun q := ⟨(q.1.2.1, q.1.1, q.1.2.2.2, q.1.2.2.1), isNilpotentPair_comm.mp q.2.1, q.2.2.2,
    q.2.2.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Underlying tuple of `balancedQuadrupleSwapEquiv`. -/
@[simp, grind =]
theorem coe_balancedQuadrupleSwapEquiv_apply {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (q : BalancedQuadruple K V W) :
    (balancedQuadrupleSwapEquiv K V W q).1 = (q.1.2.1, q.1.1, q.1.2.2.2, q.1.2.2.1) := by rfl

/-- Canonical swap equivalence $(f, g, v_u, w_u) \mapsto (g, f, w_u, v_u)$ on
`UnbalancedQuadruple`. -/
def unbalancedQuadrupleSwapEquiv (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : UnbalancedQuadruple K V W ≃ UnbalancedQuadruple K W V where
  toFun q := ⟨(q.1.2.1, q.1.1, q.1.2.2.2, q.1.2.2.1), isNilpotentPair_comm.mp q.2.1, q.2.2.2,
    q.2.2.1⟩
  invFun q := ⟨(q.1.2.1, q.1.1, q.1.2.2.2, q.1.2.2.1), isNilpotentPair_comm.mp q.2.1, q.2.2.2,
    q.2.2.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Underlying tuple of `unbalancedQuadrupleSwapEquiv`. -/
@[simp, grind =]
theorem coe_unbalancedQuadrupleSwapEquiv_apply {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (q : UnbalancedQuadruple K V W) :
    (unbalancedQuadrupleSwapEquiv K V W q).1 = (q.1.2.1, q.1.1, q.1.2.2.2, q.1.2.2.1) := by rfl

end QuadrupleCarriers

/-! ### Complement Choices, Cyclic Direct Sums, and the Hyperplane $V'$ -/

section HyperplaneComplement

/-- A complement selector on $V$, assigning to each submodule $U \le V$ a complementary submodule
$U^\perp \le V$ satisfying `IsCompl U U^\perp`. -/
abbrev QuadrupleComplChoice (K V : Type*) [Ring K] [AddCommGroup V] [Module K V] :=
  ∀ U : Submodule K V, {U' : Submodule K V // IsCompl U U'}

/-- Classical choice of a complementary submodule $U^\perp \le V$ for every $U \le V$ over a field
$K$. -/
noncomputable def classicalQuadrupleComplChoice (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] : QuadrupleComplChoice K V :=
  fun U ↦ ⟨Classical.choose (Submodule.exists_isCompl U),
    Classical.choose_spec (Submodule.exists_isCompl U)⟩

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private noncomputable def prodEquivSupOfInfEqBotQuad {M : Type*} [AddCommGroup M] [Module K M]
    {U₁ U₂ : Submodule K M} (hbot : U₁ ⊓ U₂ = ⊥) : (U₁ × U₂) ≃ₗ[K] ↥(U₁ ⊔ U₂) :=
  LinearEquiv.ofBijective ((Submodule.inclusion le_sup_left).coprod
      (Submodule.inclusion le_sup_right))
    ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq ↦ by
      have hval : (x₁ : M) + (y₁ : M) = (x₂ : M) + (y₂ : M) := congrArg Subtype.val heq
      have hsub : (x₁ : M) - (x₂ : M) = (y₂ : M) - (y₁ : M) := by
        calc (x₁ : M) - (x₂ : M) = ((x₁ : M) + (y₁ : M)) - (x₂ : M) - (y₁ : M) := by abel
          _ = (y₂ : M) - (y₁ : M) := by rw [hval]; abel
      have hmem : (x₁ : M) - (x₂ : M) ∈ U₁ ⊓ U₂ := ⟨sub_mem x₁.2 x₂.2, hsub ▸ sub_mem y₂.2 y₁.2⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp hmem)
      subst hx; exact Prod.ext rfl (Subtype.ext (add_left_cancel hval)),
    fun ⟨_, hz⟩ ↦ let ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hz
      ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext hxy⟩⟩

/-- Canonical direct-sum decomposition $(K \cdot v) \times T[T(v)] \simeq_K T[v]$ for nilpotent
$T$. -/
noncomputable def quadrupleCyclicSplitEquiv {T : Module.End K V} (hT : IsNilpotent T) (v : V) :
    ((K ∙ v) × cyclicSubspace T (T v)) ≃ₗ[K] cyclicSubspace T v :=
  (prodEquivSupOfInfEqBotQuad (span_singleton_inf_cyclicSubspace_apply_eq_bot hT v)).trans
    (LinearEquiv.ofEq _ _ (span_singleton_sup_cyclicSubspace_apply T v))

/-- Coerced evaluation of `quadrupleCyclicSplitEquiv`. -/
@[simp, grind =]
theorem coe_quadrupleCyclicSplitEquiv_apply {T : Module.End K V} (hT : IsNilpotent T) (v : V)
    (p : (K ∙ v) × cyclicSubspace T (T v)) :
    ((quadrupleCyclicSplitEquiv hT v p : cyclicSubspace T v) : V) = (p.1 : V) + (p.2 : V) := by rfl

/-- If $v \in V$ is unbalanced for $(f, g)$ and $w \in W$ is unbalanced for $(g, f)$, then
$(g \circ f)[v] \sqcap (g \circ f)[g(w)] = \bot$. -/
theorem cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsUnbalanced f g v) (hw : IsUnbalanced g f w) :
    cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥ := by
  rw [inf_comm]
  exact cyclicSubspace_inf_eq_bot_of_isBalanced_of_isUnbalanced h
    (isBalanced_apply_of_isUnbalanced_right h hw) hv

/-- Symmetric counterpart on $W$: if $v \in V$ and $w \in W$ are unbalanced, then
$(f \circ g)[f(v)] \sqcap (f \circ g)[w] = \bot$. -/
theorem cyclicSubspace_apply_inf_eq_bot_of_isUnbalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsUnbalanced f g v) (hw : IsUnbalanced g f w) :
    cyclicSubspace (f.comp g) (f v) ⊓ cyclicSubspace (f.comp g) w = ⊥ := by
  rw [inf_comm]
  exact cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced (isNilpotentPair_comm.mp h) hw hv

/-- The sum of cyclic subspaces $T[v] \sqcup T[g(w)] \le V$, where $T = g \circ f$. -/
def quadrupleCyclicSum (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) : Submodule K V :=
  cyclicSubspace (g.comp f) v ⊔ cyclicSubspace (g.comp f) (g w)

/-- Definitional unfolding of `quadrupleCyclicSum`. -/
theorem quadrupleCyclicSum_def (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) :
    quadrupleCyclicSum f g v w = cyclicSubspace (g.comp f) v ⊔ cyclicSubspace (g.comp f) (g w) := by
  rfl

section WithCompl

variable (compl : QuadrupleComplChoice K V)

/-- The chosen complementary subspace $V'' = (T[v] \sqcup T[g(w)])^\perp \le V$. -/
def quadrupleComplSubspace (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) : Submodule K V :=
  (compl (quadrupleCyclicSum f g v w)).1

/-- Definitional unfolding of `quadrupleComplSubspace`. -/
theorem quadrupleComplSubspace_def (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) :
    quadrupleComplSubspace compl f g v w = (compl (quadrupleCyclicSum f g v w)).1 := by rfl

/-- `quadrupleComplSubspace compl f g v w` is complementary to `quadrupleCyclicSum f g v w`. -/
theorem isCompl_quadrupleComplSubspace (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) :
    IsCompl (quadrupleCyclicSum f g v w) (quadrupleComplSubspace compl f g v w) :=
  (compl (quadrupleCyclicSum f g v w)).2

/-- Three-summand direct-sum decomposition $T[v] \times T[g(w)] \times V'' \simeq_K V$ whenever
$T[v] \sqcap T[g(w)] = \bot$. -/
noncomputable def quadrupleThreeSummandEquiv {f : V →ₗ[K] W} {g : W →ₗ[K] V} {v : V} {w : W}
    (hdisj : cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥) :
    ((cyclicSubspace (g.comp f) v × cyclicSubspace (g.comp f) (g w)) ×
      quadrupleComplSubspace compl f g v w) ≃ₗ[K] V :=
  ((prodEquivSupOfInfEqBotQuad hdisj).prodCongr (LinearEquiv.refl K _)).trans
    (Submodule.prodEquivOfIsCompl (quadrupleCyclicSum f g v w)
      (quadrupleComplSubspace compl f g v w) (isCompl_quadrupleComplSubspace compl f g v w))

/-- Evaluation of `quadrupleThreeSummandEquiv` sums the three subspace components in $V$. -/
@[simp, grind =]
theorem quadrupleThreeSummandEquiv_apply {f : V →ₗ[K] W} {g : W →ₗ[K] V} {v : V} {w : W}
    (hdisj : cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥)
    (p : (cyclicSubspace (g.comp f) v × cyclicSubspace (g.comp f) (g w)) ×
      quadrupleComplSubspace compl f g v w) :
    quadrupleThreeSummandEquiv compl hdisj p = (p.1.1 : V) + (p.1.2 : V) + (p.2 : V) := by rfl

/-- The hyperplane subspace $V' = V'' \sqcup T[T(v)] \sqcup T[g(w)] \le V$ on which $f'$ coincides
with $f$. -/
def quadrupleHyperplane (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) : Submodule K V :=
  quadrupleComplSubspace compl f g v w ⊔
    cyclicSubspace (g.comp f) ((g.comp f) v) ⊔ cyclicSubspace (g.comp f) (g w)

/-- Definitional unfolding of `quadrupleHyperplane`. -/
theorem quadrupleHyperplane_def (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) :
    quadrupleHyperplane compl f g v w = quadrupleComplSubspace compl f g v w ⊔
      cyclicSubspace (g.comp f) ((g.comp f) v) ⊔ cyclicSubspace (g.comp f) (g w) := by rfl

/-- Alternative presentation $V' = V'' \sqcup T(T[v]) \sqcup T[g(w)]$ using $T[T(v)] = T(T[v])$. -/
theorem quadrupleHyperplane_eq_sup_map (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) :
    quadrupleHyperplane compl f g v w = quadrupleComplSubspace compl f g v w ⊔
      (cyclicSubspace (g.comp f) v).map (g.comp f) ⊔ cyclicSubspace (g.comp f) (g w) := by
  rw [quadrupleHyperplane_def, cyclicSubspace_apply_eq_map]

/-- $V''$ is contained in `quadrupleHyperplane compl f g v w`. -/
theorem quadrupleComplSubspace_le_quadrupleHyperplane (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V)
    (w : W) : quadrupleComplSubspace compl f g v w ≤ quadrupleHyperplane compl f g v w :=
  le_sup_left.trans le_sup_left

/-- $T[T(v)]$ is contained in `quadrupleHyperplane compl f g v w`. -/
theorem cyclicSubspace_apply_le_quadrupleHyperplane (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V)
    (w : W) : cyclicSubspace (g.comp f) ((g.comp f) v) ≤ quadrupleHyperplane compl f g v w :=
  le_sup_right.trans le_sup_left

/-- $T[g(w)]$ is contained in `quadrupleHyperplane compl f g v w`. -/
theorem cyclicSubspace_right_le_quadrupleHyperplane (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V)
    (w : W) : cyclicSubspace (g.comp f) (g w) ≤ quadrupleHyperplane compl f g v w := le_sup_right

/-- $(K \cdot v) \sqcup V' = \top$ for any quadruple $(f, g, v, w)$. -/
@[simp, grind =]
theorem span_singleton_sup_quadrupleHyperplane (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) (w : W) :
    (K ∙ v) ⊔ quadrupleHyperplane compl f g v w = ⊤ := by
  calc (K ∙ v) ⊔ quadrupleHyperplane compl f g v w
      = ((K ∙ v) ⊔ cyclicSubspace (g.comp f) ((g.comp f) v)) ⊔
          cyclicSubspace (g.comp f) (g w) ⊔ quadrupleComplSubspace compl f g v w := by
        rw [quadrupleHyperplane_def]; ac_rfl
    _ = quadrupleCyclicSum f g v w ⊔ quadrupleComplSubspace compl f g v w := by
        rw [span_singleton_sup_cyclicSubspace_apply, quadrupleCyclicSum_def]
    _ = ⊤ := (isCompl_quadrupleComplSubspace compl f g v w).sup_eq_top

/-- Whenever $(f, g)$ is nilpotent and $T[v] \sqcap T[g(w)] = \bot$, $(K \cdot v) \sqcap V' =
\bot$. -/
theorem span_singleton_inf_quadrupleHyperplane_eq_bot {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W}
    (hdisj : cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥) :
    (K ∙ v) ⊓ quadrupleHyperplane compl f g v w = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hxv, hxV'⟩
  rw [quadrupleHyperplane_def, sup_assoc] at hxV'
  obtain ⟨v'', hv'', y, hy, hsum⟩ := Submodule.mem_sup.mp hxV'
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  have hx_Tv : x ∈ cyclicSubspace (g.comp f) v :=
    ((Submodule.span_singleton_le_iff_mem v _).mpr (mem_cyclicSubspace_self _ v)) hxv
  have hy₁_Tv : y₁ ∈ cyclicSubspace (g.comp f) v :=
    cyclicSubspace_le_of_mem (apply_mem_cyclicSubspace (mem_cyclicSubspace_self _ v)) hy₁
  have hy_U : y₁ + y₂ ∈ quadrupleCyclicSum f g v w :=
    add_mem (Submodule.mem_sup_left hy₁_Tv) (Submodule.mem_sup_right hy₂)
  have hv''_eq : v'' = x - (y₁ + y₂) := by rw [← hsum]; abel
  have hv''_mem : v'' ∈ quadrupleCyclicSum f g v w ⊓ quadrupleComplSubspace compl f g v w :=
    ⟨hv''_eq ▸ sub_mem (Submodule.mem_sup_left hx_Tv) hy_U, hv''⟩
  rw [(isCompl_quadrupleComplSubspace compl f g v w).inf_eq_bot, Submodule.mem_bot] at hv''_mem
  rw [hv''_mem, zero_add] at hsum
  have hy₂_eq : y₂ = x - y₁ := by rw [← hsum]; abel
  have hy₂_mem : y₂ ∈ cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) :=
    ⟨hy₂_eq ▸ sub_mem hx_Tv hy₁_Tv, hy₂⟩
  rw [hdisj, Submodule.mem_bot] at hy₂_mem
  rw [hy₂_mem, add_zero] at hsum
  have hx_mem : x ∈ (K ∙ v) ⊓ cyclicSubspace (g.comp f) ((g.comp f) v) := ⟨hxv, hsum ▸ hy₁⟩
  rwa [span_singleton_inf_cyclicSubspace_apply_eq_bot ((isNilpotentPair_def f g).mp h) v] at hx_mem

/-- Direct-sum complementarity $V = (K \cdot v) \oplus V'$ whenever $(f, g)$ is nilpotent and
$T[v] \sqcap T[g(w)] = \bot$. -/
theorem isCompl_span_singleton_quadrupleHyperplane {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W}
    (hdisj : cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥) :
    IsCompl (K ∙ v) (quadrupleHyperplane compl f g v w) :=
  IsCompl.of_eq (span_singleton_inf_quadrupleHyperplane_eq_bot compl h hdisj)
    (span_singleton_sup_quadrupleHyperplane compl f g v w)

/-- When $V$ is finite-dimensional and $v \ne 0$, $\dim_K V' + 1 = \dim_K V$. -/
theorem finrank_quadrupleHyperplane_add_one [FiniteDimensional K V] {f : V →ₗ[K] W}
    {g : W →ₗ[K] V} (h : IsNilpotentPair f g) {v : V} {w : W} (hv0 : v ≠ 0)
    (hdisj : cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥) :
    Module.finrank K (quadrupleHyperplane compl f g v w) + 1 = Module.finrank K V := by
  rw [← finrank_span_singleton (K := K) hv0]
  exact Submodule.finrank_add_eq_of_isCompl
    (isCompl_span_singleton_quadrupleHyperplane compl h hdisj).symm

end WithCompl

end HyperplaneComplement

/-! ### Unified Linear Map Redefinition and Nilpotency Preservation -/

section MapRedefinition

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private lemma linearMap_ext_of_span_singleton_sup_eq_top {v : V} {S : Submodule K V}
    (hsup : (K ∙ v) ⊔ S = ⊤) {L₁ L₂ : V →ₗ[K] W} (hv : L₁ v = L₂ v)
    (hS : ∀ u ∈ S, L₁ u = L₂ u) : L₁ = L₂ := by
  ext x
  have hx : x ∈ (K ∙ v) ⊔ S := by rw [hsup]; trivial
  obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [map_add, map_add, map_smul, map_smul, hv, hS u hu]

private lemma nilpotencyLength_eq_of_pow_eq {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] {A : Module.End K M₁} {B : Module.End K M₂}
    (hA : IsNilpotent A) (hB : IsNilpotent B) {x : M₁} {y : M₂}
    (hpow : ∀ k : ℕ, (A ^ k) x = 0 ↔ (B ^ k) y = 0) :
    nilpotencyLength A x = nilpotencyLength B y := by
  rw [nilpotencyLength_eq_iff hA]
  refine ⟨(hpow _).mpr (pow_nilpotencyLength_apply hB y), fun k hk h0 ↦ ?_⟩
  exact pow_lt_nilpotencyLength_ne_zero hk ((hpow k).mp h0)

private lemma nilpotencyLength_eq_succ_of_pow_succ_eq {A B : Module.End K V}
    (hA : IsNilpotent A) (hB : IsNilpotent B) {x y : V} (hx0 : x ≠ 0)
    (hpow : ∀ k : ℕ, (A ^ (k + 1)) x = (B ^ k) y) :
    nilpotencyLength A x = nilpotencyLength B y + 1 := by
  rw [nilpotencyLength_eq_iff hA]
  refine ⟨(hpow _).trans (pow_nilpotencyLength_apply hB y), fun k hk ↦ ?_⟩
  cases k with
  | zero => simpa using hx0
  | succ k => rw [hpow]; exact pow_lt_nilpotencyLength_ne_zero (Nat.lt_of_succ_lt_succ hk)

private lemma cyclicSubspace_eq_of_pow_eq {M : Type*} [AddCommGroup M] [Module K M]
    {A B : Module.End K M} {x y : M} (hpow : ∀ k : ℕ, (A ^ k) x = (B ^ k) y) :
    cyclicSubspace A x = cyclicSubspace B y := by
  rw [cyclicSubspace_def, cyclicSubspace_def]
  exact congrArg (Submodule.span K) (congrArg Set.range (funext hpow))

section FixedQuadruple

variable (compl : QuadrupleComplChoice K V) {f : V →ₗ[K] W} {g : W →ₗ[K] V}
  (h : IsNilpotentPair f g) {v : V} {w : W} (hv0 : v ≠ 0)
  (hdisj : cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥)

/-- Redefines $f : V \to W$ along $V = (K \cdot v) \oplus V'$ so that $f'(v) = w$ and $f'|_{V'} =
f|_{V'}$. -/
noncomputable def quadrupleRedefineMap : V →ₗ[K] W :=
  let V' := quadrupleHyperplane compl f g v w
  let hCompl := isCompl_span_singleton_quadrupleHyperplane compl h hdisj
  let fSpan : (K ∙ v) →ₗ[K] W :=
    (LinearMap.toSpanSingleton K W w).comp (LinearEquiv.coord K V v hv0).toLinearMap
  let fHyp : V' →ₗ[K] W := f.comp V'.subtype
  (fSpan.coprod fHyp).comp (Submodule.prodEquivOfIsCompl (K ∙ v) V' hCompl).symm.toLinearMap

/-- Definitional unfolding of `quadrupleRedefineMap`. -/
theorem quadrupleRedefineMap_def :
    quadrupleRedefineMap compl h hv0 hdisj =
      (((LinearMap.toSpanSingleton K W w).comp (LinearEquiv.coord K V v hv0).toLinearMap).coprod
        (f.comp (quadrupleHyperplane compl f g v w).subtype)).comp
        (Submodule.prodEquivOfIsCompl (K ∙ v) (quadrupleHyperplane compl f g v w)
          (isCompl_span_singleton_quadrupleHyperplane compl h hdisj)).symm.toLinearMap := by rfl

/-- Evaluating `quadrupleRedefineMap` at $v$ yields $w$. -/
@[simp, grind =]
theorem quadrupleRedefineMap_apply_self : quadrupleRedefineMap compl h hv0 hdisj v = w := by
  let V' := quadrupleHyperplane compl f g v w
  let hCompl := isCompl_span_singleton_quadrupleHyperplane compl h hdisj
  let e := Submodule.prodEquivOfIsCompl (K ∙ v) V' hCompl
  let x₀ : K ∙ v := LinearEquiv.toSpanNonzeroSingleton K V v hv0 1
  have he : e (x₀, 0) = v := by change (x₀ : V) + ((0 : V') : V) = v; simp [x₀]
  have hsymm : e.symm v = (x₀, 0) := e.injective (by rw [e.apply_symm_apply, he])
  have hcoord : LinearEquiv.coord K V v hv0 x₀ = 1 :=
    (LinearEquiv.toSpanNonzeroSingleton K V v hv0).symm_apply_apply 1
  change (((LinearMap.toSpanSingleton K W w).comp (LinearEquiv.coord K V v hv0).toLinearMap).coprod
    (f.comp V'.subtype)) (e.symm v) = w
  rw [hsymm, LinearMap.coprod_apply, map_zero, add_zero, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, hcoord, LinearMap.toSpanSingleton_apply, one_smul]

/-- Evaluating `quadrupleRedefineMap` on scalar multiples $c \cdot v$ yields $c \cdot w$. -/
@[grind =]
theorem quadrupleRedefineMap_apply_smul_self (c : K) :
    quadrupleRedefineMap compl h hv0 hdisj (c • v) = c • w := by
  rw [map_smul, quadrupleRedefineMap_apply_self]

/-- On `quadrupleHyperplane compl f g v w`, `quadrupleRedefineMap` coincides with $f$. -/
theorem quadrupleRedefineMap_apply_of_mem_hyperplane {u : V}
    (hu : u ∈ quadrupleHyperplane compl f g v w) :
    quadrupleRedefineMap compl h hv0 hdisj u = f u := by
  let V' := quadrupleHyperplane compl f g v w
  let hCompl := isCompl_span_singleton_quadrupleHyperplane compl h hdisj
  let e := Submodule.prodEquivOfIsCompl (K ∙ v) V' hCompl
  have he : e (0, ⟨u, hu⟩) = u := by change ((0 : K ∙ v) : V) + u = u; simp
  have hsymm : e.symm u = (0, ⟨u, hu⟩) := e.injective (by rw [e.apply_symm_apply, he])
  change (((LinearMap.toSpanSingleton K W w).comp (LinearEquiv.coord K V v hv0).toLinearMap).coprod
    (f.comp V'.subtype)) (e.symm u) = f u
  rw [hsymm]; simp

/-- Uniqueness characterization of `quadrupleRedefineMap` by its values at $v$ and on $V'$. -/
theorem eq_quadrupleRedefineMap_iff (L : V →ₗ[K] W) :
    L = quadrupleRedefineMap compl h hv0 hdisj ↔
      L v = w ∧ ∀ u ∈ quadrupleHyperplane compl f g v w, L u = f u := by
  refine ⟨fun hL ↦ ⟨hL ▸ quadrupleRedefineMap_apply_self compl h hv0 hdisj,
    fun u hu ↦ hL ▸ quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj hu⟩,
    fun ⟨hv, hV'⟩ ↦ linearMap_ext_of_span_singleton_sup_eq_top
      (span_singleton_sup_quadrupleHyperplane compl f g v w)
      (hv.trans (quadrupleRedefineMap_apply_self compl h hv0 hdisj).symm)
      (fun u hu ↦ (hV' u hu).trans
        (quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj hu).symm)⟩

/-- For $T_\circ = g \circ f'$, we have $T_\circ(v) = g(w)$. -/
@[simp, grind =]
theorem comp_quadrupleRedefineMap_apply_self :
    (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) v = g w := by simp

private lemma comp_quadrupleRedefineMap_pow_eq_of_invariant_le {S : Submodule K V}
    (hS_inv : ∀ x ∈ S, (g.comp f) x ∈ S) (hS_le : S ≤ quadrupleHyperplane compl f g v w)
    {u : V} (hu : u ∈ S) (k : ℕ) :
    ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) ^ k) u = ((g.comp f) ^ k) u := by
  have hmem : ∀ n : ℕ, ((g.comp f) ^ n) u ∈ S := fun n ↦ by
    induction n with
    | zero => exact hu
    | succ n ih => rw [end_pow_succ_apply_quad]; exact hS_inv _ ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [end_pow_succ_apply_quad, end_pow_succ_apply_quad, ih]
    change g (quadrupleRedefineMap compl h hv0 hdisj (((g.comp f) ^ k) u)) =
      g (f (((g.comp f) ^ k) u))
    rw [quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj (hS_le (hmem k))]

/-- On $g(w)$, all powers of $T_\circ = g \circ f'$ agree with powers of $T = g \circ f$. -/
@[simp, grind =]
theorem comp_quadrupleRedefineMap_pow_apply_right (k : ℕ) :
    ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) ^ k) (g w) = ((g.comp f) ^ k) (g w) :=
  comp_quadrupleRedefineMap_pow_eq_of_invariant_le compl h hv0 hdisj
    (fun _ hx ↦ apply_mem_cyclicSubspace hx)
    (cyclicSubspace_right_le_quadrupleHyperplane compl f g v w)
    (mem_cyclicSubspace_self _ (g w)) k

/-- Positive iterates of $T_\circ = g \circ f'$ on $v$ satisfy $T_\circ^{k+1}(v) = T^k(g(w))$. -/
@[simp, grind =]
theorem comp_quadrupleRedefineMap_pow_succ_apply_self (k : ℕ) :
    ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) ^ (k + 1)) v = ((g.comp f) ^ k) (g w) := by
  rw [end_pow_succ'_apply_quad, comp_quadrupleRedefineMap_apply_self,
    comp_quadrupleRedefineMap_pow_apply_right]

/-- On $w$, all powers of $T'_\circ = f' \circ g$ agree with powers of $T' = f \circ g$. -/
@[simp, grind =]
theorem quadrupleRedefineMap_comp_pow_apply_right (k : ℕ) :
    (((quadrupleRedefineMap compl h hv0 hdisj).comp g) ^ k) w = ((f.comp g) ^ k) w := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := LinearMap.congr_fun (pow_succ_comp (quadrupleRedefineMap compl h hv0 hdisj) g k) w
    have h2 := LinearMap.congr_fun (pow_succ_comp f g k) w
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, comp_quadrupleRedefineMap_pow_apply_right]
    exact quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj
      (cyclicSubspace_right_le_quadrupleHyperplane compl f g v w
        (pow_apply_mem_cyclicSubspace (g.comp f) (g w) k))

/-- On $g(f(v)) = T(v)$, all powers of $T_\circ = g \circ f'$ agree with powers of $T = g \circ
f$. -/
@[simp, grind =]
theorem comp_quadrupleRedefineMap_pow_apply_comp_self (k : ℕ) :
    ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) ^ k) (g (f v)) =
      ((g.comp f) ^ k) (g (f v)) :=
  comp_quadrupleRedefineMap_pow_eq_of_invariant_le compl h hv0 hdisj
    (fun _ hx ↦ apply_mem_cyclicSubspace hx)
    (cyclicSubspace_apply_le_quadrupleHyperplane compl f g v w)
    (mem_cyclicSubspace_self (g.comp f) ((g.comp f) v)) k

/-- On $f(v)$, all powers of $T'_\circ = f' \circ g$ agree with powers of $T' = f \circ g$. -/
@[simp, grind =]
theorem quadrupleRedefineMap_comp_pow_apply_apply_self (k : ℕ) :
    (((quadrupleRedefineMap compl h hv0 hdisj).comp g) ^ k) (f v) = ((f.comp g) ^ k) (f v) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := LinearMap.congr_fun
      (pow_succ_comp (quadrupleRedefineMap compl h hv0 hdisj) g k) (f v)
    have h2 := LinearMap.congr_fun (pow_succ_comp f g k) (f v)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, comp_quadrupleRedefineMap_pow_apply_comp_self]
    exact quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj
      (cyclicSubspace_apply_le_quadrupleHyperplane compl f g v w
        (pow_apply_mem_cyclicSubspace (g.comp f) ((g.comp f) v) k))

private lemma apply_mem_quadrupleCyclicSum_redefine {z : V} (hz : z ∈ quadrupleCyclicSum f g v w) :
    (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) z ∈ quadrupleCyclicSum f g v w := by
  rw [quadrupleCyclicSum_def, ← span_singleton_sup_cyclicSubspace_apply (g.comp f) v,
    sup_assoc] at hz
  obtain ⟨b, hb, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, map_add, map_smul, comp_quadrupleRedefineMap_apply_self]
  refine add_mem (Submodule.smul_mem _ c (Submodule.mem_sup_right
    (mem_cyclicSubspace_self _ (g w)))) (add_mem ?_ ?_)
  · change g (quadrupleRedefineMap compl h hv0 hdisj u₁) ∈ _
    rw [quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj
      (cyclicSubspace_apply_le_quadrupleHyperplane compl f g v w hu₁)]
    exact Submodule.mem_sup_left (apply_mem_cyclicSubspace
      (cyclicSubspace_le_of_mem (apply_mem_cyclicSubspace (mem_cyclicSubspace_self _ v)) hu₁))
  · change g (quadrupleRedefineMap compl h hv0 hdisj u₂) ∈ _
    rw [quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj
      (cyclicSubspace_right_le_quadrupleHyperplane compl f g v w hu₂)]
    exact Submodule.mem_sup_right (apply_mem_cyclicSubspace hu₂)

private lemma sub_apply_mem_quadrupleCyclicSum (x : V) :
    (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) x - (g.comp f) x ∈
      quadrupleCyclicSum f g v w := by
  have hx : x ∈ (K ∙ v) ⊔ quadrupleHyperplane compl f g v w := by
    rw [span_singleton_sup_quadrupleHyperplane]; trivial
  obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  have hu_eq : (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) u = (g.comp f) u := by
    change g (quadrupleRedefineMap compl h hv0 hdisj u) = g (f u)
    rw [quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj hu]
  rw [map_add, map_add, hu_eq, map_smul, map_smul, comp_quadrupleRedefineMap_apply_self,
    add_sub_add_right_eq_sub, ← smul_sub]
  exact Submodule.smul_mem _ c (sub_mem
    (Submodule.mem_sup_right (mem_cyclicSubspace_self _ (g w)))
    (Submodule.mem_sup_left (apply_mem_cyclicSubspace (mem_cyclicSubspace_self _ v))))

private lemma pow_sub_pow_mem_quadrupleCyclicSum (k : ℕ) (x : V) :
    ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) ^ k) x - ((g.comp f) ^ k) x ∈
      quadrupleCyclicSum f g v w := by
  let T₀ : Module.End K V := g.comp (quadrupleRedefineMap compl h hv0 hdisj)
  let T : Module.End K V := g.comp f
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (T₀ ^ (k + 1)) x - (T ^ (k + 1)) x =
        T₀ ((T₀ ^ k) x - (T ^ k) x) + (T₀ ((T ^ k) x) - T ((T ^ k) x)) := by
      rw [end_pow_succ_apply_quad, end_pow_succ_apply_quad, map_sub]; abel
    rw [hsplit]
    exact add_mem (apply_mem_quadrupleCyclicSum_redefine compl h hv0 hdisj ih)
      (sub_apply_mem_quadrupleCyclicSum compl h hv0 hdisj ((T ^ k) x))

/-- Redefining $f$ to $f'$ on $v$ along $V'$ preserves nilpotency of the pair $(f', g)$ over any
field $K$ (including infinite-dimensional vector spaces $V$ and $W$). -/
theorem isNilpotentPair_quadrupleRedefineMap :
    IsNilpotentPair (quadrupleRedefineMap compl h hv0 hdisj) g := by
  obtain ⟨m, hm⟩ := (isNilpotentPair_def f g).mp h
  let T₀ : Module.End K V := g.comp (quadrupleRedefineMap compl h hv0 hdisj)
  let S : Submodule K V :=
    cyclicSubspace (g.comp f) ((g.comp f) v) ⊔ cyclicSubspace (g.comp f) (g w)
  have hS_inv : ∀ x ∈ S, (g.comp f) x ∈ S := fun x hx ↦ by
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (apply_mem_cyclicSubspace hx₁))
      (Submodule.mem_sup_right (apply_mem_cyclicSubspace hx₂))
  have hS_le : S ≤ quadrupleHyperplane compl f g v w :=
    sup_le (cyclicSubspace_apply_le_quadrupleHyperplane compl f g v w)
      (cyclicSubspace_right_le_quadrupleHyperplane compl f g v w)
  have hkill : ∀ z ∈ quadrupleCyclicSum f g v w, (T₀ ^ (m + 1)) z = 0 := by
    intro z hz
    rw [quadrupleCyclicSum_def, ← span_singleton_sup_cyclicSubspace_apply (g.comp f) v,
      sup_assoc] at hz
    obtain ⟨b, hb, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add, map_smul]
    have h0 : (T₀ ^ (m + 1)) v = 0 := by
      change ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) ^ (m + 1)) v = 0
      rw [comp_quadrupleRedefineMap_pow_succ_apply_self, hm, LinearMap.zero_apply]
    have h1 : (T₀ ^ (m + 1)) u = 0 := by
      change ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) ^ (m + 1)) u = 0
      rw [comp_quadrupleRedefineMap_pow_eq_of_invariant_le compl h hv0 hdisj hS_inv hS_le hu
        (m + 1), end_pow_succ_apply_quad, hm, LinearMap.zero_apply, map_zero]
    rw [h0, h1, smul_zero, add_zero]
  refine (isNilpotentPair_def _ g).mpr ⟨(m + 1) + m, ?_⟩
  ext x
  have hxU : (T₀ ^ m) x ∈ quadrupleCyclicSum f g v w := by
    simpa [T₀, hm] using pow_sub_pow_mem_quadrupleCyclicSum compl h hv0 hdisj m x
  change (T₀ ^ ((m + 1) + m)) x = 0
  rw [end_pow_add_apply_quad]
  exact hkill _ hxU

/-- Nilpotency length of $v$ under $T_\circ = g \circ f'$ equals
$\mathrm{nilpotencyLength}(T, g(w)) + 1$. -/
theorem nilpotencyLength_comp_quadrupleRedefineMap_self :
    nilpotencyLength (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) v =
      nilpotencyLength (g.comp f) (g w) + 1 :=
  nilpotencyLength_eq_succ_of_pow_succ_eq
    ((isNilpotentPair_def _ g).mp (isNilpotentPair_quadrupleRedefineMap compl h hv0 hdisj))
    ((isNilpotentPair_def f g).mp h) hv0
    (comp_quadrupleRedefineMap_pow_succ_apply_self compl h hv0 hdisj)

/-- Nilpotency length of $f'(v) = w$ under $T'_\circ = f' \circ g$ equals
$\mathrm{nilpotencyLength}(T', w)$. -/
theorem nilpotencyLength_quadrupleRedefineMap_comp_apply_self :
    nilpotencyLength ((quadrupleRedefineMap compl h hv0 hdisj).comp g)
      (quadrupleRedefineMap compl h hv0 hdisj v) = nilpotencyLength (f.comp g) w := by
  rw [quadrupleRedefineMap_apply_self]
  exact nilpotencyLength_eq_of_pow_eq ((isNilpotentPair_def g _).mp
      (isNilpotentPair_comm.mp (isNilpotentPair_quadrupleRedefineMap compl h hv0 hdisj)))
    ((isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp h))
    (fun k ↦ by rw [quadrupleRedefineMap_comp_pow_apply_right])

/-- Nilpotency length of $f(v)$ under $T'_\circ = f' \circ g$ equals
$\mathrm{nilpotencyLength}(T', f(v))$. -/
theorem nilpotencyLength_quadrupleRedefineMap_comp_old_apply :
    nilpotencyLength ((quadrupleRedefineMap compl h hv0 hdisj).comp g) (f v) =
      nilpotencyLength (f.comp g) (f v) :=
  nilpotencyLength_eq_of_pow_eq ((isNilpotentPair_def g _).mp
      (isNilpotentPair_comm.mp (isNilpotentPair_quadrupleRedefineMap compl h hv0 hdisj)))
    ((isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp h))
    (fun k ↦ by rw [quadrupleRedefineMap_comp_pow_apply_apply_self])

/-- Nilpotency length of $g(f(v)) = T(v)$ under $T_\circ = g \circ f'$ equals
$\mathrm{nilpotencyLength}(T, T(v))$. -/
theorem nilpotencyLength_comp_quadrupleRedefineMap_old_comp :
    nilpotencyLength (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) (g (f v)) =
      nilpotencyLength (g.comp f) ((g.comp f) v) :=
  nilpotencyLength_eq_of_pow_eq
    ((isNilpotentPair_def _ g).mp (isNilpotentPair_quadrupleRedefineMap compl h hv0 hdisj))
    ((isNilpotentPair_def f g).mp h)
    (fun k ↦ by rw [comp_quadrupleRedefineMap_pow_apply_comp_self]; rfl)

/-- Cyclic subspace identity $T_\circ[T_\circ(v)] = T[g(w)]$. -/
@[grind =]
theorem cyclicSubspace_comp_quadrupleRedefineMap_apply_self :
    cyclicSubspace (g.comp (quadrupleRedefineMap compl h hv0 hdisj))
      ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) v) = cyclicSubspace (g.comp f) (g w) := by
  rw [comp_quadrupleRedefineMap_apply_self]
  exact cyclicSubspace_eq_of_pow_eq (comp_quadrupleRedefineMap_pow_apply_right compl h hv0 hdisj)

/-- Cyclic subspace identity $T_\circ[g(f(v))] = T[T(v)]$. -/
@[simp, grind =]
theorem cyclicSubspace_comp_quadrupleRedefineMap_old_comp :
    cyclicSubspace (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) (g (f v)) =
      cyclicSubspace (g.comp f) ((g.comp f) v) :=
  cyclicSubspace_eq_of_pow_eq (comp_quadrupleRedefineMap_pow_apply_comp_self compl h hv0 hdisj)

/-- Cyclic subspace identity $T'_\circ[w] = T'[w]$. -/
@[simp, grind =]
theorem cyclicSubspace_quadrupleRedefineMap_comp_right :
    cyclicSubspace ((quadrupleRedefineMap compl h hv0 hdisj).comp g) w =
      cyclicSubspace (f.comp g) w :=
  cyclicSubspace_eq_of_pow_eq (quadrupleRedefineMap_comp_pow_apply_right compl h hv0 hdisj)

/-- Cyclic subspace identity $T'_\circ[f(v)] = T'[f(v)]$. -/
@[simp, grind =]
theorem cyclicSubspace_quadrupleRedefineMap_comp_old_apply :
    cyclicSubspace ((quadrupleRedefineMap compl h hv0 hdisj).comp g) (f v) =
      cyclicSubspace (f.comp g) (f v) :=
  cyclicSubspace_eq_of_pow_eq (quadrupleRedefineMap_comp_pow_apply_apply_self compl h hv0 hdisj)

/-- The ambient cyclic sum $T_\circ[v] \sqcup T_\circ[g(f(v))]$ equals $T[v] \sqcup T[g(w)]$. -/
@[simp, grind =]
theorem quadrupleCyclicSum_quadrupleRedefineMap :
    quadrupleCyclicSum (quadrupleRedefineMap compl h hv0 hdisj) g v (f v) =
      quadrupleCyclicSum f g v w := by
  calc quadrupleCyclicSum (quadrupleRedefineMap compl h hv0 hdisj) g v (f v)
      = ((K ∙ v) ⊔ cyclicSubspace (g.comp (quadrupleRedefineMap compl h hv0 hdisj))
          ((g.comp (quadrupleRedefineMap compl h hv0 hdisj)) v)) ⊔
          cyclicSubspace (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) (g (f v)) := by
        rw [quadrupleCyclicSum_def, ← span_singleton_sup_cyclicSubspace_apply]
    _ = ((K ∙ v) ⊔ cyclicSubspace (g.comp f) (g w)) ⊔
          cyclicSubspace (g.comp f) ((g.comp f) v) := by
        rw [cyclicSubspace_comp_quadrupleRedefineMap_apply_self,
          cyclicSubspace_comp_quadrupleRedefineMap_old_comp]
    _ = ((K ∙ v) ⊔ cyclicSubspace (g.comp f) ((g.comp f) v)) ⊔
          cyclicSubspace (g.comp f) (g w) := by ac_rfl
    _ = quadrupleCyclicSum f g v w := by
        rw [span_singleton_sup_cyclicSubspace_apply, quadrupleCyclicSum_def]

/-- The chosen complement $V''_\circ$ for $(f', g, v, f(v))$ coincides with $V''$. -/
@[simp, grind =]
theorem quadrupleComplSubspace_quadrupleRedefineMap :
    quadrupleComplSubspace compl (quadrupleRedefineMap compl h hv0 hdisj) g v (f v) =
      quadrupleComplSubspace compl f g v w := by
  rw [quadrupleComplSubspace_def, quadrupleComplSubspace_def,
    quadrupleCyclicSum_quadrupleRedefineMap]

/-- The hyperplane $V'_\circ$ for $(f', g, v, f(v))$ coincides with $V'$. -/
@[simp, grind =]
theorem quadrupleHyperplane_quadrupleRedefineMap :
    quadrupleHyperplane compl (quadrupleRedefineMap compl h hv0 hdisj) g v (f v) =
      quadrupleHyperplane compl f g v w := by
  rw [quadrupleHyperplane_def, quadrupleHyperplane_def,
    quadrupleComplSubspace_quadrupleRedefineMap,
    cyclicSubspace_comp_quadrupleRedefineMap_apply_self,
    cyclicSubspace_comp_quadrupleRedefineMap_old_comp]; ac_rfl

/-- Applying `quadrupleRedefineMap` a second time to $(f', g, v, f(v))$ recovers $f$. -/
@[simp, grind =]
theorem quadrupleRedefineMap_involutive
    (hdisj' : cyclicSubspace (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) v ⊓
      cyclicSubspace (g.comp (quadrupleRedefineMap compl h hv0 hdisj)) (g (f v)) = ⊥) :
    quadrupleRedefineMap compl (isNilpotentPair_quadrupleRedefineMap compl h hv0 hdisj)
      hv0 hdisj' (w := f v) = f := by
  symm; rw [eq_quadrupleRedefineMap_iff]
  refine ⟨rfl, fun u hu ↦ ?_⟩
  rw [quadrupleHyperplane_quadrupleRedefineMap] at hu
  exact (quadrupleRedefineMap_apply_of_mem_hyperplane compl h hv0 hdisj hu).symm

end FixedQuadruple

end MapRedefinition

/-! ### Mutually Inverse Quadruple Bijections $\rho$ and $\rho'$ -/

section QuadrupleInvolution

section Parameterized

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (compl : QuadrupleComplChoice K V)

/-- When $v \ne 0$ and $w$ are balanced for $(f, g)$, $v$ becomes unbalanced for $(f', g)$. -/
theorem isUnbalanced_quadrupleRedefineMap_left {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv0 : v ≠ 0) (hv : IsBalanced f g v)
    (hw : IsBalanced g f w) :
    IsUnbalanced (quadrupleRedefineMap compl h hv0
      (cyclicSubspace_inf_apply_eq_bot_of_isBalanced h hv hw)) g v := by
  have h' := isNilpotentPair_quadrupleRedefineMap compl h hv0
    (cyclicSubspace_inf_apply_eq_bot_of_isBalanced h hv hw)
  rw [isUnbalanced_iff_nilpotencyLength_succ_eq h',
    nilpotencyLength_quadrupleRedefineMap_comp_apply_self,
    nilpotencyLength_comp_quadrupleRedefineMap_self,
    (isBalanced_iff_nilpotencyLength_eq (isNilpotentPair_comm.mp h) w).mp hw]

/-- When $v \ne 0$ and $w$ are balanced for $(f, g)$, $f(v)$ becomes unbalanced for $(g, f')$. -/
theorem isUnbalanced_quadrupleRedefineMap_right {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv0 : v ≠ 0) (hv : IsBalanced f g v)
    (hw : IsBalanced g f w) :
    IsUnbalanced g (quadrupleRedefineMap compl h hv0
      (cyclicSubspace_inf_apply_eq_bot_of_isBalanced h hv hw)) (f v) := by
  have h' := isNilpotentPair_comm.mp (isNilpotentPair_quadrupleRedefineMap compl h hv0
    (cyclicSubspace_inf_apply_eq_bot_of_isBalanced h hv hw))
  rw [isUnbalanced_iff_nilpotencyLength_succ_eq h',
    nilpotencyLength_comp_quadrupleRedefineMap_old_comp,
    nilpotencyLength_quadrupleRedefineMap_comp_old_apply,
    nilpotencyLength_apply_succ ((isNilpotentPair_def f g).mp h) hv0,
    (isBalanced_iff_nilpotencyLength_eq h v).mp hv]

/-- When $v$ and $w$ are unbalanced for $(f, g)$, $v$ becomes balanced for $(f', g)$. -/
theorem isBalanced_quadrupleRedefineMap_left {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsUnbalanced f g v) (hw : IsUnbalanced g f w) :
    IsBalanced (quadrupleRedefineMap compl h hv.ne_zero
      (cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced h hv hw)) g v := by
  have h' := isNilpotentPair_quadrupleRedefineMap compl h hv.ne_zero
    (cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced h hv hw)
  rw [isBalanced_iff_nilpotencyLength_eq h', nilpotencyLength_comp_quadrupleRedefineMap_self,
    nilpotencyLength_quadrupleRedefineMap_comp_apply_self,
    (isUnbalanced_iff_nilpotencyLength_succ_eq (isNilpotentPair_comm.mp h) w).mp hw]

/-- When $v$ and $w$ are unbalanced for $(f, g)$, $f(v)$ becomes balanced for $(g, f')$. -/
theorem isBalanced_quadrupleRedefineMap_right {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsUnbalanced f g v) (hw : IsUnbalanced g f w) :
    IsBalanced g (quadrupleRedefineMap compl h hv.ne_zero
      (cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced h hv hw)) (f v) := by
  have h' := isNilpotentPair_comm.mp (isNilpotentPair_quadrupleRedefineMap compl h hv.ne_zero
    (cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced h hv hw))
  rw [isBalanced_iff_nilpotencyLength_eq h', nilpotencyLength_quadrupleRedefineMap_comp_old_apply,
    nilpotencyLength_comp_quadrupleRedefineMap_old_comp]
  have hsucc := nilpotencyLength_apply_succ ((isNilpotentPair_def f g).mp h) hv.ne_zero
  have hvu := (isUnbalanced_iff_nilpotencyLength_succ_eq h v).mp hv
  omega

/-- Forward map $\rho : (f, g, v_b, w_b) \mapsto (f', g, v_b, f(v_b))$ from nonzero balanced
quadruples to unbalanced quadruples associated to a complement choice `compl`. -/
noncomputable def quadrupleRho : NonzeroBalancedQuadruple K V W → UnbalancedQuadruple K V W :=
  fun ⟨⟨f, g, v, _⟩, h, hv0, hv, hw⟩ ↦
    let hdisj := cyclicSubspace_inf_apply_eq_bot_of_isBalanced h hv hw
    ⟨(quadrupleRedefineMap compl h hv0 hdisj, g, v, f v),
      isNilpotentPair_quadrupleRedefineMap compl h hv0 hdisj,
      isUnbalanced_quadrupleRedefineMap_left compl h hv0 hv hw,
      isUnbalanced_quadrupleRedefineMap_right compl h hv0 hv hw⟩

/-- Underlying tuple of `quadrupleRho compl q`. -/
@[simp, grind =]
theorem coe_quadrupleRho_apply (q : NonzeroBalancedQuadruple K V W) :
    (quadrupleRho compl q).1 = (quadrupleRedefineMap compl q.2.1 q.2.2.1
      (cyclicSubspace_inf_apply_eq_bot_of_isBalanced q.2.1 q.2.2.2.1 q.2.2.2.2),
      q.1.2.1, q.1.2.2.1, q.1.1 q.1.2.2.1) := by rfl

/-- Inverse map $\rho' : (f', g, v_u, w_u) \mapsto (f'', g, v_u, f'(v_u))$ from unbalanced
quadruples to nonzero balanced quadruples associated to a complement choice `compl`. -/
noncomputable def quadrupleRhoInv : UnbalancedQuadruple K V W → NonzeroBalancedQuadruple K V W :=
  fun ⟨⟨f, g, v, _⟩, h, hv, hw⟩ ↦
    let hdisj := cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced h hv hw
    ⟨(quadrupleRedefineMap compl h hv.ne_zero hdisj, g, v, f v),
      isNilpotentPair_quadrupleRedefineMap compl h hv.ne_zero hdisj, hv.ne_zero,
      isBalanced_quadrupleRedefineMap_left compl h hv hw,
      isBalanced_quadrupleRedefineMap_right compl h hv hw⟩

/-- Underlying tuple of `quadrupleRhoInv compl q`. -/
@[simp, grind =]
theorem coe_quadrupleRhoInv_apply (q : UnbalancedQuadruple K V W) :
    (quadrupleRhoInv compl q).1 = (quadrupleRedefineMap compl q.2.1 q.2.2.1.ne_zero
      (cyclicSubspace_inf_apply_eq_bot_of_isUnbalanced q.2.1 q.2.2.1 q.2.2.2),
      q.1.2.1, q.1.2.2.1, q.1.1 q.1.2.2.1) := by rfl

/-- $\rho' \circ \rho = \mathrm{id}$ on `NonzeroBalancedQuadruple K V W`. -/
@[simp, grind =]
theorem quadrupleRhoInv_quadrupleRho (q : NonzeroBalancedQuadruple K V W) :
    quadrupleRhoInv compl (quadrupleRho compl q) = q :=
  Subtype.ext (by simp)

/-- $\rho \circ \rho' = \mathrm{id}$ on `UnbalancedQuadruple K V W`. -/
@[simp, grind =]
theorem quadrupleRho_quadrupleRhoInv (q : UnbalancedQuadruple K V W) :
    quadrupleRho compl (quadrupleRhoInv compl q) = q :=
  Subtype.ext (by simp)

/-- Equivalence between `NonzeroBalancedQuadruple K V W` and `UnbalancedQuadruple K V W`
induced by an explicit submodule complement selector `compl`. -/
noncomputable def nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl :
    NonzeroBalancedQuadruple K V W ≃ UnbalancedQuadruple K V W where
  toFun := quadrupleRho compl
  invFun := quadrupleRhoInv compl
  left_inv := quadrupleRhoInv_quadrupleRho compl
  right_inv := quadrupleRho_quadrupleRhoInv compl

/-- Forward evaluation of `nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl`. -/
@[simp, grind =]
theorem nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl_apply
    (q : NonzeroBalancedQuadruple K V W) :
    nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl compl q = quadrupleRho compl q := by rfl

/-- Inverse evaluation of `nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl`. -/
@[simp, grind =]
theorem nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl_symm_apply
    (q : UnbalancedQuadruple K V W) :
    (nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl compl).symm q =
      quadrupleRhoInv compl q := by rfl

end Parameterized

/-- Bijection between quadruples $(f, g, v_b, w_b)$ with $(f, g)$ nilpotent, $v_b \ne 0$ balanced
in $V$, and $w_b$ balanced in $W$, and quadruples $(f, g, v_u, w_u)$ with $(f, g)$ nilpotent,
$v_u$ unbalanced in $V$, and $w_u$ unbalanced in $W$. -/
noncomputable def nonzeroBalancedQuadrupleEquivUnbalancedQuadruple
    (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    NonzeroBalancedQuadruple K V W ≃ UnbalancedQuadruple K V W :=
  nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl (classicalQuadrupleComplChoice K V)

/-- Definitional unfolding of `nonzeroBalancedQuadrupleEquivUnbalancedQuadruple`. -/
theorem nonzeroBalancedQuadrupleEquivUnbalancedQuadruple_def
    (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    nonzeroBalancedQuadrupleEquivUnbalancedQuadruple K V W =
      nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl
        (classicalQuadrupleComplChoice K V) := by rfl

end QuadrupleInvolution

/-! ### Decomposition of All Balanced Quadruples -/

section BalancedQuadrupleDecomposition

/-- Canonical decomposition of `BalancedQuadruple K V W` into nonzero balanced quadruples
($v_b \ne 0$) and right-balanced nilpotent triples ($v_b = 0$). -/
noncomputable def balancedQuadrupleSplitZeroEquiv (K V W : Type*) [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] :
    BalancedQuadruple K V W ≃ NonzeroBalancedQuadruple K V W ⊕
      {t : (V →ₗ[K] W) × (W →ₗ[K] V) × W // IsNilpotentPair t.1 t.2.1 ∧ IsBalanced t.2.1 t.1 t.2.2}
    where
  toFun q := by
    classical
    exact if hv0 : q.1.2.2.1 ≠ 0 then Sum.inl ⟨q.1, q.2.1, hv0, q.2.2.1, q.2.2.2⟩
      else Sum.inr ⟨(q.1.1, q.1.2.1, q.1.2.2.2), q.2.1, q.2.2.2⟩
  invFun
    | Sum.inl q => ⟨q.1, q.2.1, q.2.2.2.1, q.2.2.2.2⟩
    | Sum.inr t => ⟨(t.1.1, t.1.2.1, 0, t.1.2.2), t.2.1, isBalanced_zero t.1.1 t.1.2.1, t.2.2⟩
  left_inv q := by
    classical
    rcases q with ⟨⟨f, g, v, w⟩, hnil, hv, hw⟩
    dsimp only; split_ifs with hv0
    · rfl
    · push Not at hv0; subst hv0; rfl
  right_inv s := by
    classical
    rcases s with ⟨⟨f, g, v, w⟩, hnil, hv0, hv, hw⟩ | ⟨⟨f, g, w⟩, hnil, hw⟩
    · dsimp only; rw [dite_eq_left hv0]
    · dsimp only; rw [dite_eq_right (not_not.mpr rfl)]

section Parameterized

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (compl : QuadrupleComplChoice K V)

/-- Parameterized bijection between all balanced quadruples and the disjoint union of unbalanced
quadruples with right-balanced nilpotent triples $(f, g, w_b)$. -/
noncomputable def balancedQuadrupleEquivSumOfCompl :
    BalancedQuadruple K V W ≃ UnbalancedQuadruple K V W ⊕
      {t : (V →ₗ[K] W) × (W →ₗ[K] V) × W // IsNilpotentPair t.1 t.2.1 ∧ IsBalanced t.2.1 t.1 t.2.2}
    :=
  (balancedQuadrupleSplitZeroEquiv K V W).trans
    (Equiv.sumCongr (nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl compl) (Equiv.refl _))

/-- On a balanced quadruple with $v_b \ne 0$, `balancedQuadrupleEquivSumOfCompl` applies
`quadrupleRho compl` in the left summand. -/
theorem balancedQuadrupleEquivSumOfCompl_of_ne_zero (q : BalancedQuadruple K V W)
    (hv0 : q.1.2.2.1 ≠ 0) :
    balancedQuadrupleEquivSumOfCompl compl q =
      Sum.inl (quadrupleRho compl ⟨q.1, q.2.1, hv0, q.2.2.1, q.2.2.2⟩) := by
  simp only [balancedQuadrupleEquivSumOfCompl, balancedQuadrupleSplitZeroEquiv,
    Equiv.trans_apply, Equiv.coe_fn_mk]
  split_ifs; rfl

/-- On a balanced quadruple with $v_b = 0$, `balancedQuadrupleEquivSumOfCompl` projects to the
right summand $(f, g, w_b)$. -/
@[simp, grind =]
theorem balancedQuadrupleEquivSumOfCompl_zero (f : V →ₗ[K] W) (g : W →ₗ[K] V) (w : W)
    (hnil : IsNilpotentPair f g) (hw : IsBalanced g f w) :
    balancedQuadrupleEquivSumOfCompl compl ⟨(f, g, 0, w), hnil, isBalanced_zero f g, hw⟩ =
      Sum.inr ⟨(f, g, w), hnil, hw⟩ := by
  simp only [balancedQuadrupleEquivSumOfCompl, balancedQuadrupleSplitZeroEquiv,
    Equiv.trans_apply, Equiv.coe_fn_mk]
  split_ifs with hv'
  · exact absurd rfl hv'
  · rfl

end Parameterized

/-- Bijection between the type of balanced quadruples $(f, g, v_b, w_b)$ and the disjoint union of
unbalanced quadruples $(f, g, v_u, w_u)$ with right-balanced nilpotent triples $(f, g, w_b)$. -/
noncomputable def balancedQuadrupleEquivSum (K V W : Type*) [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] :
    BalancedQuadruple K V W ≃ UnbalancedQuadruple K V W ⊕
      {t : (V →ₗ[K] W) × (W →ₗ[K] V) × W // IsNilpotentPair t.1 t.2.1 ∧ IsBalanced t.2.1 t.1 t.2.2}
    :=
  balancedQuadrupleEquivSumOfCompl (classicalQuadrupleComplChoice K V)

/-- Definitional unfolding of `balancedQuadrupleEquivSum`. -/
theorem balancedQuadrupleEquivSum_def (K V W : Type*) [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] :
    balancedQuadrupleEquivSum K V W =
      balancedQuadrupleEquivSumOfCompl (classicalQuadrupleComplChoice K V) := by rfl

/-- Evaluating `(balancedQuadrupleEquivSum K V W).symm` on a right-balanced triple inserts
$v_b = 0$. -/
@[simp, grind =]
theorem balancedQuadrupleEquivSum_symm_inr {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W]
    (t : {t : (V →ₗ[K] W) × (W →ₗ[K] V) × W //
      IsNilpotentPair t.1 t.2.1 ∧ IsBalanced t.2.1 t.1 t.2.2}) :
    (balancedQuadrupleEquivSum K V W).symm (Sum.inr t) =
      ⟨(t.1.1, t.1.2.1, 0, t.1.2.2), t.2.1, isBalanced_zero t.1.1 t.1.2.1, t.2.2⟩ := by rfl

end BalancedQuadrupleDecomposition

/-! ### Non-Vacuity Verification on Explicit $2$-Dimensional Vector Spaces -/

section NonVacuity

/-- Over every field $K$, $(f, g, e_0, e_1)$ on $K^2 \times K^2$ is a genuine non-degenerate
inhabitant of `NonzeroBalancedQuadruple K (Fin 2 → K) (Fin 2 → K)` with $f \ne 0$, $g \ne 0$,
$e_0 \ne 0$, and $e_1 \ne 0$, mapped by `nonzeroBalancedQuadrupleEquivUnbalancedQuadruple` to an
explicit unbalanced quadruple whose composite $g \circ f'$ has nilpotency index $2$. -/
theorem exists_nontrivial_nonzeroBalancedQuadruple_and_rho_image (K : Type*) [Field K] :
    ∃ (q : NonzeroBalancedQuadruple K (Fin 2 → K) (Fin 2 → K)),
      q.1.1 ≠ 0 ∧ q.1.2.1 ≠ 0 ∧ q.1.2.2.1 ≠ 0 ∧ q.1.2.2.2 ≠ 0 ∧
      ((nonzeroBalancedQuadrupleEquivUnbalancedQuadruple K _ _ q).1.2.1.comp
        (nonzeroBalancedQuadrupleEquivUnbalancedQuadruple K _ _ q).1.1)
        (nonzeroBalancedQuadrupleEquivUnbalancedQuadruple K _ _ q).1.2.2.1 ≠ 0 ∧
      (((nonzeroBalancedQuadrupleEquivUnbalancedQuadruple K _ _ q).1.2.1.comp
        (nonzeroBalancedQuadrupleEquivUnbalancedQuadruple K _ _ q).1.1) ^ 2)
        (nonzeroBalancedQuadrupleEquivUnbalancedQuadruple K _ _ q).1.2.2.1 = 0 := by
  let f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    (LinearMap.single K (fun _ : Fin 2 ↦ K) 0).comp (LinearMap.proj 0)
  let g : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    (LinearMap.single K (fun _ : Fin 2 ↦ K) 1).comp (LinearMap.proj 1)
  let e₀ : Fin 2 → K := Pi.single 0 1
  let e₁ : Fin 2 → K := Pi.single 1 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [e₀] at h0
  have he₁ : e₁ ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [e₁] at h1
  have hgf : g.comp f = 0 := by ext x i; simp [f, g]
  have hfg : f.comp g = 0 := by ext y i; simp [f, g]
  have hnil : IsNilpotentPair f g := (isNilpotentPair_def f g).mpr ⟨1, by rw [pow_one, hgf]⟩
  have hfe₀ : f e₀ = e₀ := by ext i; simp [f, e₀]
  have hge₁ : g e₁ = e₁ := by ext i; simp [g, e₁]
  have hlen0_e₁ : nilpotencyLength (0 : Module.End K (Fin 2 → K)) e₁ = 1 := by
    rw [nilpotencyLength_eq_iff ⟨1, pow_one 0⟩]
    refine ⟨by simp, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simpa using he₁
  have hv_bal : IsBalanced f g e₀ := by
    rw [isBalanced_iff_nilpotencyLength_eq hnil, hgf, hfg, hfe₀]
  have hw_bal : IsBalanced g f e₁ := by
    rw [isBalanced_iff_nilpotencyLength_eq (isNilpotentPair_comm.mp hnil), hfg, hgf, hge₁, hlen0_e₁]
  refine ⟨⟨(f, g, e₀, e₁), hnil, he₀, hv_bal, hw_bal⟩, ?_, ?_, he₀, he₁, ?_, ?_⟩
  · exact fun hf0 ↦ he₀ (by simpa [hfe₀] using LinearMap.congr_fun hf0 e₀)
  · exact fun hg0 ↦ he₁ (by simpa [hge₁] using LinearMap.congr_fun hg0 e₁)
  · rw [nonzeroBalancedQuadrupleEquivUnbalancedQuadruple_def,
      nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl_apply,
      coe_quadrupleRho_apply, comp_quadrupleRedefineMap_apply_self, hge₁]
    exact he₁
  · rw [nonzeroBalancedQuadrupleEquivUnbalancedQuadruple_def,
      nonzeroBalancedQuadrupleEquivUnbalancedQuadrupleOfCompl_apply,
      coe_quadrupleRho_apply, comp_quadrupleRedefineMap_pow_succ_apply_self _ _ _ _ (k := 1),
      pow_one, hgf, LinearMap.zero_apply]

end NonVacuity

end Papers.arxiv_2512_03367
