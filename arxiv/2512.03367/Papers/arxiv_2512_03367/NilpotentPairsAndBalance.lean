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

public import Papers.arxiv_2512_03367.LinearAlgebraPairs
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Nilpotent Pairs, Cyclic Subspaces, and Balanced / Unbalanced Vectors

This module formalizes the theory of nilpotent pairs, cyclic subspaces $T[v]$, nilpotency lengths,
balanced and unbalanced vectors, and their invariant-subspace structure from Sections 3.2 and 3.3
of `arXiv:2512.03367v1` under standard Lean axioms:

- Symmetry of nilpotency for pairs $(f, g)$ (`IsNilpotentPair`, `isNilpotentPair_comm`,
  `NilpotentPair`, `nilpotentPairSwapEquiv`).
- Cyclic subspace $T[v]$ (`cyclicSubspace`), vector nilpotency length (`nilpotencyLength`), Krylov
  basis (`cyclicBasis`), dimension formula (`finrank_cyclicSubspace`), and socle containment
  (`socle_mem_cyclicSubspace_of_mem`).
- Balanced and unbalanced vectors (`IsBalanced`, `IsUnbalanced`), the dichotomy
  (`isBalanced_or_isUnbalanced`), socle and kernel criteria
  (`isBalanced_iff_apply_pow_pred_ne_zero`, `isBalanced_iff_ker_inf_cyclicSubspace_eq_bot`), and
  restriction isomorphism (`IsBalanced.cyclicLinearEquiv`).
- Stability under $T[v]$, $f$, and $g$, invariant-subspace union decompositions, and cyclic
  direct-sum disjointness.

## Main declarations

- `Papers.arxiv_2512_03367.IsNilpotentPair`, `Papers.arxiv_2512_03367.NilpotentPair`,
  `Papers.arxiv_2512_03367.cyclicSubspace`, `Papers.arxiv_2512_03367.nilpotencyLength`,
  `Papers.arxiv_2512_03367.cyclicBasis`
- `Papers.arxiv_2512_03367.IsBalanced`, `Papers.arxiv_2512_03367.IsUnbalanced`,
  `Papers.arxiv_2512_03367.isBalanced_or_isUnbalanced`,
  `Papers.arxiv_2512_03367.IsBalanced.cyclicLinearEquiv`
- `Papers.arxiv_2512_03367.IsBalanced.of_mem_cyclicSubspace`,
  `Papers.arxiv_2512_03367.IsUnbalanced.of_mem_cyclicSubspace`,
  `Papers.arxiv_2512_03367.IsBalanced.isUnbalanced_apply`,
  `Papers.arxiv_2512_03367.IsUnbalanced.isBalanced_apply`
- `Papers.arxiv_2512_03367.setOf_isBalanced_eq_iUnion_invariant`,
  `Papers.arxiv_2512_03367.setOf_isUnbalanced_union_zero_eq_iUnion_invariant`,
  `Papers.arxiv_2512_03367.cyclicSubspace_inf_eq_bot_of_isBalanced_of_isUnbalanced`,
  `Papers.arxiv_2512_03367.cyclicSubspace_inf_apply_eq_bot_of_isBalanced`,
  `Papers.arxiv_2512_03367.cyclicSubspace_apply_inf_eq_bot_of_isBalanced`,
  `Papers.arxiv_2512_03367.cyclicSubspaceSupEquivLeft`,
  `Papers.arxiv_2512_03367.cyclicSubspaceSupEquivRight`

## Source correspondence

Corresponds to `arXiv:2512.03367v1` (`main.tex`, `fig_00009.tex`,
`fig_00010.tex`):
- Section 3.2 (`\label{subsection_nilp_pairs_balanced_vec}`, lines 498--514): `IsNilpotentPair`,
  `NilpotentPair`, `cyclicSubspace`, `nilpotencyLength`, `cyclicBasis`, `IsBalanced`,
  `IsUnbalanced`, `isBalanced_or_isUnbalanced`, `IsBalanced.cyclicLinearEquiv`.
- Section 3.3 (`\label{subsection_nilp_pairs_bal_finite_field}`, lines 683--716):
  - Lemma 3.11: `IsBalanced.of_mem_cyclicSubspace`, `IsUnbalanced.of_mem_cyclicSubspace`,
    `IsBalanced.isUnbalanced_apply`, `IsUnbalanced.isBalanced_apply`.
  - Corollary 3.12: `setOf_isBalanced_eq_iUnion_invariant`,
    `setOf_isUnbalanced_union_zero_eq_iUnion_invariant`.
  - Corollary 3.13: `cyclicSubspace_inf_eq_bot_of_isBalanced_of_isUnbalanced`.
  - Corollary 3.14: `cyclicSubspace_inf_apply_eq_bot_of_isBalanced`,
    `cyclicSubspace_apply_inf_eq_bot_of_isBalanced`, `cyclicSubspaceSupEquivLeft`,
    `cyclicSubspaceSupEquivRight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

private lemma end_pow_succ_apply' {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = T ((T ^ k) x) := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma end_pow_succ'_apply' {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = (T ^ k) (T x) := by
  rw [pow_succ, mul_apply_eq_comp]

private lemma end_pow_add_apply' {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (a b : ℕ) (x : V) : (T ^ (a + b)) x = (T ^ a) ((T ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]

/-! ### Nilpotent Pairs and Cyclic Subspaces -/

section NilpotentPairsAndCyclic

/-- An ordered pair $(f : V \to W, g : W \to V)$ is a *nilpotent pair* if $g \circ f$ is
nilpotent. -/
def IsNilpotentPair {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) : Prop :=
  IsNilpotent (g.comp f)

/-- Definitional unfolding of `IsNilpotentPair`. -/
theorem isNilpotentPair_def {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    IsNilpotentPair f g ↔ IsNilpotent (g.comp f) := by rfl

/-- Symmetry of `IsNilpotentPair`: $g \circ f$ is nilpotent iff $f \circ g$ is nilpotent. -/
theorem isNilpotentPair_comm {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] {f : V →ₗ[K] W} {g : W →ₗ[K] V} :
    IsNilpotentPair f g ↔ IsNilpotentPair g f :=
  isNilpotent_comp_comm f g

/-- The pair $(0, g)$ is always a nilpotent pair. -/
@[simp, grind ←]
theorem IsNilpotentPair.zero_left {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (g : W →ₗ[K] V) :
    IsNilpotentPair (0 : V →ₗ[K] W) g := by
  simp [IsNilpotentPair]

/-- The pair $(f, 0)$ is always a nilpotent pair. -/
@[simp, grind ←]
theorem IsNilpotentPair.zero_right {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) :
    IsNilpotentPair f (0 : W →ₗ[K] V) := by
  simp [IsNilpotentPair]

/-- The type $\mathcal{N}(V, W)$ of nilpotent pairs of linear maps between $V$ and $W$. -/
abbrev NilpotentPair (K V W : Type*) [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] :=
  {p : (V →ₗ[K] W) × (W →ₗ[K] V) // IsNilpotentPair p.1 p.2}

/-- Canonical swap equivalence $\mathcal{N}(V, W) \simeq \mathcal{N}(W, V)$. -/
def nilpotentPairSwapEquiv (K V W : Type*) [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] :
    NilpotentPair K V W ≃ NilpotentPair K W V where
  toFun p := ⟨(p.1.2, p.1.1), isNilpotentPair_comm.mp p.2⟩
  invFun q := ⟨(q.1.2, q.1.1), isNilpotentPair_comm.mp q.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The $T$-cyclic subspace $T[v] = \mathrm{span}_K \{T^k v \mid k \in \mathbb{N}\}$. -/
def cyclicSubspace {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (v : V) : Submodule K V :=
  Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) v)

/-- Definitional unfolding of `cyclicSubspace`. -/
theorem cyclicSubspace_def {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (v : V) :
    cyclicSubspace T v = Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) v) := by rfl

/-- Every iterate $T^k v$ belongs to `cyclicSubspace T v`. -/
theorem pow_apply_mem_cyclicSubspace {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (v : V) (k : ℕ) :
    (T ^ k) v ∈ cyclicSubspace T v :=
  Submodule.subset_span ⟨k, rfl⟩

/-- The generator $v$ belongs to `cyclicSubspace T v`. -/
@[simp, grind ←]
theorem mem_cyclicSubspace_self {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (v : V) :
    v ∈ cyclicSubspace T v := by
  simpa using pow_apply_mem_cyclicSubspace T v 0

/-- The cyclic subspace generated by $0$ is $\bot$. -/
@[simp, grind =]
theorem cyclicSubspace_zero {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) :
    cyclicSubspace T (0 : V) = ⊥ := by
  rw [cyclicSubspace_def, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  simp

/-- `cyclicSubspace T v` equals $\bot$ if and only if $v = 0$. -/
@[simp, grind =]
theorem cyclicSubspace_eq_bot_iff {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} {v : V} :
    cyclicSubspace T v = ⊥ ↔ v = 0 :=
  ⟨fun h ↦ (Submodule.mem_bot K).mp (h ▸ mem_cyclicSubspace_self T v),
    fun hv ↦ hv ▸ cyclicSubspace_zero T⟩

/-- `cyclicSubspace T v` is $T$-invariant. -/
theorem apply_mem_cyclicSubspace {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} {v x : V} (hx : x ∈ cyclicSubspace T v) :
    T x ∈ cyclicSubspace T v := by
  refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by simpa only [map_add] using add_mem ha hb)
    (fun c a _ ha ↦ by simpa only [map_smul] using Submodule.smul_mem _ c ha) hx
  subst hk
  simpa only [← end_pow_succ_apply'] using pow_apply_mem_cyclicSubspace T v (k + 1)

/-- For any $T$-invariant submodule $U \le V$, `cyclicSubspace T v ≤ U` holds iff `v ∈ U`. -/
theorem cyclicSubspace_le_iff {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} {v : V} {U : Submodule K V} (hU : ∀ x ∈ U, T x ∈ U) :
    cyclicSubspace T v ≤ U ↔ v ∈ U := by
  refine ⟨fun h ↦ h (mem_cyclicSubspace_self T v), fun hv ↦ ?_⟩
  rw [cyclicSubspace_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  induction k with
  | zero => exact hv
  | succ k ih =>
    change (T ^ (k + 1)) v ∈ U
    rw [end_pow_succ_apply']
    exact hU _ ih

/-- If $u \in T[v]$, then $T[u] \le T[v]$. -/
theorem cyclicSubspace_le_of_mem {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} {v u : V} (hu : u ∈ cyclicSubspace T v) :
    cyclicSubspace T u ≤ cyclicSubspace T v :=
  (cyclicSubspace_le_iff fun _ hx ↦ apply_mem_cyclicSubspace hx).mpr hu

/-- For any pair $(f, g)$, $f$ maps $(g \circ f)[v]$ onto $(f \circ g)[f(v)]$. -/
@[simp, grind =]
theorem map_cyclicSubspace_comp {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    (cyclicSubspace (g.comp f) v).map f = cyclicSubspace (f.comp g) (f v) := by
  rw [cyclicSubspace_def, cyclicSubspace_def, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span K)
    (congrArg Set.range (funext fun k ↦ LinearMap.congr_fun (comp_pow_comp f g k) v))

/-- Applying $T$ to `cyclicSubspace T v` equals `cyclicSubspace T (T v)`. -/
@[simp, grind =]
theorem cyclicSubspace_apply_eq_map {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (v : V) :
    cyclicSubspace T (T v) = (cyclicSubspace T v).map T := by
  simpa using (map_cyclicSubspace_comp T LinearMap.id v).symm

/-- Minimal exponent $a \in \mathbb{N}$ such that $T^a v = 0$ when $v$ is $T$-nilpotent (and $0$
otherwise). -/
noncomputable def nilpotencyLength {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (v : V) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, (T ^ k) v = 0 then Nat.find h else 0

/-- At $v = 0$, `nilpotencyLength T 0 = 0`. -/
@[simp, grind =]
theorem nilpotencyLength_zero {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) :
    nilpotencyLength T (0 : V) = 0 := by
  classical
  rw [nilpotencyLength]
  split_ifs with h
  · exact (Nat.find_eq_zero h).mpr (by simp)
  · rfl

/-- For every $k < \mathrm{nilpotencyLength}(T, v)$, $T^k v \ne 0$. -/
theorem pow_lt_nilpotencyLength_ne_zero {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} {v : V} {k : ℕ} (hk : k < nilpotencyLength T v) :
    (T ^ k) v ≠ 0 := by
  classical
  rw [nilpotencyLength] at hk
  split_ifs at hk with h
  · exact Nat.find_min h hk
  · omega

/-- If $T^m v = 0$ for some $m$, then $T^{\mathrm{nilpotencyLength}(T, v)} v = 0$. -/
theorem pow_nilpotencyLength_apply_of_exists {K V : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] {T : Module.End K V} {v : V} (h : ∃ k : ℕ, (T ^ k) v = 0) :
    (T ^ nilpotencyLength T v) v = 0 := by
  classical
  rw [nilpotencyLength, dite_eq_left h]
  exact Nat.find_spec h

/-- When $T$ is nilpotent, $T^{\mathrm{nilpotencyLength}(T, v)} v = 0$. -/
@[simp, grind =]
theorem pow_nilpotencyLength_apply {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) (v : V) :
    (T ^ nilpotencyLength T v) v = 0 :=
  pow_nilpotencyLength_apply_of_exists (let ⟨n, hn⟩ := hT; ⟨n, by simp [hn]⟩)

/-- Minimality bound: if $T^k v = 0$, then $\mathrm{nilpotencyLength}(T, v) \le k$. -/
theorem nilpotencyLength_le_of_pow_apply_eq_zero {K V : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] {T : Module.End K V} {v : V} {k : ℕ} (hk : (T ^ k) v = 0) :
    nilpotencyLength T v ≤ k := by
  classical
  rw [nilpotencyLength]
  split_ifs with h
  · exact Nat.find_min' h hk
  · exact absurd ⟨k, hk⟩ h

/-- Characterization of `nilpotencyLength T v = a` for nilpotent $T$. -/
theorem nilpotencyLength_eq_iff {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) {v : V} {a : ℕ} :
    nilpotencyLength T v = a ↔ (T ^ a) v = 0 ∧ ∀ k < a, (T ^ k) v ≠ 0 := by
  refine ⟨fun ha ↦ ⟨ha ▸ pow_nilpotencyLength_apply hT v,
    fun k hk ↦ pow_lt_nilpotencyLength_ne_zero (ha ▸ hk)⟩, fun ⟨ha, hmin⟩ ↦ ?_⟩
  refine le_antisymm (nilpotencyLength_le_of_pow_apply_eq_zero ha) ?_
  by_contra hlt
  exact hmin _ (not_le.mp hlt) (pow_nilpotencyLength_apply hT v)

/-- For nilpotent $T$, `nilpotencyLength T v = 0` holds iff $v = 0$. -/
theorem nilpotencyLength_eq_zero_iff {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) {v : V} :
    nilpotencyLength T v = 0 ↔ v = 0 := by
  rw [nilpotencyLength_eq_iff hT]; simp

/-- For nilpotent $T$, `0 < nilpotencyLength T v` holds iff $v \ne 0$. -/
theorem nilpotencyLength_pos_iff {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) {v : V} :
    0 < nilpotencyLength T v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, nilpotencyLength_eq_zero_iff hT]

/-- For nilpotent $T$ and $v \ne 0$, applying $T$ decreases `nilpotencyLength` by $1$. -/
theorem nilpotencyLength_apply_succ {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) {v : V} (hv : v ≠ 0) :
    nilpotencyLength T (T v) + 1 = nilpotencyLength T v := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((nilpotencyLength_pos_iff hT).mpr hv).ne'
  rw [hm, Nat.succ_inj, nilpotencyLength_eq_iff hT]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have h := pow_nilpotencyLength_apply hT v
    rwa [hm, end_pow_succ'_apply'] at h
  · have h := pow_lt_nilpotencyLength_ne_zero (T := T) (v := v) (k := k + 1) (by omega)
    rwa [end_pow_succ'_apply'] at h

/-- Over a field $K$, $(v, Tv, \dots, T^{a-1}v)$ where $a = \mathrm{nilpotencyLength}(T, v)$ are
linearly independent. -/
theorem linearIndependent_pow_nilpotencyLength {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (T : Module.End K V) (v : V) :
    LinearIndependent K (fun i : Fin (nilpotencyLength T v) ↦ (T ^ (i : ℕ)) v) := by
  classical
  let a := nilpotencyLength T v
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  have ha_pos : 0 < a := i₁.pos
  have hex : ∃ k : ℕ, (T ^ k) v = 0 := by
    by_contra hno
    have ha0 : a = 0 := by simp [a, nilpotencyLength, hno]
    omega
  have hTa : (T ^ a) v = 0 := pow_nilpotencyLength_apply_of_exists hex
  let S : Finset (Fin a) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hS : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
  let i₀ : Fin a := S.min' hS
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hmin : ∀ j : Fin a, j < i₀ → c j = 0 := fun j hj ↦ by
    by_contra hcj
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩))
  have happ := congrArg (T ^ (a - 1 - (i₀ : ℕ))) hc
  rw [map_sum, map_zero, Finset.sum_eq_single i₀] at happ
  · rw [map_smul, ← end_pow_add_apply', show a - 1 - (i₀ : ℕ) + (i₀ : ℕ) = a - 1 by omega,
      smul_eq_zero] at happ
    exact pow_lt_nilpotencyLength_ne_zero (T := T) (v := v) (by omega) (happ.resolve_left hci₀)
  · intro j _ hjne
    rcases lt_trichotomy j i₀ with hlt | rfl | hgt
    · simp [hmin j hlt]
    · exact absurd rfl hjne
    · rw [map_smul, ← end_pow_add_apply']
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a ≤ a - 1 - (i₀ : ℕ) + (j : ℕ) by
        have : (i₀ : ℕ) < (j : ℕ) := hgt; omega)
      rw [hd, add_comm a d, end_pow_add_apply', hTa, map_zero, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i₀) h

private lemma pow_eq_zero_of_ge_nilpotencyLength {K V : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] {T : Module.End K V} (hT : IsNilpotent T) (v : V) {k : ℕ}
    (hk : nilpotencyLength T v ≤ k) : (T ^ k) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, end_pow_add_apply', pow_nilpotencyLength_apply hT v, map_zero]

private lemma cyclicSubspace_eq_span_fin {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) (v : V) :
    cyclicSubspace T v =
      Submodule.span K (Set.range fun i : Fin (nilpotencyLength T v) ↦ (T ^ (i : ℕ)) v) := by
  refine le_antisymm ?_ ?_
  · rw [cyclicSubspace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k (nilpotencyLength T v) with hk | hk
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · change (T ^ k) v ∈ _
      rw [pow_eq_zero_of_ge_nilpotencyLength hT v hk]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact pow_apply_mem_cyclicSubspace T v i

/-- Canonical Krylov ordered basis $(v, Tv, \dots, T^{a-1}v)$ of `cyclicSubspace T v`. -/
noncomputable def cyclicBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (hT : IsNilpotent T) (v : V) :
    Module.Basis (Fin (nilpotencyLength T v)) K (cyclicSubspace T v) :=
  (Module.Basis.span (linearIndependent_pow_nilpotencyLength T v)).map
    (LinearEquiv.ofEq _ _ (cyclicSubspace_eq_span_fin hT v).symm)

/-- Coerced evaluation of `cyclicBasis T hT v`. -/
@[simp, grind =]
theorem coe_cyclicBasis_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (hT : IsNilpotent T) (v : V) (i : Fin (nilpotencyLength T v)) :
    ((cyclicBasis T hT v i : cyclicSubspace T v) : V) = (T ^ (i : ℕ)) v := by
  simp [cyclicBasis, Module.Basis.span_apply]

/-- For nilpotent $T$, `cyclicSubspace T v` is finite-dimensional. -/
theorem finiteDimensional_cyclicSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) (v : V) :
    FiniteDimensional K (cyclicSubspace T v) :=
  Module.Finite.of_basis (cyclicBasis T hT v)

/-- Dimension formula: for nilpotent $T$, $\dim_K T[v] = \mathrm{nilpotencyLength}(T, v)$. -/
theorem finrank_cyclicSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) (v : V) :
    Module.finrank K (cyclicSubspace T v) = nilpotencyLength T v := by
  rw [Module.finrank_eq_card_basis (cyclicBasis T hT v), Fintype.card_fin]

/-- For nilpotent $T$ and nonzero $u \in T[v]$, $T^{\mathrm{nilpotencyLength}(T, v) - 1} v \in
T[u]$. -/
theorem socle_mem_cyclicSubspace_of_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} (hT : IsNilpotent T) {v u : V}
    (hu : u ∈ cyclicSubspace T v) (hu0 : u ≠ 0) :
    (T ^ (nilpotencyLength T v - 1)) v ∈ cyclicSubspace T u := by
  classical
  let a := nilpotencyLength T v
  let b := cyclicBasis T hT v
  let c : Fin a → K := b.equivFun ⟨u, hu⟩
  have hu_sum : u = ∑ i : Fin a, c i • (T ^ (i : ℕ)) v := by
    have h1 := congrArg (Subtype.val : cyclicSubspace T v → V) (b.sum_equivFun ⟨u, hu⟩).symm
    rw [Submodule.coe_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by rw [SetLike.val_smul, coe_cyclicBasis_apply])
  have hex : ∃ i : Fin a, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu0 (by rw [hu_sum]; simp [hall])
  obtain ⟨i₁, hi₁⟩ := hex
  have ha_pos : 0 < a := i₁.pos
  let S : Finset (Fin a) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hS : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
  let i₀ : Fin a := S.min' hS
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hmin : ∀ j : Fin a, j < i₀ → c j = 0 := fun j hj ↦ by
    by_contra hcj
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩))
  have happ : (T ^ (a - 1 - (i₀ : ℕ))) u = c i₀ • (T ^ (a - 1)) v := by
    rw [hu_sum, map_sum, Finset.sum_eq_single i₀]
    · rw [map_smul, ← end_pow_add_apply', show a - 1 - (i₀ : ℕ) + (i₀ : ℕ) = a - 1 by omega]
    · intro j _ hjne
      rcases lt_trichotomy j i₀ with hlt | rfl | hgt
      · simp [hmin j hlt]
      · exact absurd rfl hjne
      · rw [map_smul, ← end_pow_add_apply',
          pow_eq_zero_of_ge_nilpotencyLength hT v (by have : (i₀ : ℕ) < (j : ℕ) := hgt; omega),
          smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  have hmem : c i₀ • (T ^ (a - 1)) v ∈ cyclicSubspace T u :=
    happ ▸ pow_apply_mem_cyclicSubspace T u (a - 1 - (i₀ : ℕ))
  simpa [inv_smul_smul₀ hci₀] using Submodule.smul_mem (cyclicSubspace T u) (c i₀)⁻¹ hmem

/-- For nilpotent $T$ and $v \in V$, `(K ∙ v) ⊓ cyclicSubspace T (T v) = ⊥`. -/
theorem span_singleton_inf_cyclicSubspace_apply_eq_bot {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {T : Module.End K V} (hT : IsNilpotent T) (v : V) :
    (K ∙ v) ⊓ cyclicSubspace T (T v) = ⊥ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [eq_bot_iff]
    intro x ⟨hxv, hxTv⟩
    have hxv' : x ∈ K ∙ v := hxv
    rw [Submodule.mem_span_singleton] at hxv'
    obtain ⟨c, rfl⟩ := hxv'
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exfalso
      have hv_mem : v ∈ cyclicSubspace T (T v) := by
        simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hxTv
      have hle : cyclicSubspace T v ≤ cyclicSubspace T (T v) := cyclicSubspace_le_of_mem hv_mem
      have : FiniteDimensional K (cyclicSubspace T (T v)) :=
        finiteDimensional_cyclicSubspace hT (T v)
      have hfin := Submodule.finrank_mono hle
      rw [finrank_cyclicSubspace hT v, finrank_cyclicSubspace hT (T v)] at hfin
      have hsucc := nilpotencyLength_apply_succ hT hv
      omega

/-- For any endomorphism $T$ and $v \in V$, `(K ∙ v) ⊔ cyclicSubspace T (T v) = cyclicSubspace T
v`. -/
theorem span_singleton_sup_cyclicSubspace_apply {K V : Type*} [Ring K] [AddCommGroup V]
    [Module K V] (T : Module.End K V) (v : V) :
    (K ∙ v) ⊔ cyclicSubspace T (T v) = cyclicSubspace T v := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [Submodule.span_singleton_le_iff_mem]; exact mem_cyclicSubspace_self T v
  · exact cyclicSubspace_le_of_mem (apply_mem_cyclicSubspace (mem_cyclicSubspace_self T v))
  · rw [cyclicSubspace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    | succ k =>
      refine Submodule.mem_sup_right ?_
      simpa only [end_pow_succ'_apply'] using pow_apply_mem_cyclicSubspace T (T v) k

end NilpotentPairsAndCyclic

/-! ### Balanced and Unbalanced Vectors -/

section BalancedAndUnbalanced

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A vector $v \in V$ is *balanced* for $(f, g)$ if $\dim_K (g \circ f)[v] = \dim_K (f \circ
g)[f(v)]$. -/
def IsBalanced (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) : Prop :=
  Module.finrank K (cyclicSubspace (g.comp f) v) =
    Module.finrank K (cyclicSubspace (f.comp g) (f v))

/-- A vector $v \in V$ is *unbalanced* for $(f, g)$ if $\dim_K (f \circ g)[f(v)] + 1 = \dim_K (g
\circ f)[v]$. -/
def IsUnbalanced (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) : Prop :=
  Module.finrank K (cyclicSubspace (f.comp g) (f v)) + 1 =
    Module.finrank K (cyclicSubspace (g.comp f) v)

/-- Definitional unfolding of `IsBalanced`. -/
theorem isBalanced_def (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    IsBalanced f g v ↔
      Module.finrank K (cyclicSubspace (g.comp f) v) =
        Module.finrank K (cyclicSubspace (f.comp g) (f v)) := by rfl

/-- Definitional unfolding of `IsUnbalanced`. -/
theorem isUnbalanced_def (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    IsUnbalanced f g v ↔
      Module.finrank K (cyclicSubspace (f.comp g) (f v)) + 1 =
        Module.finrank K (cyclicSubspace (g.comp f) v) := by rfl

/-- The zero vector is always balanced (of length $0$). -/
@[simp, grind ←]
theorem isBalanced_zero (f : V →ₗ[K] W) (g : W →ₗ[K] V) : IsBalanced f g 0 := by
  rw [IsBalanced, map_zero, cyclicSubspace_zero, cyclicSubspace_zero, finrank_bot, finrank_bot]

/-- The zero vector is never unbalanced. -/
@[simp, grind ←]
theorem not_isUnbalanced_zero (f : V →ₗ[K] W) (g : W →ₗ[K] V) : ¬ IsUnbalanced f g 0 := by
  rw [IsUnbalanced, map_zero, cyclicSubspace_zero, cyclicSubspace_zero, finrank_bot, finrank_bot]
  omega

/-- Every unbalanced vector is nonzero. -/
theorem IsUnbalanced.ne_zero {f : V →ₗ[K] W} {g : W →ₗ[K] V} {v : V} (hv : IsUnbalanced f g v) :
    v ≠ 0 := by
  rintro rfl; exact not_isUnbalanced_zero f g hv

/-- No vector can be simultaneously balanced and unbalanced. -/
theorem not_isBalanced_and_isUnbalanced (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    ¬ (IsBalanced f g v ∧ IsUnbalanced f g v) := by
  rintro ⟨hb, hu⟩; rw [isBalanced_def] at hb; rw [isUnbalanced_def] at hu; omega

/-- Subtraction formulation of `IsUnbalanced` when $\dim_K (g \circ f)[v] > 0$. -/
theorem isUnbalanced_iff_sub_one {f : V →ₗ[K] W} {g : W →ₗ[K] V} {v : V}
    (hpos : 0 < Module.finrank K (cyclicSubspace (g.comp f) v)) :
    IsUnbalanced f g v ↔
      Module.finrank K (cyclicSubspace (f.comp g) (f v)) =
        Module.finrank K (cyclicSubspace (g.comp f) v) - 1 := by
  rw [isUnbalanced_def]; omega

/-- For a nilpotent pair, `IsBalanced f g v` holds iff
$\mathrm{nilpotencyLength}(g \circ f, v) = \mathrm{nilpotencyLength}(f \circ g, f(v))$. -/
theorem isBalanced_iff_nilpotencyLength_eq {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    IsBalanced f g v ↔ nilpotencyLength (g.comp f) v = nilpotencyLength (f.comp g) (f v) := by
  rw [isBalanced_def, finrank_cyclicSubspace h, finrank_cyclicSubspace (isNilpotentPair_comm.mp h)]

/-- For a nilpotent pair, `IsUnbalanced f g v` holds iff
$\mathrm{nilpotencyLength}(f \circ g, f(v)) + 1 = \mathrm{nilpotencyLength}(g \circ f, v)$. -/
theorem isUnbalanced_iff_nilpotencyLength_succ_eq {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    IsUnbalanced f g v ↔
      nilpotencyLength (f.comp g) (f v) + 1 = nilpotencyLength (g.comp f) v := by
  rw [isUnbalanced_def, finrank_cyclicSubspace h,
    finrank_cyclicSubspace (isNilpotentPair_comm.mp h)]

private lemma nilpotencyLength_apply_bounds {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    nilpotencyLength (f.comp g) (f v) ≤ nilpotencyLength (g.comp f) v ∧
      nilpotencyLength (g.comp f) v ≤ nilpotencyLength (f.comp g) (f v) + 1 := by
  let a := nilpotencyLength (g.comp f) v
  let ℓ := nilpotencyLength (f.comp g) (f v)
  have h' : IsNilpotent (f.comp g) := isNilpotentPair_comm.mp h
  refine ⟨nilpotencyLength_le_of_pow_apply_eq_zero ?_,
    nilpotencyLength_le_of_pow_apply_eq_zero ?_⟩
  · have h1 := LinearMap.congr_fun (comp_pow_comp f g a).symm v
    simpa [a, pow_nilpotencyLength_apply h v] using h1
  · have h2 := LinearMap.congr_fun (pow_succ_comp g f ℓ) v
    simpa [ℓ, pow_nilpotencyLength_apply h' (f v)] using h2

/-- Dichotomy for nilpotent pairs: every vector $v \in V$ is either balanced or unbalanced. -/
theorem isBalanced_or_isUnbalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : IsNilpotentPair f g)
    (v : V) : IsBalanced f g v ∨ IsUnbalanced f g v := by
  rw [isBalanced_iff_nilpotencyLength_eq h, isUnbalanced_iff_nilpotencyLength_succ_eq h]
  have hb := nilpotencyLength_apply_bounds h v
  omega

/-- For a nilpotent pair $(f, g)$, $v$ fails to be balanced iff it is unbalanced. -/
@[simp, grind =]
theorem not_isBalanced_iff_isUnbalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : IsNilpotentPair f g)
    {v : V} : ¬ IsBalanced f g v ↔ IsUnbalanced f g v :=
  ⟨fun hnb ↦ (isBalanced_or_isUnbalanced h v).resolve_left hnb,
    fun hu hb ↦ not_isBalanced_and_isUnbalanced f g v ⟨hb, hu⟩⟩

/-- For a nilpotent pair $(f, g)$, $v$ fails to be unbalanced iff it is balanced. -/
@[simp, grind =]
theorem not_isUnbalanced_iff_isBalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : IsNilpotentPair f g)
    {v : V} : ¬ IsUnbalanced f g v ↔ IsBalanced f g v := by
  rw [← not_isBalanced_iff_isUnbalanced h, not_not]

/-- Socle test for balanced vectors: $v$ is balanced iff $v = 0$ or $f((g \circ f)^{a-1} v) \ne
0$. -/
theorem isBalanced_iff_apply_pow_pred_ne_zero {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    IsBalanced f g v ↔
      v = 0 ∨ f (((g.comp f) ^ (nilpotencyLength (g.comp f) v - 1)) v) ≠ 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · simp only [hv, false_or, isBalanced_iff_nilpotencyLength_eq h]
    have ha_pos : 0 < nilpotencyLength (g.comp f) v := (nilpotencyLength_pos_iff h).mpr hv
    have hb := nilpotencyLength_apply_bounds h v
    have hcomp : f (((g.comp f) ^ (nilpotencyLength (g.comp f) v - 1)) v) =
        ((f.comp g) ^ (nilpotencyLength (g.comp f) v - 1)) (f v) :=
      LinearMap.congr_fun (comp_pow_comp f g (nilpotencyLength (g.comp f) v - 1)) v
    rw [hcomp]
    refine ⟨fun hlen ↦ pow_lt_nilpotencyLength_ne_zero (by omega), fun hne ↦ ?_⟩
    by_contra hlen
    exact hne (pow_eq_zero_of_ge_nilpotencyLength (isNilpotentPair_comm.mp h) (f v) (by omega))

/-- Socle test for unbalanced vectors: $v$ is unbalanced iff $v \ne 0$ and
$f((g \circ f)^{a-1} v) = 0$. -/
theorem isUnbalanced_iff_apply_pow_pred_eq_zero {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    IsUnbalanced f g v ↔
      v ≠ 0 ∧ f (((g.comp f) ^ (nilpotencyLength (g.comp f) v - 1)) v) = 0 := by
  rw [← not_isBalanced_iff_isUnbalanced h, isBalanced_iff_apply_pow_pred_ne_zero h]
  push Not
  rfl

/-- Restriction of $f$ to a linear map $(g \circ f)[v] \to (f \circ g)[f(v)]$. -/
def cyclicMapRestrict (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    cyclicSubspace (g.comp f) v →ₗ[K] cyclicSubspace (f.comp g) (f v) :=
  (f.comp (cyclicSubspace (g.comp f) v).subtype).codRestrict (cyclicSubspace (f.comp g) (f v))
    fun x ↦ by rw [← map_cyclicSubspace_comp]; exact Submodule.mem_map_of_mem x.2

/-- Coerced evaluation of `cyclicMapRestrict`. -/
@[simp, grind =]
theorem coe_cyclicMapRestrict_apply (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V)
    (x : cyclicSubspace (g.comp f) v) :
    (cyclicMapRestrict f g v x : W) = f (x : V) := by rfl

/-- `cyclicMapRestrict f g v` is always surjective. -/
theorem surjective_cyclicMapRestrict (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    Function.Surjective (cyclicMapRestrict f g v) := by
  rintro ⟨w, hw⟩
  rw [← map_cyclicSubspace_comp] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact ⟨⟨u, hu⟩, Subtype.ext (coe_cyclicMapRestrict_apply f g v ⟨u, hu⟩)⟩

/-- Kernel criterion for balanced vectors: $\ker f \sqcap (g \circ f)[v] = \bot$. -/
theorem isBalanced_iff_ker_inf_cyclicSubspace_eq_bot {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    IsBalanced f g v ↔ LinearMap.ker f ⊓ cyclicSubspace (g.comp f) v = ⊥ := by
  rw [isBalanced_iff_apply_pow_pred_ne_zero h]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · simp only [hv, false_or]
    constructor
    · intro hne
      rw [eq_bot_iff]
      intro u ⟨huk, huv⟩
      by_contra hu0
      have hsoc := socle_mem_cyclicSubspace_of_mem h huv hu0
      have hle : cyclicSubspace (g.comp f) u ≤ LinearMap.ker f :=
        (cyclicSubspace_le_iff fun x hx ↦ by
          rw [LinearMap.mem_ker] at hx ⊢; simp [hx]).mpr huk
      exact hne (LinearMap.mem_ker.mp (hle hsoc))
    · intro hbot hzero
      have ha : 0 < nilpotencyLength (g.comp f) v := (nilpotencyLength_pos_iff h).mpr hv
      have hmem : ((g.comp f) ^ (nilpotencyLength (g.comp f) v - 1)) v ∈
          LinearMap.ker f ⊓ cyclicSubspace (g.comp f) v :=
        ⟨LinearMap.mem_ker.mpr hzero, pow_apply_mem_cyclicSubspace _ v _⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact pow_lt_nilpotencyLength_ne_zero (by omega) hmem

/-- Kernel criterion for unbalanced vectors: $\ker f \sqcap (g \circ f)[v] \ne \bot$. -/
theorem isUnbalanced_iff_ker_inf_cyclicSubspace_ne_bot {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    IsUnbalanced f g v ↔ LinearMap.ker f ⊓ cyclicSubspace (g.comp f) v ≠ ⊥ := by
  rw [← not_isBalanced_iff_isUnbalanced h, isBalanced_iff_ker_inf_cyclicSubspace_eq_bot h]

/-- For a nilpotent pair $(f, g)$, $v$ is balanced iff `cyclicMapRestrict f g v` is bijective. -/
theorem isBalanced_iff_bijective_cyclicMapRestrict {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) (v : V) :
    IsBalanced f g v ↔ Function.Bijective (cyclicMapRestrict f g v) := by
  rw [isBalanced_iff_ker_inf_cyclicSubspace_eq_bot h]
  refine ⟨fun hbot ↦ ⟨?_, surjective_cyclicMapRestrict f g v⟩, fun hbij ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hfx : f (x : V) = 0 := by
      simpa [coe_cyclicMapRestrict_apply] using congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hmem : (x : V) ∈ LinearMap.ker f ⊓ cyclicSubspace (g.comp f) v :=
      ⟨LinearMap.mem_ker.mpr hfx, x.2⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  · rw [eq_bot_iff]
    intro x ⟨hxk, hxv⟩
    have hx0 : cyclicMapRestrict f g v ⟨x, hxv⟩ = 0 :=
      Subtype.ext ((coe_cyclicMapRestrict_apply f g v ⟨x, hxv⟩).trans (LinearMap.mem_ker.mp hxk))
    exact congrArg Subtype.val (hbij.1 (hx0.trans (map_zero _).symm))

/-- When $v$ is balanced for $(f, g)$, $f$ restricts to $(g \circ f)[v] \simeq_K (f \circ
g)[f(v)]$. -/
noncomputable def IsBalanced.cyclicLinearEquiv {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} (hv : IsBalanced f g v) :
    cyclicSubspace (g.comp f) v ≃ₗ[K] cyclicSubspace (f.comp g) (f v) :=
  LinearEquiv.ofBijective (cyclicMapRestrict f g v)
    ((isBalanced_iff_bijective_cyclicMapRestrict h v).mp hv)

/-- Coerced evaluation of `IsBalanced.cyclicLinearEquiv`. -/
@[simp, grind =]
theorem IsBalanced.coe_cyclicLinearEquiv_apply {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} (hv : IsBalanced f g v)
    (x : cyclicSubspace (g.comp f) v) :
    (hv.cyclicLinearEquiv h x : W) = f (x : V) := by rfl

end BalancedAndUnbalanced

/-! ### Invariant Subspace Structure of Balanced and Unbalanced Vectors -/

section InvariantSubspaceStructure

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Every vector in $(g \circ f)[v]$ is balanced when $v \in V$ is balanced. -/
theorem IsBalanced.of_mem_cyclicSubspace {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v u : V} (hv : IsBalanced f g v)
    (hu : u ∈ cyclicSubspace (g.comp f) v) : IsBalanced f g u := by
  rw [isBalanced_iff_ker_inf_cyclicSubspace_eq_bot h] at hv ⊢
  rw [eq_bot_iff, ← hv]
  exact inf_le_inf_left _ (cyclicSubspace_le_of_mem hu)

/-- Symmetric counterpart on $W$: every vector in $(f \circ g)[w]$ is balanced when $w \in W$ is
balanced. -/
theorem isBalanced_right_of_mem_cyclicSubspace {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {w w' : W} (hw : IsBalanced g f w)
    (hw' : w' ∈ cyclicSubspace (f.comp g) w) : IsBalanced g f w' :=
  hw.of_mem_cyclicSubspace (isNilpotentPair_comm.mp h) hw'

/-- Every nonzero vector in $(g \circ f)[v]$ is unbalanced when $v \in V$ is unbalanced. -/
theorem IsUnbalanced.of_mem_cyclicSubspace {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v u : V} (hv : IsUnbalanced f g v)
    (hu : u ∈ cyclicSubspace (g.comp f) v) (hu0 : u ≠ 0) : IsUnbalanced f g u := by
  rw [isUnbalanced_iff_apply_pow_pred_eq_zero h] at hv
  rw [isUnbalanced_iff_ker_inf_cyclicSubspace_ne_bot h]
  intro hbot
  have ha : 0 < nilpotencyLength (g.comp f) v := (nilpotencyLength_pos_iff h).mpr hv.1
  have hsoc : ((g.comp f) ^ (nilpotencyLength (g.comp f) v - 1)) v ∈
      LinearMap.ker f ⊓ cyclicSubspace (g.comp f) u :=
    ⟨LinearMap.mem_ker.mpr hv.2, socle_mem_cyclicSubspace_of_mem h hu hu0⟩
  rw [hbot, Submodule.mem_bot] at hsoc
  exact pow_lt_nilpotencyLength_ne_zero (by omega) hsoc

/-- Symmetric counterpart on $W$: every nonzero vector in $(f \circ g)[w]$ is unbalanced when
$w \in W$ is unbalanced. -/
theorem isUnbalanced_right_of_mem_cyclicSubspace {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {w w' : W} (hw : IsUnbalanced g f w)
    (hw' : w' ∈ cyclicSubspace (f.comp g) w) (hw'0 : w' ≠ 0) : IsUnbalanced g f w' :=
  hw.of_mem_cyclicSubspace (isNilpotentPair_comm.mp h) hw' hw'0

/-- If $v \in V$ is balanced and $f(v) \ne 0$, then $f(v) \in W$ is unbalanced. -/
theorem IsBalanced.isUnbalanced_apply {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} (hv : IsBalanced f g v) (hfv : f v ≠ 0) :
    IsUnbalanced g f (f v) := by
  have h' : IsNilpotentPair g f := isNilpotentPair_comm.mp h
  rw [isUnbalanced_iff_apply_pow_pred_eq_zero h']
  refine ⟨hfv, ?_⟩
  have hlen : nilpotencyLength (f.comp g) (f v) = nilpotencyLength (g.comp f) v :=
    ((isBalanced_iff_nilpotencyLength_eq h v).mp hv).symm
  have hv0 : v ≠ 0 := fun hv0 ↦ hfv (by simp [hv0])
  have ha : 0 < nilpotencyLength (g.comp f) v := (nilpotencyLength_pos_iff h).mpr hv0
  rw [hlen]
  have hpow : g (((f.comp g) ^ (nilpotencyLength (g.comp f) v - 1)) (f v)) =
      ((g.comp f) ^ nilpotencyLength (g.comp f) v) v := by
    have h1 := LinearMap.congr_fun
      (pow_succ_comp g f (nilpotencyLength (g.comp f) v - 1)).symm v
    simpa [Nat.sub_add_cancel ha] using h1
  rw [hpow, pow_nilpotencyLength_apply h v]

/-- Symmetric counterpart on $W$: if $w \in W$ is balanced and $g(w) \ne 0$, then $g(w) \in V$ is
unbalanced. -/
theorem isUnbalanced_apply_of_isBalanced_right {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {w : W} (hw : IsBalanced g f w) (hgw : g w ≠ 0) :
    IsUnbalanced f g (g w) :=
  hw.isUnbalanced_apply (isNilpotentPair_comm.mp h) hgw

/-- If $v \in V$ is unbalanced, then $f(v) \in W$ is balanced. -/
theorem IsUnbalanced.isBalanced_apply {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} (hv : IsUnbalanced f g v) :
    IsBalanced g f (f v) := by
  have h' : IsNilpotentPair g f := isNilpotentPair_comm.mp h
  rw [isBalanced_iff_apply_pow_pred_ne_zero h']
  rcases eq_or_ne (f v) 0 with hfv | hfv
  · exact Or.inl hfv
  · right
    have hlen : nilpotencyLength (f.comp g) (f v) + 1 = nilpotencyLength (g.comp f) v :=
      (isUnbalanced_iff_nilpotencyLength_succ_eq h v).mp hv
    have hℓ : 0 < nilpotencyLength (f.comp g) (f v) := (nilpotencyLength_pos_iff h').mpr hfv
    have hpow : g (((f.comp g) ^ (nilpotencyLength (f.comp g) (f v) - 1)) (f v)) =
        ((g.comp f) ^ nilpotencyLength (f.comp g) (f v)) v := by
      have h1 := LinearMap.congr_fun
        (pow_succ_comp g f (nilpotencyLength (f.comp g) (f v) - 1)).symm v
      simpa [Nat.sub_add_cancel hℓ] using h1
    rw [hpow]
    exact pow_lt_nilpotencyLength_ne_zero (by omega)

/-- Symmetric counterpart on $W$: if $w \in W$ is unbalanced, then $g(w) \in V$ is balanced. -/
theorem isBalanced_apply_of_isUnbalanced_right {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {w : W} (hw : IsUnbalanced g f w) :
    IsBalanced f g (g w) :=
  hw.isBalanced_apply (isNilpotentPair_comm.mp h)

/-- Balanced vectors in $V$ equal the union of $(g \circ f)[v]$ over balanced $v \in V$. -/
theorem setOf_isBalanced_eq_iUnion_cyclicSubspace {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) :
    {v : V | IsBalanced f g v} =
      ⋃ (v : V) (_ : IsBalanced f g v), (cyclicSubspace (g.comp f) v : Set V) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hu ↦ ⟨u, hu, mem_cyclicSubspace_self _ u⟩,
    fun ⟨v, hv, huv⟩ ↦ hv.of_mem_cyclicSubspace h huv⟩

/-- The set of balanced vectors in $V$ is a union of $(g \circ f)$-invariant subspaces of $V$. -/
theorem setOf_isBalanced_eq_iUnion_invariant {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) :
    {v : V | IsBalanced f g v} =
      ⋃ (U : Submodule K V) (_ : ∀ x ∈ U, (g.comp f) x ∈ U)
        (_ : ∀ x ∈ U, IsBalanced f g x), (U : Set V) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hu ↦ ⟨cyclicSubspace (g.comp f) u, fun _ hx ↦ apply_mem_cyclicSubspace hx,
    fun _ hx ↦ hu.of_mem_cyclicSubspace h hx, mem_cyclicSubspace_self _ u⟩,
    fun ⟨U, _, hUb, huU⟩ ↦ hUb u huU⟩

/-- Symmetric counterpart on $W$: balanced vectors in $W$ form a union of $(f \circ g)$-invariant
subspaces. -/
theorem setOf_isBalanced_right_eq_iUnion_invariant {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) :
    {w : W | IsBalanced g f w} =
      ⋃ (U : Submodule K W) (_ : ∀ y ∈ U, (f.comp g) y ∈ U)
        (_ : ∀ y ∈ U, IsBalanced g f y), (U : Set W) :=
  setOf_isBalanced_eq_iUnion_invariant (isNilpotentPair_comm.mp h)

/-- Unbalanced vectors in $V$ union $\{0\}$ equal the union of $(g \circ f)[v]$ over
`IsUnbalanced f g v ∨ v = 0`. -/
theorem setOf_isUnbalanced_union_zero_eq_iUnion_cyclicSubspace {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) :
    {v : V | IsUnbalanced f g v} ∪ {0} =
      ⋃ (v : V) (_ : IsUnbalanced f g v ∨ v = 0), (cyclicSubspace (g.comp f) v : Set V) := by
  ext u
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_iUnion,
    SetLike.mem_coe]
  refine ⟨fun hu ↦ ⟨u, hu, mem_cyclicSubspace_self _ u⟩, ?_⟩
  rintro ⟨v, hv | rfl, huv⟩
  · rcases eq_or_ne u 0 with rfl | hu0
    · exact Or.inr rfl
    · exact Or.inl (hv.of_mem_cyclicSubspace h huv hu0)
  · rw [cyclicSubspace_zero, Submodule.mem_bot] at huv; exact Or.inr huv

/-- The set of unbalanced vectors in $V$ union $\{0\}$ is a union of $(g \circ f)$-invariant
subspaces of $V$. -/
theorem setOf_isUnbalanced_union_zero_eq_iUnion_invariant {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) :
    {v : V | IsUnbalanced f g v} ∪ {0} =
      ⋃ (U : Submodule K V) (_ : ∀ x ∈ U, (g.comp f) x ∈ U)
        (_ : ∀ x ∈ U, x ≠ 0 → IsUnbalanced f g x), (U : Set V) := by
  ext u
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_iUnion,
    SetLike.mem_coe]
  constructor
  · rintro (hu | rfl)
    · exact ⟨cyclicSubspace (g.comp f) u, fun _ hx ↦ apply_mem_cyclicSubspace hx,
        fun _ hx hx0 ↦ hu.of_mem_cyclicSubspace h hx hx0, mem_cyclicSubspace_self _ u⟩
    · exact ⟨⊥, by simp, by simp, zero_mem ⊥⟩
  · rintro ⟨U, _, hUu, huU⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · exact Or.inr rfl
    · exact Or.inl (hUu u huU hu0)

/-- Symmetric counterpart on $W$: unbalanced vectors in $W$ union $\{0\}$ form a union of
$(f \circ g)$-invariant subspaces. -/
theorem setOf_isUnbalanced_right_union_zero_eq_iUnion_invariant {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) :
    {w : W | IsUnbalanced g f w} ∪ {0} =
      ⋃ (U : Submodule K W) (_ : ∀ y ∈ U, (f.comp g) y ∈ U)
        (_ : ∀ y ∈ U, y ≠ 0 → IsUnbalanced g f y), (U : Set W) :=
  setOf_isUnbalanced_union_zero_eq_iUnion_invariant (isNilpotentPair_comm.mp h)

/-- If $v \in V$ is balanced and $v' \in V$ is unbalanced, then
$(g \circ f)[v] \sqcap (g \circ f)[v'] = \bot$. -/
theorem cyclicSubspace_inf_eq_bot_of_isBalanced_of_isUnbalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v v' : V} (hv : IsBalanced f g v) (hv' : IsUnbalanced f g v') :
    cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) v' = ⊥ := by
  rw [eq_bot_iff]
  intro u ⟨huv, huv'⟩
  by_contra hu0
  exact not_isBalanced_and_isUnbalanced f g u
    ⟨hv.of_mem_cyclicSubspace h huv, hv'.of_mem_cyclicSubspace h huv' hu0⟩

/-- Lattice `Disjoint` form of `cyclicSubspace_inf_eq_bot_of_isBalanced_of_isUnbalanced`. -/
theorem disjoint_cyclicSubspace_of_isBalanced_of_isUnbalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v v' : V} (hv : IsBalanced f g v) (hv' : IsUnbalanced f g v') :
    Disjoint (cyclicSubspace (g.comp f) v) (cyclicSubspace (g.comp f) v') :=
  disjoint_iff.mpr (cyclicSubspace_inf_eq_bot_of_isBalanced_of_isUnbalanced h hv hv')

/-- If $v \in V$ and $w \in W$ are balanced, then $(g \circ f)[v] \sqcap (g \circ f)[g(w)] =
\bot$. -/
theorem cyclicSubspace_inf_apply_eq_bot_of_isBalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsBalanced f g v) (hw : IsBalanced g f w) :
    cyclicSubspace (g.comp f) v ⊓ cyclicSubspace (g.comp f) (g w) = ⊥ := by
  rcases eq_or_ne (g w) 0 with hgw | hgw
  · simp [hgw]
  · exact cyclicSubspace_inf_eq_bot_of_isBalanced_of_isUnbalanced h hv
      (isUnbalanced_apply_of_isBalanced_right h hw hgw)

/-- If $v \in V$ and $w \in W$ are balanced, then $(f \circ g)[f(v)] \sqcap (f \circ g)[w] =
\bot$. -/
theorem cyclicSubspace_apply_inf_eq_bot_of_isBalanced {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsBalanced f g v) (hw : IsBalanced g f w) :
    cyclicSubspace (f.comp g) (f v) ⊓ cyclicSubspace (f.comp g) w = ⊥ := by
  rw [inf_comm]
  exact cyclicSubspace_inf_apply_eq_bot_of_isBalanced (isNilpotentPair_comm.mp h) hw hv

private noncomputable def prodEquivSupOfInfEqBot {M : Type*} [AddCommGroup M] [Module K M]
    {U₁ U₂ : Submodule K M} (hbot : U₁ ⊓ U₂ = ⊥) : (U₁ × U₂) ≃ₗ[K] ↥(U₁ ⊔ U₂) :=
  LinearEquiv.ofBijective
    ((Submodule.inclusion (le_sup_left : U₁ ≤ U₁ ⊔ U₂)).coprod
      (Submodule.inclusion (le_sup_right : U₂ ≤ U₁ ⊔ U₂)))
    ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq ↦ by
      have hval : (x₁ : M) + (y₁ : M) = (x₂ : M) + (y₂ : M) := congrArg Subtype.val heq
      have hsub : (x₁ : M) - (x₂ : M) = (y₂ : M) - (y₁ : M) := by
        calc (x₁ : M) - (x₂ : M) = ((x₁ : M) + (y₁ : M)) - (x₂ : M) - (y₁ : M) := by abel
          _ = ((x₂ : M) + (y₂ : M)) - (x₂ : M) - (y₁ : M) := by rw [hval]
          _ = (y₂ : M) - (y₁ : M) := by abel
      have hmem : (x₁ : M) - (x₂ : M) ∈ U₁ ⊓ U₂ :=
        ⟨sub_mem x₁.2 x₂.2, hsub ▸ sub_mem y₂.2 y₁.2⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp hmem)
      subst hx
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hval)),
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext rfl⟩⟩

/-- Canonical direct-sum isomorphism $((g \circ f)[v] \times (g \circ f)[g(w)]) \simeq_K
((g \circ f)[v] \sqcup (g \circ f)[g(w)])$ for balanced $v \in V$ and $w \in W$. -/
noncomputable def cyclicSubspaceSupEquivLeft {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsBalanced f g v) (hw : IsBalanced g f w) :
    (cyclicSubspace (g.comp f) v × cyclicSubspace (g.comp f) (g w)) ≃ₗ[K]
      ↥(cyclicSubspace (g.comp f) v ⊔ cyclicSubspace (g.comp f) (g w)) :=
  prodEquivSupOfInfEqBot (cyclicSubspace_inf_apply_eq_bot_of_isBalanced h hv hw)

/-- Coerced evaluation of `cyclicSubspaceSupEquivLeft`. -/
@[simp, grind =]
theorem coe_cyclicSubspaceSupEquivLeft_apply {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsBalanced f g v) (hw : IsBalanced g f w)
    (p : cyclicSubspace (g.comp f) v × cyclicSubspace (g.comp f) (g w)) :
    ((cyclicSubspaceSupEquivLeft h hv hw p :
      ↥(cyclicSubspace (g.comp f) v ⊔ cyclicSubspace (g.comp f) (g w))) : V) =
      (p.1 : V) + (p.2 : V) := by rfl

/-- Canonical direct-sum isomorphism $((f \circ g)[f(v)] \times (f \circ g)[w]) \simeq_K
((f \circ g)[f(v)] \sqcup (f \circ g)[w])$ for balanced $v \in V$ and $w \in W$. -/
noncomputable def cyclicSubspaceSupEquivRight {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsBalanced f g v) (hw : IsBalanced g f w) :
    (cyclicSubspace (f.comp g) (f v) × cyclicSubspace (f.comp g) w) ≃ₗ[K]
      ↥(cyclicSubspace (f.comp g) (f v) ⊔ cyclicSubspace (f.comp g) w) :=
  prodEquivSupOfInfEqBot (cyclicSubspace_apply_inf_eq_bot_of_isBalanced h hv hw)

/-- Coerced evaluation of `cyclicSubspaceSupEquivRight`. -/
@[simp, grind =]
theorem coe_cyclicSubspaceSupEquivRight_apply {f : V →ₗ[K] W} {g : W →ₗ[K] V}
    (h : IsNilpotentPair f g) {v : V} {w : W} (hv : IsBalanced f g v) (hw : IsBalanced g f w)
    (p : cyclicSubspace (f.comp g) (f v) × cyclicSubspace (f.comp g) w) :
    ((cyclicSubspaceSupEquivRight h hv hw p :
      ↥(cyclicSubspace (f.comp g) (f v) ⊔ cyclicSubspace (f.comp g) w)) : W) =
      (p.1 : W) + (p.2 : W) := by rfl

end InvariantSubspaceStructure

end Papers.arxiv_2512_03367
