module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal O. Vontobel, "Understanding the
   ratio of the partition sum to its Bethe approximation via double covers", arXiv:2509.19910
   (v1), https://arxiv.org/abs/2509.19910. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Normal Factor Graphs, Finite Graph Covers, and Bethe Partition Sums

Formalizes the foundational definitions and basic identities from Sections I–III of
Pascal O. Vontobel, *Understanding the Ratio of the Partition Sum to its Bethe Approximation via
Double Covers* (`arXiv:2509.19910v1`).

## Main declarations

- `NormalFactorGraph`: finite normal factor graph (Forney-style factor graph) with function nodes,
  half (external) edges, full (internal) edges, and local potential functions.
- `NormalFactorGraph.globalFun`, `NormalFactorGraph.partitionSum`: global function and partition
  sum $Z(\mathcal{N})$.
- `NormalFactorGraph.graphCover`, `NormalFactorGraph.degreeMBethePartitionSum`,
  `NormalFactorGraph.combBethePartitionSum`: $M$-covers $\mathcal{N}^{(\pi)}$, degree-$M$ Bethe
  partition sum $Z_{\mathrm{B}, M}(\mathcal{N})$, and combinatorial Bethe partition sum
  $Z_{\mathrm{B}}(\mathcal{N}) = \limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N})$.
- `NormalFactorGraph.IsSPAFixedPoint`, `NormalFactorGraph.spaBethePartitionSum`: stationary
  sum-product algorithm (SPA) messages and analytical Bethe partition sum.
- `NormalFactorGraph.betheRatio`: the ratio
  $\rho(\mathcal{N}) = Z(\mathcal{N}) Z_{\mathrm{B}}(\mathcal{N}) /
  Z_{\mathrm{B}, 2}(\mathcal{N})^2$.
- `example1NFG`, `example2TrivialCover`, `example2IntertwinedCover`: the five-node factor graph
  and its two $2$-covers from Examples 1 and 2.

## Source correspondence

- Equation (1) (`eq:partition:sum:1`): `NormalFactorGraph.partitionSum`.
- Equations (2)–(4) (`eq:ZBethe:intro:1`–`eq:ZBethe:intro:3`):
  `NormalFactorGraph.combBethePartitionSum`, `NormalFactorGraph.degreeMBethePartitionSum`,
  `NormalFactorGraph.degreeMBethePartitionSum_one`,
  `NormalFactorGraph.degreeMBethePartitionSum_pow`.
- Equation (7) (`eq:approximate:Z:ZBethe:relationship:3`): `NormalFactorGraph.betheRatio`.
- Equation (10) (`eq:Z:ratios:2`): `NormalFactorGraph.telescoping_partial_product`,
  `NormalFactorGraph.telescoping_tendsto`.
- Section III (`sec:justification:1`): `NormalFactorGraph.geometric_scaling_partial_product`,
  `NormalFactorGraph.geometric_scaling_tendsto`.
- Example 1 (`example:simple:ffg:1`, Fig. 2): `example1NFG`, `example1NFG_globalFun`,
  `example1NFG_nonneg_and_pos`.
- Example 2 (`example:simple:ffg:1:cont:1`, Fig. 3): `example2TrivialCover`,
  `example2IntertwinedCover`, `example2TrivialCover_partitionSum`,
  `example2IntertwinedCover_globalFun`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19910

open scoped BigOperators

/-- A finite normal factor graph (Forney-style factor graph) with function nodes indexed by `F`,
half-edges indexed by `EHalf`, full edges indexed by `EFull`, and edge alphabet `α`. Each port
`(f, i)` of a function node `f` is incident on a unique half-edge or endpoint of a full edge. -/
structure NormalFactorGraph (F EHalf EFull α : Type*) where
  /-- Degree (number of incident edge ports) of each function node. -/
  arity : F → ℕ
  /-- Local potential function at each function node. -/
  potential : (f : F) → (Fin (arity f) → α) → ℝ
  /-- Incident function-node port of each half-edge. -/
  halfAttach : EHalf → Σ f : F, Fin (arity f)
  /-- Two incident function-node ports (`false` and `true` endpoints) of each full edge. -/
  fullAttach : EFull → Bool → Σ f : F, Fin (arity f)
  /-- Bijection identifying function-node ports with half-edges and full-edge endpoints. -/
  portEquiv : (Σ f : F, Fin (arity f)) ≃ EHalf ⊕ (EFull × Bool)
  /-- Compatibility of `portEquiv` with `halfAttach`. -/
  portEquiv_halfAttach : ∀ e : EHalf, portEquiv (halfAttach e) = Sum.inl e
  /-- Compatibility of `portEquiv` with `fullAttach`. -/
  portEquiv_fullAttach : ∀ (e : EFull) (b : Bool), portEquiv (fullAttach e b) = Sum.inr (e, b)

namespace NormalFactorGraph

section Core

variable {F EHalf EFull α : Type*}

/-- The edge (half or full) incident to port `(f, i)` of function node `f`. -/
def edgeOfPort (N : NormalFactorGraph F EHalf EFull α) (f : F) (i : Fin (N.arity f)) :
    EHalf ⊕ EFull :=
  match N.portEquiv ⟨f, i⟩ with
  | Sum.inl e => Sum.inl e
  | Sum.inr (e, _) => Sum.inr e

@[simp]
theorem edgeOfPort_halfAttach (N : NormalFactorGraph F EHalf EFull α) (e : EHalf) :
    N.edgeOfPort (N.halfAttach e).1 (N.halfAttach e).2 = Sum.inl e := by
  simp [edgeOfPort, N.portEquiv_halfAttach]

@[simp]
theorem edgeOfPort_fullAttach (N : NormalFactorGraph F EHalf EFull α) (e : EFull) (b : Bool) :
    N.edgeOfPort (N.fullAttach e b).1 (N.fullAttach e b).2 = Sum.inr e := by
  simp [edgeOfPort, N.portEquiv_fullAttach]

/-- A configuration assigns an alphabet symbol in `α` to every half-edge and full edge. -/
@[reducible]
def Config (EHalf EFull α : Type*) : Type _ :=
  EHalf ⊕ EFull → α

/-- Restriction of a global edge configuration `a` to the incident ports of function node `f`. -/
def localConfig (N : NormalFactorGraph F EHalf EFull α) (a : Config EHalf EFull α) (f : F) :
    Fin (N.arity f) → α :=
  fun i ↦ a (N.edgeOfPort f i)

/-- The global function $g(\mathbf{a}) = \prod_{f \in F} f(\mathbf{a}_f)$ of a finite normal
factor graph. -/
def globalFun [Fintype F] (N : NormalFactorGraph F EHalf EFull α)
    (a : Config EHalf EFull α) : ℝ :=
  ∏ f : F, N.potential f (N.localConfig a f)

theorem globalFun_nonneg [Fintype F] (N : NormalFactorGraph F EHalf EFull α)
    (hnonneg : ∀ f x, 0 ≤ N.potential f x) (a : Config EHalf EFull α) :
    0 ≤ N.globalFun a :=
  Finset.prod_nonneg fun f _ ↦ hnonneg f (N.localConfig a f)

/-- The partition sum $Z(\mathcal{N}) = \sum_{\mathbf{a} \in \mathcal{A}} g(\mathbf{a})$
(Equation (1)). -/
def partitionSum [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) : ℝ :=
  ∑ a : Config EHalf EFull α, N.globalFun a

theorem partitionSum_nonneg [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) (hnonneg : ∀ f x, 0 ≤ N.potential f x) :
    0 ≤ N.partitionSum :=
  Finset.sum_nonneg fun a _ ↦ N.globalFun_nonneg hnonneg a

end Core

section Covers

variable {F EHalf EFull α : Type*}

/-- Tuple of sheet permutations $\pi = (\pi_e)_{e \in E_{\mathrm{full}}} \in
S_M^{E_{\mathrm{full}}}$ defining an $M$-cover of a normal factor graph. -/
@[reducible]
def CoverPermutation (EFull : Type*) (M : ℕ) : Type _ :=
  EFull → Equiv.Perm (Fin M)

/-- Port bijection for the $M$-cover $\mathcal{N}^{(\pi)}$ induced by edge permutations `π`. -/
def coverPortEquiv (N : NormalFactorGraph F EHalf EFull α) (M : ℕ)
    (π : CoverPermutation EFull M) :
    (Σ p : F × Fin M, Fin (N.arity p.1)) ≃
      (EHalf × Fin M) ⊕ ((EFull × Fin M) × Bool) where
  toFun
    | ⟨⟨f, m⟩, i⟩ =>
      match N.portEquiv ⟨f, i⟩ with
      | Sum.inl e => Sum.inl (e, m)
      | Sum.inr (e, false) => Sum.inr ((e, m), false)
      | Sum.inr (e, true) => Sum.inr ((e, (π e).symm m), true)
  invFun
    | Sum.inl (e, m) => ⟨⟨(N.halfAttach e).1, m⟩, (N.halfAttach e).2⟩
    | Sum.inr ((e, m), false) => ⟨⟨(N.fullAttach e false).1, m⟩, (N.fullAttach e false).2⟩
    | Sum.inr ((e, m), true) => ⟨⟨(N.fullAttach e true).1, π e m⟩, (N.fullAttach e true).2⟩
  left_inv := by
    rintro ⟨⟨f, m⟩, i⟩
    dsimp only
    cases h : N.portEquiv ⟨f, i⟩ with
    | inl e =>
      have he : N.halfAttach e = ⟨f, i⟩ := by
        apply N.portEquiv.injective
        rw [N.portEquiv_halfAttach, h]
      obtain ⟨hf, hi⟩ := Sigma.mk.inj_iff.mp he
      subst hf
      cases eq_of_heq hi
      rfl
    | inr eb =>
      rcases eb with ⟨e, _ | _⟩
      · have he : N.fullAttach e false = ⟨f, i⟩ := by
          apply N.portEquiv.injective
          rw [N.portEquiv_fullAttach, h]
        obtain ⟨hf, hi⟩ := Sigma.mk.inj_iff.mp he
        subst hf
        cases eq_of_heq hi
        rfl
      · have he : N.fullAttach e true = ⟨f, i⟩ := by
          apply N.portEquiv.injective
          rw [N.portEquiv_fullAttach, h]
        obtain ⟨hf, hi⟩ := Sigma.mk.inj_iff.mp he
        subst hf
        cases eq_of_heq hi
        simp
  right_inv := by
    rintro (⟨e, m⟩ | ⟨⟨e, m⟩, _ | _⟩)
    · simp [N.portEquiv_halfAttach]
    · simp [N.portEquiv_fullAttach]
    · simp [N.portEquiv_fullAttach]

/-- The $M$-cover $\mathcal{N}^{(\pi)}$ of $\mathcal{N}$ induced by edge permutations
$\pi \in S_M^{E_{\mathrm{full}}}$: full edge `(e, m)` connects sheet `m` at the `false` endpoint
to sheet `π e m` at the `true` endpoint. -/
def graphCover (N : NormalFactorGraph F EHalf EFull α) (M : ℕ)
    (π : CoverPermutation EFull M) :
    NormalFactorGraph (F × Fin M) (EHalf × Fin M) (EFull × Fin M) α where
  arity p := N.arity p.1
  potential p x := N.potential p.1 x
  halfAttach
    | (e, m) => ⟨⟨(N.halfAttach e).1, m⟩, (N.halfAttach e).2⟩
  fullAttach
    | (e, m), false => ⟨⟨(N.fullAttach e false).1, m⟩, (N.fullAttach e false).2⟩
    | (e, m), true => ⟨⟨(N.fullAttach e true).1, π e m⟩, (N.fullAttach e true).2⟩
  portEquiv := coverPortEquiv N M π
  portEquiv_halfAttach
    | (e, m) => by simp [coverPortEquiv, N.portEquiv_halfAttach]
  portEquiv_fullAttach
    | (e, m), false => by simp [coverPortEquiv, N.portEquiv_fullAttach]
    | (e, m), true => by simp [coverPortEquiv, N.portEquiv_fullAttach]

theorem graphCover_edgeOfPort (N : NormalFactorGraph F EHalf EFull α) (M : ℕ)
    (π : CoverPermutation EFull M) (f : F) (m : Fin M) (i : Fin (N.arity f)) :
    (N.graphCover M π).edgeOfPort (f, m) i =
      match N.portEquiv ⟨f, i⟩ with
      | Sum.inl e => Sum.inl (e, m)
      | Sum.inr (e, false) => Sum.inr (e, m)
      | Sum.inr (e, true) => Sum.inr (e, (π e).symm m) := by
  have hp : (N.graphCover M π).portEquiv ⟨(f, m), i⟩ =
      (N.coverPortEquiv M π) ⟨(f, m), i⟩ := rfl
  unfold edgeOfPort
  rw [hp]
  simp only [coverPortEquiv, Equiv.coe_fn_mk]
  cases N.portEquiv ⟨f, i⟩ with
  | inl e => rfl
  | inr eb => rcases eb with ⟨e, _ | _⟩ <;> rfl

/-- The degree-$M$ Bethe partition sum
$$Z_{\mathrm{B}, M}(\mathcal{N}) = \left( \frac{1}{|\mathcal{N}_M|}
\sum_{\tilde{\mathcal{N}} \in \mathcal{N}_M} Z(\tilde{\mathcal{N}}) \right)^{1/M}$$
for $M \ge 1$ (Equation (3)). -/
noncomputable def degreeMBethePartitionSum [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) (M : ℕ) : ℝ :=
  ((∑ π : CoverPermutation EFull M, (N.graphCover M π).partitionSum) /
    (Fintype.card (CoverPermutation EFull M) : ℝ)) ^ ((1 : ℝ) / (M : ℝ))

/-- Combinatorial characterization of the Bethe partition sum
$Z_{\mathrm{B}}(\mathcal{N}) = \limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N})$
(Equation (2), Vontobel 2013). -/
noncomputable def combBethePartitionSum [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) : ℝ :=
  Filter.limsup (fun M : ℕ ↦ N.degreeMBethePartitionSum (M + 1)) Filter.atTop

/-- Equation (4): for $M = 1$, $Z_{\mathrm{B}, 1}(\mathcal{N}) = Z(\mathcal{N})$. -/
theorem degreeMBethePartitionSum_one [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) :
    N.degreeMBethePartitionSum 1 = N.partitionSum := by
  let _ : Unique (CoverPermutation EFull 1) :=
    { default := fun _ ↦ 1
      uniq := fun π ↦ funext fun e ↦ Subsingleton.elim _ _ }
  have hcard : Fintype.card (CoverPermutation EFull 1) = 1 := Fintype.card_unique
  have hsum : (∑ π : CoverPermutation EFull 1, (N.graphCover 1 π).partitionSum) =
      N.partitionSum := by
    rw [Fintype.sum_unique]
    let eCfg : Config (EHalf × Fin 1) (EFull × Fin 1) α ≃ Config EHalf EFull α :=
      { toFun := fun a e ↦ a (Sum.map (fun x ↦ (x, 0)) (fun x ↦ (x, 0)) e)
        invFun := fun a e ↦ a (Sum.map Prod.fst Prod.fst e)
        left_inv := fun a ↦ funext fun e ↦ by
          rcases e with ⟨x, i⟩ | ⟨x, i⟩ <;> cases Subsingleton.elim i 0 <;> rfl
        right_inv := fun a ↦ funext fun e ↦ by rcases e with x | x <;> rfl }
    simp only [partitionSum, globalFun]
    refine Fintype.sum_equiv eCfg _ _ fun a ↦ ?_
    refine Fintype.prod_equiv (Equiv.prodUnique F (Fin 1)) _ _ fun ⟨f, i⟩ ↦ ?_
    cases Subsingleton.elim i 0
    simp only [Equiv.prodUnique_apply]
    change N.potential f ((N.graphCover 1 default).localConfig a (f, 0)) =
      N.potential f (N.localConfig (eCfg a) f)
    congr 1
    funext j
    change a ((N.graphCover 1 default).edgeOfPort (f, 0) j) = eCfg a (N.edgeOfPort f j)
    rw [N.graphCover_edgeOfPort 1 default f 0 j]
    simp only [edgeOfPort, eCfg, Equiv.coe_fn_mk]
    cases N.portEquiv ⟨f, j⟩ with
    | inl e => rfl
    | inr eb => rcases eb with ⟨e, _ | _⟩ <;> rfl
  simp only [degreeMBethePartitionSum, hcard, hsum, Nat.cast_one, div_one, Real.rpow_one]

/-- Exact $M$-th power identity for the degree-$M$ Bethe partition sum (Equation (3)):
$$\bigl(Z_{\mathrm{B}, M}(\mathcal{N})\bigr)^M
= \frac{1}{|\mathcal{N}_M|} \sum_{\tilde{\mathcal{N}} \in \mathcal{N}_M} Z(\tilde{\mathcal{N}})$$
whenever $M \ge 1$ and all local potentials are non-negative. -/
theorem degreeMBethePartitionSum_pow [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α)
    (hnonneg : ∀ f x, 0 ≤ N.potential f x) {M : ℕ} (hM : 0 < M) :
    (N.degreeMBethePartitionSum M) ^ M =
      (∑ π : CoverPermutation EFull M, (N.graphCover M π).partitionSum) /
        (Fintype.card (CoverPermutation EFull M) : ℝ) := by
  have hS_nonneg :
      0 ≤ (∑ π : CoverPermutation EFull M, (N.graphCover M π).partitionSum) /
        (Fintype.card (CoverPermutation EFull M) : ℝ) := by
    refine div_nonneg (Finset.sum_nonneg fun π _ ↦ ?_) (Nat.cast_nonneg _)
    exact (N.graphCover M π).partitionSum_nonneg fun p x ↦ hnonneg p.1 x
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [degreeMBethePartitionSum, ← Real.rpow_natCast, ← Real.rpow_mul hS_nonneg,
    div_mul_cancel₀ _ hM_ne, Real.rpow_one]

/-- The partition sum of the trivial $M$-cover ($\pi_e = 1$ for all $e$) equals
$Z(\mathcal{N})^M$. -/
theorem partitionSum_trivialCover [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) (M : ℕ) :
    (N.graphCover M 1).partitionSum = N.partitionSum ^ M := by
  let eCfg : Config (EHalf × Fin M) (EFull × Fin M) α ≃ (Fin M → Config EHalf EFull α) :=
    { toFun := fun a m e ↦ a (Sum.map (fun x ↦ (x, m)) (fun x ↦ (x, m)) e)
      invFun := fun a e ↦
        match e with
        | Sum.inl (x, m) => a m (Sum.inl x)
        | Sum.inr (x, m) => a m (Sum.inr x)
      left_inv := fun a ↦ funext fun e ↦ by rcases e with ⟨x, m⟩ | ⟨x, m⟩ <;> rfl
      right_inv := fun a ↦ funext fun m ↦ funext fun e ↦ by rcases e with x | x <;> rfl }
  have hprod : (N.graphCover M 1).partitionSum =
      ∏ _m : Fin M, N.partitionSum := by
    simp only [partitionSum, globalFun]
    rw [Fintype.sum_equiv eCfg _ (fun b ↦ ∏ m : Fin M, ∏ f : F,
      N.potential f (N.localConfig (b m) f))]
    · exact (Fintype.prod_sum
        (fun (_ : Fin M) (c : Config EHalf EFull α) ↦
          ∏ f : F, N.potential f (N.localConfig c f))).symm
    · intro a
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      refine Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun f _ ↦ ?_
      change N.potential f ((N.graphCover M 1).localConfig a (f, m)) =
        N.potential f (N.localConfig (eCfg a m) f)
      congr 1
      funext j
      change a ((N.graphCover M 1).edgeOfPort (f, m) j) = eCfg a m (N.edgeOfPort f j)
      rw [N.graphCover_edgeOfPort M 1 f m j]
      simp only [Pi.one_apply, edgeOfPort, eCfg, Equiv.coe_fn_mk]
      cases N.portEquiv ⟨f, j⟩ with
      | inl e => rfl
      | inr eb => rcases eb with ⟨e, _ | _⟩ <;> rfl
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Finite telescoping product identity corresponding to Equation (10) (`eq:Z:ratios:2`)
truncated at $M = 2^K$:
$$\frac{Z(\mathcal{N})}{Z_{\mathrm{B}, 2^K}(\mathcal{N})}
= \prod_{k=0}^{K-1} \frac{Z_{\mathrm{B}, 2^k}(\mathcal{N})}{Z_{\mathrm{B}, 2^{k+1}}(\mathcal{N})}$$
whenever $Z_{\mathrm{B}, 2^k}(\mathcal{N}) \ne 0$ for $k \le K$. -/
theorem telescoping_partial_product [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) (K : ℕ)
    (hpos : ∀ k ≤ K, N.degreeMBethePartitionSum (2 ^ k) ≠ 0) :
    N.partitionSum / N.degreeMBethePartitionSum (2 ^ K) =
      ∏ k ∈ Finset.range K,
        (N.degreeMBethePartitionSum (2 ^ k) / N.degreeMBethePartitionSum (2 ^ (k + 1))) := by
  induction K with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty]
    rw [N.degreeMBethePartitionSum_one]
    exact div_self (by simpa [N.degreeMBethePartitionSum_one] using hpos 0 le_rfl)
  | succ K ih =>
    rw [Finset.prod_range_succ, ← ih (fun k hk ↦ hpos k (Nat.le_succ_of_le hk))]
    exact (div_mul_div_cancel₀ (hpos K (Nat.le_succ K))).symm

/-- Asymptotic telescoping product limit from Section III (`eq:Z:ratios:2`): if
$Z_{\mathrm{B}, 2^k}(\mathcal{N}) \to Z_{\mathrm{B}} \ne 0$ as $k \to \infty$ and
$Z_{\mathrm{B}, 2^k}(\mathcal{N}) \ne 0$ for all $k$, then the partial products of consecutive
cover partition-sum ratios converge to $Z(\mathcal{N}) / Z_{\mathrm{B}}$. -/
theorem telescoping_tendsto [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) (ZB : ℝ)
    (hlim : Filter.Tendsto (fun k : ℕ ↦ N.degreeMBethePartitionSum (2 ^ k))
      Filter.atTop (nhds ZB))
    (hZB : ZB ≠ 0)
    (hpos : ∀ k : ℕ, N.degreeMBethePartitionSum (2 ^ k) ≠ 0) :
    Filter.Tendsto
      (fun K : ℕ ↦ ∏ k ∈ Finset.range K,
        (N.degreeMBethePartitionSum (2 ^ k) / N.degreeMBethePartitionSum (2 ^ (k + 1))))
      Filter.atTop (nhds (N.partitionSum / ZB)) := by
  have h_eq :
      (fun K : ℕ ↦ ∏ k ∈ Finset.range K,
        (N.degreeMBethePartitionSum (2 ^ k) / N.degreeMBethePartitionSum (2 ^ (k + 1)))) =
      fun K : ℕ ↦ N.partitionSum / N.degreeMBethePartitionSum (2 ^ K) :=
    funext fun K ↦ (N.telescoping_partial_product K (fun k _ ↦ hpos k)).symm
  rw [h_eq]
  exact Filter.Tendsto.div (tendsto_const_nhds (x := N.partitionSum)) hlim hZB

/-- Exact finite geometric-scaling partial product from Section III (`sec:justification:1`):
under the dyadic scaling law
$Z_{\mathrm{B}, 2^k}(\mathcal{N}) / Z_{\mathrm{B}, 2^{k+1}}(\mathcal{N}) = \eta^{2^{-k}}$
with $\eta = Z(\mathcal{N}) / Z_{\mathrm{B}, 2}(\mathcal{N}) > 0$, the cumulative ratio satisfies
$Z(\mathcal{N}) / Z_{\mathrm{B}, 2^K}(\mathcal{N}) = \eta^{2(1 - 2^{-K})}$. -/
theorem geometric_scaling_partial_product [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α) (K : ℕ)
    (hpos : ∀ k ≤ K, N.degreeMBethePartitionSum (2 ^ k) ≠ 0)
    (hη_pos : 0 < N.partitionSum / N.degreeMBethePartitionSum 2)
    (hstep : ∀ k < K,
      N.degreeMBethePartitionSum (2 ^ k) / N.degreeMBethePartitionSum (2 ^ (k + 1)) =
        (N.partitionSum / N.degreeMBethePartitionSum 2) ^ ((1 / 2 : ℝ) ^ k)) :
    N.partitionSum / N.degreeMBethePartitionSum (2 ^ K) =
      (N.partitionSum / N.degreeMBethePartitionSum 2) ^ (2 * (1 - (1 / 2 : ℝ) ^ K)) := by
  induction K with
  | zero =>
    simp only [pow_zero, sub_self, mul_zero, Real.rpow_zero]
    rw [N.degreeMBethePartitionSum_one]
    exact div_self (by simpa [N.degreeMBethePartitionSum_one] using hpos 0 le_rfl)
  | succ K ih =>
    rw [N.telescoping_partial_product (K + 1) hpos, Finset.prod_range_succ,
      ← N.telescoping_partial_product K (fun k hk ↦ hpos k (Nat.le_succ_of_le hk)),
      ih (fun k hk ↦ hpos k (Nat.le_succ_of_le hk)) (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)),
      hstep K (Nat.lt_succ_self K), ← Real.rpow_add hη_pos]
    congr 1
    rw [pow_succ]
    ring

/-- Asymptotic geometric-scaling limit from Section III (`sec:justification:1`): under the dyadic
scaling law $Z_{\mathrm{B}, 2^k}(\mathcal{N}) / Z_{\mathrm{B}, 2^{k+1}}(\mathcal{N}) =
\eta^{2^{-k}}$ for all $k \in \mathbb{N}$ with $\eta = Z(\mathcal{N}) /
Z_{\mathrm{B}, 2}(\mathcal{N}) > 0$, we have
$Z(\mathcal{N}) / Z_{\mathrm{B}, 2^K}(\mathcal{N}) \to \eta^2$ as $K \to \infty$. -/
theorem geometric_scaling_tendsto [Fintype F] [Fintype EHalf] [DecidableEq EHalf]
    [Fintype EFull] [DecidableEq EFull] [Fintype α]
    (N : NormalFactorGraph F EHalf EFull α)
    (hpos : ∀ k : ℕ, N.degreeMBethePartitionSum (2 ^ k) ≠ 0)
    (hη_pos : 0 < N.partitionSum / N.degreeMBethePartitionSum 2)
    (hstep : ∀ k : ℕ,
      N.degreeMBethePartitionSum (2 ^ k) / N.degreeMBethePartitionSum (2 ^ (k + 1)) =
        (N.partitionSum / N.degreeMBethePartitionSum 2) ^ ((1 / 2 : ℝ) ^ k)) :
    Filter.Tendsto (fun K : ℕ ↦ N.partitionSum / N.degreeMBethePartitionSum (2 ^ K))
      Filter.atTop (nhds ((N.partitionSum / N.degreeMBethePartitionSum 2) ^ 2)) := by
  have h_eq :
      (fun K : ℕ ↦ N.partitionSum / N.degreeMBethePartitionSum (2 ^ K)) =
      fun K : ℕ ↦
        (N.partitionSum / N.degreeMBethePartitionSum 2) ^ (2 * (1 - (1 / 2 : ℝ) ^ K)) :=
    funext fun K ↦
      N.geometric_scaling_partial_product K (fun k _ ↦ hpos k) hη_pos (fun k _ ↦ hstep k)
  rw [h_eq]
  have hhalf : Filter.Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hexp : Filter.Tendsto (fun K : ℕ ↦ 2 * (1 - (1 / 2 : ℝ) ^ K)) Filter.atTop (nhds 2) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hhalf).const_mul 2
  have hrpow :
      Filter.Tendsto
        (fun K : ℕ ↦
          (N.partitionSum / N.degreeMBethePartitionSum 2) ^ (2 * (1 - (1 / 2 : ℝ) ^ K)))
        Filter.atTop (nhds ((N.partitionSum / N.degreeMBethePartitionSum 2) ^ (2 : ℝ))) :=
    (Real.continuousAt_const_rpow hη_pos.ne').tendsto.comp hexp
  simpa [Real.rpow_two] using hrpow

end Covers

section SPABethe

variable {F EHalf EFull α : Type*}

/-- Normalized sum-product algorithm (SPA) messages on directed full-edge endpoints of a closed
normal factor graph ($E_{\mathrm{half}} = \emptyset$). -/
structure SPAMessage (EFull α : Type*) where
  /-- Message entering endpoint `b` along full edge `e`. -/
  msg : EFull → Bool → α → ℝ

/-- Stationarity (SPA fixed-point condition) of probability-distribution messages `μ` on a closed
normal factor graph ($E_{\mathrm{half}} = \emptyset$): each directed edge message is non-negative
and sums to $1$, and the outgoing message at port `(f, i)` is proportional to the sum-product of
`potential f` against incoming messages on all other ports `j ≠ i`. -/
def IsSPAFixedPoint [Fintype α] [DecidableEq α]
    (N : NormalFactorGraph F Empty EFull α) (μ : SPAMessage EFull α) : Prop :=
  (∀ (e : EFull) (b : Bool) (a : α), 0 ≤ μ.msg e b a) ∧
  (∀ (e : EFull) (b : Bool), ∑ a : α, μ.msg e b a = 1) ∧
  (∀ (e : EFull) (b : Bool),
    let p := N.fullAttach e (!b)
    let Zout := ∑ x : Fin (N.arity p.1) → α,
      N.potential p.1 x *
        ∏ j ∈ Finset.univ.erase p.2,
          match N.portEquiv ⟨p.1, j⟩ with
          | Sum.inl h => Empty.elim h
          | Sum.inr (e', b') => μ.msg e' b' (x j)
    Zout ≠ 0 ∧ ∀ a : α,
      μ.msg e b a =
        (∑ x : Fin (N.arity p.1) → α,
          if x p.2 = a then
            N.potential p.1 x *
              ∏ j ∈ Finset.univ.erase p.2,
                match N.portEquiv ⟨p.1, j⟩ with
                | Sum.inl h => Empty.elim h
                | Sum.inr (e', b') => μ.msg e' b' (x j)
          else 0) / Zout)

/-- Node partition sum $Z_f = \sum_{\mathbf{a}_f} f(\mathbf{a}_f) \prod_{i} \mu_{e_i \to f}(a_i)$
at function node `f` (Section V-B). -/
def nodePartitionSum [Fintype α] (N : NormalFactorGraph F Empty EFull α)
    (μ : SPAMessage EFull α) (f : F) : ℝ :=
  ∑ x : Fin (N.arity f) → α,
    N.potential f x *
      ∏ i : Fin (N.arity f),
        match N.portEquiv ⟨f, i⟩ with
        | Sum.inl h => Empty.elim h
        | Sum.inr (e, b) => μ.msg e b (x i)

/-- Edge partition sum $Z_e = \sum_{a \in \alpha} \mu_{e, \mathrm{false}}(a)
\mu_{e, \mathrm{true}}(a)$ at full edge `e` (Section V-B). -/
def edgePartitionSum [Fintype α] (μ : SPAMessage EFull α) (e : EFull) : ℝ :=
  ∑ a : α, μ.msg e false a * μ.msg e true a

/-- Analytical Bethe partition sum
$Z_{\mathrm{B}}(\mathcal{N}) = \frac{\prod_{f \in F} Z_f}{\prod_{e \in E_{\mathrm{full}}} Z_e}$
evaluated at stationary SPA messages `μ` (Section V-B). -/
noncomputable def spaBethePartitionSum [Fintype F] [Fintype EFull] [Fintype α]
    (N : NormalFactorGraph F Empty EFull α) (μ : SPAMessage EFull α) : ℝ :=
  (∏ f : F, N.nodePartitionSum μ f) / (∏ e : EFull, edgePartitionSum μ e)

/-- The ratio
$$\rho(\mathcal{N}) = \frac{Z(\mathcal{N}) \cdot Z_{\mathrm{B}}(\mathcal{N})}
{\bigl(Z_{\mathrm{B}, 2}(\mathcal{N})\bigr)^2}$$
from Equation (7) (`eq:approximate:Z:ZBethe:relationship:3`). -/
noncomputable def betheRatio [Fintype F] [Fintype EHalf] [DecidableEq EHalf] [Fintype EFull]
    [DecidableEq EFull] [Fintype α] (N : NormalFactorGraph F EHalf EFull α) (ZB : ℝ) : ℝ :=
  (N.partitionSum * ZB) / (N.degreeMBethePartitionSum 2) ^ 2

end SPABethe

end NormalFactorGraph

section Examples

/-! ### Examples 1 and 2 (`example:simple:ffg:1` and `example:simple:ffg:1:cont:1`) -/

/-- Port arities `(3, 3, 3, 3, 2)` for the 5-node normal factor graph in Example 1. -/
def ex1Arity : Fin 5 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 2

/-- Half-edge attachments for Example 1 (`e₁` at `(f₁, 0)` and `e₄` at `(f₃, 1)`). -/
def ex1HalfAttach : Fin 2 → Σ f : Fin 5, Fin (ex1Arity f)
  | 0 => ⟨0, ⟨0, by decide⟩⟩
  | 1 => ⟨2, ⟨1, by decide⟩⟩

/-- Full-edge endpoint attachments for Example 1 (`e₂, e₃, e₅, e₆, e₇, e₈`). -/
def ex1FullAttach : Fin 6 → Bool → Σ f : Fin 5, Fin (ex1Arity f)
  | 0, false => ⟨0, ⟨1, by decide⟩⟩
  | 0, true => ⟨1, ⟨0, by decide⟩⟩
  | 1, false => ⟨1, ⟨1, by decide⟩⟩
  | 1, true => ⟨2, ⟨0, by decide⟩⟩
  | 2, false => ⟨0, ⟨2, by decide⟩⟩
  | 2, true => ⟨3, ⟨0, by decide⟩⟩
  | 3, false => ⟨1, ⟨2, by decide⟩⟩
  | 3, true => ⟨3, ⟨1, by decide⟩⟩
  | 4, false => ⟨2, ⟨2, by decide⟩⟩
  | 4, true => ⟨4, ⟨0, by decide⟩⟩
  | 5, false => ⟨3, ⟨2, by decide⟩⟩
  | 5, true => ⟨4, ⟨1, by decide⟩⟩

/-- Map from function-node ports to half-edges and full-edge endpoints in Example 1. -/
def ex1PortToEdge (p : Σ f : Fin 5, Fin (ex1Arity f)) : Fin 2 ⊕ (Fin 6 × Bool) :=
  match p.1.1, p.2.1 with
  | 0, 0 => Sum.inl 0
  | 0, 1 => Sum.inr (0, false)
  | 0, _ => Sum.inr (2, false)
  | 1, 0 => Sum.inr (0, true)
  | 1, 1 => Sum.inr (1, false)
  | 1, _ => Sum.inr (3, false)
  | 2, 0 => Sum.inr (1, true)
  | 2, 1 => Sum.inl 1
  | 2, _ => Sum.inr (4, false)
  | 3, 0 => Sum.inr (2, true)
  | 3, 1 => Sum.inr (3, true)
  | 3, _ => Sum.inr (5, false)
  | _, 0 => Sum.inr (4, true)
  | _, _ => Sum.inr (5, true)

/-- Map from half-edges and full-edge endpoints to function-node ports in Example 1. -/
def ex1EdgeToPort :
    Fin 2 ⊕ (Fin 6 × Bool) → Σ f : Fin 5, Fin (ex1Arity f)
  | Sum.inl h => ex1HalfAttach h
  | Sum.inr (e, b) => ex1FullAttach e b

/-- Port bijection for the 5-node normal factor graph in Example 1. -/
def ex1ExactPortEquiv :
    (Σ f : Fin 5, Fin (ex1Arity f)) ≃ Fin 2 ⊕ (Fin 6 × Bool) where
  toFun p := ex1PortToEdge p
  invFun q := ex1EdgeToPort q
  left_inv := by
    rintro ⟨f, i⟩
    dsimp only
    fin_cases f <;> fin_cases i <;> rfl
  right_inv := by
    rintro (h | ⟨e, b⟩)
    · dsimp only
      fin_cases h <;> rfl
    · dsimp only
      fin_cases e <;> fin_cases b <;> rfl

/-- The 5-node normal factor graph $\mathcal{N}$ from Example 1 (`example:simple:ffg:1`, Figure 2)
with half-edges `e₁, e₄` (indexed `0, 1`) and full edges `e₂, e₃, e₅, e₆, e₇, e₈`
(indexed `0..5`). -/
def example1NFG {α : Type*}
    (f₁ f₂ f₃ f₄ : α → α → α → ℝ) (f₅ : α → α → ℝ) :
    NormalFactorGraph (Fin 5) (Fin 2) (Fin 6) α where
  arity := ex1Arity
  potential
    | 0 => fun x ↦ f₁ (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
    | 1 => fun x ↦ f₂ (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
    | 2 => fun x ↦ f₃ (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
    | 3 => fun x ↦ f₄ (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
    | 4 => fun x ↦ f₅ (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
  halfAttach := ex1HalfAttach
  fullAttach := ex1FullAttach
  portEquiv := ex1ExactPortEquiv
  portEquiv_halfAttach h := by fin_cases h <;> rfl
  portEquiv_fullAttach e b := by fin_cases e <;> fin_cases b <;> rfl

/-- Example 1 global function factorization:
$$g(a_{e_1}, \ldots, a_{e_8}) = f_1(a_{e_1}, a_{e_2}, a_{e_5}) f_2(a_{e_2}, a_{e_3}, a_{e_6})
f_3(a_{e_3}, a_{e_4}, a_{e_7}) f_4(a_{e_5}, a_{e_6}, a_{e_8}) f_5(a_{e_7}, a_{e_8}).$$ -/
theorem example1NFG_globalFun {α : Type*}
    (f₁ f₂ f₃ f₄ : α → α → α → ℝ) (f₅ : α → α → ℝ)
    (a : NormalFactorGraph.Config (Fin 2) (Fin 6) α) :
    (example1NFG f₁ f₂ f₃ f₄ f₅).globalFun a =
      f₁ (a (Sum.inl 0)) (a (Sum.inr 0)) (a (Sum.inr 2)) *
      f₂ (a (Sum.inr 0)) (a (Sum.inr 1)) (a (Sum.inr 3)) *
      f₃ (a (Sum.inr 1)) (a (Sum.inl 1)) (a (Sum.inr 4)) *
      f₄ (a (Sum.inr 2)) (a (Sum.inr 3)) (a (Sum.inr 5)) *
      f₅ (a (Sum.inr 4)) (a (Sum.inr 5)) := by
  simp only [NormalFactorGraph.globalFun, Fin.prod_univ_five]
  rfl

/-- First (trivial) $2$-cover of `example1NFG` in Example 2 (Figure 3a): two disjoint copies. -/
def example2TrivialCover {α : Type*}
    (f₁ f₂ f₃ f₄ : α → α → α → ℝ) (f₅ : α → α → ℝ) :
    NormalFactorGraph (Fin 5 × Fin 2) (Fin 2 × Fin 2) (Fin 6 × Fin 2) α :=
  (example1NFG f₁ f₂ f₃ f₄ f₅).graphCover 2 1

/-- Sheet permutations for the intertwined $2$-cover in Example 2 (Figure 3b): edges `e₃`
(index `1`) and `e₅` (index `2`) swap the two sheets, while `e₂, e₆, e₇, e₈` use the identity. -/
def example2IntertwinedPerm : NormalFactorGraph.CoverPermutation (Fin 6) 2
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 1
  | 3 => 1
  | 4 => 1
  | 5 => 1

/-- Second (intertwined) $2$-cover of `example1NFG` in Example 2 (Figure 3b). -/
def example2IntertwinedCover {α : Type*}
    (f₁ f₂ f₃ f₄ : α → α → α → ℝ) (f₅ : α → α → ℝ) :
    NormalFactorGraph (Fin 5 × Fin 2) (Fin 2 × Fin 2) (Fin 6 × Fin 2) α :=
  (example1NFG f₁ f₂ f₃ f₄ f₅).graphCover 2 example2IntertwinedPerm

/-- Example 2 (Figure 3a): the partition sum of the trivial $2$-cover equals
$Z(\mathcal{N})^2$. -/
theorem example2TrivialCover_partitionSum {α : Type*} [Fintype α]
    (f₁ f₂ f₃ f₄ : α → α → α → ℝ) (f₅ : α → α → ℝ) :
    (example2TrivialCover f₁ f₂ f₃ f₄ f₅).partitionSum =
      (example1NFG f₁ f₂ f₃ f₄ f₅).partitionSum ^ 2 :=
  (example1NFG f₁ f₂ f₃ f₄ f₅).partitionSum_trivialCover 2

/-- Example 2 (Figure 3b): explicit global function of the intertwined $2$-cover where full edges
`e₃` (index `1`) and `e₅` (index `2`) cross between sheets `0` and `1`. -/
theorem example2IntertwinedCover_globalFun {α : Type*}
    (f₁ f₂ f₃ f₄ : α → α → α → ℝ) (f₅ : α → α → ℝ)
    (a : NormalFactorGraph.Config (Fin 2 × Fin 2) (Fin 6 × Fin 2) α) :
    (example2IntertwinedCover f₁ f₂ f₃ f₄ f₅).globalFun a =
      (f₁ (a (Sum.inl (0, 0))) (a (Sum.inr (0, 0))) (a (Sum.inr (2, 0))) *
       f₂ (a (Sum.inr (0, 0))) (a (Sum.inr (1, 0))) (a (Sum.inr (3, 0))) *
       f₃ (a (Sum.inr (1, 1))) (a (Sum.inl (1, 0))) (a (Sum.inr (4, 0))) *
       f₄ (a (Sum.inr (2, 1))) (a (Sum.inr (3, 0))) (a (Sum.inr (5, 0))) *
       f₅ (a (Sum.inr (4, 0))) (a (Sum.inr (5, 0)))) *
      (f₁ (a (Sum.inl (0, 1))) (a (Sum.inr (0, 1))) (a (Sum.inr (2, 1))) *
       f₂ (a (Sum.inr (0, 1))) (a (Sum.inr (1, 1))) (a (Sum.inr (3, 1))) *
       f₃ (a (Sum.inr (1, 0))) (a (Sum.inl (1, 1))) (a (Sum.inr (4, 1))) *
       f₄ (a (Sum.inr (2, 0))) (a (Sum.inr (3, 1))) (a (Sum.inr (5, 1))) *
       f₅ (a (Sum.inr (4, 1))) (a (Sum.inr (5, 1)))) := by
  simp only [NormalFactorGraph.globalFun, Fintype.prod_prod_type, Fin.prod_univ_five,
    Fin.prod_univ_two]
  change (f₁ (a (Sum.inl (0, 0))) (a (Sum.inr (0, 0))) (a (Sum.inr (2, 0))) *
    f₁ (a (Sum.inl (0, 1))) (a (Sum.inr (0, 1))) (a (Sum.inr (2, 1)))) *
    (f₂ (a (Sum.inr (0, 0))) (a (Sum.inr (1, 0))) (a (Sum.inr (3, 0))) *
    f₂ (a (Sum.inr (0, 1))) (a (Sum.inr (1, 1))) (a (Sum.inr (3, 1)))) *
    (f₃ (a (Sum.inr (1, 1))) (a (Sum.inl (1, 0))) (a (Sum.inr (4, 0))) *
    f₃ (a (Sum.inr (1, 0))) (a (Sum.inl (1, 1))) (a (Sum.inr (4, 1)))) *
    (f₄ (a (Sum.inr (2, 1))) (a (Sum.inr (3, 0))) (a (Sum.inr (5, 0))) *
    f₄ (a (Sum.inr (2, 0))) (a (Sum.inr (3, 1))) (a (Sum.inr (5, 1)))) *
    (f₅ (a (Sum.inr (4, 0))) (a (Sum.inr (5, 0))) *
    f₅ (a (Sum.inr (4, 1))) (a (Sum.inr (5, 1)))) = _
  ring

/-- Non-vacuity witness for Example 1 (`example1NFG`): for any nonempty finite alphabet `α` and
strictly positive local potentials `f₁, …, f₅`, every local potential is non-negative and both
$Z(\mathcal{N})$ and $Z_{\mathrm{B}, 2}(\mathcal{N})$ are strictly positive. -/
theorem example1NFG_nonneg_and_pos {α : Type*} [Fintype α] [Nonempty α]
    (f₁ f₂ f₃ f₄ : α → α → α → ℝ) (f₅ : α → α → ℝ)
    (hf₁ : ∀ a b c, 0 < f₁ a b c) (hf₂ : ∀ a b c, 0 < f₂ a b c)
    (hf₃ : ∀ a b c, 0 < f₃ a b c) (hf₄ : ∀ a b c, 0 < f₄ a b c)
    (hf₅ : ∀ a b, 0 < f₅ a b) :
    (∀ f x, 0 ≤ (example1NFG f₁ f₂ f₃ f₄ f₅).potential f x) ∧
      0 < (example1NFG f₁ f₂ f₃ f₄ f₅).partitionSum ∧
      0 < (example1NFG f₁ f₂ f₃ f₄ f₅).degreeMBethePartitionSum 2 := by
  let N := example1NFG f₁ f₂ f₃ f₄ f₅
  have hpot_pos : ∀ f x, 0 < N.potential f x := by
    intro f x
    fin_cases f
    · exact hf₁ _ _ _
    · exact hf₂ _ _ _
    · exact hf₃ _ _ _
    · exact hf₄ _ _ _
    · exact hf₅ _ _
  have hpot_nonneg : ∀ f x, 0 ≤ N.potential f x := fun f x ↦ (hpot_pos f x).le
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  let a : NormalFactorGraph.Config (Fin 2) (Fin 6) α := fun _ ↦ a₀
  have ha_pos : 0 < N.globalFun a := Finset.prod_pos fun f _ ↦ hpot_pos f _
  have hZ_pos : 0 < N.partitionSum :=
    lt_of_lt_of_le ha_pos
      (Finset.single_le_sum (fun b _ ↦ N.globalFun_nonneg hpot_nonneg b) (Finset.mem_univ a))
  have htriv_pos : 0 < (N.graphCover 2 1).partitionSum := by
    rw [N.partitionSum_trivialCover 2]
    exact pow_pos hZ_pos 2
  have hsum_pos :
      0 < ∑ π : NormalFactorGraph.CoverPermutation (Fin 6) 2, (N.graphCover 2 π).partitionSum :=
    lt_of_lt_of_le htriv_pos
      (Finset.single_le_sum
        (fun π _ ↦ (N.graphCover 2 π).partitionSum_nonneg fun p x ↦ hpot_nonneg p.1 x)
        (Finset.mem_univ (1 : NormalFactorGraph.CoverPermutation (Fin 6) 2)))
  have hcard_pos : (0 : ℝ) < (Fintype.card (NormalFactorGraph.CoverPermutation (Fin 6) 2) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hZB2_pos : 0 < N.degreeMBethePartitionSum 2 :=
    Real.rpow_pos_of_pos (div_pos hsum_pos hcard_pos) _
  exact ⟨hpot_nonneg, hZ_pos, hZB2_pos⟩

end Examples

end Papers.arxiv_2509_19910
