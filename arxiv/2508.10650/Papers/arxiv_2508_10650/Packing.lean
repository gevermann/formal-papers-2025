module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2508_10650.Basic

/-!
# Phi-Packing: Finite and Countable Inflationary Packing Closure

Formalization of $\Phi$-packing and product closure on complete lattices from Sections 1 and 4 of
Alpay and Kilictas (*The $\Phi$-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite
Stabilization, and a Quantitative Application to Sensory Depletion*, `arXiv:2508.10650`).

## Main declarations

- `Papers.arxiv_2508_10650.prefixPack`, `Papers.arxiv_2508_10650.finitePack`: finite prefix
  compositions $\Phi_{n-1} \circ \cdots \circ \Phi_0$ of countable and finite operator families.
- `Papers.arxiv_2508_10650.ωScottContinuous_finitePack`,
  `Papers.arxiv_2508_10650.lfp_finitePack_eq_iSup`,
  `Papers.arxiv_2508_10650.phiOrderLimit_finitePack_eq_iSup`,
  `Papers.arxiv_2508_10650.phiOrderStage_finitePack_le_omega0`: $\omega$-Scott continuity,
  Kleene fixed-point representation, and stage-$\omega$ stabilization for finite packings.
- `Papers.arxiv_2508_10650.packedLimit`: countable inflationary packing limit
  $\sup_{N \in \mathbb{N}} (\Phi_{N-1} \circ \cdots \circ \Phi_0)(x)$.
- `Papers.arxiv_2508_10650.prefixPack_mono_nat`,
  `Papers.arxiv_2508_10650.isInflationaryOperator_packedLimit`,
  `Papers.arxiv_2508_10650.ωScottContinuous_packedLimit`,
  `Papers.arxiv_2508_10650.lfp_packedLimit_eq_iSup`,
  `Papers.arxiv_2508_10650.phiOrderLimit_packedLimit_eq_iSup`,
  `Papers.arxiv_2508_10650.forall_apply_eq_lfp_packedLimit`: countable inflationary packing
  closure and common fixed-point universality.
- `Papers.arxiv_2508_10650.natInsertFamily`: non-vacuous infinite witness on `Set ℕ` stabilizing
  to `Set.univ` in one packing step.
- `Papers.arxiv_2508_10650.not_monotone_prefixPack_alternatingConstSet`,
  `Papers.arxiv_2508_10650.packedLimit_alternatingConstSet_not_fixed`: counterexamples showing
  that infinite compositions fail to stabilize without inflationarity.

## Source correspondence

- `\label{def:packing}`: `prefixPack`, `finitePack`, `packedLimit`.
- `\label{lem:packing}`: finite closure (`ωScottContinuous_finitePack`, `lfp_finitePack_eq_iSup`,
  `phiOrderLimit_finitePack_eq_iSup`) and sharp countable inflationary closure
  (`ωScottContinuous_packedLimit`, `lfp_packedLimit_eq_iSup`, `forall_apply_eq_lfp_packedLimit`,
  `isLeast_commonFixedPoints_packedLimit`).

## Formalization Notes

In Section 4 of `arXiv:2508.10650v1`, the countable packed operator
$\Phi_{\mathrm{pack}} = \cdots \circ \Phi_3 \circ \Phi_2 \circ \Phi_1$ is written for arbitrary
monotone, Scott-continuous self-maps $(\Phi_k)_{k \in \mathbb{N}}$ without an inflationarity
hypothesis ($x \le \Phi_k(x)$). Without inflationarity, the prefix compositions
$(\Phi_{N-1} \circ \cdots \circ \Phi_0)(x)$ need not form a directed chain or converge pointwise
(see `alternatingConstSet` and `not_monotone_prefixPack_alternatingConstSet`), and the supremum
`packedLimit Φ ⊥` need not be fixed by every $\Phi_k$ (see
`packedLimit_alternatingConstSet_not_fixed`). Adding `Order.IsInflationaryOperator (Φ k)` repairs
the countable statement cleanly and yields the least common fixed point of the entire family
`(Φ k)`.
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section PrefixAndFinitePacking

open Order

/-- Finite prefix composition $\Phi_{n-1} \circ \cdots \circ \Phi_0$ of a countable family
$(\Phi_k)_{k \in \mathbb{N}}$ of self-maps on $\alpha$. -/
def prefixPack {α : Type*} (Φ : ℕ → α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => Φ n (prefixPack Φ n x)

/-- Explicit unfolding lemma for `prefixPack`. -/
theorem prefixPack_def {α : Type*} (Φ : ℕ → α → α) (n : ℕ) (x : α) :
    prefixPack Φ n x = Nat.rec x (fun k prev ↦ Φ k prev) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixPack, ih]

/-- Base-case reduction for `prefixPack` at `0`. -/
@[simp, grind =]
theorem prefixPack_zero {α : Type*} (Φ : ℕ → α → α) (x : α) :
    prefixPack Φ 0 x = x := rfl

/-- Step-case reduction for `prefixPack` at `n + 1`. -/
@[simp, grind =]
theorem prefixPack_succ {α : Type*} (Φ : ℕ → α → α) (n : ℕ) (x : α) :
    prefixPack Φ (n + 1) x = Φ n (prefixPack Φ n x) := rfl

/-- A prefix packing of a constant family reduces to ordinary function iteration. -/
theorem prefixPack_const {α : Type*} (T : α → α) (n : ℕ) (x : α) :
    prefixPack (fun _ ↦ T) n x = T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixPack_succ, ih, Function.iterate_succ_apply']

/-- Every finite prefix packing of monotone maps is monotone. -/
theorem monotone_prefixPack {α : Type*} [Preorder α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, Monotone (Φ k)) (n : ℕ) : Monotone (prefixPack Φ n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact fun _ _ hxy ↦ hΦ n (ih hxy)

/-- Every finite prefix packing of $\omega$-Scott-continuous maps is $\omega$-Scott-continuous. -/
theorem ωScottContinuous_prefixPack {α : Type*} [OmegaCompletePartialOrder α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) (n : ℕ) :
    OmegaCompletePartialOrder.ωScottContinuous (prefixPack Φ n) := by
  induction n with
  | zero => exact OmegaCompletePartialOrder.ωScottContinuous.id
  | succ n ih =>
    have hcomp : prefixPack Φ (n + 1) = Φ n ∘ prefixPack Φ n :=
      funext (prefixPack_succ Φ n)
    rw [hcomp]
    exact (hΦ n).comp ih

/-- Finite packing composition $\Phi_{m-1} \circ \cdots \circ \Phi_0$ of a finite tuple
$(\Phi_i)_{i \in \mathrm{Fin}\, m}$ of self-maps on $\alpha$. -/
def finitePack {α : Type*} : ∀ {m : ℕ}, (Fin m → α → α) → α → α
  | 0, _ => id
  | m + 1, Φ => Φ (Fin.last m) ∘ finitePack (fun i : Fin m ↦ Φ i.castSucc)

/-- Explicit unfolding lemma for `finitePack`. -/
theorem finitePack_def {α : Type*} {m : ℕ} (Φ : Fin m → α → α) :
    finitePack Φ =
      Nat.rec (motive := fun n ↦ (Fin n → α → α) → α → α) (fun _ ↦ id)
        (fun k rec Ψ ↦ Ψ (Fin.last k) ∘ rec (fun i : Fin k ↦ Ψ i.castSucc)) m Φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    change Φ (Fin.last m) (finitePack (fun i : Fin m ↦ Φ i.castSucc) x) = _
    rw [ih]
    rfl

/-- Base-case reduction for `finitePack` at length `0`. -/
@[simp, grind =]
theorem finitePack_zero {α : Type*} (Φ : Fin 0 → α → α) (x : α) :
    finitePack Φ x = x := rfl

/-- Step-case reduction for `finitePack` at length `m + 1`. -/
@[simp, grind =]
theorem finitePack_succ {α : Type*} {m : ℕ} (Φ : Fin (m + 1) → α → α) (x : α) :
    finitePack Φ x = Φ (Fin.last m) (finitePack (fun i : Fin m ↦ Φ i.castSucc) x) := rfl

/-- Prefix packing of length `m` agrees with finite packing over `Fin m`. -/
theorem prefixPack_eq_finitePack {α : Type*} (Φ : ℕ → α → α) (m : ℕ) (x : α) :
    prefixPack Φ m x = finitePack (fun i : Fin m ↦ Φ i.1) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixPack_succ, finitePack_succ, ih]
    rfl

end PrefixAndFinitePacking

section FinitePackingClosure

open Order

universe u

/-- A finite packing of monotone maps is monotone. -/
theorem monotone_finitePack {α : Type*} [Preorder α] {m : ℕ} {Φ : Fin m → α → α}
    (hΦ : ∀ i : Fin m, Monotone (Φ i)) : Monotone (finitePack Φ) := by
  induction m with
  | zero => exact monotone_id
  | succ m ih => exact (hΦ (Fin.last m)).comp (ih fun i ↦ hΦ i.castSucc)

/-- A finite packing of inflationary operators is an inflationary operator. -/
theorem isInflationaryOperator_finitePack {α : Type*} [Preorder α] {m : ℕ} {Φ : Fin m → α → α}
    (hΦ : ∀ i : Fin m, IsInflationaryOperator (Φ i)) :
    IsInflationaryOperator (finitePack Φ) := by
  induction m with
  | zero => exact IsInflationaryOperator.id
  | succ m ih => exact (hΦ (Fin.last m)).comp (ih fun i ↦ hΦ i.castSucc)

/-- A finite packing of $\omega$-Scott-continuous maps is $\omega$-Scott-continuous. -/
theorem ωScottContinuous_finitePack {α : Type*} [OmegaCompletePartialOrder α] {m : ℕ}
    {Φ : Fin m → α → α} (hΦ : ∀ i : Fin m, OmegaCompletePartialOrder.ωScottContinuous (Φ i)) :
    OmegaCompletePartialOrder.ωScottContinuous (finitePack Φ) := by
  induction m with
  | zero => exact OmegaCompletePartialOrder.ωScottContinuous.id
  | succ m ih => exact (hΦ (Fin.last m)).comp (ih fun i ↦ hΦ i.castSucc)

/-- Kleene fixed-point representation for finite packings of $\omega$-Scott-continuous maps on a
complete lattice. -/
theorem lfp_finitePack_eq_iSup {α : Type u} [CompleteLattice α] {m : ℕ}
    {Φ : Fin m → α → α} (hΦ : ∀ i : Fin m, OmegaCompletePartialOrder.ωScottContinuous (Φ i)) :
    (OrderHom.mk (finitePack Φ) (monotone_finitePack fun i ↦ (hΦ i).monotone)).lfp =
      ⨆ n : ℕ, (finitePack Φ)^[n] ⊥ :=
  fixedPoints.lfp_eq_sSup_iterate _ (ωScottContinuous_finitePack hΦ)

/-- Transfinite iteration of a finite packing of $\omega$-Scott-continuous maps from $\bot$
stabilizes by stage $\omega$. -/
theorem phiOrderStage_finitePack_le_omega0 {α : Type u} [CompleteLattice α] {m : ℕ}
    {Φ : Fin m → α → α} (hΦ : ∀ i : Fin m, OmegaCompletePartialOrder.ωScottContinuous (Φ i)) :
    phiOrderStage (finitePack Φ) ⊥ ≤ Ordinal.omega0.{u} :=
  phiOrderStage_le_omega0 (ωScottContinuous_finitePack hΦ) bot_le

/-- Terminal ordinal iteration limit of a finite packing of $\omega$-Scott-continuous maps from
$\bot$ equals the countable supremum $\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(\bot)$. -/
theorem phiOrderLimit_finitePack_eq_iSup {α : Type u} [CompleteLattice α] {m : ℕ}
    {Φ : Fin m → α → α} (hΦ : ∀ i : Fin m, OmegaCompletePartialOrder.ωScottContinuous (Φ i)) :
    phiOrderLimit (finitePack Φ) ⊥ = ⨆ n : ℕ, (finitePack Φ)^[n] ⊥ :=
  phiOrderLimit_eq_iSup_iterate (ωScottContinuous_finitePack hΦ) bot_le

/-- Terminal ordinal iteration limit of a finite packing of monotone maps from $\bot$ coincides
with its Knaster–Tarski least fixed point. -/
theorem phiOrderLimit_finitePack_bot_eq_lfp {α : Type u} [CompleteLattice α] {m : ℕ}
    {Φ : Fin m → α → α} (hΦ : ∀ i : Fin m, Monotone (Φ i)) :
    phiOrderLimit (finitePack Φ) ⊥ =
      (OrderHom.mk (finitePack Φ) (monotone_finitePack hΦ)).lfp :=
  phiOrderLimit_bot_eq_lfp (monotone_finitePack hΦ)

/-- Knaster–Tarski closure fixed point of a finite packing of $\omega$-Scott-continuous maps at
$\bot$ equals $\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(\bot)$. -/
theorem closureFixedPoint_finitePack_bot_eq_iSup {α : Type u} [CompleteLattice α] {m : ℕ}
    {Φ : Fin m → α → α} (hΦ : ∀ i : Fin m, OmegaCompletePartialOrder.ωScottContinuous (Φ i)) :
    closureFixedPoint (finitePack Φ) ⊥ = ⨆ n : ℕ, (finitePack Φ)^[n] ⊥ := by
  rw [← phiOrderLimit_eq_closureFixedPoint (ωScottContinuous_finitePack hΦ).monotone bot_le,
    phiOrderLimit_finitePack_eq_iSup hΦ]

end FinitePackingClosure

section CountableInflationaryPacking

open Order

universe u

/-- Countable packing limit operator $\Phi_{\mathrm{pack}}(x) := \sup_{N \in \mathbb{N}}
(\Phi_{N-1} \circ \cdots \circ \Phi_0)(x)$ on a complete lattice. When every $\Phi_k$ is
inflationary, the prefix compositions form an increasing chain whose $\omega$-supremum is
`packedLimit Φ x`. -/
def packedLimit {α : Type*} [CompleteLattice α] (Φ : ℕ → α → α) (x : α) : α :=
  ⨆ N : ℕ, prefixPack Φ N x

/-- Explicit unfolding lemma for `packedLimit`. -/
theorem packedLimit_def {α : Type*} [CompleteLattice α] (Φ : ℕ → α → α) (x : α) :
    packedLimit Φ x = ⨆ N : ℕ, prefixPack Φ N x := rfl

/-- Pointwise supremum characterization of `packedLimit` as a supremum of operators. -/
theorem packedLimit_eq_iSup_prefixPack {α : Type*} [CompleteLattice α] (Φ : ℕ → α → α) :
    packedLimit Φ = ⨆ N : ℕ, prefixPack Φ N := by
  ext x
  simp [packedLimit_def]

/-- Every element lies below its image under `packedLimit` since the `0`-th prefix is `id`. -/
theorem le_packedLimit {α : Type*} [CompleteLattice α] (Φ : ℕ → α → α) (x : α) :
    x ≤ packedLimit Φ x :=
  le_iSup (fun N : ℕ ↦ prefixPack Φ N x) 0

/-- Under inflationarity of every $\Phi_k$, the finite prefix compositions form a monotone chain
indexed by $n \in \mathbb{N}$. -/
theorem prefixPack_mono_nat {α : Type*} [Preorder α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, IsInflationaryOperator (Φ k)) (x : α) {n m : ℕ} (hnm : n ≤ m) :
    prefixPack Φ n x ≤ prefixPack Φ m x := by
  induction hnm with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans ((hΦ k).le_apply _)

/-- Every finite prefix composition of inflationary operators is inflationary. -/
theorem isInflationaryOperator_prefixPack {α : Type*} [Preorder α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, IsInflationaryOperator (Φ k)) (n : ℕ) :
    IsInflationaryOperator (prefixPack Φ n) :=
  ⟨monotone_prefixPack (fun k ↦ (hΦ k).monotone) n,
    fun x ↦ prefixPack_mono_nat hΦ x (Nat.zero_le n)⟩

/-- If every $\Phi_k$ is monotone, then `packedLimit Φ` is monotone. -/
theorem monotone_packedLimit {α : Type*} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, Monotone (Φ k)) : Monotone (packedLimit Φ) :=
  fun _ _ hxy ↦ iSup_mono fun N ↦ monotone_prefixPack hΦ N hxy

/-- If every $\Phi_k$ is an inflationary operator on a complete lattice, then `packedLimit Φ` is an
inflationary operator. -/
theorem isInflationaryOperator_packedLimit {α : Type*} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, IsInflationaryOperator (Φ k)) :
    IsInflationaryOperator (packedLimit Φ) :=
  ⟨monotone_packedLimit fun k ↦ (hΦ k).monotone, le_packedLimit Φ⟩

/-- If every $\Phi_k$ is $\omega$-Scott-continuous on a complete lattice, then `packedLimit Φ` is
$\omega$-Scott-continuous. -/
theorem ωScottContinuous_packedLimit {α : Type*} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) :
    OmegaCompletePartialOrder.ωScottContinuous (packedLimit Φ) := by
  rw [packedLimit_eq_iSup_prefixPack]
  exact CompleteLattice.ωScottContinuous.iSup (ωScottContinuous_prefixPack hΦ)

/-- Kleene fixed-point representation for `packedLimit Φ` when each $\Phi_k$ is
$\omega$-Scott-continuous. -/
theorem lfp_packedLimit_eq_iSup {α : Type u} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) :
    (OrderHom.mk (packedLimit Φ) (monotone_packedLimit fun k ↦ (hΦ k).monotone)).lfp =
      ⨆ n : ℕ, (packedLimit Φ)^[n] ⊥ :=
  fixedPoints.lfp_eq_sSup_iterate _ (ωScottContinuous_packedLimit hΦ)

/-- Transfinite iteration of `packedLimit Φ` from any $x \in \alpha$ stabilizes by stage $\omega$
when each $\Phi_k$ is $\omega$-Scott-continuous. -/
theorem phiOrderStage_packedLimit_le_omega0 {α : Type u} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) (x : α) :
    phiOrderStage (packedLimit Φ) x ≤ Ordinal.omega0.{u} :=
  phiOrderStage_le_omega0 (ωScottContinuous_packedLimit hΦ) (le_packedLimit Φ x)

/-- Terminal ordinal iteration limit of `packedLimit Φ` from $x \in \alpha$ equals the countable
supremum $\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(x)$ under $\omega$-Scott continuity. -/
theorem phiOrderLimit_packedLimit_eq_iSup_of {α : Type u} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) (x : α) :
    phiOrderLimit (packedLimit Φ) x = ⨆ n : ℕ, (packedLimit Φ)^[n] x :=
  phiOrderLimit_eq_iSup_iterate (ωScottContinuous_packedLimit hΦ) (le_packedLimit Φ x)

/-- Terminal ordinal iteration limit of `packedLimit Φ` from $\bot$ equals
$\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(\bot)$ under $\omega$-Scott continuity. -/
theorem phiOrderLimit_packedLimit_eq_iSup {α : Type u} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) :
    phiOrderLimit (packedLimit Φ) ⊥ = ⨆ n : ℕ, (packedLimit Φ)^[n] ⊥ :=
  phiOrderLimit_packedLimit_eq_iSup_of hΦ ⊥

private theorem prefixPack_le_of_forall_apply_le {α : Type*} [Preorder α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, Monotone (Φ k)) {y : α} (hy : ∀ k : ℕ, Φ k y ≤ y) (N : ℕ) :
    prefixPack Φ N y ≤ y := by
  induction N with
  | zero => exact le_rfl
  | succ N ih => exact (hΦ N ih).trans (hy N)

/-- For a countable family of inflationary operators, prefixed points of `packedLimit Φ` are
precisely the common prefixed points of all $\Phi_k$. -/
theorem packedLimit_le_iff_forall_apply_le {α : Type*} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, IsInflationaryOperator (Φ k)) (y : α) :
    packedLimit Φ y ≤ y ↔ ∀ k : ℕ, Φ k y ≤ y := by
  refine ⟨fun h k ↦ ?_, fun hy ↦ iSup_le fun N ↦ prefixPack_le_of_forall_apply_le
    (fun k ↦ (hΦ k).monotone) hy N⟩
  have hk : y ≤ prefixPack Φ k y := prefixPack_mono_nat hΦ y (Nat.zero_le k)
  exact ((hΦ k).monotone hk).trans
    ((le_iSup (fun N : ℕ ↦ prefixPack Φ N y) (k + 1)).trans h)

/-- For a countable family of inflationary operators, fixed points of `packedLimit Φ` are
precisely the common fixed points of all $\Phi_k$. -/
theorem packedLimit_eq_self_iff_forall_apply_eq {α : Type*} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, IsInflationaryOperator (Φ k)) (y : α) :
    packedLimit Φ y = y ↔ ∀ k : ℕ, Φ k y = y := by
  refine ⟨fun h k ↦ le_antisymm ?_ ((hΦ k).le_apply y), fun h ↦ ?_⟩
  · exact (packedLimit_le_iff_forall_apply_le hΦ y).mp h.le k
  · exact le_antisymm ((packedLimit_le_iff_forall_apply_le hΦ y).mpr fun k ↦ (h k).le)
      (le_packedLimit Φ y)

/-- Common fixed-point property for the Knaster–Tarski least fixed point of `packedLimit Φ`
under inflationarity alone. -/
theorem forall_apply_lfp_packedLimit {α : Type u} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ : ∀ k : ℕ, IsInflationaryOperator (Φ k)) :
    ∀ k : ℕ,
      Φ k (OrderHom.mk (packedLimit Φ) (monotone_packedLimit fun j ↦ (hΦ j).monotone)).lfp =
        (OrderHom.mk (packedLimit Φ) (monotone_packedLimit fun j ↦ (hΦ j).monotone)).lfp :=
  (packedLimit_eq_self_iff_forall_apply_eq hΦ _).mp
    (OrderHom.mk (packedLimit Φ) (monotone_packedLimit fun j ↦ (hΦ j).monotone)).map_lfp

/-- Common fixed-point universality: when every $\Phi_k$ is inflationary and
$\omega$-Scott-continuous, $L := \sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(\bot)$ is fixed
by every $\Phi_k$. -/
theorem forall_apply_eq_lfp_packedLimit {α : Type u} [CompleteLattice α] {Φ : ℕ → α → α}
    (hΦ_inf : ∀ k : ℕ, IsInflationaryOperator (Φ k))
    (hΦ_cont : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) :
    ∀ k : ℕ, Φ k (⨆ n : ℕ, (packedLimit Φ)^[n] ⊥) = ⨆ n : ℕ, (packedLimit Φ)^[n] ⊥ := by
  rw [← lfp_packedLimit_eq_iSup hΦ_cont]
  exact forall_apply_lfp_packedLimit hΦ_inf

/-- Any common prefixed point above $x$ bounds $\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(x)$
from above. -/
theorem iSup_iterate_packedLimit_le_of_forall_apply_le {α : Type*} [CompleteLattice α]
    {Φ : ℕ → α → α} (hΦ : ∀ k : ℕ, Monotone (Φ k)) {x y : α} (hxy : x ≤ y)
    (hy : ∀ k : ℕ, Φ k y ≤ y) :
    (⨆ n : ℕ, (packedLimit Φ)^[n] x) ≤ y := by
  have hpack : packedLimit Φ y ≤ y :=
    iSup_le fun N ↦ prefixPack_le_of_forall_apply_le hΦ hy N
  refine iSup_le fun n ↦ ?_
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (monotone_packedLimit hΦ ih).trans hpack

/-- Leastness of $\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(\bot)$ among all common prefixed
points of $(\Phi_k)_{k \in \mathbb{N}}$. -/
theorem iSup_iterate_packedLimit_bot_le_of_forall_apply_le {α : Type*} [CompleteLattice α]
    {Φ : ℕ → α → α} (hΦ : ∀ k : ℕ, Monotone (Φ k)) {y : α} (hy : ∀ k : ℕ, Φ k y ≤ y) :
    (⨆ n : ℕ, (packedLimit Φ)^[n] ⊥) ≤ y :=
  iSup_iterate_packedLimit_le_of_forall_apply_le hΦ bot_le hy

/-- For a countable family of inflationary $\omega$-Scott-continuous operators,
$L = \sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(\bot)$ is the least common prefixed point of
all $\Phi_k$. -/
theorem isLeast_commonPrefixedPoints_packedLimit {α : Type u} [CompleteLattice α]
    {Φ : ℕ → α → α} (hΦ_inf : ∀ k : ℕ, IsInflationaryOperator (Φ k))
    (hΦ_cont : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) :
    IsLeast {y : α | ∀ k : ℕ, Φ k y ≤ y} (⨆ n : ℕ, (packedLimit Φ)^[n] ⊥) :=
  ⟨fun k ↦ (forall_apply_eq_lfp_packedLimit hΦ_inf hΦ_cont k).le,
    fun _ hy ↦ iSup_iterate_packedLimit_bot_le_of_forall_apply_le
      (fun k ↦ (hΦ_cont k).monotone) hy⟩

/-- For a countable family of inflationary $\omega$-Scott-continuous operators,
$L = \sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(\bot)$ is the least common fixed point of
all $\Phi_k$. -/
theorem isLeast_commonFixedPoints_packedLimit {α : Type u} [CompleteLattice α]
    {Φ : ℕ → α → α} (hΦ_inf : ∀ k : ℕ, IsInflationaryOperator (Φ k))
    (hΦ_cont : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) :
    IsLeast {y : α | ∀ k : ℕ, Φ k y = y} (⨆ n : ℕ, (packedLimit Φ)^[n] ⊥) :=
  ⟨forall_apply_eq_lfp_packedLimit hΦ_inf hΦ_cont,
    fun _ hy ↦ iSup_iterate_packedLimit_bot_le_of_forall_apply_le
      (fun k ↦ (hΦ_cont k).monotone) fun k ↦ (hy k).le⟩

/-- Relativized common fixed-point property above an arbitrary seed $x \in \alpha$: when every
$\Phi_k$ is inflationary and $\omega$-Scott-continuous,
$\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(x)$ is the least common fixed point of all
$\Phi_k$ above $x$. -/
theorem isLeast_commonFixedPoints_above_packedLimit {α : Type u} [CompleteLattice α]
    {Φ : ℕ → α → α} (hΦ_inf : ∀ k : ℕ, IsInflationaryOperator (Φ k))
    (hΦ_cont : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) (x : α) :
    IsLeast {y : α | x ≤ y ∧ ∀ k : ℕ, Φ k y = y} (⨆ n : ℕ, (packedLimit Φ)^[n] x) := by
  refine ⟨⟨le_iSup (fun n : ℕ ↦ (packedLimit Φ)^[n] x) 0, ?_⟩, ?_⟩
  · rw [← phiOrderLimit_packedLimit_eq_iSup_of hΦ_cont x]
    exact (packedLimit_eq_self_iff_forall_apply_eq hΦ_inf _).mp
      (map_phiOrderLimit (monotone_packedLimit fun k ↦ (hΦ_cont k).monotone)
        (le_packedLimit Φ x))
  · rintro y ⟨hxy, hy⟩
    exact iSup_iterate_packedLimit_le_of_forall_apply_le (fun k ↦ (hΦ_cont k).monotone)
      hxy fun k ↦ (hy k).le

/-- Knaster–Tarski closure fixed point `Order.closureFixedPoint (packedLimit Φ) x` agrees with
the countable Kleene supremum $\sup_{n \in \mathbb{N}} \Phi_{\mathrm{pack}}^n(x)$ under
$\omega$-Scott continuity. -/
theorem closureFixedPoint_packedLimit_eq_iSup_of {α : Type u} [CompleteLattice α]
    {Φ : ℕ → α → α} (hΦ : ∀ k : ℕ, OmegaCompletePartialOrder.ωScottContinuous (Φ k)) (x : α) :
    closureFixedPoint (packedLimit Φ) x = ⨆ n : ℕ, (packedLimit Φ)^[n] x := by
  rw [← phiOrderLimit_eq_closureFixedPoint (ωScottContinuous_packedLimit hΦ).monotone
    (le_packedLimit Φ x), phiOrderLimit_packedLimit_eq_iSup_of hΦ x]

/-- For any countable family of inflationary operators, `Order.closureFixedPoint (packedLimit Φ) x`
is fixed by every member $\Phi_k$ without requiring $\omega$-Scott continuity. -/
theorem forall_apply_eq_closureFixedPoint_packedLimit {α : Type u} [CompleteLattice α]
    {Φ : ℕ → α → α} (hΦ : ∀ k : ℕ, IsInflationaryOperator (Φ k)) (x : α) :
    ∀ k : ℕ, Φ k (closureFixedPoint (packedLimit Φ) x) = closureFixedPoint (packedLimit Φ) x :=
  (packedLimit_eq_self_iff_forall_apply_eq hΦ _).mp
    ((isInflationaryOperator_packedLimit hΦ).closureFixedPoint_fixed x)

end CountableInflationaryPacking

section WitnessAndSharpness

open Order

/-- Countable family of inflationary insertion maps $S \mapsto \{k\} \cup S$ on the infinite
complete lattice `Set ℕ`. -/
def natInsertFamily (k : ℕ) (S : Set ℕ) : Set ℕ := insert k S

/-- Explicit unfolding lemma for `natInsertFamily`. -/
theorem natInsertFamily_def (k : ℕ) (S : Set ℕ) :
    natInsertFamily k S = insert k S := rfl

/-- Each operator `natInsertFamily k` is inflationary on `Set ℕ`. -/
theorem isInflationaryOperator_natInsertFamily (k : ℕ) :
    IsInflationaryOperator (natInsertFamily k) :=
  ⟨fun _ _ hST ↦ Set.insert_subset_insert hST, fun S ↦ Set.subset_insert k S⟩

/-- Each operator `natInsertFamily k` is $\omega$-Scott-continuous on `Set ℕ`. -/
theorem ωScottContinuous_natInsertFamily (k : ℕ) :
    OmegaCompletePartialOrder.ωScottContinuous (natInsertFamily k) := by
  refine OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
    ⟨(isInflationaryOperator_natInsertFamily k).monotone, fun c ↦ ?_⟩
  have hsup : OmegaCompletePartialOrder.ωSup c = ⨆ n : ℕ, c n :=
    (OmegaCompletePartialOrder.ωSup_eq_of_isLUB (c := c) isLUB_iSup).symm
  have hmap :
      OmegaCompletePartialOrder.ωSup
          (c.map ⟨natInsertFamily k, (isInflationaryOperator_natInsertFamily k).monotone⟩) =
        ⨆ n : ℕ, insert k (c n) :=
    (OmegaCompletePartialOrder.ωSup_eq_of_isLUB
      (c := c.map ⟨natInsertFamily k, (isInflationaryOperator_natInsertFamily k).monotone⟩)
      isLUB_iSup).symm
  rw [hsup, hmap]
  ext x
  simp only [natInsertFamily_def, Set.mem_insert_iff, Set.iSup_eq_iUnion, Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨n, Or.inr hn⟩
  · rintro ⟨n, rfl | hn⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨n, hn⟩

/-- Prefix packings of `natInsertFamily` accumulate `{0, ..., N - 1}` into `S`. -/
theorem prefixPack_natInsertFamily (N : ℕ) (S : Set ℕ) :
    prefixPack natInsertFamily N S = S ∪ {k : ℕ | k < N} := by
  induction N with
  | zero => simp [prefixPack_zero]
  | succ N ih =>
    rw [prefixPack_succ, ih, natInsertFamily_def]
    ext k
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
    tauto

/-- On `Set ℕ`, the countable packing limit of `natInsertFamily` reaches `Set.univ` in a single
packing evaluation from any seed `S`. -/
theorem packedLimit_natInsertFamily (S : Set ℕ) :
    packedLimit natInsertFamily S = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun k ↦ ?_
  rw [packedLimit_def]
  have hk : k ∈ prefixPack natInsertFamily (k + 1) S := by
    rw [prefixPack_natInsertFamily]
    exact Or.inr (Nat.lt_succ_self k)
  exact (le_iSup (fun N : ℕ ↦ prefixPack natInsertFamily N S) (k + 1)) hk

/-- For `natInsertFamily`, the Kleene / ordinal packing fixed point
`⨆ n : ℕ, (packedLimit natInsertFamily)^[n] ⊥` equals `Set.univ` and stabilizes at step `1`. -/
theorem iSup_iterate_packedLimit_natInsertFamily :
    (⨆ n : ℕ, (packedLimit natInsertFamily)^[n] (⊥ : Set ℕ)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun k ↦ ?_
  have hk : k ∈ (packedLimit natInsertFamily)^[1] (⊥ : Set ℕ) := by
    simp [packedLimit_natInsertFamily]
  exact (le_iSup (fun n : ℕ ↦ (packedLimit natInsertFamily)^[n] (⊥ : Set ℕ)) 1) hk

/-- The terminal stabilization stage for `packedLimit natInsertFamily` from `⊥` is `1`. -/
theorem phiOrderStage_packedLimit_natInsertFamily :
    phiOrderStage (packedLimit natInsertFamily) (⊥ : Set ℕ) = 1 := by
  have h1 : ordinalOrderIter (packedLimit natInsertFamily) (⊥ : Set ℕ) 1 =
      ordinalOrderIter (packedLimit natInsertFamily) (⊥ : Set ℕ) (1 + 1) := by
    rw [ordinalOrderIter_add_one, ← zero_add (1 : Ordinal), ordinalOrderIter_add_one,
      ordinalOrderIter_zero, packedLimit_natInsertFamily, packedLimit_natInsertFamily]
  have hle1 : phiOrderStage (packedLimit natInsertFamily) (⊥ : Set ℕ) ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) h1
  have hge1 : 1 ≤ phiOrderStage (packedLimit natInsertFamily) (⊥ : Set ℕ) := by
    refine le_csInf ⟨1, h1⟩ fun β hβ ↦ ?_
    change ordinalOrderIter (packedLimit natInsertFamily) (⊥ : Set ℕ) β =
      ordinalOrderIter (packedLimit natInsertFamily) (⊥ : Set ℕ) (β + 1) at hβ
    by_contra! hlt
    have hle0 : β ≤ 0 := Order.lt_add_one_iff.mp (by simpa only [zero_add] using hlt)
    have h0 : β = 0 := nonpos_iff_eq_zero.mp hle0
    rw [h0, zero_add, ordinalOrderIter_zero, ← zero_add (1 : Ordinal), ordinalOrderIter_add_one,
      ordinalOrderIter_zero, packedLimit_natInsertFamily] at hβ
    have hmem : (0 : ℕ) ∈ (⊥ : Set ℕ) := hβ ▸ Set.mem_univ 0
    exact hmem
  exact le_antisymm hle1 hge1

/-- Every `natInsertFamily k` fixes the terminal packed state `Set.univ`. -/
theorem forall_apply_natInsertFamily_univ :
    ∀ k : ℕ, natInsertFamily k Set.univ = Set.univ := by
  have h := forall_apply_eq_lfp_packedLimit isInflationaryOperator_natInsertFamily
    ωScottContinuous_natInsertFamily
  simpa only [iSup_iterate_packedLimit_natInsertFamily] using h

/-- Non-inflationary countable family of constant maps on `Set ℕ` oscillating between `Set.univ`
and `∅`. Every map is $\omega$-Scott-continuous (hence monotone with a least fixed point), yet
neither monotonicity of prefixes nor common fixed-point closure holds. -/
def alternatingConstSet (k : ℕ) (_ : Set ℕ) : Set ℕ :=
  if k % 2 = 0 then Set.univ else ∅

/-- Explicit unfolding lemma for `alternatingConstSet`. -/
theorem alternatingConstSet_def (k : ℕ) (S : Set ℕ) :
    alternatingConstSet k S = if k % 2 = 0 then Set.univ else ∅ := rfl

/-- Each operator `alternatingConstSet k` is $\omega$-Scott-continuous (and hence monotone). -/
theorem ωScottContinuous_alternatingConstSet (k : ℕ) :
    OmegaCompletePartialOrder.ωScottContinuous (alternatingConstSet k) := by
  change OmegaCompletePartialOrder.ωScottContinuous
    (Function.const (Set ℕ) (if k % 2 = 0 then Set.univ else ∅))
  exact OmegaCompletePartialOrder.ωScottContinuous.const

/-- Odd prefix compositions of `alternatingConstSet` evaluate to `Set.univ`. -/
theorem prefixPack_alternatingConstSet_odd (m : ℕ) (S : Set ℕ) :
    prefixPack alternatingConstSet (2 * m + 1) S = Set.univ := by
  have hmod : (2 * m) % 2 = 0 := by omega
  simp [prefixPack_succ, alternatingConstSet_def, hmod]

/-- Even positive prefix compositions of `alternatingConstSet` evaluate to `∅`. -/
theorem prefixPack_alternatingConstSet_even_succ (m : ℕ) (S : Set ℕ) :
    prefixPack alternatingConstSet (2 * m + 2) S = ∅ := by
  simp [prefixPack_succ, alternatingConstSet_def]

/-- Without inflationarity, the sequence of prefix compositions `n ↦ prefixPack Φ n S` need not be
monotone (and does not converge in order or discrete topology). -/
theorem not_monotone_prefixPack_alternatingConstSet (S : Set ℕ) :
    ¬ Monotone (fun n : ℕ ↦ prefixPack alternatingConstSet n S) := by
  intro hmono
  have hle : prefixPack alternatingConstSet 1 S ≤ prefixPack alternatingConstSet 2 S :=
    hmono (by omega)
  have h1 : prefixPack alternatingConstSet 1 S = Set.univ :=
    prefixPack_alternatingConstSet_odd 0 S
  have h2 : prefixPack alternatingConstSet 2 S = ∅ :=
    prefixPack_alternatingConstSet_even_succ 0 S
  rw [h1, h2] at hle
  exact hle (Set.mem_univ 0)

/-- Without inflationarity, `packedLimit Φ ⊥` can fail to be fixed by members of the family
`(Φ k)`. -/
theorem packedLimit_alternatingConstSet_not_fixed :
    packedLimit alternatingConstSet (⊥ : Set ℕ) = Set.univ ∧
      alternatingConstSet 1 (packedLimit alternatingConstSet (⊥ : Set ℕ)) ≠
        packedLimit alternatingConstSet (⊥ : Set ℕ) := by
  have hlim : packedLimit alternatingConstSet (⊥ : Set ℕ) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun k ↦ ?_
    have hk : k ∈ prefixPack alternatingConstSet 1 (⊥ : Set ℕ) := by
      rw [prefixPack_alternatingConstSet_odd 0]
      exact Set.mem_univ k
    exact (le_iSup (fun N : ℕ ↦ prefixPack alternatingConstSet N (⊥ : Set ℕ)) 1) hk
  refine ⟨hlim, ?_⟩
  rw [hlim, alternatingConstSet_def]
  simpa using Set.empty_ne_univ (α := ℕ)

end WitnessAndSharpness

end Papers.arxiv_2508_10650
