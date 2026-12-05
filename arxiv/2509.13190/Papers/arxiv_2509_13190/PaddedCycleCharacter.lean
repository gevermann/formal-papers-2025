module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Roichman, "A note on polynomials for
   character degrees", arXiv:2509.13190 (v1), https://arxiv.org/abs/2509.13190. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2509_13190.Defs
public import Papers.arxiv_2509_13190.InducedCharacter

import Mathlib.Tactic.Ring
import Papers.arxiv_2509_13190.SymmetricIdentity
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Polynomiality of Character Values on Ones-Padded Cycle-Type Partitions

This module formalizes Yuval Roichman's proof that for fixed partitions $\lambda \vdash k$ and
$\nu \vdash m$, the symmetric group character value $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$
is a polynomial in $n$ for all $n \ge \lambda_1$ with $m \le n + k$.

## Main declarations

* `Papers.«arxiv-2509.13190».notMem_one_and_parts_le_iff_forall_two_le`,
  `Papers.«arxiv-2509.13190».notMem_one_and_parts_le_iff_Icc`,
  `Papers.«arxiv-2509.13190».paddedCycleSubpartitionEquiv`,
  `Papers.«arxiv-2509.13190».prod_choose_paddedCyclePartition_eq`: ones-free sub-partitions and
  binomial product factorization.
* `Papers.«arxiv-2509.13190».spechtCharValue_prependPart_paddedCyclePartition_eq_sum_outerIndProd`,
  `Papers.«arxiv-2509.13190».spechtCharValue_prependPart_paddedCyclePartition_eq_repaired_sum`,
  `Papers.«arxiv-2509.13190».spechtCharValue_prependPart_paddedCyclePartition_eq_range_sum`:
  outer-induced and binomial character expansions of $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$.
* `Papers.«arxiv-2509.13190».paddedCycleCharPoly`,
  `Papers.«arxiv-2509.13190».eval_paddedCycleCharPoly`,
  `Papers.«arxiv-2509.13190».exists_poly_spechtCharValue_paddedCyclePartition`: explicit polynomial
  in $\mathbb{Q}[X]$ interpolating $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$.
* `Papers.«arxiv-2509.13190».unadjustedPaddedCycleSum`,
  `Papers.«arxiv-2509.13190».paddedCycle_unadjusted_bound_counterexample`,
  `Papers.«arxiv-2509.13190».paddedCycleCharPoly_ones_two_indiscrete_two`,
  `Papers.«arxiv-2509.13190».spechtCharValue_prependPart_ones_two_indiscrete_two`: comparison with
  the unadjusted $b_1$ bound and concrete witnesses.

## Source correspondence

* `Note_on_Rasala_polynomials_250915.tex`, lines 401--459
  (`arXiv:2509.13190v1`).

## Formalization notes

In the second displayed equality of the proof of the unlabelled Proposition on lines 437--444
(`arXiv:2509.13190v1`), the upper summation bound for $b_1$ is written $\min\{k - j, n + k - m\}$
rather than $\min\{k - j, n + k - m + a_1\}$ (where $a_1$ is the multiplicity of $1$ in
$\nu \vdash m$). Because the multiplicity of $1$ in $(\nu, 1^{n + k - m})$ is $n + k - m + a_1$,
summands with $n + k - m < b_1 \le \min\{k - j, n + k - m + a_1\}$ can be nonzero when $a_1 > 0$
(as witnessed at $\lambda = (2, 1) \vdash 3$, $\nu = (1^5) \vdash 5$, $n = 3$, where the
unadjusted sum gives $6$ while $\chi^{(3, 2, 1)}_{(1^6)} = 16$). Replacing the bound by
$\min\{k - j, n + k - m + a_1\}$ (or equivalently $k - j$, since
$\binom{n + k - m + a_1}{b_1} = 0$ for $b_1 > n + k - m + a_1$) repairs the intermediate step, and
the Proposition statement itself holds unchanged for all $\lambda \vdash k$, $\nu \vdash m$, and
$n \ge \lambda_1$ with $m \le n + k$.
-/

public section

namespace Papers.arxiv_2509_13190

open Nat.Partition (indiscrete)
open Polynomial (C X)
open TauCeti (ClassFunction partMultiplicity partitionEquivConjClasses spechtChar spechtCharValue
  spechtModule)
open TauCeti.Nat.Partition (ones singletonSecondRow)
open YoungDiagram (ofPartition skewSpechtChar skewSpechtCharValue skewSpechtClassFunction)

/-! ### Ones-free sub-partitions and padded-cycle sub-partition decomposition -/

/-- Ones-free $\gamma \vdash s$ satisfies $\gamma.\mathrm{parts} \le \nu.\mathrm{parts}$ iff its
part multiplicities are bounded by those of $\nu$ for all $i \ge 2$. -/
theorem notMem_one_and_parts_le_iff_forall_two_le {m s : ℕ} (ν : m.Partition) (γ : s.Partition) :
    (1 ∉ γ.parts ∧ γ.parts ≤ ν.parts) ↔
      1 ∉ γ.parts ∧ ∀ i, 2 ≤ i → partMultiplicity γ i ≤ partMultiplicity ν i := by
  rw [parts_le_iff_forall_partMultiplicity_le]
  refine ⟨fun h ↦ ⟨h.1, fun i _ ↦ h.2 i⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ ?_⟩⟩
  rcases i with _ | _ | i; · simp
  · rw [TauCeti.partMultiplicity_eq_count, Multiset.count_eq_zero.mpr h1]; exact Nat.zero_le _
  · exact h2 (i + 2) (by omega)

/-- Ones-free $\gamma \vdash s$ satisfies $\gamma.\mathrm{parts} \le \nu.\mathrm{parts}$ for
$\nu \vdash m$ iff all parts lie in $[2, m]$ and multiplicities on $[2, m]$ are bounded by $\nu$. -/
theorem notMem_one_and_parts_le_iff_Icc {m s : ℕ} (ν : m.Partition) (γ : s.Partition) :
    (1 ∉ γ.parts ∧ γ.parts ≤ ν.parts) ↔ (∀ x ∈ γ.parts, x ∈ Finset.Icc 2 m) ∧
      ∀ i ∈ Finset.Icc 2 m, partMultiplicity γ i ≤ partMultiplicity ν i := by
  refine ⟨fun ⟨h1, hle⟩ ↦ ⟨fun x hx ↦ ?_, fun i _ ↦
      (parts_le_iff_forall_partMultiplicity_le ν γ).mp hle i⟩, fun ⟨hmem, hle⟩ ↦ ?_⟩
  · have := γ.parts_pos hx; have : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
    exact Finset.mem_Icc.mpr ⟨by omega, ν.le_of_mem_parts (Multiset.mem_of_le hle hx)⟩
  · refine ⟨fun h1 ↦ by have := Finset.mem_Icc.mp (hmem 1 h1); omega,
      (parts_le_iff_forall_partMultiplicity_le ν γ).mpr fun i ↦ ?_⟩
    by_cases hi : i ∈ Finset.Icc 2 m; · exact hle i hi
    rw [TauCeti.partMultiplicity_eq_count, Multiset.count_eq_zero.mpr fun him ↦ hi (hmem i him)]
    exact Nat.zero_le _

/-- When $s \le m$, ones-free containment $\gamma.\mathrm{parts} \le \nu.\mathrm{parts}$ reduces to
$1 \notin \gamma.\mathrm{parts}$ and multiplicity dominance on $[2, m]$. -/
theorem notMem_one_and_parts_le_iff_forall_Icc_of_le {m s : ℕ} (ν : m.Partition)
    (γ : s.Partition) (hs : s ≤ m) : (1 ∉ γ.parts ∧ γ.parts ≤ ν.parts) ↔
      1 ∉ γ.parts ∧ ∀ i ∈ Finset.Icc 2 m, partMultiplicity γ i ≤ partMultiplicity ν i := by
  rw [notMem_one_and_parts_le_iff_Icc]
  refine ⟨fun ⟨hmem, hle⟩ ↦ ⟨fun h1 ↦ by have := Finset.mem_Icc.mp (hmem 1 h1); omega, hle⟩,
    fun ⟨h1, hle⟩ ↦ ⟨fun x hx ↦ ?_, hle⟩⟩
  have := γ.parts_pos hx; have : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
  exact Finset.mem_Icc.mpr ⟨by omega, (γ.le_of_mem_parts hx).trans hs⟩

private lemma ones_parts_le_self {M : ℕ} (β : M.Partition) :
    (ones (partMultiplicity β 1)).parts ≤ β.parts := by
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.le_iff_count]; intro a
  rw [Multiset.count_replicate]; split_ifs with ha; · subst ha; simp
  exact Nat.zero_le _

/-- Bijection decomposing sub-partitions $\beta \vdash M$ of $(\nu, 1^{N - m}) \vdash N$ into
$b_1 = \mathrm{mult}_1(\beta) \le \min\{M, N - m + a_1\}$ and a ones-free sub-partition $\gamma$. -/
def paddedCycleSubpartitionEquiv {m : ℕ} (ν : m.Partition) (N : ℕ) (hN : m ≤ N) (M : ℕ) :
    {β : M.Partition // β.parts ≤ (paddedCyclePartition ν N hN).parts} ≃
      Σ b₁ : {b₁ : ℕ // b₁ ≤ min M (N - m + partMultiplicity ν 1)},
        {γ : (M - b₁.1).Partition // 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts} where
  toFun β := ⟨⟨partMultiplicity β.1 1, le_min (le_of_parts_le (ones_parts_le_self β.1)) <| by
      have h1 := (parts_le_iff_forall_partMultiplicity_le _ _).mp β.2 1
      rw [partMultiplicity_paddedCyclePartition_one] at h1; omega⟩,
    ⟨subPartition β.1 (ones (partMultiplicity β.1 1)) (ones_parts_le_self β.1), by
      rw [parts_subPartition, TauCeti.Nat.Partition.ones_parts, ← Multiset.count_eq_zero,
        Multiset.count_sub, Multiset.count_replicate_self, ← TauCeti.partMultiplicity_eq_count,
        Nat.sub_self], by
      rw [parts_le_iff_forall_partMultiplicity_le]; intro i; rw [partMultiplicity_subPartition]
      by_cases hi1 : i = 1; · subst hi1; simp [TauCeti.Nat.Partition.ones_parts]
      have h0 : partMultiplicity (ones (partMultiplicity β.1 1)) i = 0 := by
        simp [TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate, Ne.symm hi1]
      rw [h0, Nat.sub_zero, ← partMultiplicity_paddedCyclePartition_of_ne ν N hN hi1]
      exact (parts_le_iff_forall_partMultiplicity_le _ _).mp β.2 i⟩⟩
  invFun x := ⟨Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel (le_min_iff.mp x.1.2).1))
      (appendOnesPartition x.2.1 x.1.1), by
    rw [TauCeti.parts_equivCast (Nat.sub_add_cancel (le_min_iff.mp x.1.2).1),
      parts_le_iff_forall_partMultiplicity_le]; intro i
    by_cases hi1 : i = 1
    · subst hi1; rw [partMultiplicity_appendOnesPartition_one,
        partMultiplicity_paddedCyclePartition_one, TauCeti.partMultiplicity_eq_count x.2.1,
        Multiset.count_eq_zero.mpr x.2.2.1]; have := (le_min_iff.mp x.1.2).2; omega
    · rw [partMultiplicity_appendOnesPartition_of_ne _ _ hi1,
        partMultiplicity_paddedCyclePartition_of_ne _ _ _ hi1]
      exact (parts_le_iff_forall_partMultiplicity_le _ _).mp x.2.2.2 i⟩
  left_inv β := Subtype.ext <| Nat.Partition.ext <| by
    rw [TauCeti.parts_equivCast (Nat.sub_add_cancel (le_of_parts_le (ones_parts_le_self β.1))),
      parts_appendOnesPartition, parts_subPartition, TauCeti.Nat.Partition.ones_parts,
      tsub_add_cancel_of_le]
    simpa [TauCeti.Nat.Partition.ones_parts] using ones_parts_le_self β.1
  right_inv := fun ⟨⟨b₁, hb₁⟩, ⟨γ, hγ⟩⟩ ↦ by
    have hEq := Nat.sub_add_cancel (le_min_iff.mp hb₁).1
    have hb : partMultiplicity (Equiv.cast (congrArg Nat.Partition hEq)
        (appendOnesPartition γ b₁)) 1 = b₁ := by
      rw [TauCeti.partMultiplicity_eq_count, TauCeti.parts_equivCast hEq,
        ← TauCeti.partMultiplicity_eq_count, partMultiplicity_appendOnesPartition_one,
        TauCeti.partMultiplicity_eq_count, Multiset.count_eq_zero.mpr hγ.1, zero_add]
    dsimp only; generalize_proofs hp1 hp2 hp3 pf; revert hp2 hp3 pf; rw [hb]; intro hp2 hp3 pf
    congr 1; refine Subtype.ext (Nat.Partition.ext ?_)
    rw [parts_subPartition, Subsingleton.elim hp1 (congrArg Nat.Partition hEq),
      TauCeti.parts_equivCast hEq, parts_appendOnesPartition, TauCeti.Nat.Partition.ones_parts,
      add_tsub_cancel_right]

/-- `paddedCycleSubpartitionEquiv` records the multiplicity of `1` in `β` as its first component. -/
@[simp, grind =] theorem fst_paddedCycleSubpartitionEquiv {m : ℕ} (ν : m.Partition) (N : ℕ)
    (hN : m ≤ N) (M : ℕ) (β : {β : M.Partition // β.parts ≤ (paddedCyclePartition ν N hN).parts}) :
    (paddedCycleSubpartitionEquiv ν N hN M β).1.1 = partMultiplicity β.1 1 := by rfl

/-- The second component of `paddedCycleSubpartitionEquiv` removes all singleton parts from `β`. -/
@[simp, grind =] theorem parts_snd_paddedCycleSubpartitionEquiv {m : ℕ} (ν : m.Partition) (N : ℕ)
    (hN : m ≤ N) (M : ℕ) (β : {β : M.Partition // β.parts ≤ (paddedCyclePartition ν N hN).parts}) :
    (paddedCycleSubpartitionEquiv ν N hN M β).2.1.parts =
      β.1.parts - Multiset.replicate (partMultiplicity β.1 1) 1 := by
  change (subPartition β.1 _ _).parts = _; rw [parts_subPartition, TauCeti.Nat.Partition.ones_parts]

/-- The inverse of `paddedCycleSubpartitionEquiv` appends `b₁` singleton parts to `γ`. -/
@[simp, grind =] theorem parts_paddedCycleSubpartitionEquiv_symm {m : ℕ} (ν : m.Partition) (N : ℕ)
    (hN : m ≤ N) (M : ℕ) (x : Σ b₁ : {b₁ : ℕ // b₁ ≤ min M (N - m + partMultiplicity ν 1)},
      {γ : (M - b₁.1).Partition // 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts}) :
    ((paddedCycleSubpartitionEquiv ν N hN M).symm x).1.parts =
      x.2.1.parts + Multiset.replicate x.1.1 1 := by
  have hEq := Nat.sub_add_cancel (le_min_iff.mp x.1.2).1
  exact (TauCeti.parts_equivCast hEq (appendOnesPartition x.2.1 x.1.1)).trans
    (parts_appendOnesPartition x.2.1 x.1.1)

/-- Centralizer binomial product factorization $\binom{N - m + a_1}{b_1} \prod_{i = 2}^m
\binom{a_i}{b_i}$ under $\beta = (\gamma, 1^{b_1}) \subseteq (\nu, 1^{N - m})$. -/
theorem prod_choose_paddedCyclePartition_eq {m N M b₁ : ℕ} (ν : m.Partition) (hN : m ≤ N)
    (hb₁ : b₁ ≤ M) (γ : (M - b₁).Partition) (hγ1 : 1 ∉ γ.parts) (hγle : γ.parts ≤ ν.parts)
    (β : M.Partition) (hβ : β.parts = (appendOnesPartition γ b₁).parts)
    (hβle : β.parts ≤ (paddedCyclePartition ν N hN).parts) :
    (∏ i ∈ Finset.Icc 1 N,
        (partMultiplicity (paddedCyclePartition ν N hN) i).choose (partMultiplicity β i)) =
      (N - m + partMultiplicity ν 1).choose b₁ *
        ∏ i ∈ Finset.Icc 2 m, (partMultiplicity ν i).choose (partMultiplicity γ i) := by
  rcases Nat.eq_zero_or_pos N with rfl | _
  · obtain rfl : m = 0 := Nat.le_zero.mp hN
    have : M = 0 := Nat.le_zero.mp (le_of_parts_le hβle); obtain rfl : b₁ = 0 := by omega
    simp
  · rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) by ext; simp [Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp), partMultiplicity_paddedCyclePartition_one,
      add_comm (partMultiplicity ν 1) (N - m), TauCeti.partMultiplicity_eq_count β, hβ,
      ← TauCeti.partMultiplicity_eq_count, partMultiplicity_appendOnesPartition_one,
      TauCeti.partMultiplicity_eq_count γ, Multiset.count_eq_zero.mpr hγ1, zero_add]
    congr 1; rw [← Finset.prod_subset (Finset.Icc_subset_Icc_right hN)]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_; have hi2 := (Finset.mem_Icc.mp hi).1
      rw [partMultiplicity_paddedCyclePartition_of_two_le ν N hN hi2,
        TauCeti.partMultiplicity_eq_count β, hβ, ← TauCeti.partMultiplicity_eq_count,
        partMultiplicity_appendOnesPartition_of_two_le γ b₁ hi2]
    · intro i hiN him; have hi2 := (Finset.mem_Icc.mp hiN).1
      have hνi : partMultiplicity ν i = 0 :=
        partMultiplicity_eq_zero_of_gt ν (by rw [Finset.mem_Icc] at him; omega)
      have hγi := Nat.le_zero.mp (hνi ▸ (parts_le_iff_forall_partMultiplicity_le ν γ).mp hγle i)
      rw [partMultiplicity_paddedCyclePartition_of_two_le ν N hN hi2, hνi,
        TauCeti.partMultiplicity_eq_count β, hβ, ← TauCeti.partMultiplicity_eq_count,
        partMultiplicity_appendOnesPartition_of_two_le γ b₁ hi2, hγi]; rfl

/-! ### Induced character and binomial expansions on $(\nu, 1^{n + k - m})$ -/

private lemma exists_perm_partition_parts_eq {N : ℕ} (α : N.Partition) :
    ∃ π : Equiv.Perm (Fin N), π.partition.parts = α.parts :=
  let ⟨π, hπ⟩ := TauCeti.exists_perm_partition_eq (α := Fin N)
    (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin N).symm) α)
  ⟨π, by rw [hπ, TauCeti.parts_equivCast (Fintype.card_fin N).symm]⟩
private lemma mk_eq_partitionEquivConjClasses_of_parts_eq {N : ℕ} {π : Equiv.Perm (Fin N)}
    {α : N.Partition} (hπ : π.partition.parts = α.parts) :
    ConjClasses.mk π = partitionEquivConjClasses N α :=
  (partitionEquivConjClasses N).symm.injective <| (Equiv.symm_apply_apply _ _).symm ▸
    Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk N π).trans hπ)

/-- Outer-induced character decomposition of $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$ over
$0 \le j \le \ell(\lambda)$. -/
theorem spechtCharValue_prependPart_paddedCyclePartition_eq_sum_outerIndProd {k m : ℕ}
    (lam : k.Partition) (ν : m.Partition) (n : ℕ)
    (hn : (ofPartition lam).rowLen 0 ≤ n) (hmn : m ≤ n + k) :
    spechtCharValue (prependPart n lam hn) (paddedCyclePartition ν (n + k) hmn) =
      ∑ j ∈ (Finset.range (lam.parts.card + 1)).attach, (-1 : ℤ) ^ j.1 * evalCyclePartition
        (ClassFunction.outerIndProd
          (skewSpechtClassFunction ℤ (ofPartition (ones j.1)) (ofPartition lam))
          (ClassFunction.map (Int.castRingHom ℤ)
            (FDRep.intClassFunction (spechtModule (R := ℚ) (indiscrete (n + j.1))))))
        (Equiv.cast (congrArg Nat.Partition (by
          have := le_of_le_parts_card lam (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
          simp; omega)) (paddedCyclePartition ν (n + k) hmn)) := by
  obtain ⟨π, hπ⟩ := exists_perm_partition_parts_eq (paddedCyclePartition ν (n + k) hmn)
  rw [TauCeti.spechtCharValue_eq_spechtChar _ _ (mk_eq_partitionEquivConjClasses_of_parts_eq hπ),
    spechtChar_prependPart_eq_sum_swap lam n hn π]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ j.1 * ·) ?_
  have hdeg : n + k = ((ofPartition lam).card - (ofPartition (ones j.1)).card) + (n + j.1) := by
    have := le_of_le_parts_card lam (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)); simp; omega
  exact (evalCyclePartition_eq_apply _ <| by
    rw [Equiv.Perm.parts_partition_permCongr, hπ, TauCeti.parts_equivCast hdeg]).symm

private lemma sum_ite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (f : α → M) : (∑ x : α, if p x then f x else 0) = ∑ x : {x // p x}, f x.1 :=
  (Finset.sum_filter p f).symm.trans (Finset.sum_subtype _ (fun _ ↦ by simp) f)
private lemma sum_subtype_eq_sum_dite {α M : Type*} [Fintype α] [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (g : ∀ x, p x → M) :
    (∑ x : {x // p x}, g x.1 x.2) = ∑ x : α, if hx : p x then g x hx else 0 := by
  let f (x : α) : M := if hx : p x then g x hx else 0
  simp_rw [show ∀ x : {x // p x}, g x.1 x.2 = f x.1 from fun x ↦ (dite_eq_left x.2).symm]
  exact (sum_ite_eq_sum_subtype p f).symm.trans
    (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : p x <;> simp [f, hx])
private lemma sum_fin_eq_sum_range_dite {B : ℕ} {M : Type*} [AddCommMonoid M]
    (g : ∀ b₁, b₁ ≤ B → M) : (∑ i : Fin (B + 1), g i.1 (Nat.lt_succ_iff.mp i.2)) =
      ∑ b₁ ∈ Finset.range (B + 1), if hb : b₁ ≤ B then g b₁ hb else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun b₁ ↦ if hb : b₁ ≤ B then g b₁ hb else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ (dite_eq_left (Nat.lt_succ_iff.mp i.2)).symm

/-- Binomial-expanded character formula for $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$ with the
repaired upper bound $\min\{k - j, n + k - m + a_1\}$ on $b_1$, summing over ones-free partitions
$\gamma \vdash k - j - b_1$ with $\gamma.\mathrm{parts} \le \nu.\mathrm{parts}$ (equivalently
$(2^{b_2}, \dots, m^{b_m}) \vdash k - j - b_1$ with $b_i \le a_i$ by
`notMem_one_and_parts_le_iff_Icc`). -/
theorem spechtCharValue_prependPart_paddedCyclePartition_eq_repaired_sum {k m : ℕ}
    (lam : k.Partition) (ν : m.Partition) (n : ℕ)
    (hn : (ofPartition lam).rowLen 0 ≤ n) (hmn : m ≤ n + k) :
    spechtCharValue (prependPart n lam hn) (paddedCyclePartition ν (n + k) hmn) =
      ∑ j ∈ Finset.range (lam.parts.card + 1), (-1 : ℤ) ^ j *
        ∑ b₁ ∈ Finset.range (min (k - j) (n + k - m + partMultiplicity ν 1) + 1),
          ((n + k - m + partMultiplicity ν 1).choose b₁ : ℤ) *
            ∑ γ : (k - j - b₁).Partition, if hb : b₁ ≤ k - j ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then
              (∏ i ∈ Finset.Icc 2 m, ((partMultiplicity ν i).choose (partMultiplicity γ i) : ℤ)) *
                skewSpechtCharValue (ofPartition (ones j)) (ofPartition lam) (Equiv.cast
                  (congrArg Nat.Partition (by simp [Nat.sub_add_cancel hb.1]))
                  (appendOnesPartition γ b₁)) else 0 := by
  classical
  rw [spechtCharValue_prependPart_paddedCyclePartition_eq_sum_outerIndProd lam ν n hn hmn,
    ← Finset.sum_attach (Finset.range (lam.parts.card + 1))]
  refine Finset.sum_congr rfl fun ⟨j, hj_mem⟩ _ ↦ congrArg ((-1 : ℤ) ^ j * ·) ?_
  dsimp only; set inner := ofPartition (ones j); set outer := ofPartition lam
  set α₀ := paddedCyclePartition ν (n + k) hmn
  have hM : outer.card - inner.card = k - j := by simp [outer, inner]
  have hdeg : n + k = (outer.card - inner.card) + (n + j) := by
    have := le_of_le_parts_card lam (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)); omega
  have hcast_parts := TauCeti.parts_equivCast hdeg α₀; rw [evalCyclePartition_outerIndProd]
  trans ∑ β : (k - j).Partition, if β.parts ≤ α₀.parts then
    (∏ i ∈ Finset.Icc 1 (n + k), ((partMultiplicity α₀ i).choose (partMultiplicity β i) : ℤ)) *
      skewSpechtCharValue inner outer (Equiv.cast (congrArg Nat.Partition hM.symm) β) else 0
  · refine Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition hM)) _ _ fun β ↦ ?_
    have hβparts := TauCeti.parts_equivCast hM β
    by_cases h : β.parts ≤ (Equiv.cast (congrArg Nat.Partition hdeg) α₀).parts
    · rw [dite_eq_left h, ite_eq_left (by rwa [hβparts, ← hcast_parts]),
        evalCyclePartition_skewSpechtClassFunction_int, evalCyclePartition_indiscrete_int,
        mul_one, congrArg (Finset.Icc 1) hdeg.symm]; congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [TauCeti.partMultiplicity_eq_count, hcast_parts, ← TauCeti.partMultiplicity_eq_count,
          TauCeti.partMultiplicity_eq_count (Equiv.cast _ β), hβparts,
          ← TauCeti.partMultiplicity_eq_count]
      · congr 1; apply Nat.Partition.ext; rw [TauCeti.parts_equivCast hM.symm, hβparts]
    · rw [dite_eq_right h, ite_eq_right (by rwa [hβparts, ← hcast_parts])]
  · set B := min (k - j) (n + k - m + partMultiplicity ν 1)
    let eB : Fin (B + 1) ≃ {b₁ : ℕ // b₁ ≤ B} := ⟨fun i ↦ ⟨i.1, Nat.lt_succ_iff.mp i.2⟩,
      fun b ↦ ⟨b.1, Nat.lt_succ_iff.mpr b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eSym := (paddedCycleSubpartitionEquiv ν (n + k) hmn (k - j)).symm
    let term (b₁ : ℕ) (hb₁ : b₁ ≤ B)
        (γ : {γ : (k - j - b₁).Partition // 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts}) : ℤ :=
      (∏ r ∈ Finset.Icc 1 (n + k),
        ((partMultiplicity α₀ r).choose (partMultiplicity (eSym ⟨⟨b₁, hb₁⟩, γ⟩).1 r) : ℤ)) *
        skewSpechtCharValue inner outer
          (Equiv.cast (congrArg Nat.Partition hM.symm) (eSym ⟨⟨b₁, hb₁⟩, γ⟩).1)
    rw [sum_ite_eq_sum_subtype (fun β : (k - j).Partition ↦ β.parts ≤ α₀.parts),
      ← Fintype.sum_equiv ((Equiv.sigmaCongrLeft eB).trans eSym) _ _ (fun _ ↦ rfl),
      Fintype.sum_sigma]
    change (∑ i : Fin (B + 1), ∑ γ, term i.1 (Nat.lt_succ_iff.mp i.2) γ) = _
    rw [sum_fin_eq_sum_range_dite (fun b₁ hb₁B ↦ ∑ γ, term b₁ hb₁B γ)]
    refine Finset.sum_congr rfl fun b₁ hb₁_mem ↦ ?_
    have hb₁B : b₁ ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁_mem)
    have hb₁_le : b₁ ≤ k - j := (le_min_iff.mp hb₁B).1
    rw [dite_eq_left hb₁B, Finset.mul_sum,
      sum_subtype_eq_sum_dite (fun γ : (k - j - b₁).Partition ↦ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts)
        (fun γ hγ ↦ term b₁ hb₁B ⟨γ, hγ⟩)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγ : 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts
    · have hb : b₁ ≤ k - j ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts := ⟨hb₁_le, hγ⟩
      rw [dite_eq_left hγ, dite_eq_left hb]; set βsym := eSym ⟨⟨b₁, hb₁B⟩, ⟨γ, hγ⟩⟩
      have hβp := (parts_paddedCycleSubpartitionEquiv_symm ν (n + k) hmn (k - j)
        ⟨⟨b₁, hb₁B⟩, ⟨γ, hγ⟩⟩).trans (parts_appendOnesPartition γ b₁).symm
      have hprod : (∏ r ∈ Finset.Icc 1 (n + k),
            ((partMultiplicity α₀ r).choose (partMultiplicity βsym.1 r) : ℤ)) =
          ((n + k - m + partMultiplicity ν 1).choose b₁ : ℤ) *
            ∏ i ∈ Finset.Icc 2 m, ((partMultiplicity ν i).choose (partMultiplicity γ i) : ℤ) := by
        exact_mod_cast prod_choose_paddedCyclePartition_eq ν hmn hb₁_le γ hγ.1 hγ.2
          βsym.1 hβp βsym.2
      dsimp only [term]; rw [hprod, mul_assoc]; congr 2
      exact congrArg (skewSpechtCharValue inner outer) <| Nat.Partition.ext <| by
        rw [TauCeti.parts_equivCast hM.symm, hβp,
          TauCeti.parts_equivCast (by rw [hM, Nat.sub_add_cancel hb.1])]
    · rw [dite_eq_right hγ, dite_eq_right fun h ↦ hγ h.2, mul_zero]

/-- Binomial-expanded character formula for $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$ with the
$n$-independent summation range $0 \le b_1 \le k - j$. -/
theorem spechtCharValue_prependPart_paddedCyclePartition_eq_range_sum {k m : ℕ}
    (lam : k.Partition) (ν : m.Partition) (n : ℕ)
    (hn : (ofPartition lam).rowLen 0 ≤ n) (hmn : m ≤ n + k) :
    spechtCharValue (prependPart n lam hn) (paddedCyclePartition ν (n + k) hmn) =
      ∑ j ∈ Finset.range (lam.parts.card + 1), (-1 : ℤ) ^ j * ∑ b₁ ∈ Finset.range (k - j + 1),
        ((n + k - m + partMultiplicity ν 1).choose b₁ : ℤ) *
          ∑ γ : (k - j - b₁).Partition, if hb : b₁ ≤ k - j ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then
            (∏ i ∈ Finset.Icc 2 m, ((partMultiplicity ν i).choose (partMultiplicity γ i) : ℤ)) *
              skewSpechtCharValue (ofPartition (ones j)) (ofPartition lam) (Equiv.cast
                (congrArg Nat.Partition (by simp [Nat.sub_add_cancel hb.1]))
                (appendOnesPartition γ b₁)) else 0 := by
  rw [spechtCharValue_prependPart_paddedCyclePartition_eq_repaired_sum lam ν n hn hmn]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ j * ·) ?_
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) ?_
  intro b₁ hb₁ h; rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff, not_and] at h
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge
    (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁)))), Nat.cast_zero, zero_mul]

/-! ### Explicit polynomial `paddedCycleCharPoly` and polynomiality in $n$ -/

/-- Explicit rational polynomial in $X$ (depending only on $\lambda \vdash k$ and $\nu \vdash m$)
evaluating at $n$ to $\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$ for $n \ge \lambda_1$,
$m \le n + k$. -/
noncomputable def paddedCycleCharPoly {k m : ℕ} (lam : k.Partition) (ν : m.Partition) :
    Polynomial ℚ :=
  ∑ j ∈ Finset.range (lam.parts.card + 1), (-1 : Polynomial ℚ) ^ j *
    ∑ b₁ ∈ Finset.range (k - j + 1),
      Ring.choose (X + C ((k : ℚ) - (m : ℚ) + (partMultiplicity ν 1 : ℚ))) b₁ *
        C (∑ γ : (k - j - b₁).Partition, if hb : b₁ ≤ k - j ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then
          (∏ i ∈ Finset.Icc 2 m, ((partMultiplicity ν i).choose (partMultiplicity γ i) : ℚ)) *
            (skewSpechtCharValue (ofPartition (ones j)) (ofPartition lam) (Equiv.cast
              (congrArg Nat.Partition (by simp [Nat.sub_add_cancel hb.1]))
              (appendOnesPartition γ b₁)) : ℚ) else 0)

/-- Definitional expansion of `paddedCycleCharPoly` via `Ring.choose` in `Polynomial ℚ`. -/
theorem paddedCycleCharPoly_def {k m : ℕ} (lam : k.Partition) (ν : m.Partition) :
    paddedCycleCharPoly lam ν =
      ∑ j ∈ Finset.range (lam.parts.card + 1), (-1 : Polynomial ℚ) ^ j *
        ∑ b₁ ∈ Finset.range (k - j + 1),
          Ring.choose (X + C ((k : ℚ) - (m : ℚ) + (partMultiplicity ν 1 : ℚ))) b₁ *
            C (∑ γ : (k - j - b₁).Partition,
              if hb : b₁ ≤ k - j ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then
                (∏ i ∈ Finset.Icc 2 m, ((partMultiplicity ν i).choose (partMultiplicity γ i) : ℚ)) *
                  (skewSpechtCharValue (ofPartition (ones j)) (ofPartition lam) (Equiv.cast
                    (congrArg Nat.Partition (by simp [Nat.sub_add_cancel hb.1]))
                    (appendOnesPartition γ b₁)) : ℚ) else 0) :=
  (rfl)

/-- Evaluating `paddedCycleCharPoly lam ν` at $(n : \mathbb{Q})$ yields
$\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$ whenever $n \ge \lambda_1$ and $m \le n + k$. -/
theorem eval_paddedCycleCharPoly {k m : ℕ} (lam : k.Partition) (ν : m.Partition) (n : ℕ)
    (hn : (ofPartition lam).rowLen 0 ≤ n) (hmn : m ≤ n + k) :
    (paddedCycleCharPoly lam ν).eval (n : ℚ) =
      (spechtCharValue (prependPart n lam hn) (paddedCyclePartition ν (n + k) hmn) : ℚ) := by
  rw [paddedCycleCharPoly_def,
    spechtCharValue_prependPart_paddedCyclePartition_eq_range_sum lam ν n hn hmn,
    ← Polynomial.coe_evalRingHom, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, map_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_sum]; congr 1
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [map_mul, Ring.map_choose (Polynomial.evalRingHom (n : ℚ)), Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Int.cast_mul,
    Int.cast_natCast, Int.cast_sum, show (n : ℚ) + ((k : ℚ) - (m : ℚ) + (partMultiplicity ν 1 : ℚ))
      = ((n + k - m + partMultiplicity ν 1 : ℕ) : ℚ) by
        rw [Nat.cast_add, Nat.cast_sub hmn, Nat.cast_add]; ring,
    Ring.choose_natCast]; congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  split_ifs; · rw [Int.cast_mul, Int.cast_prod]; simp only [Int.cast_natCast]
  simp

/-- For every fixed $\lambda \vdash k$ and $\nu \vdash m$, there exists $P \in \mathbb{Q}[X]$ with
$\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})} = P(n)$ for all $n \ge \lambda_1$ and $m \le n + k$. -/
theorem exists_poly_spechtCharValue_paddedCyclePartition {k m : ℕ}
    (lam : k.Partition) (ν : m.Partition) :
    ∃ P : Polynomial ℚ, ∀ (n : ℕ) (hn : (ofPartition lam).rowLen 0 ≤ n) (hmn : m ≤ n + k),
      (spechtCharValue (prependPart n lam hn) (paddedCyclePartition ν (n + k) hmn) : ℚ) =
        P.eval (n : ℚ) :=
  ⟨paddedCycleCharPoly lam ν, fun n hn hmn ↦ (eval_paddedCycleCharPoly lam ν n hn hmn).symm⟩

/-! ### Unadjusted $b_1$ upper-bound comparison and concrete non-vacuity witnesses -/

/-- Alternating binomial sum using the unadjusted upper bound $\min\{k - j, n + k - m\}$ on $b_1$
(omitting the multiplicity of $1$ in $\nu$) in the ones-padded cycle-type expansion. -/
noncomputable def unadjustedPaddedCycleSum {k m : ℕ} (lam : k.Partition) (ν : m.Partition)
    (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (lam.parts.card + 1), (-1 : ℤ) ^ j *
    ∑ b₁ ∈ Finset.range (min (k - j) (n + k - m) + 1),
      ((n + k - m + partMultiplicity ν 1).choose b₁ : ℤ) *
        ∑ γ : (k - j - b₁).Partition, if hb : b₁ ≤ k - j ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then
          (∏ i ∈ Finset.Icc 2 m, ((partMultiplicity ν i).choose (partMultiplicity γ i) : ℤ)) *
            skewSpechtCharValue (ofPartition (ones j)) (ofPartition lam) (Equiv.cast
              (congrArg Nat.Partition (by simp [Nat.sub_add_cancel hb.1]))
              (appendOnesPartition γ b₁)) else 0

/-- Definitional expansion of `unadjustedPaddedCycleSum`. -/
theorem unadjustedPaddedCycleSum_def {k m : ℕ} (lam : k.Partition) (ν : m.Partition) (n : ℕ) :
    unadjustedPaddedCycleSum lam ν n =
      ∑ j ∈ Finset.range (lam.parts.card + 1), (-1 : ℤ) ^ j *
        ∑ b₁ ∈ Finset.range (min (k - j) (n + k - m) + 1),
          ((n + k - m + partMultiplicity ν 1).choose b₁ : ℤ) *
            ∑ γ : (k - j - b₁).Partition, if hb : b₁ ≤ k - j ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then
              (∏ i ∈ Finset.Icc 2 m, ((partMultiplicity ν i).choose (partMultiplicity γ i) : ℤ)) *
                skewSpechtCharValue (ofPartition (ones j)) (ofPartition lam) (Equiv.cast
                  (congrArg Nat.Partition (by simp [Nat.sub_add_cancel hb.1]))
                  (appendOnesPartition γ b₁)) else 0 :=
  (rfl)

/-- When $1 \notin \nu.\mathrm{parts}$, `unadjustedPaddedCycleSum` agrees with
$\chi^{(n, \lambda)}_{(\nu, 1^{n + k - m})}$. -/
theorem spechtCharValue_eq_unadjustedPaddedCycleSum_of_notMem_one {k m : ℕ}
    (lam : k.Partition) (ν : m.Partition) (hν1 : 1 ∉ ν.parts) (n : ℕ)
    (hn : (ofPartition lam).rowLen 0 ≤ n) (hmn : m ≤ n + k) :
    spechtCharValue (prependPart n lam hn) (paddedCyclePartition ν (n + k) hmn) =
      unadjustedPaddedCycleSum lam ν n := by
  rw [spechtCharValue_prependPart_paddedCyclePartition_eq_repaired_sum lam ν n hn hmn,
    unadjustedPaddedCycleSum_def, show partMultiplicity ν 1 = 0 by
      rw [TauCeti.partMultiplicity_eq_count, Multiset.count_eq_zero.mpr hν1], add_zero]

private lemma ofPartition_ones_zero : ofPartition (ones 0) = ⊥ :=
  eq_bot_iff.mpr (YoungDiagram.le_of_forall_rowLen_le fun i ↦ by rw [rowLen_ofPartition_ones]; simp)
private lemma skewSpechtChar_one_of_card_sub_eq_one {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (hcard : outer.card - inner.card = 1) :
    skewSpechtChar inner outer 1 = 1 := by
  have hs : Fintype.card ↥(outer.cells \ inner.cells) = 1 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle),
      hcard]
  have hf : Fintype.card (Fin (outer.card - inner.card)) = 1 := by rw [Fintype.card_fin, hcard]
  have hdom := Fintype.card_le_one_iff_subsingleton.mp hs.le
  have hcod := Fintype.card_le_one_iff_subsingleton.mp hf.le
  rw [YoungDiagram.skewSpechtChar_one, Fintype.card_eq_one_iff.mpr ⟨⟨hle,
    Fintype.equivOfCardEq (hs.trans hf.symm),
    fun a b _ hj ↦ (hj.ne (congrArg (·.1.2) (hdom.elim a b))).elim,
    fun a b _ hi ↦ (hi.ne (congrArg (·.1.1) (hdom.elim a b))).elim⟩,
    fun _ ↦ TauCeti.SkewStandardYoungTableau.ext fun _ ↦ hcod.elim _ _⟩, Nat.cast_one]
private lemma sum_partition_eq_zero {M : Type*} [AddCommMonoid M] {s : ℕ} (hs : s = 0)
    (f : s.Partition → M) : ∑ γ : s.Partition, f γ =
      f (Equiv.cast (congrArg Nat.Partition hs.symm) (indiscrete 0)) := by
  subst hs; rw [show (Finset.univ : Finset (0 : ℕ).Partition) = {indiscrete 0} by
    ext γ; simp [Nat.Partition.ext_iff], Finset.sum_singleton, Equiv.cast_refl, Equiv.refl_apply]
private lemma skewSpechtCharValue_cast_appendOnes_zero {k j b₁ : ℕ} (lam : k.Partition)
    {heq : 0 + b₁ = (ofPartition lam).card - (ofPartition (ones j)).card} :
    skewSpechtCharValue (ofPartition (ones j)) (ofPartition lam)
        (Equiv.cast (congrArg Nat.Partition heq) (appendOnesPartition (indiscrete 0) b₁)) =
      skewSpechtChar (ofPartition (ones j)) (ofPartition lam) 1 := by
  rw [← YoungDiagram.skewSpechtCharValue_ones]; refine congrArg _ (Nat.Partition.ext ?_)
  rw [TauCeti.parts_equivCast heq, parts_appendOnesPartition, Nat.Partition.partition_zero_parts _,
    zero_add, TauCeti.Nat.Partition.ones_parts]; congr 1; omega

/-- Counterexample at $\lambda = (2, 1) \vdash 3$, $\nu = (1^5) \vdash 5$, and $n = 3$:
$\chi^{(3, 2, 1)}_{(1^6)} = 16$ whereas `unadjustedPaddedCycleSum` evaluates to $6$. -/
theorem paddedCycle_unadjusted_bound_counterexample :
    let lam := singletonSecondRow 1; let ν := ones 5
    have hn : (ofPartition lam).rowLen 0 ≤ 3 := by
      rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
      decide
    have hmn : 5 ≤ 3 + 3 := by decide
    spechtCharValue (prependPart 3 lam hn) (paddedCyclePartition ν (3 + 3) hmn) = 16 ∧
      unadjustedPaddedCycleSum lam ν 3 = 6 ∧
      spechtCharValue (prependPart 3 lam hn) (paddedCyclePartition ν (3 + 3) hmn) ≠
        unadjustedPaddedCycleSum lam ν 3 := by
  intro lam ν hn hmn
  have hparts : lam.parts.card = 2 := by
    dsimp [lam]; rw [TauCeti.Nat.Partition.singletonSecondRow_parts]; decide
  have hskew1 : skewSpechtChar (ofPartition (ones 1)) (ofPartition lam) 1 = 2 :=
    YoungDiagram.skewSpechtChar_ones_one_singletonSecondRow_one_one
  have hskew2 : skewSpechtChar (ofPartition (ones 2)) (ofPartition lam) 1 = 1 :=
    skewSpechtChar_one_of_card_sub_eq_one (ofPartition_ones_le_ofPartition lam (by omega))
      (by simp [lam])
  have hskew0 : skewSpechtChar (ofPartition (ones 0)) (ofPartition lam) 1 = 2 := by
    have hcz2 : spechtChar (prependPart 2 lam _) 1 = 5 := cohen_zemel_singletonSecondRow_one_two.1
    rw [cohen_zemel_spechtChar_one lam 2 _, hparts] at hcz2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hskew1, hskew2,
      show (2 + 3).choose 3 = 10 by decide, show (2 + 3).choose (3 - 1) = 10 by decide,
      show (2 + 3).choose (3 - 2) = 5 by decide] at hcz2; omega
  have hval : spechtCharValue (prependPart 3 lam hn) (paddedCyclePartition ν (3 + 3) hmn) = 16 := by
    rw [show paddedCyclePartition ν (3 + 3) hmn = ones 6 by
        ext; dsimp [ν]; rw [parts_paddedCyclePartition, TauCeti.Nat.Partition.ones_parts,
          TauCeti.Nat.Partition.ones_parts, ← Multiset.replicate_add],
      TauCeti.spechtCharValue_eq_spechtChar _ _ (mk_eq_partitionEquivConjClasses_of_parts_eq (by
        rw [Equiv.Perm.parts_partition_one, TauCeti.Nat.Partition.ones_parts, Fintype.card_fin])),
      cohen_zemel_spechtChar_one lam 3 hn, hparts]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hskew0, hskew1, hskew2]
    exact rfl
  have hdite {s : ℕ} (hs : 0 < s) {P : Prop} [Decidable P]
      (g : ∀ γ : s.Partition, P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts → ℤ) :
      (∑ γ, if hb : P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then g γ hb else 0) = 0 :=
    Finset.sum_eq_zero fun γ _ ↦ dite_eq_right fun ⟨_, h1, hle⟩ ↦ by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := γ.parts) fun h0 ↦ by
        have := γ.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
      have hxm := Multiset.mem_of_le hle hx; dsimp [ν] at hxm
      rw [TauCeti.Nat.Partition.ones_parts] at hxm; exact h1 (Multiset.eq_of_mem_replicate hxm ▸ hx)
  have hunadj : unadjustedPaddedCycleSum lam ν 3 = 6 := by
    rw [unadjustedPaddedCycleSum_def, hparts, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, show partMultiplicity ν 1 = 5 by
        dsimp [ν]; simp [TauCeti.Nat.Partition.ones_parts],
      show min (1 + 2 - 0) (3 + (1 + 2) - 5) = 1 by decide,
      show min (1 + 2 - 1) (3 + (1 + 2) - 5) = 1 by decide,
      show min (1 + 2 - 2) (3 + (1 + 2) - 5) = 1 by decide]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hdite (by decide), hdite (by decide), hdite (by decide), hdite (by decide),
      hdite (by decide), sum_partition_eq_zero (rfl : 1 + 2 - 2 - 1 = 0), Equiv.cast_refl,
      Equiv.refl_apply, dite_eq_left (by simp), Finset.prod_eq_one fun _ _ ↦ by simp,
      skewSpechtCharValue_cast_appendOnes_zero, hskew2]; · decide
    simp [lam]
  exact ⟨hval, hunadj, by omega⟩

/-- For $\lambda = (1, 1) \vdash 2$ and $\nu = (2) \vdash 2$, `paddedCycleCharPoly` equals
$\binom{X}{2} - X$. -/
theorem paddedCycleCharPoly_ones_two_indiscrete_two :
    paddedCycleCharPoly (ones 2) (indiscrete 2) = Ring.choose X 2 - X := by
  set lam := ones 2; set ν := indiscrete 2
  have hparts : lam.parts.card = 2 := by simp [lam, TauCeti.Nat.Partition.ones_parts]
  have h1 {P : Prop} [Decidable P]
      (g : ∀ γ : (1 : ℕ).Partition, P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts → ℚ) :
      (∑ γ, if hb : P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then g γ hb else 0) = 0 :=
    Finset.sum_eq_zero fun γ _ ↦ dite_eq_right fun ⟨_, h, _⟩ ↦ by
      rw [Nat.Partition.partition_one_parts] at h; simp at h
  have h2 {P : Prop} [Decidable P] (hP : P)
      (g : ∀ γ : (2 : ℕ).Partition, P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts → ℚ) :
      (∑ γ, if hb : P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then g γ hb else 0) =
        g (indiscrete 2) ⟨hP, by simp [ν]⟩ := by
    rw [Finset.sum_eq_single (indiscrete 2)]; · exact dite_eq_left ⟨hP, by simp [ν]⟩
    · intro γ _ hne; refine dite_eq_right fun ⟨_, _, hle⟩ ↦ hne (Nat.Partition.ext ?_)
      have hνp : ν.parts = {2} := Nat.Partition.indiscrete_parts (by decide)
      have hr := Multiset.eq_replicate_card.mpr fun x hx ↦
        Multiset.mem_singleton.mp (hνp ▸ Multiset.mem_of_le hle hx)
      have hs : γ.parts.card * 2 = 2 := by
        simpa [Multiset.sum_replicate] using (congrArg Multiset.sum hr).symm.trans γ.parts_sum
      rw [hr, show γ.parts.card = 1 by omega, Nat.Partition.indiscrete_parts (by decide)]; rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have h0 {P : Prop} [Decidable P] (hP : P)
      (g : ∀ γ : (0 : ℕ).Partition, P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts → ℚ) :
      (∑ γ, if hb : P ∧ 1 ∉ γ.parts ∧ γ.parts ≤ ν.parts then g γ hb else 0) =
        g (indiscrete 0) ⟨hP, by simp⟩ := by
    rw [sum_partition_eq_zero rfl, Equiv.cast_refl, Equiv.refl_apply, dite_eq_left ⟨hP, by simp⟩]
  have hskew0_ind {heq : 2 + 0 = (ofPartition lam).card - (ofPartition (ones 0)).card} :
      skewSpechtCharValue (ofPartition (ones 0)) (ofPartition lam)
        (Equiv.cast (congrArg Nat.Partition heq) (appendOnesPartition (indiscrete 2) 0)) = -1 := by
    have hbot : ∀ (D : YoungDiagram) (_ : D = ⊥) (α : ((ofPartition lam).card - D.card).Partition)
        (_ : α.parts = (indiscrete 2).parts),
        skewSpechtCharValue D (ofPartition lam) α = spechtCharValue lam (indiscrete 2) := by
      rintro _ rfl α hp; rw [← YoungDiagram.skewSpechtCharValue_bot lam (indiscrete 2)]
      congr 1; apply Nat.Partition.ext
      rw [hp, TauCeti.parts_equivCast (by have h0 : (⊥ : YoungDiagram).card = 0 := rfl; simp [h0])]
    rw [hbot _ ofPartition_ones_zero _
      (by rw [TauCeti.parts_equivCast heq, parts_appendOnesPartition]; simp),
      TauCeti.spechtCharValue_ones, Nat.Partition.indiscrete_parts (by decide)]; decide
  rw [paddedCycleCharPoly_def, hparts, show partMultiplicity ν 1 = 0 by simp [ν],
    show ((2 : ℕ) : ℚ) - ((2 : ℕ) : ℚ) + ((0 : ℕ) : ℚ) = 0 by norm_num, Polynomial.C_0, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; dsimp only [Nat.reduceSub]
  rw [h2 (by decide), h1, h0 (by decide), h1, h0 (by decide), h0 (by decide)]
  simp only [show Finset.Icc 2 2 = {2} by decide, Finset.prod_singleton,
    show partMultiplicity ν 2 = 1 by simp [ν]]
  rw [hskew0_ind, skewSpechtCharValue_cast_appendOnes_zero,
    skewSpechtCharValue_cast_appendOnes_zero, skewSpechtCharValue_cast_appendOnes_zero,
    show skewSpechtChar (ofPartition (ones 0)) (ofPartition lam) 1 = 1 by
      rw [ofPartition_ones_zero, YoungDiagram.skewSpechtChar_bot_one,
        ← TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule_ones]; rfl,
    skewSpechtChar_one_of_card_sub_eq_one
      (ofPartition_ones_le_ofPartition lam (by rw [hparts]; decide)) (by simp [lam]),
    YoungDiagram.skewSpechtChar_self]
  · rw [show partMultiplicity (indiscrete 2) 2 = 1 by simp,
      show partMultiplicity (indiscrete 0) 2 = 0 by simp, Ring.choose_zero_right,
      Ring.choose_one_right]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Int.cast_neg, Int.cast_one,
      mul_one, mul_neg, map_zero, map_one, map_neg]; ring
  all_goals simp [lam]

/-- Concrete non-singleton-cycle witness at $\lambda = (1, 1) \vdash 2$, $\nu = (2) \vdash 2$, and
$n = 2$: both `(paddedCycleCharPoly lam ν).eval 2` and $\chi^{(2, 1, 1)}_{(2, 1, 1)}$ equal $-1$. -/
theorem spechtCharValue_prependPart_ones_two_indiscrete_two :
    let lam := ones 2; let ν := indiscrete 2
    have hn : (ofPartition lam).rowLen 0 ≤ 2 :=
      (YoungDiagram.rowLen_ofPartition_ones_le_one 2 0).trans (by decide)
    have hmn : 2 ≤ 2 + 2 := by decide
    (paddedCycleCharPoly lam ν).eval (2 : ℚ) = -1 ∧
      spechtCharValue (prependPart 2 lam hn) (paddedCyclePartition ν (2 + 2) hmn) = -1 := by
  intro lam ν hn hmn
  have heval : (paddedCycleCharPoly lam ν).eval (2 : ℚ) = -1 := by
    rw [paddedCycleCharPoly_ones_two_indiscrete_two, ← Polynomial.coe_evalRingHom, map_sub,
      Ring.map_choose (Polynomial.evalRingHom (2 : ℚ)), Polynomial.coe_evalRingHom,
      Polynomial.eval_X, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Ring.choose_natCast]; norm_num
  exact ⟨heval, Int.cast_injective (α := ℚ)
    ((eval_paddedCycleCharPoly lam ν 2 hn hmn).symm.trans (by simpa using heval))⟩

end Papers.arxiv_2509_13190
