module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiance Tian, Penghui Wang, Zeyou Zhu, "The norms for symmetric and antisymmetric tensor products of
the weighted shift operators", arXiv:2507.17181 (Canadian Journal of Mathematics, 2026-01-26,
DOI: https://doi.org/10.4153/s0008414x26101990), https://arxiv.org/abs/2507.17181.
Original paper copyright (c) 2026 Xiance Tian, Penghui Wang, and Zeyou Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.BoundedPartitionRatio
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2507_17181.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Symmetric-Tuple Combinatorics for Weighted Shift Tensor Products

Section 2 combinatorial infrastructure for
*The norms for symmetric and antisymmetric tensor products of the weighted shift operators*
(`Norms_of_symmetric_tensor_of_operators-final-version.tex`),
developing unordered tuples (`Sym ℕ n`, `Sym ℤ n`), canonical monotone representatives (`symRep`),
shift-vector orbit and stabilizer counts, preimage sets `R_s`, maximal-orbit fibers `E_{r, m}`,
defect sets `A_k` and `A'_k`, stabilizer-counting estimates, good/bad fiber splits, and the
valid-permutation partition decomposition.

## Main declarations

* Symmetric tuples & representatives: `Papers.arxiv_2507_17181.mkSymNat`,
  `Papers.arxiv_2507_17181.mkSymZ`,
  `Papers.arxiv_2507_17181.symNatToZ`, `Papers.arxiv_2507_17181.symWeightNat`,
  `Papers.arxiv_2507_17181.mkSymNat_eq_iff`, `Papers.arxiv_2507_17181.mkSymZ_eq_iff`,
  `Papers.arxiv_2507_17181.symRep`, `Papers.arxiv_2507_17181.monotone_symRep`,
  `Papers.arxiv_2507_17181.mkSymNat_symRep`, `Papers.arxiv_2507_17181.sum_symRep`,
  `Papers.arxiv_2507_17181.symRep_mkSymNat_of_monotone`,
  `Papers.arxiv_2507_17181.eq_symRep_of_monotone`,
  `Papers.arxiv_2507_17181.symNatLayer`, `Papers.arxiv_2507_17181.card_symNatLayer`.
* Shift vector invariants: `Papers.arxiv_2507_17181.shiftSum`,
  `Papers.arxiv_2507_17181.shiftOrbit`,
  `Papers.arxiv_2507_17181.shiftOrbitCard`, `Papers.arxiv_2507_17181.shiftStabCard`,
  `Papers.arxiv_2507_17181.tupleStabCard`, `Papers.arxiv_2507_17181.shiftOrbitCard_pos`,
  `Papers.arxiv_2507_17181.shiftOrbitCard_mul_shiftStabCard`.
* Preimages, fibers & defects: `Papers.arxiv_2507_17181.symPreimage`,
  `Papers.arxiv_2507_17181.card_symPreimage_le`, `Papers.arxiv_2507_17181.symFiber`,
  `Papers.arxiv_2507_17181.pairwiseDisjoint_symFiber`,
  `Papers.arxiv_2507_17181.biUnion_symFiber_eq_symNatLayer`,
  `Papers.arxiv_2507_17181.symDefectOrdered`,
  `Papers.arxiv_2507_17181.symDefect`, `Papers.arxiv_2507_17181.card_symDefectOrdered_le`,
  `Papers.arxiv_2507_17181.card_symDefect_le`.
* Injectivity & stabilizer estimates:
  `Papers.arxiv_2507_17181.card_image_mkSymZ_sub_le_sub_one_of_eq`,
  `Papers.arxiv_2507_17181.card_symPreimage_le_sub_one_of_eq`,
  `Papers.arxiv_2507_17181.injective_symRep_of_mem_symFiber_max`,
  `Papers.arxiv_2507_17181.permFixing`,
  `Papers.arxiv_2507_17181.permFixing_nonempty_iff_mem_symPreimage`,
  `Papers.arxiv_2507_17181.tupleStabCard_mul_shiftStabCard_le_card_permFixing`,
  `Papers.arxiv_2507_17181.sqrt_tupleStabCard_div_factorial_le`.
* Good/bad fibers & permutation decomposition: `Papers.arxiv_2507_17181.symGood`,
  `Papers.arxiv_2507_17181.symBad`, `Papers.arxiv_2507_17181.symGood_union_symBad`,
  `Papers.arxiv_2507_17181.disjoint_symGood_symBad`, `Papers.arxiv_2507_17181.card_symBad_le`,
  `Papers.arxiv_2507_17181.tendsto_card_symGood_div_boundedPartCount`,
  `Papers.arxiv_2507_17181.one_sub_pow_le_norm_shiftBeta_of_mem_symGood`,
  `Papers.arxiv_2507_17181.validSymPerms`,
  `Papers.arxiv_2507_17181.validSymPerms_eq_biUnion_symFiber`,
  `Papers.arxiv_2507_17181.sum_validSymPerms`.

## Source correspondence

* Section 2:
  `mkSymNat`, `mkSymZ`, `symNatLayer`, `shiftSum`, `shiftOrbitCard`, `symPreimage`,
  `card_symPreimage_le`, `symDefect`, `symDefectOrdered`.
* Section 2: `card_symDefectOrdered_le`, `card_symDefect_le`.
* Section 2: `symFiber`,
  `permFixing`, `card_image_mkSymZ_sub_le_sub_one_of_eq`, `card_symPreimage_le_sub_one_of_eq`,
  `injective_symRep_of_mem_symFiber_max`, `tupleStabCard_mul_shiftStabCard_le_card_permFixing`,
  `sqrt_tupleStabCard_div_factorial_le`.
* Section 2: `card_symNatLayer`,
  `tendsto_card_symNatLayer_div_succ`.
* Section 2: `symGood`, `symBad`, `symGood_union_symBad`, `disjoint_symGood_symBad`,
  `card_symBad_le`, `tendsto_card_symGood_div_boundedPartCount`,
  `one_sub_pow_le_norm_shiftBeta_of_mem_symGood`.
* Section 2:
  `validSymPerms`, `validSymPerms_eq_biUnion_symFiber`, `sum_validSymPerms`.

## Formalization Notes

* The union display after `\eqref{eq8}` writes `A_r = \bigcup_{m=1}^{\mathscr{M}-1} E_{r,m}`,
  omitting `E_{r,0}` even though `\eqref{eq311}` defines `A_r` by `#R_{\mathfrak{i}} < \mathscr{M}`
  and the proof of `\label{lem2.7}` uses `#E_{k+S_{\mathfrak{l}}, j} ≤ #A_{k+S_{\mathfrak{l}}}`
  for all `0 ≤ j ≤ \mathscr{M} - 1`. Here `symDefect` includes `m = 0`
  (`symFiber_subset_symDefect`).
* `\label{lem248}` states strict inequality
  `|\beta_{i_a, l_{\pi(a)}}| > (1 - \varepsilon)^{|l_{\pi(a)}|}`, which becomes an equality
  `1 = 1` when `l_{\pi(a)} = 0`; formalized with `≤` in
  `one_sub_pow_le_norm_shiftBeta_of_mem_symGood`.
* `\label{lem2.7}` implicitly assumes `1 ≤ n` (at `n = 0`, `boundedPartCount k 0 = 0` for `k ≥ 1`),
  weight-norm convergence `‖α k‖ → 1`, and `0 < ε`. Meanwhile `card_symDefectOrdered_le` and
  `card_symDefect_le` hold unconditionally for all `n` and `l` without requiring `l` to be
  non-constant (since the interior defect set vanishes when `l` is constant and at most one tuple
  exists when `n ≤ 1`).
-/

@[expose] public section

open Filter
open scoped Finset Nat Topology

namespace Papers.arxiv_2507_17181

/-! ### Unordered tuples, canonical sorted representatives, and layers -/

section SymTuples

/-- Unordered `n`-tuple in `Sym ℕ n` associated with `i : Fin n → ℕ`. -/
def mkSymNat {n : ℕ} (i : Fin n → ℕ) : Sym ℕ n := ⟨(List.ofFn i : Multiset ℕ), by simp⟩
theorem mkSymNat_def {n : ℕ} (i : Fin n → ℕ) :
    mkSymNat i = ⟨(List.ofFn i : Multiset ℕ), by simp⟩ := rfl
@[simp] theorem coe_mkSymNat {n : ℕ} (i : Fin n → ℕ) :
    ((mkSymNat i : Sym ℕ n) : Multiset ℕ) = List.ofFn i := rfl

/-- Unordered `n`-tuple in `Sym ℤ n` associated with `z : Fin n → ℤ`. -/
def mkSymZ {n : ℕ} (z : Fin n → ℤ) : Sym ℤ n := ⟨(List.ofFn z : Multiset ℤ), by simp⟩
theorem mkSymZ_def {n : ℕ} (z : Fin n → ℤ) :
    mkSymZ z = ⟨(List.ofFn z : Multiset ℤ), by simp⟩ := rfl
@[simp] theorem coe_mkSymZ {n : ℕ} (z : Fin n → ℤ) :
    ((mkSymZ z : Sym ℤ n) : Multiset ℤ) = List.ofFn z := rfl

/-- Canonical embedding `Sym ℕ n → Sym ℤ n` induced by `Int.ofNat`. -/
def symNatToZ {n : ℕ} (s : Sym ℕ n) : Sym ℤ n := s.map Int.ofNat
theorem symNatToZ_def {n : ℕ} (s : Sym ℕ n) : symNatToZ s = s.map Int.ofNat := rfl

/-- Total coordinate weight `∑ r, i r` of an unordered tuple `s : Sym ℕ n`. -/
def symWeightNat {n : ℕ} (s : Sym ℕ n) : ℕ := (s : Multiset ℕ).sum
theorem symWeightNat_def {n : ℕ} (s : Sym ℕ n) : symWeightNat s = (s : Multiset ℕ).sum := rfl

private lemma mkSym_eq_iff_perm {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n → α) :
    (⟨(List.ofFn f : Multiset α), by simp⟩ : Sym α n) =
      ⟨(List.ofFn g : Multiset α), by simp⟩ ↔ ∃ π : Equiv.Perm (Fin n), f = g ∘ π := by
  constructor
  · intro h
    have hperm : List.Perm (List.ofFn f) (List.ofFn g) :=
      Multiset.coe_eq_coe.mp (Subtype.ext_iff.mp h)
    have hsortPerm : List.Perm (List.ofFn (f ∘ Tuple.sort f)) (List.ofFn (g ∘ Tuple.sort g)) :=
      ((Tuple.sort f).ofFn_comp_perm f).trans
        (hperm.trans ((Tuple.sort g).ofFn_comp_perm g).symm)
    have hpair (k : Fin n → α) (hk : Monotone k) : (List.ofFn k).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
        simp only [List.getElem_ofFn]; exact hk (Fin.mk_le_mk.mpr hab.le)
    have hfun : f ∘ Tuple.sort f = g ∘ Tuple.sort g :=
      List.ofFn_injective (hsortPerm.eq_of_pairwise'
        (hpair _ (Tuple.monotone_sort f)) (hpair _ (Tuple.monotone_sort g)))
    refine ⟨Tuple.sort g * (Tuple.sort f)⁻¹, funext fun r ↦ ?_⟩
    simpa [Equiv.Perm.coe_mul] using
      congrArg (fun h : Fin n → α ↦ h ((Tuple.sort f)⁻¹ r)) hfun
  · rintro ⟨π, rfl⟩; exact Subtype.ext (Multiset.coe_eq_coe.mpr (π.ofFn_comp_perm g))

@[simp, grind =] theorem mkSymNat_comp_perm {n : ℕ} (i : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    mkSymNat (i ∘ π) = mkSymNat i := (mkSym_eq_iff_perm (i ∘ π) i).mpr ⟨π, rfl⟩
@[simp, grind =] theorem mkSymZ_comp_perm {n : ℕ} (z : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    mkSymZ (z ∘ π) = mkSymZ z := (mkSym_eq_iff_perm (z ∘ π) z).mpr ⟨π, rfl⟩

/-- Characterization of equality in `Sym ℕ n` for ordered tuples via coordinate permutations. -/
theorem mkSymNat_eq_iff {n : ℕ} {i j : Fin n → ℕ} :
    mkSymNat i = mkSymNat j ↔ ∃ π : Equiv.Perm (Fin n), i = j ∘ π := mkSym_eq_iff_perm i j

/-- Characterization of equality in `Sym ℤ n` for ordered tuples via coordinate permutations. -/
theorem mkSymZ_eq_iff {n : ℕ} {z w : Fin n → ℤ} :
    mkSymZ z = mkSymZ w ↔ ∃ π : Equiv.Perm (Fin n), z = w ∘ π := mkSym_eq_iff_perm z w

@[simp, grind =] theorem symNatToZ_mkSymNat {n : ℕ} (i : Fin n → ℕ) :
    symNatToZ (mkSymNat i) = mkSymZ fun r ↦ (i r : ℤ) := by
  apply Sym.ext; rw [symNatToZ_def, Sym.coe_map, coe_mkSymNat, coe_mkSymZ, Multiset.map_coe,
    List.map_ofFn]; rfl

/-- `symNatToZ` is injective on `Sym ℕ n`. -/
theorem symNatToZ_injective {n : ℕ} : Function.Injective (symNatToZ (n := n)) :=
  fun _ _ h ↦ Sym.map_injective (fun _ _ ↦ Int.ofNat.inj) n h

@[simp, grind =] theorem symNatToZ_inj {n : ℕ} {s t : Sym ℕ n} :
    symNatToZ s = symNatToZ t ↔ s = t := symNatToZ_injective.eq_iff

@[simp, grind =] theorem symWeightNat_mkSymNat {n : ℕ} (i : Fin n → ℕ) :
    symWeightNat (mkSymNat i) = ∑ r, i r := by
  rw [symWeightNat_def, coe_mkSymNat, Multiset.sum_coe, List.sum_ofFn]

/-- Every `s : Sym ℕ n` admits a weakly increasing representative `i : Fin n → ℕ`. -/
theorem exists_monotone_mkSymNat_eq {n : ℕ} (s : Sym ℕ n) :
    ∃ i : Fin n → ℕ, Monotone i ∧ mkSymNat i = s := by
  let l : List ℕ := (s : Multiset ℕ).sort (· ≤ ·)
  have hlen : l.length = n := by rw [Multiset.length_sort, Sym.card_coe]
  let i : Fin n → ℕ := fun a ↦ l[a.1]'(hlen.symm ▸ a.2)
  have hl_eq : List.ofFn i = l := List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [i]
  refine ⟨i, fun a b hab ↦ ?_, Sym.ext ?_⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _)
        a.1 b.1 (Nat.lt_of_lt_of_eq a.2 hlen.symm) (Nat.lt_of_lt_of_eq b.2 hlen.symm) hlt
  · rw [coe_mkSymNat, hl_eq, Multiset.sort_eq]

/-- Canonical unique weakly increasing representative `Fin n → ℕ` of an unordered tuple
`s : Sym ℕ n`. -/
noncomputable def symRep {n : ℕ} (s : Sym ℕ n) : Fin n → ℕ :=
  Classical.choose (exists_monotone_mkSymNat_eq s)

/-- `symRep s` is weakly increasing (`Monotone`). -/
theorem monotone_symRep {n : ℕ} (s : Sym ℕ n) : Monotone (symRep s) :=
  (Classical.choose_spec (exists_monotone_mkSymNat_eq s)).1

/-- Applying `mkSymNat` to `symRep s` recovers `s`. -/
@[simp, grind =] theorem mkSymNat_symRep {n : ℕ} (s : Sym ℕ n) : mkSymNat (symRep s) = s :=
  (Classical.choose_spec (exists_monotone_mkSymNat_eq s)).2

/-- The coordinate sum of `symRep s` equals `symWeightNat s`. -/
@[simp, grind =] theorem sum_symRep {n : ℕ} (s : Sym ℕ n) : ∑ r, symRep s r = symWeightNat s := by
  rw [← symWeightNat_mkSymNat, mkSymNat_symRep]

/-- Any monotone tuple `j : Fin n → ℕ` representing `s` equals `symRep s`. -/
theorem eq_symRep_of_monotone {n : ℕ} {s : Sym ℕ n} {j : Fin n → ℕ} (hj : Monotone j)
    (hs : mkSymNat j = s) : j = symRep s := by
  obtain ⟨π, hπ⟩ := mkSymNat_eq_iff.mp (hs.trans (mkSymNat_symRep s).symm)
  exact hπ.trans (Tuple.unique_monotone (hπ ▸ hj)
    (by simpa using monotone_symRep s : Monotone (symRep s ∘ Equiv.refl (Fin n))))

/-- `symRep (mkSymNat j) = j` whenever `j` is monotone. -/
theorem symRep_mkSymNat_of_monotone {n : ℕ} {j : Fin n → ℕ} (hj : Monotone j) :
    symRep (mkSymNat j) = j := (eq_symRep_of_monotone hj rfl).symm

/-- `symRep` is injective on `Sym ℕ n`. -/
theorem symRep_injective {n : ℕ} : Function.Injective (symRep (n := n)) := fun s t h ↦ by
  rw [← mkSymNat_symRep s, ← mkSymNat_symRep t, h]

/-- Every entry `j b` of a tuple representing `s` appears as `symRep s m` for some `m : Fin n`. -/
theorem exists_symRep_eq_of_mkSymNat_eq {n : ℕ} {j : Fin n → ℕ} {s : Sym ℕ n}
    (h : mkSymNat j = s) (b : Fin n) : ∃ m : Fin n, symRep s m = j b := by
  obtain ⟨π, hπ⟩ := mkSymNat_eq_iff.mp (h.trans (mkSymNat_symRep s).symm)
  exact ⟨π b, (congrFun hπ b).symm⟩

/-- Finite layer of unordered tuples `s : Sym ℕ n` of total weight `k`. -/
def symNatLayer (k n : ℕ) : Finset (Sym ℕ n) :=
  ((Finset.range (k + 1)).sym n).filter fun s ↦ symWeightNat s = k
theorem symNatLayer_def (k n : ℕ) :
    symNatLayer k n = ((Finset.range (k + 1)).sym n).filter fun s ↦ symWeightNat s = k := rfl

@[simp, grind =] theorem mem_symNatLayer_iff {k n : ℕ} {s : Sym ℕ n} :
    s ∈ symNatLayer k n ↔ symWeightNat s = k := by
  rw [symNatLayer_def, Finset.mem_filter, Finset.mem_sym_iff]
  exact ⟨And.right, fun hk ↦ ⟨fun a ha ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Multiset.le_sum_of_mem ha).trans (hk ▸ le_rfl))), hk⟩⟩

theorem mkSymNat_mem_symNatLayer_iff {k n : ℕ} {i : Fin n → ℕ} :
    mkSymNat i ∈ symNatLayer k n ↔ ∑ r, i r = k := by simp

/-- `symNatLayer k n` is the image of `Finset.Nat.antidiagonalTuple n k` under `mkSymNat`. -/
theorem symNatLayer_eq_image_antidiagonalTuple (k n : ℕ) :
    symNatLayer k n = (Finset.Nat.antidiagonalTuple n k).image mkSymNat := by
  ext s; simp only [mem_symNatLayer_iff, Finset.mem_image, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨fun hs ↦ ⟨symRep s, by rw [sum_symRep, hs], mkSymNat_symRep s⟩,
    fun ⟨i, hi, hmk⟩ ↦ by rw [← hmk, symWeightNat_mkSymNat, hi]⟩

/-- The cardinality of `symNatLayer k n` equals `Combinatorics.boundedPartCount k n`. -/
theorem card_symNatLayer (k n : ℕ) :
    #(symNatLayer k n) = Combinatorics.boundedPartCount k n := by
  rw [Combinatorics.boundedPartCount_eq_card_sym]; symm
  refine Finset.card_bij (fun s _ ↦ s.map Fin.val) ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [mem_symNatLayer_iff, symWeightNat_def, Sym.coe_map, hs]
  · intro _ _ _ _ h; exact Sym.map_injective Fin.val_injective n h
  · intro u hu; rw [mem_symNatLayer_iff, symWeightNat_def] at hu
    let s : Sym (Fin (k + 1)) n := u.attach.map fun x ↦
      ⟨x.1, Nat.lt_succ_of_le ((Multiset.le_sum_of_mem (Sym.mem_coe.mpr x.2)).trans_eq hu)⟩
    have hs_map : s.map Fin.val = u := by
      dsimp [s]; rw [Sym.map_map]; exact Sym.attach_map_coe u
    refine ⟨s, ?_, hs_map⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [← Sym.coe_map, hs_map]; exact hu

/-- For `1 ≤ n`, the consecutive layer-cardinality ratio
`#(symNatLayer k n) / #(symNatLayer (k + 1) n)` converges to `1` as `k → ∞`. -/
theorem tendsto_card_symNatLayer_div_succ {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun k : ℕ ↦ (#(symNatLayer k n) : ℝ) / (#(symNatLayer (k + 1) n) : ℝ))
      Filter.atTop (𝓝 1) := by
  simp_rw [card_symNatLayer]
  exact Combinatorics.tendsto_boundedPartCount_div_succ hn

end SymTuples

/-! ### Shift vector invariants -/

section ShiftInvariants

/-- Signed coordinate sum `∑ r, l r` of a shift tuple `l : Fin n → ℤ`. -/
def shiftSum {n : ℕ} (l : Fin n → ℤ) : ℤ := ∑ r, l r
theorem shiftSum_def {n : ℕ} (l : Fin n → ℤ) : shiftSum l = ∑ r, l r := rfl

/-- Permutation orbit `{l ∘ π : π ∈ Σ_n}` of a shift tuple `l : Fin n → ℤ`. -/
def shiftOrbit {n : ℕ} (l : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ l ∘ π
theorem shiftOrbit_def {n : ℕ} (l : Fin n → ℤ) :
    shiftOrbit l = Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ l ∘ π := rfl
@[simp, grind =] theorem mem_shiftOrbit_iff {n : ℕ} {l v : Fin n → ℤ} :
    v ∈ shiftOrbit l ↔ ∃ π : Equiv.Perm (Fin n), l ∘ π = v := by simp [shiftOrbit_def]

/-- Orbit size `#(shiftOrbit l)` of a shift tuple `l : Fin n → ℤ`. -/
def shiftOrbitCard {n : ℕ} (l : Fin n → ℤ) : ℕ := #(shiftOrbit l)
theorem shiftOrbitCard_def {n : ℕ} (l : Fin n → ℤ) : shiftOrbitCard l = #(shiftOrbit l) := rfl

/-- Cardinality of the permutation stabilizer of a shift tuple `l : Fin n → ℤ`. -/
def shiftStabCard {n : ℕ} (l : Fin n → ℤ) : ℕ :=
  #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ l ∘ π = l)
theorem shiftStabCard_def {n : ℕ} (l : Fin n → ℤ) :
    shiftStabCard l = #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ l ∘ π = l) := rfl

/-- Cardinality of the permutation stabilizer of a natural-number tuple `i : Fin n → ℕ`. -/
def tupleStabCard {n : ℕ} (i : Fin n → ℕ) : ℕ :=
  #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ i ∘ σ = i)
theorem tupleStabCard_def {n : ℕ} (i : Fin n → ℕ) :
    tupleStabCard i = #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ i ∘ σ = i) := rfl

/-- `shiftOrbitCard l` is strictly positive for every `l : Fin n → ℤ`. -/
theorem shiftOrbitCard_pos {n : ℕ} (l : Fin n → ℤ) : 0 < shiftOrbitCard l :=
  Finset.card_pos.mpr ⟨l, mem_shiftOrbit_iff.mpr ⟨1, rfl⟩⟩

/-- `shiftStabCard l` is strictly positive for every `l : Fin n → ℤ`. -/
theorem shiftStabCard_pos {n : ℕ} (l : Fin n → ℤ) : 0 < shiftStabCard l :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- `tupleStabCard i` is strictly positive for every `i : Fin n → ℕ`. -/
theorem tupleStabCard_pos {n : ℕ} (i : Fin n → ℕ) : 0 < tupleStabCard i :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Orbit–stabilizer identity: `shiftOrbitCard l * shiftStabCard l = n !`. -/
theorem shiftOrbitCard_mul_shiftStabCard {n : ℕ} (l : Fin n → ℤ) :
    shiftOrbitCard l * shiftStabCard l = n ! := by
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), l ∘ ⇑π ∈ shiftOrbit l :=
    fun π _ ↦ mem_shiftOrbit_iff.mpr ⟨π, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
  have hfiber : ∀ v ∈ shiftOrbit l,
      #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ l ∘ ⇑π = v) = shiftStabCard l := by
    intro v hv; obtain ⟨π₀, rfl⟩ := mem_shiftOrbit_iff.mp hv; rw [shiftStabCard_def]
    refine Finset.card_bij (fun π _ ↦ π * π₀⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro π hπ; rw [Finset.mem_filter] at hπ ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      change (l ∘ ⇑π) ∘ ⇑π₀⁻¹ = l; rw [hπ.2]; ext x; simp
    · intro σ hσ; rw [Finset.mem_filter] at hσ
      refine ⟨σ * π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      change (l ∘ ⇑σ) ∘ ⇑π₀ = l ∘ ⇑π₀; rw [hσ.2]
  rw [hfib, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, shiftOrbitCard_def]

end ShiftInvariants

/-! ### Preimage sets, fibers, and defect sets -/

section PreimageAndFibers

/-- Preimage finset of unordered tuples `u : Sym ℕ n` reaching `s` under some permutation of `l`.
-/
noncomputable def symPreimage {n : ℕ} (l : Fin n → ℤ) (s : Sym ℕ n) : Finset (Sym ℕ n) :=
  if (symWeightNat s : ℤ) - shiftSum l < 0 then ∅
  else (symNatLayer ((symWeightNat s : ℤ) - shiftSum l).toNat n).filter fun u ↦
    ∃ π : Equiv.Perm (Fin n), mkSymZ (fun r ↦ (symRep u r : ℤ) + l (π r)) = symNatToZ s
theorem symPreimage_def {n : ℕ} (l : Fin n → ℤ) (s : Sym ℕ n) :
    symPreimage l s = if (symWeightNat s : ℤ) - shiftSum l < 0 then ∅
      else (symNatLayer ((symWeightNat s : ℤ) - shiftSum l).toNat n).filter fun u ↦
        ∃ π : Equiv.Perm (Fin n),
          mkSymZ (fun r ↦ (symRep u r : ℤ) + l (π r)) = symNatToZ s := rfl

private lemma sum_mkSymZ_add_shift {n : ℕ} (i : Fin n → ℕ) (l : Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) :
    ((mkSymZ (fun r ↦ (i r : ℤ) + l (π r)) : Sym ℤ n) : Multiset ℤ).sum =
      (∑ r, (i r : ℤ)) + shiftSum l := by
  rw [coe_mkSymZ, Multiset.sum_coe, List.sum_ofFn, Finset.sum_add_distrib, shiftSum_def]
  congr 1; exact Fintype.sum_equiv π (fun r ↦ l (π r)) l fun _ ↦ rfl

private lemma sum_symNatToZ {n : ℕ} (s : Sym ℕ n) :
    ((symNatToZ s : Sym ℤ n) : Multiset ℤ).sum = (symWeightNat s : ℤ) := by
  rw [← mkSymNat_symRep s, symNatToZ_mkSymNat, coe_mkSymZ, Multiset.sum_coe,
    List.sum_ofFn, symWeightNat_mkSymNat, Nat.cast_sum]

@[simp, grind =] theorem mem_symPreimage_iff {n : ℕ} {l : Fin n → ℤ} {s u : Sym ℕ n} :
    u ∈ symPreimage l s ↔
      ∃ π : Equiv.Perm (Fin n), mkSymZ (fun r ↦ (symRep u r : ℤ) + l (π r)) = symNatToZ s := by
  rw [symPreimage_def]; split_ifs with hneg
  · refine ⟨fun hu ↦ by simp at hu, fun ⟨π, hπ⟩ ↦ ?_⟩
    have hsum := congrArg (fun t : Sym ℤ n ↦ (t : Multiset ℤ).sum) hπ
    rw [sum_mkSymZ_add_shift, sum_symNatToZ, ← Nat.cast_sum, sum_symRep] at hsum; omega
  · refine ⟨fun hu ↦ (Finset.mem_filter.mp hu).2, fun ⟨π, hπ⟩ ↦ ?_⟩
    have hsum := congrArg (fun t : Sym ℤ n ↦ (t : Multiset ℤ).sum) hπ
    rw [sum_mkSymZ_add_shift, sum_symNatToZ, ← Nat.cast_sum, sum_symRep] at hsum
    exact Finset.mem_filter.mpr ⟨mem_symNatLayer_iff.mpr (by omega), π, hπ⟩

/-- Membership characterization in `symPreimage l s` for an ordered tuple `mkSymNat i`. -/
theorem mkSymNat_mem_symPreimage_iff {n : ℕ} {l : Fin n → ℤ} {s : Sym ℕ n} {i : Fin n → ℕ} :
    mkSymNat i ∈ symPreimage l s ↔
      ∃ π : Equiv.Perm (Fin n), mkSymZ (fun r ↦ (i r : ℤ) + l (π r)) = symNatToZ s := by
  rw [mem_symPreimage_iff]
  obtain ⟨σ, hσ⟩ := mkSymNat_eq_iff.mp (mkSymNat_symRep (mkSymNat i))
  constructor
  · rintro ⟨π, hπ⟩; refine ⟨π * σ⁻¹, ?_⟩
    have heq : (fun r ↦ (i r : ℤ) + l ((π * σ⁻¹) r)) ∘ σ =
        fun r ↦ (symRep (mkSymNat i) r : ℤ) + l (π r) := by
      ext r; have hr := congrFun hσ r; simp [hr]
    rw [← mkSymZ_comp_perm (fun r ↦ (i r : ℤ) + l ((π * σ⁻¹) r)) σ, heq, hπ]
  · rintro ⟨π, hπ⟩; refine ⟨π * σ, ?_⟩
    have heq : (fun r ↦ (symRep (mkSymNat i) r : ℤ) + l ((π * σ) r)) =
        (fun r ↦ (i r : ℤ) + l (π r)) ∘ σ := by
      ext r; have hr := congrFun hσ r; simp [hr]
    rw [heq, mkSymZ_comp_perm, hπ]

private lemma mem_symPreimage_mkSymNat_iff_exists_sub {n : ℕ} {l : Fin n → ℤ} {j : Fin n → ℕ}
    {u : Sym ℕ n} :
    u ∈ symPreimage l (mkSymNat j) ↔
      ∃ v ∈ shiftOrbit l, (∀ r, 0 ≤ (j r : ℤ) - v r) ∧
        symNatToZ u = mkSymZ fun r ↦ (j r : ℤ) - v r := by
  rw [mem_symPreimage_iff, symNatToZ_mkSymNat]; constructor
  · rintro ⟨π, hπ⟩; obtain ⟨τ, hτ⟩ := mkSymZ_eq_iff.mp hπ
    refine ⟨l ∘ ⇑(π * τ⁻¹), mem_shiftOrbit_iff.mpr ⟨π * τ⁻¹, rfl⟩, fun r ↦ ?_, ?_⟩
    · have htr := congrFun hτ (τ⁻¹ r); have h1 : τ (τ⁻¹ r) = r := by simp
      have h2 : (l ∘ ⇑(π * τ⁻¹)) r = l (π (τ⁻¹ r)) := by simp
      simp only [Function.comp_apply, h1] at htr
      have hnonneg : (0 : ℤ) ≤ (symRep u (τ⁻¹ r) : ℤ) := Int.natCast_nonneg _; omega
    · rw [← mkSymNat_symRep u, symNatToZ_mkSymNat]
      refine mkSymZ_eq_iff.mpr ⟨τ, funext fun r ↦ ?_⟩
      have htr := congrFun hτ r; have h1 : l ((π * τ⁻¹) (τ r)) = l (π r) := by simp
      simp only [Function.comp_apply] at htr ⊢; omega
  · rintro ⟨v, hv, _, hu⟩; obtain ⟨σ, rfl⟩ := mem_shiftOrbit_iff.mp hv
    rw [← mkSymNat_symRep u, symNatToZ_mkSymNat] at hu
    obtain ⟨τ, hτ⟩ := mkSymZ_eq_iff.mp hu
    refine ⟨σ * τ, mkSymZ_eq_iff.mpr ⟨τ, funext fun r ↦ ?_⟩⟩
    have htr := congrFun hτ r; simp only [Function.comp_apply, Equiv.Perm.coe_mul] at htr ⊢; omega

/-- Upper bound `#(symPreimage l s) ≤ shiftOrbitCard l`. -/
theorem card_symPreimage_le {n : ℕ} (l : Fin n → ℤ) (s : Sym ℕ n) :
    #(symPreimage l s) ≤ shiftOrbitCard l := by
  let f : (Fin n → ℤ) → Sym ℕ n := fun v ↦ mkSymNat fun r ↦ ((symRep s r : ℤ) - v r).toNat
  have hsub : symPreimage l s ⊆ (shiftOrbit l).image f := by
    intro u hu; rw [← mkSymNat_symRep s] at hu
    obtain ⟨v, hv, hnn, hu⟩ := mem_symPreimage_mkSymNat_iff_exists_sub.mp hu
    refine Finset.mem_image.mpr ⟨v, hv, symNatToZ_injective ?_⟩
    rw [hu, symNatToZ_mkSymNat]; congr 1; ext r; exact Int.toNat_of_nonneg (hnn r)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (shiftOrbitCard_def l).symm)

/-- Fiber of unordered tuples `s : Sym ℕ n` of weight `r` with `#(symPreimage l s) = m`. -/
noncomputable def symFiber {n : ℕ} (l : Fin n → ℤ) (r : ℤ) (m : ℕ) : Finset (Sym ℕ n) :=
  if 0 ≤ r then (symNatLayer r.toNat n).filter fun s ↦ #(symPreimage l s) = m else ∅
theorem symFiber_def {n : ℕ} (l : Fin n → ℤ) (r : ℤ) (m : ℕ) :
    symFiber l r m =
      if 0 ≤ r then (symNatLayer r.toNat n).filter fun s ↦ #(symPreimage l s) = m else ∅ := rfl

@[simp, grind =] theorem mem_symFiber_iff {n : ℕ} {l : Fin n → ℤ} {r : ℤ} {m : ℕ}
    {s : Sym ℕ n} : s ∈ symFiber l r m ↔ (symWeightNat s : ℤ) = r ∧ #(symPreimage l s) = m := by
  rw [symFiber_def]; split_ifs with hr
  · simp only [Finset.mem_filter, mem_symNatLayer_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  · exact ⟨fun h ↦ by simp at h, fun ⟨h, _⟩ ↦ by omega⟩

/-- Distinct fiber indices give disjoint `symFiber` sets. -/
theorem disjoint_symFiber {n : ℕ} (l : Fin n → ℤ) (r : ℤ) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    Disjoint (symFiber l r m₁) (symFiber l r m₂) := by
  rw [Finset.disjoint_left]; intro s h₁ h₂
  exact hm (((mem_symFiber_iff.mp h₁).2).symm.trans (mem_symFiber_iff.mp h₂).2)

/-- Pairwise disjointness of `symFiber l r` over any set `S : Set ℕ`. -/
theorem pairwiseDisjoint_symFiber {n : ℕ} (l : Fin n → ℤ) (r : ℤ) (S : Set ℕ) :
    S.PairwiseDisjoint (symFiber l r) := fun _ _ _ _ h ↦ disjoint_symFiber l r h

/-- Disjoint union of `symFiber l (k : ℤ) m` over `0 ≤ m ≤ shiftOrbitCard l` recovers
`symNatLayer k n`. -/
theorem biUnion_symFiber_eq_symNatLayer {n : ℕ} (l : Fin n → ℤ) (k : ℕ) :
    (Finset.range (shiftOrbitCard l + 1)).biUnion (symFiber l (k : ℤ)) = symNatLayer k n := by
  ext s; simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, mem_symFiber_iff,
    mem_symNatLayer_iff]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ Int.ofNat.inj h,
    fun h ↦ ⟨#(symPreimage l s), card_symPreimage_le l s, congrArg Nat.cast h, rfl⟩⟩

/-- Nonnegative-integer version of `biUnion_symFiber_eq_symNatLayer`. -/
theorem biUnion_symFiber_eq_symNatLayer_of_nonneg {n : ℕ} (l : Fin n → ℤ) {r : ℤ} (hr : 0 ≤ r) :
    (Finset.range (shiftOrbitCard l + 1)).biUnion (symFiber l r) = symNatLayer r.toNat n := by
  have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  conv_lhs => rw [← hr_eq]
  exact biUnion_symFiber_eq_symNatLayer l r.toNat

/-- Ordered defect set of tuples `i : Fin n → ℕ` summing to `k` with strictly submaximal
preimage cardinality `#(symPreimage l (mkSymNat i)) < shiftOrbitCard l`. -/
noncomputable def symDefectOrdered {n : ℕ} (l : Fin n → ℤ) (k : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.Nat.antidiagonalTuple n k).filter fun i ↦ #(symPreimage l (mkSymNat i)) < shiftOrbitCard l
theorem symDefectOrdered_def {n : ℕ} (l : Fin n → ℤ) (k : ℕ) :
    symDefectOrdered l k = (Finset.Nat.antidiagonalTuple n k).filter fun i ↦
      #(symPreimage l (mkSymNat i)) < shiftOrbitCard l := rfl

@[simp, grind =] theorem mem_symDefectOrdered_iff {n : ℕ} {l : Fin n → ℤ} {k : ℕ}
    {i : Fin n → ℕ} : i ∈ symDefectOrdered l k ↔
      ∑ r, i r = k ∧ #(symPreimage l (mkSymNat i)) < shiftOrbitCard l := by
  simp [symDefectOrdered_def, Finset.Nat.mem_antidiagonalTuple]

/-- Unordered defect set of tuples `s : Sym ℕ n` of weight `k` with strictly submaximal
preimage cardinality `#(symPreimage l s) < shiftOrbitCard l`. -/
noncomputable def symDefect {n : ℕ} (l : Fin n → ℤ) (k : ℤ) : Finset (Sym ℕ n) :=
  if 0 ≤ k then (symNatLayer k.toNat n).filter fun s ↦ #(symPreimage l s) < shiftOrbitCard l
  else ∅
theorem symDefect_def {n : ℕ} (l : Fin n → ℤ) (k : ℤ) :
    symDefect l k = if 0 ≤ k then
      (symNatLayer k.toNat n).filter fun s ↦ #(symPreimage l s) < shiftOrbitCard l
    else ∅ := rfl

@[simp, grind =] theorem mem_symDefect_iff {n : ℕ} {l : Fin n → ℤ} {k : ℤ} {s : Sym ℕ n} :
    s ∈ symDefect l k ↔ (symWeightNat s : ℤ) = k ∧ #(symPreimage l s) < shiftOrbitCard l := by
  rw [symDefect_def]; split_ifs with hk
  · simp only [Finset.mem_filter, mem_symNatLayer_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  · exact ⟨fun h ↦ by simp at h, fun ⟨h, _⟩ ↦ by omega⟩

/-- Every submaximal fiber `symFiber l r m` (`m < shiftOrbitCard l`) lies in `symDefect l r`. -/
theorem symFiber_subset_symDefect {n : ℕ} (l : Fin n → ℤ) (r : ℤ) {m : ℕ}
    (hm : m < shiftOrbitCard l) : symFiber l r m ⊆ symDefect l r := fun _ hs ↦
  let ⟨h1, h2⟩ := mem_symFiber_iff.mp hs; mem_symDefect_iff.mpr ⟨h1, h2 ▸ hm⟩

/-- Cardinality of `symDefect l (k : ℤ)` is bounded above by `#(symDefectOrdered l k)`. -/
theorem card_symDefect_le_card_symDefectOrdered {n : ℕ} (l : Fin n → ℤ) (k : ℕ) :
    #(symDefect l (k : ℤ)) ≤ #(symDefectOrdered l k) := by
  refine Finset.card_le_card_of_injOn symRep ?_ (fun _ _ _ _ h ↦ symRep_injective h)
  intro s hs; rw [Finset.mem_coe, mem_symDefect_iff] at hs
  rw [Finset.mem_coe, mem_symDefectOrdered_iff, sum_symRep, mkSymNat_symRep]
  exact ⟨Int.ofNat.inj hs.1, hs.2⟩

end PreimageAndFibers

/-! ### Defect bounds, injectivity of maximal fibers, and stabilizer bounds -/

section DefectAndStabilizerBounds

private lemma card_subtype_ne_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Fintype.card {t : Fin n // t ≠ a ∧ t ≠ b} = n - 2 := by
  have heq : Fintype.card {t : Fin n // t ≠ a ∧ t ≠ b} =
      Fintype.card {t : Fin n // t ∉ ({a, b} : Finset (Fin n))} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun t ↦ by simp [not_or])
  rw [heq, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hab]

private lemma eq_of_antidiagonal_ne_two {n k : ℕ} {a b : Fin n} (hab : a ≠ b)
    {i₁ i₂ : Fin n → ℕ} (h₁ : ∑ t, i₁ t = k) (h₂ : ∑ t, i₂ t = k)
    (hrest : ∀ t : {t : Fin n // t ≠ a ∧ t ≠ b}, i₁ t.1 = i₂ t.1)
    (hdiff : i₁ a = i₂ a ∨ (i₁ a : ℤ) - (i₁ b : ℤ) = (i₂ a : ℤ) - (i₂ b : ℤ)) : i₁ = i₂ := by
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hsum_eq : i₁ a + i₁ b + ∑ t ∈ (Finset.univ.erase a).erase b, i₁ t =
      i₂ a + i₂ b + ∑ t ∈ (Finset.univ.erase a).erase b, i₂ t := by
    rw [add_assoc, Finset.add_sum_erase _ i₁ hb_mem, Finset.add_sum_erase _ i₁ (Finset.mem_univ a),
      add_assoc, Finset.add_sum_erase _ i₂ hb_mem, Finset.add_sum_erase _ i₂ (Finset.mem_univ a),
      h₁, h₂]
  have hrest_sum : ∑ t ∈ (Finset.univ.erase a).erase b, i₁ t =
      ∑ t ∈ (Finset.univ.erase a).erase b, i₂ t := Finset.sum_congr rfl fun t ht ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at ht; exact hrest ⟨t, ht.2.1, ht.1⟩
  have hab_eq : i₁ a = i₂ a ∧ i₁ b = i₂ b := by rcases hdiff with h | h <;> omega
  ext x; by_cases hxa : x = a
  · subst hxa; exact hab_eq.1
  · by_cases hxb : x = b
    · subst hxb; exact hab_eq.2
    · exact hrest ⟨x, hxa, hxb⟩

private lemma card_antidiagonalTuple_filter_coord_le {n : ℕ} (hn : 2 ≤ n) (r c : ℕ)
    (j₀ : Fin n) :
    #((Finset.Nat.antidiagonalTuple n r).filter fun i ↦ i j₀ ≤ c) ≤
      (c + 1) * (r + 1) ^ (n - 2) := by
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨b₀, hb₀⟩ := exists_ne j₀
  let R := {t : Fin n // t ≠ j₀ ∧ t ≠ b₀}
  let target : Finset (ℕ × (R → ℕ)) :=
    Finset.range (c + 1) ×ˢ Fintype.piFinset fun _ : R ↦ Finset.range (r + 1)
  have hle : #((Finset.Nat.antidiagonalTuple n r).filter fun i ↦ i j₀ ≤ c) ≤ #target := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (i j₀, fun t : R ↦ i t.1)) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
        dsimp only; omega), Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ?_)⟩)
      rw [← hi.1]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t.1)
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi₁ hi₂
      exact eq_of_antidiagonal_ne_two hb₀.symm hi₁.1 hi₂.1
        (congrFun (congrArg Prod.snd heq)) (Or.inl (congrArg Prod.fst heq))
  refine hle.trans_eq ?_
  rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Finset.card_range, card_subtype_ne_two hb₀.symm]

private lemma card_biUnion_antidiagonalTuple_coord_le {n : ℕ} (hn : 2 ≤ n) (r c : ℕ) :
    #((Finset.univ : Finset (Fin n)).biUnion fun m ↦
        (Finset.Nat.antidiagonalTuple n r).filter fun i ↦ i m ≤ c) ≤
      n * (c + 1) * (r + 1) ^ (n - 2) := by
  calc #((Finset.univ : Finset (Fin n)).biUnion fun m ↦
          (Finset.Nat.antidiagonalTuple n r).filter fun i ↦ i m ≤ c)
      ≤ ∑ m : Fin n, #((Finset.Nat.antidiagonalTuple n r).filter fun i ↦ i m ≤ c) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _m : Fin n, (c + 1) * (r + 1) ^ (n - 2) :=
        Finset.sum_le_sum fun m _ ↦ card_antidiagonalTuple_filter_coord_le hn r c m
    _ = n * (c + 1) * (r + 1) ^ (n - 2) := by simp [Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma card_antidiagonalTuple_filter_diff_eq {n : ℕ} (k : ℕ) {a b : Fin n} (hab : a ≠ b)
    (d : ℤ) :
    #((Finset.Nat.antidiagonalTuple n k).filter fun i ↦ (i a : ℤ) - (i b : ℤ) = d) ≤
      (k + 1) ^ (n - 2) := by
  let R := {t : Fin n // t ≠ a ∧ t ≠ b}
  let target : Finset (R → ℕ) := Fintype.piFinset fun _ : R ↦ Finset.range (k + 1)
  have hle :
      #((Finset.Nat.antidiagonalTuple n k).filter fun i ↦ (i a : ℤ) - (i b : ℤ) = d) ≤
        #target := by
    refine Finset.card_le_card_of_injOn (fun i (t : R) ↦ i t.1) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi
      refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun t ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le ?_))
      rw [← hi.1]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t.1)
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi₁ hi₂
      exact eq_of_antidiagonal_ne_two hab hi₁.1 hi₂.1 (congrFun heq)
        (Or.inr (hi₁.2.trans hi₂.2.symm))
  refine hle.trans_eq ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_range,
    card_subtype_ne_two hab]

private lemma exists_diff_eq_of_forall_sub_nonneg {n : ℕ} (l : Fin n → ℤ) {i : Fin n → ℕ}
    (hnn : ∀ j : Fin n, ∀ π : Equiv.Perm (Fin n), 0 ≤ (i j : ℤ) - l (π j))
    (hlt : #(symPreimage l (mkSymNat i)) < shiftOrbitCard l) :
    ∃ (τ σ : Equiv.Perm (Fin n)) (a b : Fin n),
      a ≠ b ∧ (i a : ℤ) - l (τ a) = (i b : ℤ) - l (σ b) := by
  let f : (Fin n → ℤ) → Sym ℕ n := fun v ↦ mkSymNat fun r ↦ ((i r : ℤ) - v r).toNat
  have hsub : (shiftOrbit l).image f ⊆ symPreimage l (mkSymNat i) := by
    intro u hu; obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu
    obtain ⟨π, hπ⟩ := mem_shiftOrbit_iff.mp hv; rw [← hvu, ← hπ]
    refine mkSymNat_mem_symPreimage_iff.mpr ⟨π, ?_⟩
    rw [symNatToZ_mkSymNat]; congr 1; ext r
    simp only [Function.comp_apply]; rw [Int.toNat_of_nonneg (hnn r π)]; ring
  have hcard : #((shiftOrbit l).image f) < #(shiftOrbit l) :=
    (Finset.card_le_card hsub).trans_lt (hlt.trans_eq (shiftOrbitCard_def l))
  have hnot_inj : ∃ v₁ ∈ shiftOrbit l, ∃ v₂ ∈ shiftOrbit l, v₁ ≠ v₂ ∧ f v₁ = f v₂ := by
    by_contra hcon; push Not at hcon
    exact hcard.ne (Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦
      by_contra fun hne' ↦ hcon v₁ hv₁ v₂ hv₂ hne' heq)
  obtain ⟨v₁, hv₁, v₂, hv₂, hne, hφ⟩ := hnot_inj
  obtain ⟨τ, hτ⟩ := mem_shiftOrbit_iff.mp hv₁
  obtain ⟨σ, hσ⟩ := mem_shiftOrbit_iff.mp hv₂
  rw [← hτ, ← hσ] at hne hφ
  have hz : mkSymZ (fun r ↦ (i r : ℤ) - l (τ r)) = mkSymZ (fun r ↦ (i r : ℤ) - l (σ r)) := by
    have hz0 := congrArg symNatToZ hφ
    rw [symNatToZ_mkSymNat, symNatToZ_mkSymNat] at hz0
    convert hz0 using 2 <;> ext r <;> exact (Int.toNat_of_nonneg (hnn r _)).symm
  obtain ⟨ρ, hρ⟩ := mkSymZ_eq_iff.mp hz
  have hρ_ne : ∃ a : Fin n, ρ a ≠ a := by
    by_contra hcon; push Not at hcon; apply hne; ext a
    have ha := congrFun hρ a; simp only [Function.comp_apply, hcon a] at ha ⊢; omega
  obtain ⟨a, ha⟩ := hρ_ne
  exact ⟨τ, σ, a, ρ a, ha.symm, congrFun hρ a⟩

/-- Upper bound `#(symDefectOrdered l k) ≤ M * k ^ (n - 2)` for `1 ≤ k`. -/
theorem card_symDefectOrdered_le {n : ℕ} (l : Fin n → ℤ) :
    ∃ M > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → (#(symDefectOrdered l k) : ℝ) ≤ M * (k : ℝ) ^ (n - 2) := by
  classical
  by_cases hn : n < 2
  · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
    have hcard : #(symDefectOrdered l k) ≤ 1 := by
      have hsub := Finset.card_le_card (Finset.filter_subset
        (fun i ↦ #(symPreimage l (mkSymNat i)) < shiftOrbitCard l)
        (Finset.Nat.antidiagonalTuple n k))
      rw [← Combinatorics.orderedPartCount_eq_card_antidiagonalTuple] at hsub
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hn) with rfl | rfl
      · rw [Combinatorics.orderedPartCount_zero_right,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hsub
        exact hsub.trans (Nat.zero_le 1)
      · rw [Combinatorics.orderedPartCount_one_right] at hsub; exact hsub
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ (n - 2) := by rw [show n - 2 = 0 by omega, pow_zero]
    exact (Nat.cast_le.mpr hcard).trans (by simpa using hpow)
  · have hn2 : 2 ≤ n := not_lt.mp hn
    let h : ℕ := Finset.univ.sup fun r : Fin n ↦ (l r).natAbs
    let Mnat : ℕ := (n * (h + 1) + (n !) * (n !) * (n * n) + 1) * 2 ^ (n - 2)
    refine ⟨(Mnat : ℝ), by positivity, fun k hk ↦ ?_⟩
    let Bk := (symDefectOrdered l k).filter fun i ↦
      ∃ (j : Fin n) (π : Equiv.Perm (Fin n)), (i j : ℤ) - l (π j) < 0
    let Dk := (symDefectOrdered l k).filter fun i ↦
      ∀ (j : Fin n) (π : Equiv.Perm (Fin n)), 0 ≤ (i j : ℤ) - l (π j)
    have hsplit : symDefectOrdered l k ⊆ Bk ∪ Dk := fun i hi ↦ by
      by_cases hneg : ∃ (j : Fin n) (π : Equiv.Perm (Fin n)), (i j : ℤ) - l (π j) < 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hneg⟩)
      · push Not at hneg; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hneg⟩)
    have hBk_sub : Bk ⊆ (Finset.univ : Finset (Fin n)).biUnion fun j₀ ↦
        (Finset.Nat.antidiagonalTuple n k).filter fun i ↦ i j₀ ≤ h := by
      intro i hi; obtain ⟨hi_def, j₀, π, hj₀⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi_def).1, ?_⟩⟩
      have hle : (l (π j₀)).natAbs ≤ h :=
        Finset.le_sup (f := fun r : Fin n ↦ (l r).natAbs) (Finset.mem_univ (π j₀))
      omega
    have hBk_card : #Bk ≤ n * (h + 1) * (k + 1) ^ (n - 2) :=
      (Finset.card_le_card hBk_sub).trans (card_biUnion_antidiagonalTuple_coord_le hn2 k h)
    let permPairs : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := Finset.univ ×ˢ Finset.univ
    let idxPairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    have hDk_sub : Dk ⊆ (permPairs ×ˢ idxPairs).biUnion fun p ↦
        (Finset.Nat.antidiagonalTuple n k).filter fun i ↦
          (i p.2.1 : ℤ) - (i p.2.2 : ℤ) = l (p.1.1 p.2.1) - l (p.1.2 p.2.2) := by
      intro i hi; obtain ⟨hi_def, hnn⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi_anti, hlt⟩ := Finset.mem_filter.mp hi_def
      obtain ⟨τ, σ, a, b, hab, heq⟩ := exists_diff_eq_of_forall_sub_nonneg l hnn hlt
      refine Finset.mem_biUnion.mpr ⟨((τ, σ), (a, b)), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
           Finset.mem_univ _⟩, hab⟩⟩,
        Finset.mem_filter.mpr ⟨hi_anti, ?_⟩⟩
      dsimp only; omega
    have hDk_card : #Dk ≤ (n !) * (n !) * (n * n) * (k + 1) ^ (n - 2) := by
      calc #Dk ≤ #((permPairs ×ˢ idxPairs).biUnion fun p ↦
              (Finset.Nat.antidiagonalTuple n k).filter fun i ↦
                (i p.2.1 : ℤ) - (i p.2.2 : ℤ) = l (p.1.1 p.2.1) - l (p.1.2 p.2.2)) :=
            Finset.card_le_card hDk_sub
        _ ≤ ∑ p ∈ permPairs ×ˢ idxPairs, #((Finset.Nat.antidiagonalTuple n k).filter fun i ↦
              (i p.2.1 : ℤ) - (i p.2.2 : ℤ) = l (p.1.1 p.2.1) - l (p.1.2 p.2.2)) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ permPairs ×ˢ idxPairs, (k + 1) ^ (n - 2) :=
            Finset.sum_le_sum fun p hp ↦ card_antidiagonalTuple_filter_diff_eq k
              (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2 _
        _ = #(permPairs ×ˢ idxPairs) * (k + 1) ^ (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (n !) * (n !) * (n * n) * (k + 1) ^ (n - 2) := by
            refine Nat.mul_le_mul_right _ ?_
            rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_perm,
              Fintype.card_fin]
            exact Nat.mul_le_mul_left _
              ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
    have hpow : (k + 1) ^ (n - 2) ≤ 2 ^ (n - 2) * k ^ (n - 2) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) (n - 2)
    have hnat : #(symDefectOrdered l k) ≤ Mnat * k ^ (n - 2) := by
      calc #(symDefectOrdered l k) ≤ #(Bk ∪ Dk) := Finset.card_le_card hsplit
        _ ≤ #Bk + #Dk := Finset.card_union_le Bk Dk
        _ ≤ n * (h + 1) * (k + 1) ^ (n - 2) + (n !) * (n !) * (n * n) * (k + 1) ^ (n - 2) :=
            add_le_add hBk_card hDk_card
        _ = (n * (h + 1) + (n !) * (n !) * (n * n)) * (k + 1) ^ (n - 2) := by rw [add_mul]
        _ ≤ (n * (h + 1) + (n !) * (n !) * (n * n) + 1) * (k + 1) ^ (n - 2) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ (n * (h + 1) + (n !) * (n !) * (n * n) + 1) * (2 ^ (n - 2) * k ^ (n - 2)) :=
            Nat.mul_le_mul_left _ hpow
        _ = Mnat * k ^ (n - 2) := by simp [Mnat, mul_assoc]
    exact_mod_cast hnat

/-- Upper bound `#(symDefect l (k : ℤ)) ≤ M * k ^ (n - 2)` for `1 ≤ k`. -/
theorem card_symDefect_le {n : ℕ} (l : Fin n → ℤ) :
    ∃ M > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → (#(symDefect l (k : ℤ)) : ℝ) ≤ M * (k : ℝ) ^ (n - 2) := by
  obtain ⟨M, hMpos, hM⟩ := card_symDefectOrdered_le l
  exact ⟨M, hMpos, fun k hk ↦
    (Nat.cast_le.mpr (card_symDefect_le_card_symDefectOrdered l k)).trans (hM k hk)⟩

/-- If `l` is non-constant and `j` has two equal coordinates, then the quotient image
`{mkSymZ (fun r ↦ (j r : ℤ) - l (π r)) : π ∈ Σ_n}` has cardinality at most `shiftOrbitCard l - 1`.
-/
theorem card_image_mkSymZ_sub_le_sub_one_of_eq {n : ℕ} {l : Fin n → ℤ}
    (hl : ∃ a b : Fin n, l a ≠ l b) {j : Fin n → ℕ}
    (hj : ∃ s₀ t₀ : Fin n, s₀ ≠ t₀ ∧ j s₀ = j t₀) :
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).image fun π ↦
      mkSymZ fun r ↦ (j r : ℤ) - l (π r)) ≤ shiftOrbitCard l - 1 := by
  obtain ⟨s₀, t₀, hst, hjst⟩ := hj
  let T : (Fin n → ℤ) → Sym ℤ n := fun v ↦ mkSymZ fun r ↦ (j r : ℤ) - v r
  have himg_eq :
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).image fun π ↦
        mkSymZ fun r ↦ (j r : ℤ) - l (π r)) = (shiftOrbit l).image T := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_shiftOrbit_iff]
    constructor
    · rintro ⟨π, rfl⟩; exact ⟨l ∘ π, ⟨π, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨π, rfl⟩, rfl⟩; exact ⟨π, rfl⟩
  have hcoll : ∃ v₁ ∈ shiftOrbit l, ∃ v₂ ∈ shiftOrbit l, v₁ ≠ v₂ ∧ T v₁ = T v₂ := by
    by_cases hls : l s₀ = l t₀
    · obtain ⟨a, b, hab⟩ := hl
      have hr₀ : ∃ r₀ : Fin n, l r₀ ≠ l s₀ :=
        if has : l a = l s₀ then ⟨b, fun hbs ↦ hab (has.trans hbs.symm)⟩ else ⟨a, has⟩
      obtain ⟨r₀, hr₀⟩ := hr₀
      have hrs : r₀ ≠ s₀ := fun h ↦ hr₀ (h ▸ rfl)
      have hrt : r₀ ≠ t₀ := fun h ↦ hr₀ (h ▸ hls.symm)
      let π₁ := Equiv.swap r₀ s₀; let π₂ := Equiv.swap r₀ t₀
      refine ⟨l ∘ π₁, mem_shiftOrbit_iff.mpr ⟨π₁, rfl⟩,
        l ∘ π₂, mem_shiftOrbit_iff.mpr ⟨π₂, rfl⟩, ?_, ?_⟩
      · intro hveq; have hval := congrFun hveq s₀
        simp only [Function.comp_apply, π₁, π₂, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hrs.symm hst] at hval; exact hr₀ hval
      · refine (mkSymZ_comp_perm (fun r ↦ (j r : ℤ) - (l ∘ π₁) r) (Equiv.swap s₀ t₀)).symm.trans ?_
        congr 1; ext r; simp only [Function.comp_apply, π₁, π₂]
        by_cases hrs' : r = s₀
        · rw [hrs', Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hrs.symm hst,
            Equiv.swap_apply_of_ne_of_ne hrt.symm hst.symm, hjst, hls]
        · by_cases hrt' : r = t₀
          · rw [hrt', Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_right, hjst]
          · by_cases hrr' : r = r₀
            · rw [hrr', Equiv.swap_apply_of_ne_of_ne hrs hrt, Equiv.swap_apply_left,
                Equiv.swap_apply_left, hls]
            · rw [Equiv.swap_apply_of_ne_of_ne hrs' hrt', Equiv.swap_apply_of_ne_of_ne hrr' hrs',
                Equiv.swap_apply_of_ne_of_ne hrr' hrt']
    · let π₂ := Equiv.swap s₀ t₀
      refine ⟨l, mem_shiftOrbit_iff.mpr ⟨1, rfl⟩, l ∘ π₂, mem_shiftOrbit_iff.mpr ⟨π₂, rfl⟩, ?_, ?_⟩
      · intro hveq; have hval := congrFun hveq s₀
        simp only [Function.comp_apply, π₂, Equiv.swap_apply_left] at hval; exact hls hval
      · refine (mkSymZ_comp_perm (fun r ↦ (j r : ℤ) - l r) π₂).symm.trans ?_
        congr 1; ext r; simp only [Function.comp_apply, π₂]
        by_cases hrs' : r = s₀
        · subst hrs'; simp [Equiv.swap_apply_left, hjst]
        · by_cases hrt' : r = t₀
          · subst hrt'; simp [Equiv.swap_apply_right, hjst]
          · simp [Equiv.swap_apply_of_ne_of_ne hrs' hrt']
  obtain ⟨v₁, hv₁, v₂, hv₂, hne, heq⟩ := hcoll
  have himg : (shiftOrbit l).image T ⊆ ((shiftOrbit l).erase v₁).image T := by
    intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    by_cases hvv₁ : v = v₁
    · subst hvv₁; exact Finset.mem_image.mpr ⟨v₂, Finset.mem_erase.mpr ⟨hne.symm, hv₂⟩, heq.symm⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvv₁, hv⟩, rfl⟩
  rw [himg_eq]
  calc #((shiftOrbit l).image T)
      ≤ #(((shiftOrbit l).erase v₁).image T) := Finset.card_le_card himg
    _ ≤ #((shiftOrbit l).erase v₁) := Finset.card_image_le
    _ = shiftOrbitCard l - 1 := by rw [Finset.card_erase_of_mem hv₁, shiftOrbitCard_def]

/-- If `l` is non-constant and `j` has two equal coordinates, then
`#(symPreimage l (mkSymNat j)) ≤ shiftOrbitCard l - 1`. -/
theorem card_symPreimage_le_sub_one_of_eq {n : ℕ} {l : Fin n → ℤ} (hl : ∃ a b : Fin n, l a ≠ l b)
    {j : Fin n → ℕ} (hj : ∃ s₀ t₀ : Fin n, s₀ ≠ t₀ ∧ j s₀ = j t₀) :
    #(symPreimage l (mkSymNat j)) ≤ shiftOrbitCard l - 1 := by
  have hsub : (symPreimage l (mkSymNat j)).image symNatToZ ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun π ↦
        mkSymZ fun r ↦ (j r : ℤ) - l (π r) := by
    intro _ hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, _, hvu⟩ := mem_symPreimage_mkSymNat_iff_exists_sub.mp hu
    obtain ⟨π, rfl⟩ := mem_shiftOrbit_iff.mp hv
    exact Finset.mem_image.mpr ⟨π, Finset.mem_univ _, hvu.symm⟩
  calc #(symPreimage l (mkSymNat j))
      = #((symPreimage l (mkSymNat j)).image symNatToZ) :=
        (Finset.card_image_of_injective _ symNatToZ_injective).symm
    _ ≤ #((Finset.univ : Finset (Equiv.Perm (Fin n))).image fun π ↦
          mkSymZ fun r ↦ (j r : ℤ) - l (π r)) := Finset.card_le_card hsub
    _ ≤ shiftOrbitCard l - 1 := card_image_mkSymZ_sub_le_sub_one_of_eq hl hj

/-- If `l` is non-constant and `s` lies in the maximal-orbit fiber
`symFiber l r (shiftOrbitCard l)`, then `symRep s` is injective. -/
theorem injective_symRep_of_mem_symFiber_max {n : ℕ} {l : Fin n → ℤ}
    (hl : ∃ a b : Fin n, l a ≠ l b) {r : ℤ} {s : Sym ℕ n}
    (hs : s ∈ symFiber l r (shiftOrbitCard l)) : Function.Injective (symRep s) := by
  by_contra hninj
  obtain ⟨s₀, t₀, heq, hne⟩ : ∃ s₀ t₀ : Fin n, symRep s s₀ = symRep s t₀ ∧ s₀ ≠ t₀ := by
    simpa [Function.Injective] using hninj
  have hle := card_symPreimage_le_sub_one_of_eq hl ⟨s₀, t₀, hne, heq⟩
  rw [mkSymNat_symRep, (mem_symFiber_iff.mp hs).2] at hle
  have hpos := shiftOrbitCard_pos l; omega

/-- Permutation fiber `{π ∈ Σ_n : mkSymZ (i + l ∘ π) = mkSymZ j}`. -/
def permFixing {n : ℕ} (l : Fin n → ℤ) (j i : Fin n → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ mkSymZ (fun r ↦ (i r : ℤ) + l (π r)) = mkSymZ fun r ↦ (j r : ℤ)
theorem permFixing_def {n : ℕ} (l : Fin n → ℤ) (j i : Fin n → ℕ) :
    permFixing l j i = Finset.univ.filter fun π ↦
      mkSymZ (fun r ↦ (i r : ℤ) + l (π r)) = mkSymZ fun r ↦ (j r : ℤ) := rfl

@[simp, grind =] theorem mem_permFixing_iff {n : ℕ} {l : Fin n → ℤ} {j i : Fin n → ℕ}
    {π : Equiv.Perm (Fin n)} :
    π ∈ permFixing l j i ↔ mkSymZ (fun r ↦ (i r : ℤ) + l (π r)) = mkSymZ fun r ↦ (j r : ℤ) := by
  simp [permFixing_def]

/-- Characterization of `permFixing l (symRep s) i` in terms of `symNatToZ s`. -/
theorem permFixing_symRep {n : ℕ} (l : Fin n → ℤ) (s : Sym ℕ n) (i : Fin n → ℕ) :
    permFixing l (symRep s) i =
      Finset.univ.filter fun π ↦ mkSymZ (fun r ↦ (i r : ℤ) + l (π r)) = symNatToZ s := by
  ext π; rw [mem_permFixing_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    ← symNatToZ_mkSymNat, mkSymNat_symRep]

/-- `permFixing l j i` depends on `j` only through `mkSymNat j`. -/
theorem permFixing_eq_of_mkSymNat_eq {n : ℕ} (l : Fin n → ℤ) {j₁ j₂ i : Fin n → ℕ}
    (h : mkSymNat j₁ = mkSymNat j₂) : permFixing l j₁ i = permFixing l j₂ i := by
  have hz : mkSymZ (fun r ↦ (j₁ r : ℤ)) = mkSymZ (fun r ↦ (j₂ r : ℤ)) := by
    rw [← symNatToZ_mkSymNat, ← symNatToZ_mkSymNat, h]
  ext π; simp only [mem_permFixing_iff, hz]

/-- `permFixing l j i` is nonempty if and only if `mkSymNat i ∈ symPreimage l (mkSymNat j)`. -/
theorem permFixing_nonempty_iff_mem_symPreimage {n : ℕ} (l : Fin n → ℤ) (j i : Fin n → ℕ) :
    (permFixing l j i).Nonempty ↔ mkSymNat i ∈ symPreimage l (mkSymNat j) := by
  rw [mkSymNat_mem_symPreimage_iff, symNatToZ_mkSymNat]
  exact ⟨fun ⟨π, hπ⟩ ↦ ⟨π, mem_permFixing_iff.mp hπ⟩,
    fun ⟨π, hπ⟩ ↦ ⟨π, mem_permFixing_iff.mpr hπ⟩⟩

/-- Stabilizer lower bound: when `j` is injective and `mkSymNat i ∈ symPreimage l (mkSymNat j)`,
`tupleStabCard i * shiftStabCard l ≤ #(permFixing l j i)`. -/
theorem tupleStabCard_mul_shiftStabCard_le_card_permFixing {n : ℕ} {l : Fin n → ℤ}
    {j i : Fin n → ℕ} (hj : Function.Injective j) (hi : mkSymNat i ∈ symPreimage l (mkSymNat j)) :
    tupleStabCard i * shiftStabCard l ≤ #(permFixing l j i) := by
  obtain ⟨π₀, hπ₀⟩ := (permFixing_nonempty_iff_mem_symPreimage l j i).mpr hi
  obtain ⟨ρ₀, hρ₀⟩ := mkSymZ_eq_iff.mp (mem_permFixing_iff.mp hπ₀)
  rw [tupleStabCard_def, shiftStabCard_def, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ p.2 * π₀ * p.1) ?_ ?_
  · rintro ⟨σ, τ⟩ hp; obtain ⟨hσ, hτ⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_filter] at hσ hτ; refine Finset.mem_coe.mpr (mem_permFixing_iff.mpr ?_)
    have hcomp : (fun r ↦ (i r : ℤ) + l ((τ * π₀ * σ) r)) =
        (fun r ↦ (i r : ℤ) + l (π₀ r)) ∘ σ := by
      ext r; have hiσ := congrFun hσ.2 r; have hlτ := congrFun hτ.2 (π₀ (σ r))
      simp only [Function.comp_apply, Equiv.Perm.coe_mul] at hiσ hlτ ⊢; rw [hiσ, hlτ]
    rw [hcomp, mkSymZ_comp_perm]; exact mem_permFixing_iff.mp hπ₀
  · rintro ⟨σ₁, τ₁⟩ hp₁ ⟨σ₂, τ₂⟩ hp₂ heq
    dsimp only at heq
    obtain ⟨hσ₁, hτ₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨hσ₂, hτ₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    rw [Finset.mem_filter] at hσ₁ hτ₁ hσ₂ hτ₂
    have hconj : π₀ * (σ₂ * σ₁⁻¹) = (τ₂⁻¹ * τ₁) * π₀ := by
      calc π₀ * (σ₂ * σ₁⁻¹) = (τ₂⁻¹ * (τ₂ * π₀ * σ₂)) * σ₁⁻¹ := by group
        _ = (τ₂⁻¹ * (τ₁ * π₀ * σ₁)) * σ₁⁻¹ := by rw [heq]
        _ = (τ₂⁻¹ * τ₁) * π₀ := by group
    have hσ_eq : σ₂ * σ₁⁻¹ = 1 := by
      refine Equiv.Perm.ext fun r ↦ ?_
      have hi₁ : i (σ₁⁻¹ r) = i r := by
        simpa [Function.comp_apply] using (congrFun hσ₁.2 (σ₁⁻¹ r)).symm
      have hi₂ : i (σ₂ (σ₁⁻¹ r)) = i (σ₁⁻¹ r) := by
        simpa [Function.comp_apply] using congrFun hσ₂.2 (σ₁⁻¹ r)
      have hl₁ : l (τ₁ (π₀ r)) = l (π₀ r) := by
        simpa [Function.comp_apply] using congrFun hτ₁.2 (π₀ r)
      have hl₂ : l (τ₂⁻¹ (τ₁ (π₀ r))) = l (τ₁ (π₀ r)) := by
        simpa [Function.comp_apply] using (congrFun hτ₂.2 (τ₂⁻¹ (τ₁ (π₀ r)))).symm
      have hLHS := congrFun hρ₀ ((σ₂ * σ₁⁻¹) r); have hRHS := congrFun hρ₀ r
      have hperm := congrArg (fun π : Equiv.Perm (Fin n) ↦ π r) hconj
      simp only [Function.comp_apply, Equiv.Perm.coe_mul] at hLHS hRHS hperm ⊢
      rw [hperm, hi₂, hi₁, hl₂, hl₁] at hLHS
      simpa using ρ₀.injective (hj (Int.ofNat.inj (hLHS.symm.trans hRHS)))
    have hσ : σ₁ = σ₂ := by
      calc σ₁ = 1 * σ₁ := (one_mul σ₁).symm
        _ = (σ₂ * σ₁⁻¹) * σ₁ := by rw [← hσ_eq]
        _ = σ₂ := by group
    subst hσ
    have hτ : τ₁ = τ₂ :=
      mul_right_cancel (by simpa [mul_assoc] using heq : τ₁ * (π₀ * σ₁) = τ₂ * (π₀ * σ₁))
    rw [hτ]

/-- When `j` is injective and `mkSymNat i ∈ symPreimage l (mkSymNat j)`,
`√(tupleStabCard i / n!) ≤ (#(permFixing l j i) * shiftOrbitCard l) / (n! * √(n!))`. -/
theorem sqrt_tupleStabCard_div_factorial_le {n : ℕ} {l : Fin n → ℤ} {j i : Fin n → ℕ}
    (hj : Function.Injective j) (hi : mkSymNat i ∈ symPreimage l (mkSymNat j)) :
    Real.sqrt ((tupleStabCard i : ℝ) / (n ! : ℝ)) ≤
      ((#(permFixing l j i) : ℝ) * (shiftOrbitCard l : ℝ)) /
        ((n ! : ℝ) * Real.sqrt (n ! : ℝ)) := by
  have h1 : (1 : ℝ) ≤ (tupleStabCard i : ℝ) := by exact_mod_cast tupleStabCard_pos i
  have hsqrt_le : Real.sqrt (tupleStabCard i : ℝ) ≤ (tupleStabCard i : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hstab_pos : (0 : ℝ) < (shiftStabCard l : ℝ) := by exact_mod_cast shiftStabCard_pos l
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hsqrt_fac_pos : 0 < Real.sqrt (n ! : ℝ) := Real.sqrt_pos.mpr hfac_pos
  have hmul : (tupleStabCard i : ℝ) * (shiftStabCard l : ℝ) ≤ (#(permFixing l j i) : ℝ) := by
    exact_mod_cast tupleStabCard_mul_shiftStabCard_le_card_permFixing hj hi
  have horb : (shiftOrbitCard l : ℝ) * (shiftStabCard l : ℝ) = (n ! : ℝ) := by
    exact_mod_cast shiftOrbitCard_mul_shiftStabCard l
  have hdiv : (tupleStabCard i : ℝ) ≤
      ((#(permFixing l j i) : ℝ) * (shiftOrbitCard l : ℝ)) / (n ! : ℝ) := by
    rw [le_div_iff₀ hfac_pos, ← horb]
    calc (tupleStabCard i : ℝ) * ((shiftOrbitCard l : ℝ) * (shiftStabCard l : ℝ))
        = ((tupleStabCard i : ℝ) * (shiftStabCard l : ℝ)) * (shiftOrbitCard l : ℝ) := by ring
      _ ≤ (#(permFixing l j i) : ℝ) * (shiftOrbitCard l : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
  rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv (Real.sqrt (tupleStabCard i : ℝ))]
  calc Real.sqrt (tupleStabCard i : ℝ) * (Real.sqrt (n ! : ℝ))⁻¹
      ≤ (tupleStabCard i : ℝ) * (Real.sqrt (n ! : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hsqrt_le (inv_nonneg.mpr hsqrt_fac_pos.le)
    _ ≤ (((#(permFixing l j i) : ℝ) * (shiftOrbitCard l : ℝ)) / (n ! : ℝ)) *
          (Real.sqrt (n ! : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr hsqrt_fac_pos.le)
    _ = ((#(permFixing l j i) : ℝ) * (shiftOrbitCard l : ℝ)) /
          ((n ! : ℝ) * Real.sqrt (n ! : ℝ)) := by rw [div_eq_mul_inv]; ring

end DefectAndStabilizerBounds

/-! ### Good/bad fibers, asymptotic density, weight lower bounds, and permutation splits -/

section GoodBadAndPermDecomposition

/-- Good maximal-orbit fiber of `s ∈ symFiber l r (shiftOrbitCard l)` where
`1 - ε < shiftGamma α (symRep s m) (-l (π m))` for all `m : Fin n` and `π : Equiv.Perm (Fin n)`.
-/
noncomputable def symGood {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    Finset (Sym ℕ n) :=
  @Finset.filter (Sym ℕ n)
    (fun s ↦ ∀ (m : Fin n) (π : Equiv.Perm (Fin n)),
      1 - ε < shiftGamma α (symRep s m) (-l (π m)))
    (Classical.decPred _) (symFiber l r (shiftOrbitCard l))
theorem symGood_def {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    symGood l α r ε = @Finset.filter (Sym ℕ n)
      (fun s ↦ ∀ (m : Fin n) (π : Equiv.Perm (Fin n)),
        1 - ε < shiftGamma α (symRep s m) (-l (π m)))
      (Classical.decPred _) (symFiber l r (shiftOrbitCard l)) := rfl

@[simp, grind =] theorem mem_symGood_iff {n : ℕ} {l : Fin n → ℤ} {α : ℕ → ℂ} {r : ℤ} {ε : ℝ}
    {s : Sym ℕ n} :
    s ∈ symGood l α r ε ↔ s ∈ symFiber l r (shiftOrbitCard l) ∧
      ∀ (m : Fin n) (π : Equiv.Perm (Fin n)), 1 - ε < shiftGamma α (symRep s m) (-l (π m)) := by
  simp [symGood_def]

/-- `symGood l α r ε` is contained in `symFiber l r (shiftOrbitCard l)`. -/
theorem symGood_subset_symFiber {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    symGood l α r ε ⊆ symFiber l r (shiftOrbitCard l) := fun _ h ↦ (mem_symGood_iff.mp h).1

/-- Bad maximal-orbit fiber of `s ∈ symFiber l r (shiftOrbitCard l)` where
`shiftGamma α (symRep s m) (-l (π m)) ≤ 1 - ε` for some `m : Fin n` and `π : Equiv.Perm (Fin n)`.
-/
noncomputable def symBad {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    Finset (Sym ℕ n) :=
  @Finset.filter (Sym ℕ n)
    (fun s ↦ ∃ (m : Fin n) (π : Equiv.Perm (Fin n)),
      shiftGamma α (symRep s m) (-l (π m)) ≤ 1 - ε)
    (Classical.decPred _) (symFiber l r (shiftOrbitCard l))
theorem symBad_def {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    symBad l α r ε = @Finset.filter (Sym ℕ n)
      (fun s ↦ ∃ (m : Fin n) (π : Equiv.Perm (Fin n)),
        shiftGamma α (symRep s m) (-l (π m)) ≤ 1 - ε)
      (Classical.decPred _) (symFiber l r (shiftOrbitCard l)) := rfl

@[simp, grind =] theorem mem_symBad_iff {n : ℕ} {l : Fin n → ℤ} {α : ℕ → ℂ} {r : ℤ} {ε : ℝ}
    {s : Sym ℕ n} :
    s ∈ symBad l α r ε ↔ s ∈ symFiber l r (shiftOrbitCard l) ∧
      ∃ (m : Fin n) (π : Equiv.Perm (Fin n)), shiftGamma α (symRep s m) (-l (π m)) ≤ 1 - ε := by
  simp [symBad_def]

/-- `symBad l α r ε` is contained in `symFiber l r (shiftOrbitCard l)`. -/
theorem symBad_subset_symFiber {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    symBad l α r ε ⊆ symFiber l r (shiftOrbitCard l) := fun _ h ↦ (mem_symBad_iff.mp h).1

/-- Partition identity `symGood l α r ε ∪ symBad l α r ε = symFiber l r (shiftOrbitCard l)`. -/
theorem symGood_union_symBad {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    symGood l α r ε ∪ symBad l α r ε = symFiber l r (shiftOrbitCard l) := by
  ext s; simp only [Finset.mem_union, mem_symGood_iff, mem_symBad_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hs ↦ ?_⟩
  by_cases hgood : ∀ (m : Fin n) (π : Equiv.Perm (Fin n)),
      1 - ε < shiftGamma α (symRep s m) (-l (π m))
  · exact Or.inl ⟨hs, hgood⟩
  · push Not at hgood; exact Or.inr ⟨hs, hgood⟩

/-- Disjointness of `symGood l α r ε` and `symBad l α r ε`. -/
theorem disjoint_symGood_symBad {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    Disjoint (symGood l α r ε) (symBad l α r ε) := by
  rw [Finset.disjoint_left]; intro s hg hb
  exact absurd ((mem_symGood_iff.mp hg).2 _ _)
    (not_lt_of_ge (mem_symBad_iff.mp hb).2.choose_spec.choose_spec)

/-- Cardinality split `#(symGood l α r ε) + #(symBad l α r ε) = #(symFiber l r (shiftOrbitCard l))`.
-/
theorem card_symGood_add_card_symBad {n : ℕ} (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    #(symGood l α r ε) + #(symBad l α r ε) = #(symFiber l r (shiftOrbitCard l)) := by
  rw [← Finset.card_union_of_disjoint (disjoint_symGood_symBad l α r ε), symGood_union_symBad]

private lemma symBad_eq_empty_eventually_of_le_one {n : ℕ} (hn : n ≤ 1) (l : Fin n → ℤ)
    {α : ℕ → ℂ} (hα : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, symBad l α ((k : ℤ) + shiftSum l) ε = ∅ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact Eventually.of_forall fun k ↦ Finset.eq_empty_of_forall_notMem fun s hs ↦
      Fin.elim0 (mem_symBad_iff.mp hs).2.choose
  · obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hα.eventually (Ioi_mem_nhds (sub_lt_self (1 : ℝ) hε)))
    refine eventually_atTop.mpr ⟨N + (l 0).natAbs + (-l 0).toNat + 1, fun k hk ↦ ?_⟩
    refine Finset.eq_empty_of_forall_notMem fun s hs ↦ ?_
    obtain ⟨hfiber, m, π, hbad⟩ := mem_symBad_iff.mp hs
    rw [Fin.eq_zero m, Fin.eq_zero (π 0)] at hbad
    have hle := (le_add_natAbs_of_shiftGamma_neg_le hε (N := N) (fun t ht ↦ hN t ht.le) hbad).2
    have hwt := (mem_symFiber_iff.mp hfiber).1
    rw [← sum_symRep, Fin.sum_univ_one, shiftSum_def, Fin.sum_univ_one] at hwt; omega

/-- Upper bound `#(symBad l α ((k : ℤ) + shiftSum l) ε) ≤ C * k ^ (n - 2)` eventually as
`k → ∞`. -/
theorem card_symBad_le {n : ℕ} (l : Fin n → ℤ) {α : ℕ → ℂ}
    (hα : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      (#(symBad l α ((k : ℤ) + shiftSum l) ε) : ℝ) ≤ C * (k : ℝ) ^ (n - 2) := by
  by_cases hn : n < 2
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [symBad_eq_empty_eventually_of_le_one (Nat.lt_succ_iff.mp hn) l hα hε,
      eventually_ge_atTop 1] with k hkemp _
    rw [hkemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hn2 : 2 ≤ n := not_lt.mp hn
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hα.eventually (Ioi_mem_nhds (sub_lt_self (1 : ℝ) hε)))
    let h : ℕ := Finset.univ.sup fun r : Fin n ↦ (l r).natAbs
    let Cnat : ℕ := (n * (N + h + 1) + 1) * 3 ^ (n - 2)
    refine ⟨(Cnat : ℝ), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop ((shiftSum l).natAbs + 1)] with k hk
    let r : ℕ := ((k : ℤ) + shiftSum l).toNat
    have hsub : (symBad l α ((k : ℤ) + shiftSum l) ε).image symRep ⊆
        (Finset.univ : Finset (Fin n)).biUnion fun m ↦
          (Finset.Nat.antidiagonalTuple n r).filter fun j ↦ j m ≤ N + h := by
      intro _ hj; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hfiber, m, π, hbad⟩ := mem_symBad_iff.mp hs
      have hwt : ∑ t : Fin n, symRep s t = r := by
        have hs' := (mem_symFiber_iff.mp hfiber).1; rw [← sum_symRep] at hs'; omega
      have hjm : symRep s m ≤ N + h := by
        have h1 := (le_add_natAbs_of_shiftGamma_neg_le hε (N := N) (fun t ht ↦ hN t ht.le) hbad).2
        have h2 : (l (π m)).natAbs ≤ h :=
          Finset.le_sup (f := fun r : Fin n ↦ (l r).natAbs) (Finset.mem_univ (π m))
        omega
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr hwt, hjm⟩⟩
    have hcard_nat : #(symBad l α ((k : ℤ) + shiftSum l) ε) ≤ Cnat * k ^ (n - 2) := by
      calc #(symBad l α ((k : ℤ) + shiftSum l) ε)
          = #((symBad l α ((k : ℤ) + shiftSum l) ε).image symRep) :=
            (Finset.card_image_of_injective _ symRep_injective).symm
        _ ≤ n * (N + h + 1) * (r + 1) ^ (n - 2) :=
            (Finset.card_le_card hsub).trans (card_biUnion_antidiagonalTuple_coord_le hn2 r (N + h))
        _ ≤ (n * (N + h + 1) + 1) * (3 * k) ^ (n - 2) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by omega) _)
        _ = Cnat * k ^ (n - 2) := by rw [Nat.mul_pow, ← mul_assoc]
    exact_mod_cast hcard_nat

/-- Asymptotic density of the good maximal-orbit fiber:
`#(symGood l α ((k : ℤ) + shiftSum l) ε) / boundedPartCount k n → 1` as `k → ∞`. -/
theorem tendsto_card_symGood_div_boundedPartCount {n : ℕ} (hn : 1 ≤ n) (l : Fin n → ℤ)
    {α : ℕ → ℂ} (hα : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k : ℕ ↦
      (#(symGood l α ((k : ℤ) + shiftSum l) ε) : ℝ) / (Combinatorics.boundedPartCount k n : ℝ))
      Filter.atTop (𝓝 1) := by
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1; refine tendsto_const_nhds.congr' ?_
    filter_upwards [symBad_eq_empty_eventually_of_le_one le_rfl l hα hε,
      eventually_ge_atTop (-l 0).toNat] with k hk_bad hk
    have hr_nn : 0 ≤ (k : ℤ) + shiftSum l := by rw [shiftSum_def, Fin.sum_univ_one]; omega
    have hlayer := biUnion_symFiber_eq_symNatLayer_of_nonneg l hr_nn
    have hcard_layer : #(symNatLayer ((k : ℤ) + shiftSum l).toNat 1) = 1 := by
      rw [card_symNatLayer, Combinatorics.boundedPartCount_one_right]
    have horb : shiftOrbitCard l = 1 := by
      have hmul := shiftOrbitCard_mul_shiftStabCard l
      have h1 := shiftOrbitCard_pos l; have h2 := shiftStabCard_pos l
      simp only [Nat.factorial_one] at hmul; nlinarith
    have hfib0 : symFiber l ((k : ℤ) + shiftSum l) 0 = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun s hs ↦ ?_
      obtain ⟨hwt, hcard⟩ := mem_symFiber_iff.mp hs
      have hpre : mkSymNat (fun _ ↦ k) ∈ symPreimage l s := by
        rw [mkSymNat_mem_symPreimage_iff]; refine ⟨1, ?_⟩
        rw [← mkSymNat_symRep s, symNatToZ_mkSymNat]; congr 1; ext a
        rw [← sum_symRep, Fin.sum_univ_one, shiftSum_def, Fin.sum_univ_one] at hwt
        rw [Fin.eq_zero a, Equiv.Perm.one_apply]; omega
      have hpos : 0 < #(symPreimage l s) := Finset.card_pos.mpr ⟨_, hpre⟩; omega
    have hbi_eq : #(symNatLayer ((k : ℤ) + shiftSum l).toNat 1) =
        #(symFiber l ((k : ℤ) + shiftSum l) 1) := by
      rw [← hlayer, horb, Finset.card_biUnion (pairwiseDisjoint_symFiber l _ _)]
      simp [Finset.sum_range_succ, hfib0]
    have hgood : #(symGood l α ((k : ℤ) + shiftSum l) ε) = 1 := by
      have hsum := card_symGood_add_card_symBad l α ((k : ℤ) + shiftSum l) ε
      rw [horb, hk_bad, Finset.card_empty, add_zero, ← hbi_eq, hcard_layer] at hsum; exact hsum
    simp [hgood]
  · have hn2' : 2 ≤ n := not_lt.mp hn2
    obtain ⟨M, hMpos, hM⟩ := card_symDefect_le l
    obtain ⟨C, hCpos, hC⟩ := card_symBad_le l hα hε
    obtain ⟨c, hcpos, hc⟩ := Combinatorics.eventually_pos_mul_pow_le_boundedPartCount hn
    let K : ℝ := (shiftOrbitCard l : ℝ) * M * 2 ^ (n - 2) + C
    let err : ℕ → ℝ := fun k ↦
      ((∑ j ∈ Finset.range (shiftOrbitCard l), (#(symFiber l ((k : ℤ) + shiftSum l) j) : ℝ)) +
        (#(symBad l α ((k : ℤ) + shiftSum l) ε) : ℝ)) / (Combinatorics.boundedPartCount k n : ℝ)
    have herr_nonneg : ∀ k : ℕ, 0 ≤ err k := fun k ↦ div_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have herr_le : ∀ᶠ k : ℕ in Filter.atTop, err k ≤ (K / c) * (k : ℝ)⁻¹ := by
      filter_upwards [hC, hc, eventually_ge_atTop ((shiftSum l).natAbs + 1)] with k hCk hck hk
      let r : ℕ := ((k : ℤ) + shiftSum l).toNat
      have hr1 : 1 ≤ r := by omega
      have hr2k : r ≤ 2 * k := by omega
      have hr_cast : (r : ℤ) = (k : ℤ) + shiftSum l := Int.toNat_of_nonneg (by omega)
      have hfib_sum : (∑ j ∈ Finset.range (shiftOrbitCard l),
            (#(symFiber l ((k : ℤ) + shiftSum l) j) : ℝ)) ≤
            ((shiftOrbitCard l : ℝ) * M * 2 ^ (n - 2)) * (k : ℝ) ^ (n - 2) := by
        calc ∑ j ∈ Finset.range (shiftOrbitCard l), (#(symFiber l ((k : ℤ) + shiftSum l) j) : ℝ)
            ≤ ∑ _j ∈ Finset.range (shiftOrbitCard l), M * (r : ℝ) ^ (n - 2) :=
              Finset.sum_le_sum fun j hj ↦ (Nat.cast_le.mpr (Finset.card_le_card (hr_cast ▸
                symFiber_subset_symDefect l _ (Finset.mem_range.mp hj)))).trans (hM r hr1)
          _ = (shiftOrbitCard l : ℝ) * (M * (r : ℝ) ^ (n - 2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (shiftOrbitCard l : ℝ) * (M * (2 * (k : ℝ)) ^ (n - 2)) := by
              gcongr; exact_mod_cast hr2k
          _ = ((shiftOrbitCard l : ℝ) * M * 2 ^ (n - 2)) * (k : ℝ) ^ (n - 2) := by
              rw [mul_pow]; ring
      have hk0 : 0 < k := by omega
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hc_pos_pow : 0 < c * (k : ℝ) ^ (n - 1) := by positivity
      have hnum : (∑ j ∈ Finset.range (shiftOrbitCard l),
            (#(symFiber l ((k : ℤ) + shiftSum l) j) : ℝ)) +
            (#(symBad l α ((k : ℤ) + shiftSum l) ε) : ℝ) ≤ K * (k : ℝ) ^ (n - 2) := by
        dsimp [K]; linarith [hfib_sum, hCk]
      calc err k ≤ (K * (k : ℝ) ^ (n - 2)) / (c * (k : ℝ) ^ (n - 1)) :=
            div_le_div₀ (by positivity) hnum hc_pos_pow hck
        _ = (K / c) * (k : ℝ)⁻¹ := by
            have hpow : (k : ℝ) ^ (n - 1) = (k : ℝ) ^ (n - 2) * (k : ℝ) := by
              rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
            rw [hpow]
            have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
            have hpow_ne : (k : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ hkne
            field_simp [hkne, hpow_ne]
    have hbound : Filter.Tendsto (fun k : ℕ ↦ (K / c) * (k : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K / c)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have herr_tend : Filter.Tendsto err Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall herr_nonneg) herr_le
    have hlim := (Combinatorics.tendsto_boundedPartCount_add_div hn (shiftSum l)).sub herr_tend
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (shiftSum l).natAbs] with k hk
    have hr_nn : 0 ≤ (k : ℤ) + shiftSum l := by omega
    have hnat : Combinatorics.boundedPartCount ((k : ℤ) + shiftSum l).toNat n =
        (∑ j ∈ Finset.range (shiftOrbitCard l), #(symFiber l ((k : ℤ) + shiftSum l) j)) +
          (#(symGood l α ((k : ℤ) + shiftSum l) ε) + #(symBad l α ((k : ℤ) + shiftSum l) ε)) := by
      rw [← card_symNatLayer, ← biUnion_symFiber_eq_symNatLayer_of_nonneg l hr_nn,
        Finset.card_biUnion (pairwiseDisjoint_symFiber l _ _), Finset.sum_range_succ,
        card_symGood_add_card_symBad]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hcast
    dsimp [err]; rw [hcast]; ring

/-- Non-strict lower bound `(1 - ε) ^ (l (π a)).natAbs ≤ ‖shiftBeta α (i a) (l (π a))‖` for
`s ∈ symGood l α r ε` and `π ∈ permFixing l (symRep s) i` (equality holds when `l (π a) = 0`).
-/
theorem one_sub_pow_le_norm_shiftBeta_of_mem_symGood {n : ℕ} {l : Fin n → ℤ} {α : ℕ → ℂ}
    {r : ℤ} {ε : ℝ} (hε : ε ≤ 1) {s : Sym ℕ n} (hs : s ∈ symGood l α r ε)
    {i : Fin n → ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ∈ permFixing l (symRep s) i) (a : Fin n) :
    (1 - ε) ^ (l (π a)).natAbs ≤ ‖shiftBeta α (i a) (l (π a))‖ := by
  obtain ⟨ρ, hρ⟩ := mkSymZ_eq_iff.mp (mem_permFixing_iff.mp hπ)
  have ha : (i a : ℤ) + l (π a) = (symRep s (ρ a) : ℤ) := by
    simpa [Function.comp_apply] using congrFun hρ a
  have hil : 0 ≤ (i a : ℤ) + l (π a) := ha ▸ Int.natCast_nonneg _
  have htoNat : ((i a : ℤ) + l (π a)).toNat = symRep s (ρ a) := by omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap (ρ a) (π a)
  have hγ : 1 - ε < shiftGamma α ((i a : ℤ) + l (π a)).toNat (-l (π a)) := by
    rw [htoNat, ← Equiv.swap_apply_left (ρ a) (π a)]
    exact (mem_symGood_iff.mp hs).2 (ρ a) τ
  exact one_sub_pow_le_norm_shiftBeta_of_shiftGamma_neg hε hil hγ

/-- Valid permutations `{π ∈ Σ_n : ∀ r, 0 ≤ i r + l (π r)}`. -/
def validSymPerms {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ ∀ r, 0 ≤ (i r : ℤ) + l (π r)
theorem validSymPerms_def {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    validSymPerms l i = Finset.univ.filter fun π ↦ ∀ r, 0 ≤ (i r : ℤ) + l (π r) := rfl

@[simp, grind =] theorem mem_validSymPerms_iff {n : ℕ} {l : Fin n → ℤ} {i : Fin n → ℕ}
    {π : Equiv.Perm (Fin n)} : π ∈ validSymPerms l i ↔ ∀ r, 0 ≤ (i r : ℤ) + l (π r) := by
  simp [validSymPerms_def]

/-- Distinct `s : Sym ℕ n` yield disjoint permutation fibers `permFixing l (symRep s) i`. -/
theorem pairwiseDisjoint_permFixing_symRep {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ)
    (S : Set (Sym ℕ n)) : S.PairwiseDisjoint fun s ↦ permFixing l (symRep s) i := by
  intro s₁ _ s₂ _ hne; exact Finset.disjoint_left.mpr fun π h₁ h₂ ↦ by
    dsimp only at h₁ h₂; rw [permFixing_symRep, Finset.mem_filter] at h₁ h₂
    exact hne (symNatToZ_injective (h₁.2.symm.trans h₂.2))

/-- Distinct fiber cardinalities `t` yield disjoint `permFixing` unions over `symFiber l r t`. -/
theorem pairwiseDisjoint_biUnion_permFixing {n : ℕ} (l : Fin n → ℤ) (r : ℤ) (i : Fin n → ℕ)
    (S : Set ℕ) :
    S.PairwiseDisjoint fun t ↦ (symFiber l r t).biUnion fun s ↦ permFixing l (symRep s) i := by
  intro t₁ _ t₂ _ hne; exact Finset.disjoint_left.mpr fun π h₁ h₂ ↦ by
    dsimp only at h₁ h₂
    obtain ⟨s₁, hs₁, hπ₁⟩ := Finset.mem_biUnion.mp h₁
    obtain ⟨s₂, hs₂, hπ₂⟩ := Finset.mem_biUnion.mp h₂
    rw [permFixing_symRep, Finset.mem_filter] at hπ₁ hπ₂
    have hs_eq : s₁ = s₂ := symNatToZ_injective (hπ₁.2.symm.trans hπ₂.2); subst hs_eq
    exact Finset.disjoint_left.mp (disjoint_symFiber l r hne) hs₁ hs₂

/-- If `π ∈ permFixing l (symRep s) i`, then `(∑ r, i r : ℤ) + shiftSum l = symWeightNat s`. -/
theorem sum_add_shiftSum_eq_of_mem_permFixing {n : ℕ} {l : Fin n → ℤ} {s : Sym ℕ n}
    {i : Fin n → ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ∈ permFixing l (symRep s) i) :
    (∑ r, (i r : ℤ)) + shiftSum l = (symWeightNat s : ℤ) := by
  rw [permFixing_symRep, Finset.mem_filter] at hπ
  have hsum := congrArg (fun t : Sym ℤ n ↦ (t : Multiset ℤ).sum) hπ.2
  rw [sum_mkSymZ_add_shift, sum_symNatToZ] at hsum; exact hsum

/-- Fiber partition of `validSymPerms l i` by preimage cardinality `t ∈ [1, shiftOrbitCard l]`
and target unordered tuple `s ∈ symFiber l ((∑ r, i r : ℤ) + shiftSum l) t`. -/
theorem validSymPerms_eq_biUnion_symFiber {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    validSymPerms l i = (Finset.Icc 1 (shiftOrbitCard l)).biUnion fun t ↦
      (symFiber l ((∑ r, (i r : ℤ)) + shiftSum l) t).biUnion fun s ↦
        permFixing l (symRep s) i := by
  ext π; simp only [mem_validSymPerms_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_symFiber_iff]
  constructor
  · intro hnn
    let s : Sym ℕ n := mkSymNat fun r ↦ ((i r : ℤ) + l (π r)).toNat
    have hπs : π ∈ permFixing l (symRep s) i := by
      rw [permFixing_symRep, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [symNatToZ_mkSymNat]; congr 1; ext r; exact (Int.toNat_of_nonneg (hnn r)).symm
    have hpre : mkSymNat i ∈ symPreimage l s := by
      rw [mkSymNat_mem_symPreimage_iff]
      rw [permFixing_symRep, Finset.mem_filter] at hπs; exact ⟨π, hπs.2⟩
    exact ⟨#(symPreimage l s), ⟨Finset.card_pos.mpr ⟨_, hpre⟩, card_symPreimage_le l s⟩,
      s, ⟨(sum_add_shiftSum_eq_of_mem_permFixing hπs).symm, rfl⟩, hπs⟩
  · rintro ⟨_, _, s, _, hπs⟩; obtain ⟨ρ, hρ⟩ := mkSymZ_eq_iff.mp (mem_permFixing_iff.mp hπs)
    intro r; have hr := congrFun hρ r; simp only [Function.comp_apply] at hr; rw [hr]
    exact Int.natCast_nonneg _

/-- Sum decomposition over `validSymPerms l i` matching `validSymPerms_eq_biUnion_symFiber`. -/
theorem sum_validSymPerms {M : Type*} [AddCommMonoid M] {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ)
    (f : Equiv.Perm (Fin n) → M) :
    ∑ π ∈ validSymPerms l i, f π =
      ∑ t ∈ Finset.Icc 1 (shiftOrbitCard l),
        ∑ s ∈ symFiber l ((∑ r, (i r : ℤ)) + shiftSum l) t,
          ∑ π ∈ permFixing l (symRep s) i, f π := by
  rw [validSymPerms_eq_biUnion_symFiber,
    Finset.sum_biUnion (pairwiseDisjoint_biUnion_permFixing l _ i _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_biUnion (pairwiseDisjoint_permFixing_symRep l i _)

end GoodBadAndPermDecomposition

end Papers.arxiv_2507_17181
