module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Formal Eta-Quotients and Kernel-Verified Series Truncation Arithmetic

This module bridges the canonical formal eta-quotient series `ModularForm.etaQuotientSeries`
(`PaperLib.NumberTheory.ModularForms.EtaQuotientCusp`) to Euler's pentagonal series
`PowerSeries.pentagonalSeries` and provides computable `List ℤ` truncated power-series arithmetic
(`trunc B`) verified against `PowerSeries.trunc B` for Tewodros Amdeberhan and Mircea Merca,
*From crank to congruences* (`arXiv:2505.19991v1`), proved in Lean with standard Lean axioms:

1. **Canonical formal eta-quotient bridges**: `eulerProductSeries_eq_pentagonalSeries`,
   `etaExp`, `etaQuotientSeries_eval`, and exponent additivity `etaQuotientSeries_add`.
2. **Sparse and binary-power truncation arithmetic**: `listCoeff`, `seriesOfList`, dense list
   operations (`lOne`, `lAdd`, `lSub`, `lSmul`, `lShift`, `lDissect`, `lMul`, `lPow`), and sparse
   pentagonal/triangular operations (`pentPairs`, `jacobiCubePairs`, `expandPairs`, `lOfSparse`,
   `lMulSparse`, `lPent`, `lMulSparsePow`) with soundness theorems
   (`trunc_etaQuotientSeries_of_clear`, `trunc_etaQuotientSeries_of_clear_sp`,
   `trunc_pent_cube_eq_lOfSparse`, `trunc_expand_eq_lOfSparse`, `trunc_pow_eq_lPow`).

## Main declarations

* `Papers.arxiv_2505_19991.eulerProductSeries_eq_pentagonalSeries`,
  `Papers.arxiv_2505_19991.etaExp`,
  `Papers.arxiv_2505_19991.etaQuotientSeries_eval`,
  `Papers.arxiv_2505_19991.etaQuotientSeries_add`.
* `Papers.arxiv_2505_19991.seriesOfList`,
  `Papers.arxiv_2505_19991.trunc_etaQuotientSeries_of_clear`,
  `Papers.arxiv_2505_19991.trunc_etaQuotientSeries_of_clear_sp`,
  `Papers.arxiv_2505_19991.trunc_pent_eq_lOfSparse`,
  `Papers.arxiv_2505_19991.trunc_pent_cube_eq_lOfSparse`,
  `Papers.arxiv_2505_19991.trunc_expand_eq_lOfSparse`.

## Source correspondence

Supports the Sturm-bound coefficient comparisons in Sections 1--6 of
`main.tex` (`arXiv:2505.19991v1`).
-/

public section

namespace Papers.arxiv_2505_19991

open scoped BigOperators PowerSeries

/-! ### Part 1: Canonical Eta-Quotient Series Bridges and Cancellation Helpers -/

/-- `ModularForm.eulerProductSeries R` equals `PowerSeries.pentagonalSeries R` over any
commutative ring `R`. -/
lemma eulerProductSeries_eq_pentagonalSeries (R : Type*) [CommRing R] :
    ModularForm.eulerProductSeries R = PowerSeries.pentagonalSeries R := by
  ext m
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R m)
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  rw [ModularForm.coeff_eulerProductSeries_eq_finset (le_max_left m M),
    ← hs (Finset.range (max m M)) (hM.trans (Finset.range_mono (le_max_right m M)))]

/-- Map a `4`-component divisor/exponent pair `(d, r)` to a `ℕ → ℤ` exponent function. -/
@[expose] def etaExp (d : Fin 4 → ℕ) (r : Fin 4 → ℤ) (m : ℕ) : ℤ :=
  ∑ i : Fin 4, if m = d i then r i else 0

lemma etaExp_def (d : Fin 4 → ℕ) (r : Fin 4 → ℤ) (m : ℕ) :
    etaExp d r m = ∑ i : Fin 4, if m = d i then r i else 0 := rfl

lemma etaExp_add (d : Fin 4 → ℕ) (r₁ r₂ : Fin 4 → ℤ) :
    etaExp d (r₁ + r₂) = etaExp d r₁ + etaExp d r₂ := by
  ext m
  simp only [etaExp_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

lemma etaExp_apply_of_injective {d : Fin 4 → ℕ} (hd : Function.Injective d) (r : Fin 4 → ℤ)
    (i : Fin 4) : etaExp d r (d i) = r i := by
  rw [etaExp_def, Finset.sum_eq_single i
    (fun j _ hne ↦ ite_eq_right fun h ↦ hne (hd h).symm)
    (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left rfl]

lemma etaExp_apply_of_not_mem {d : Fin 4 → ℕ} (r : Fin 4 → ℤ) {m : ℕ}
    (hm : m ∉ Finset.image d Finset.univ) : etaExp d r m = 0 := by
  rw [etaExp_def]
  refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun heq ↦ hm ?_
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩

/-- Shift identity for `ModularForm.etaQuotientSeries`. -/
lemma etaQuotientSeries_eq_X_pow_mul (r : ℕ → ℤ) (N v : ℕ) :
    ModularForm.etaQuotientSeries r N v =
      PowerSeries.X ^ v * ModularForm.etaQuotientSeries r N 0 := by
  simp only [ModularForm.etaQuotientSeries_def, pow_zero, one_mul]

/-- Exponent and shift additivity of `ModularForm.etaQuotientSeries`. -/
lemma etaQuotientSeries_add (r₁ r₂ : ℕ → ℤ) (N s₁ s₂ : ℕ) :
    ModularForm.etaQuotientSeries (r₁ + r₂) N (s₁ + s₂) =
      ModularForm.etaQuotientSeries r₁ N s₁ * ModularForm.etaQuotientSeries r₂ N s₂ := by
  simp only [ModularForm.etaQuotientSeries_def, pow_add, Pi.add_apply, zpow_add, Units.val_mul,
    Finset.prod_mul_distrib]
  ring

private lemma eulerProductUnit_val_eq_pentagonal (d : ℕ) (hd : d ≠ 0) :
    (ModularForm.eulerProductUnit d hd).val =
      PowerSeries.expand d hd (PowerSeries.pentagonalSeries ℤ) := by
  rw [ModularForm.eulerProductUnit_val, eulerProductSeries_eq_pentagonalSeries]

private lemma eulerProductUnit_inv_val_eq_invOfUnit (d : ℕ) (hd : d ≠ 0) :
    ((ModularForm.eulerProductUnit d hd)⁻¹ : (PowerSeries ℤ)ˣ).val =
      PowerSeries.invOfUnit (PowerSeries.expand d hd (PowerSeries.pentagonalSeries ℤ)) 1 := by
  let u := ModularForm.eulerProductUnit d hd
  have hu : (u : ℤ⟦X⟧) = PowerSeries.expand d hd (PowerSeries.pentagonalSeries ℤ) :=
    eulerProductUnit_val_eq_pentagonal d hd
  have hcc : PowerSeries.constantCoeff (u : ℤ⟦X⟧) = 1 := by
    rw [hu, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]
  refine (PowerSeries.isUnit_expand_pentagonalSeries ℤ hd).mul_left_cancel ?_
  rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, PowerSeries.mul_invOfUnit _ 1 hcc]

/-- Explicit evaluation of `ModularForm.etaQuotientSeries (etaExp d r) N s` in terms of
powers and `PowerSeries.invOfUnit` of
`PowerSeries.expand (d i) _ (PowerSeries.pentagonalSeries ℤ)`. -/
lemma etaQuotientSeries_eval {N : ℕ} (hN : N ≠ 0) (d : Fin 4 → ℕ)
    (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N) (r : Fin 4 → ℤ) (s : ℕ) :
    ModularForm.etaQuotientSeries (etaExp d r) N s =
      PowerSeries.X ^ s * ∏ i : Fin 4,
        if 0 ≤ r i then
          (PowerSeries.expand (d i)
            (Nat.pos_of_dvd_of_pos (hd_dvd i) (Nat.pos_of_ne_zero hN)).ne'
            (PowerSeries.pentagonalSeries ℤ)) ^ (r i).toNat
        else
          (PowerSeries.invOfUnit
            (PowerSeries.expand (d i)
              (Nat.pos_of_dvd_of_pos (hd_dvd i) (Nat.pos_of_ne_zero hN)).ne'
              (PowerSeries.pentagonalSeries ℤ)) 1) ^ (-r i).toNat := by
  rw [ModularForm.etaQuotientSeries_def]
  congr 1
  let f : ℕ → ℤ⟦X⟧ := fun m ↦
    if hm : m ∈ N.divisors then
      ((ModularForm.eulerProductUnit m (Nat.pos_of_mem_divisors hm).ne' ^
        etaExp d r m : (PowerSeries ℤ)ˣ).val)
    else 1
  have hattach : (∏ m ∈ N.divisors.attach,
      ((ModularForm.eulerProductUnit m.1 (Nat.pos_of_mem_divisors m.2).ne' ^
        etaExp d r m.1 : (PowerSeries ℤ)ˣ).val)) = ∏ m ∈ N.divisors, f m := by
    rw [← Finset.prod_attach N.divisors f]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    dsimp only [f]; rw [dite_eq_left m.2]
  have himg_sub : Finset.image d Finset.univ ⊆ N.divisors := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.mem_divisors.mpr ⟨hd_dvd i, hN⟩
  have hzero : ∀ m ∈ N.divisors, m ∉ Finset.image d Finset.univ → f m = 1 := fun m hm hnot ↦ by
    dsimp only [f]
    rw [dite_eq_left hm, etaExp_apply_of_not_mem r hnot, zpow_zero, Units.val_one]
  rw [hattach, ← Finset.prod_subset himg_sub hzero, Finset.prod_image (fun a _ b _ h ↦ hd_inj h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdi_mem : d i ∈ N.divisors := Nat.mem_divisors.mpr ⟨hd_dvd i, hN⟩
  have hdi_ne : d i ≠ 0 := (Nat.pos_of_mem_divisors hdi_mem).ne'
  dsimp only [f]
  rw [dite_eq_left hdi_mem, etaExp_apply_of_injective hd_inj r i]
  by_cases hri : 0 ≤ r i
  · rw [ite_eq_left hri]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hri
    rw [hn, Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      eulerProductUnit_val_eq_pentagonal (d i) hdi_ne]
  · rw [ite_eq_right hri]
    have hneg : 0 ≤ -r i := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hneg
    have hrn : r i = -(n : ℤ) := by omega
    rw [hrn, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      eulerProductUnit_inv_val_eq_invOfUnit (d i) hdi_ne, neg_neg, Int.toNat_natCast]

/-- Left cancellation by `PowerSeries.X` in `R⟦X⟧`. -/
lemma X_mul_left_cancel {R : Type*} [CommRing R] {F G : R⟦X⟧}
    (h : PowerSeries.X * F = PowerSeries.X * G) : F = G := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using hn

/-- Monotonicity of truncation equality to a smaller bound `B₁ ≤ B₂`. -/
lemma trunc_le {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) {F G : ℤ⟦X⟧}
    (ht : PowerSeries.trunc B₂ F = PowerSeries.trunc B₂ G) :
    PowerSeries.trunc B₁ F = PowerSeries.trunc B₁ G :=
  (PowerSeries.trunc_eq_trunc_iff).mpr fun _ hn ↦
    PowerSeries.coeff_eq_of_trunc_eq ht (Nat.lt_of_lt_of_le hn h)

/-! ### Part 2: Computable `List ℤ` Truncated Power Series Arithmetic -/

/-- Coefficient `n` of a truncated coefficient list, padded by `0`. -/
@[expose] def listCoeff (l : List ℤ) (n : ℕ) : ℤ := l[n]?.getD 0

/-- Formal integer power series represented by a `List ℤ` of coefficients. -/
noncomputable def seriesOfList (l : List ℤ) : ℤ⟦X⟧ := PowerSeries.mk (listCoeff l)

@[simp] lemma coeff_seriesOfList (l : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (seriesOfList l) = listCoeff l n := PowerSeries.coeff_mk n _

/-- Length-`B` list representing `1 : ℤ⟦X⟧`. -/
@[expose] def lOne (B : ℕ) : List ℤ := List.ofFn fun i : Fin B ↦ if i.val = 0 then 1 else 0

/-- Length-`B` list representing `F + G`. -/
@[expose] def lAdd (B : ℕ) (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin B ↦ listCoeff a i.val + listCoeff b i.val

/-- Length-`B` list representing `F - G`. -/
@[expose] def lSub (B : ℕ) (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin B ↦ listCoeff a i.val - listCoeff b i.val

/-- Length-`B` list representing `c * F`. -/
@[expose] def lSmul (B : ℕ) (c : ℤ) (a : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin B ↦ c * listCoeff a i.val

/-- Length-`B` list representing `X ^ s * F`. -/
@[expose] def lShift (B s : ℕ) (a : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin B ↦ if s ≤ i.val then listCoeff a (i.val - s) else 0

/-- Length-`B` list representing `PowerSeries.dissect m r F`. -/
@[expose] def lDissect (B m r : ℕ) (a : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin B ↦ listCoeff a (m * i.val + r)

/-- Length-`B` list representing `F * G`. -/
@[expose] def lMul (B : ℕ) (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin B ↦
    (List.range (i.val + 1)).foldl (fun acc j ↦ acc + listCoeff a j * listCoeff b (i.val - j)) 0

/-- Length-`B` list representing `F ^ k` via binary squaring. -/
@[expose] def lPow (B : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => lOne B
  | k + 1 =>
    if (k + 1) % 2 = 0 then
      let half := lPow B a ((k + 1) / 2)
      lMul B half half
    else
      lMul B a (lPow B a k)

/-- Sparse `(degree, coeff)` pairs for `(X ^ d; X ^ d)_\infty` below `B` (valid for `B ≤ 300`). -/
@[expose] def pentPairs (d B : ℕ) : List (ℕ × ℤ) :=
  ((List.range 29).map fun j : ℕ ↦
    let k : ℤ := (j : ℤ) - 14
    (d * (k * (3 * k - 1) / 2).toNat, if k % 2 = 0 then (1 : ℤ) else -1)).filter (·.1 < B)

/-- Sparse `(degree, coeff)` pairs for `(X; X)_\infty ^ 3` below `B` (valid for `B ≤ 210`). -/
@[expose] def jacobiCubePairs (B : ℕ) : List (ℕ × ℤ) :=
  ((List.range 20).map fun k : ℕ ↦
    let sgn : ℤ := if k % 2 = 0 then 1 else -1
    (k * (k + 1) / 2, sgn * (2 * (k : ℤ) + 1))).filter (·.1 < B)

/-- Sparse `(degree, coeff)` pairs representing `PowerSeries.expand m _ (seriesOfList a)`. -/
@[expose] def expandPairs (m B : ℕ) (a : List ℤ) : List (ℕ × ℤ) :=
  (List.range B).map fun i : ℕ ↦ (m * i, listCoeff a i)

/-- Dense length-`B` coefficient list constructed from sparse `(degree, coeff)` pairs. -/
@[expose] def lOfSparse (B : ℕ) (sp : List (ℕ × ℤ)) : List ℤ :=
  List.ofFn fun i : Fin B ↦
    sp.foldl (fun acc p ↦ if p.1 = i.val then acc + p.2 else acc) 0

/-- Length-`B` list multiplying a sparse `(degree, coeff)` list into `a`. -/
@[expose] def lMulSparse (B : ℕ) (sp : List (ℕ × ℤ)) (a : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin B ↦
    sp.foldl (fun acc p ↦ if p.1 ≤ i.val then acc + p.2 * listCoeff a (i.val - p.1) else acc) 0

/-- Dense length-`B` coefficient list of `(X ^ d; X ^ d)_\infty` for `B ≤ 300`. -/
@[expose] def lPent (d B : ℕ) : List ℤ := lOfSparse B (pentPairs d B)

/-- Repeated sparse multiplication by `(X ^ d; X ^ d)_\infty`. -/
@[expose] def lMulSparsePow (B d : ℕ) : ℕ → List ℤ → List ℤ
  | 0, a => a
  | k + 1, a => lMulSparse B (pentPairs d B) (lMulSparsePow B d k a)

/-- Repeated sparse multiplication using a precomputed sparse list `sp`. -/
@[expose] def lMulSparsePowSp (B : ℕ) (sp : List (ℕ × ℤ)) : ℕ → List ℤ → List ℤ
  | 0, a => a
  | k + 1, a => lMulSparse B sp (lMulSparsePowSp B sp k a)

private lemma listCoeff_ofFn {B : ℕ} (f : Fin B → ℤ) {n : ℕ} (hn : n < B) :
    listCoeff (List.ofFn f) n = f ⟨n, hn⟩ := by
  dsimp only [listCoeff]; simp [hn]

private lemma foldl_add_eq_add_sum {α : Type*} (l : List α) (g : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma finset_sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]

private lemma list_sum_map_mul {α : Type*} (l : List α) (f : α → ℤ) (c : ℤ) :
    (l.map f).sum * c = (l.map fun x ↦ f x * c).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

private lemma trunc_eq_seriesOfList_ofFn {B : ℕ} {F : ℤ⟦X⟧} {f : Fin B → ℤ}
    (hf : ∀ i : Fin B, PowerSeries.coeff i.val F = f i) :
    PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList (List.ofFn f)) := by
  rw [PowerSeries.trunc_eq_trunc_iff]
  intro n hn
  rw [hf ⟨n, hn⟩, coeff_seriesOfList, listCoeff_ofFn f hn]

/-- Equality of `seriesOfList` truncations from decidable finite prefix agreement. -/
lemma trunc_seriesOfList_eq_of_eq_on_fin {B : ℕ} {a b : List ℤ}
    (h : List.ofFn (fun i : Fin B ↦ listCoeff a i.val) =
      List.ofFn (fun i : Fin B ↦ listCoeff b i.val)) :
    PowerSeries.trunc B (seriesOfList a) = PowerSeries.trunc B (seriesOfList b) := by
  rw [PowerSeries.trunc_eq_trunc_iff]
  intro n hn
  have hi := congrArg (fun l ↦ l[n]?) h
  simpa [coeff_seriesOfList, hn] using hi

/-- Truncation rule for `1 : ℤ⟦X⟧`. -/
lemma trunc_one_eq_lOne (B : ℕ) :
    PowerSeries.trunc B (1 : ℤ⟦X⟧) = PowerSeries.trunc B (seriesOfList (lOne B)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  by_cases hi : i.val = 0
  · simp [PowerSeries.coeff_one, hi]
  · simp [PowerSeries.coeff_one, hi]

/-- Truncation rule for `F + G`. -/
lemma trunc_add_eq_lAdd {B : ℕ} {F G : ℤ⟦X⟧} {a b : List ℤ}
    (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList a))
    (hG : PowerSeries.trunc B G = PowerSeries.trunc B (seriesOfList b)) :
    PowerSeries.trunc B (F + G) = PowerSeries.trunc B (seriesOfList (lAdd B a b)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  rw [map_add, PowerSeries.coeff_eq_of_trunc_eq hF i.isLt,
    PowerSeries.coeff_eq_of_trunc_eq hG i.isLt, coeff_seriesOfList, coeff_seriesOfList]

/-- Truncation rule for `F - G`. -/
lemma trunc_sub_eq_lSub {B : ℕ} {F G : ℤ⟦X⟧} {a b : List ℤ}
    (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList a))
    (hG : PowerSeries.trunc B G = PowerSeries.trunc B (seriesOfList b)) :
    PowerSeries.trunc B (F - G) = PowerSeries.trunc B (seriesOfList (lSub B a b)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  rw [map_sub, PowerSeries.coeff_eq_of_trunc_eq hF i.isLt,
    PowerSeries.coeff_eq_of_trunc_eq hG i.isLt, coeff_seriesOfList, coeff_seriesOfList]

/-- Truncation rule for integer scalar multiplication. -/
lemma trunc_smul_eq_lSmul {B : ℕ} (c : ℤ) {F : ℤ⟦X⟧} {a : List ℤ}
    (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList a)) :
    PowerSeries.trunc B ((c : ℤ⟦X⟧) * F) = PowerSeries.trunc B (seriesOfList (lSmul B c a)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  rw [PowerSeries.coeff_intCast_mul, PowerSeries.coeff_eq_of_trunc_eq hF i.isLt,
    coeff_seriesOfList, Int.cast_id]

/-- Truncation rule for multiplying by `X ^ s`. -/
lemma trunc_shift_eq_lShift {B s : ℕ} {F : ℤ⟦X⟧} {a : List ℤ}
    (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList a)) :
    PowerSeries.trunc B (PowerSeries.X ^ s * F) =
      PowerSeries.trunc B (seriesOfList (lShift B s a)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · have hlt : i.val - s < B := by omega
    rw [PowerSeries.coeff_eq_of_trunc_eq hF hlt, coeff_seriesOfList]
  · rfl

/-- Truncation rule for `PowerSeries.dissect m r`. -/
lemma trunc_dissect_eq_lDissect {B m r : ℕ} (hr : r < m) {F : ℤ⟦X⟧} {a : List ℤ}
    (hF : PowerSeries.trunc (m * B) F = PowerSeries.trunc (m * B) (seriesOfList a)) :
    PowerSeries.trunc B (PowerSeries.dissect m r F) =
      PowerSeries.trunc B (seriesOfList (lDissect B m r a)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  have hmul : m * i.val + m = m * (i.val + 1) := by ring
  have hle : m * (i.val + 1) ≤ m * B := Nat.mul_le_mul_left m i.isLt
  have hlt : m * i.val + r < m * B := by omega
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_eq_of_trunc_eq hF hlt, coeff_seriesOfList]

/-- Truncation rule for `F * G`. -/
lemma trunc_mul_eq_lMul {B : ℕ} {F G : ℤ⟦X⟧} {a b : List ℤ}
    (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList a))
    (hG : PowerSeries.trunc B G = PowerSeries.trunc B (seriesOfList b)) :
    PowerSeries.trunc B (F * G) = PowerSeries.trunc B (seriesOfList (lMul B a b)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  have h1 := PowerSeries.trunc_mul_eq_of_trunc_eq hF hG
  rw [PowerSeries.coeff_eq_of_trunc_eq h1 i.isLt, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∑ j ∈ Finset.range (i.val + 1),
      PowerSeries.coeff j (seriesOfList a) * PowerSeries.coeff (i.val - j) (seriesOfList b) =
      ∑ j ∈ Finset.range (i.val + 1), listCoeff a j * listCoeff b (i.val - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_seriesOfList, coeff_seriesOfList]
  change ∑ j ∈ Finset.range (i.val + 1),
      PowerSeries.coeff j (seriesOfList a) * PowerSeries.coeff (i.val - j) (seriesOfList b) = _
  rw [hterm, finset_sum_range_eq_list_sum,
    foldl_add_eq_add_sum (List.range (i.val + 1))
      (fun j ↦ listCoeff a j * listCoeff b (i.val - j)) 0, zero_add]

/-- Truncation rule for `F ^ k` via binary squaring `lPow`. -/
lemma trunc_pow_eq_lPow {B : ℕ} {F : ℤ⟦X⟧} {a : List ℤ} (k : ℕ)
    (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList a)) :
    PowerSeries.trunc B (F ^ k) = PowerSeries.trunc B (seriesOfList (lPow B a k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [pow_zero, lPow] using trunc_one_eq_lOne B
    | succ m =>
      rw [lPow]
      split_ifs with hev
      · have hhalf_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have hhalf := ih ((m + 1) / 2) hhalf_lt
        have hmul := trunc_mul_eq_lMul hhalf hhalf
        have hexp : F ^ ((m + 1) / 2) * F ^ ((m + 1) / 2) = F ^ (m + 1) := by
          rw [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by omega]
        rwa [hexp] at hmul
      · have hm := ih m (Nat.lt_succ_self m)
        simpa only [pow_succ'] using trunc_mul_eq_lMul hF hm

private lemma pentagonal_ge_300_of_abs_ge_15 {k : ℤ} (hk : ¬ (-14 ≤ k ∧ k ≤ 14)) :
    300 ≤ pentagonal k := by
  have hp := two_mul_natCast_pentagonal k
  have hk2 : k ≤ -15 ∨ 15 ≤ k := by omega
  rcases hk2 with hneg | hpos
  · have : 2 * (pentagonal k : ℤ) ≥ 690 := by nlinarith
    omega
  · have : 2 * (pentagonal k : ℤ) ≥ 660 := by nlinarith
    omega

private lemma filter_map_sum_eq_map_sum {α : Type*} (l : List α) (f : α → ℕ × ℤ) (B n : ℕ)
    (hn : n < B) :
    (((l.map f).filter (·.1 < B)).map fun p ↦ if p.1 = n then p.2 else 0).sum =
      (l.map fun j ↦ if (f j).1 = n then (f j).2 else 0).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    by_cases hlt : (f hd).1 < B
    · rw [ite_eq_left (by simp [hlt]), List.map_cons, List.sum_cons, ih]
    · have hne : (f hd).1 ≠ n := fun heq ↦ hlt (heq ▸ hn)
      rw [ite_eq_right (by simp [hlt]), ih, ite_eq_right hne, zero_add]

private lemma listCoeff_lOfSparse {B : ℕ} (sp : List (ℕ × ℤ)) {d : ℕ} (hd : d < B) :
    listCoeff (lOfSparse B sp) d = (sp.map fun p ↦ if p.1 = d then p.2 else 0).sum := by
  rw [lOfSparse, listCoeff_ofFn _ hd]
  have hfun : (fun acc (p : ℕ × ℤ) ↦ if p.1 = d then acc + p.2 else acc) =
      (fun acc p ↦ acc + if p.1 = d then p.2 else 0) := by
    ext acc p; split_ifs <;> ring
  rw [hfun, foldl_add_eq_add_sum, zero_add]

private lemma negOnePow_int_eq_ite (k : ℤ) :
    (k.negOnePow : ℤ) = if k % 2 = 0 then 1 else -1 := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [Int.negOnePow_even _ ⟨m, rfl⟩, ite_eq_left (by omega)]; rfl
  · rw [Int.negOnePow_odd _ ⟨m, rfl⟩, ite_eq_right (by omega)]; rfl

private lemma negOnePow_nat_eq_ite (k : ℕ) :
    (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, ite_eq_left (Nat.even_iff.mp hk)]
  · rw [hk.neg_one_pow, ite_eq_right (by rw [Nat.odd_iff.mp hk]; decide)]

private lemma foldl_filter_ne_zero (k : ℕ) (sp : List (ℕ × ℤ)) (init : ℤ) :
    (sp.filter (fun p ↦ decide (p.2 ≠ 0))).foldl
        (fun acc p ↦ if p.1 = k then acc + p.2 else acc) init =
      sp.foldl (fun acc p ↦ if p.1 = k then acc + p.2 else acc) init := by
  induction sp generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h0 : hd.2 = 0
    · simp only [List.filter_cons, h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.foldl_cons, add_zero, ite_self]
      exact ih init
    · simp only [List.filter_cons, ne_eq, h0, not_false_eq_true, decide_true, ↓reduceIte,
        List.foldl_cons]
      exact ih _

/-- Dropping zero-coefficient pairs from a sparse list preserves `lOfSparse`. -/
lemma lOfSparse_filter_ne_zero (B : ℕ) (sp : List (ℕ × ℤ)) :
    lOfSparse B (sp.filter (fun p ↦ decide (p.2 ≠ 0))) = lOfSparse B sp := by
  simp only [lOfSparse]
  congr 1; funext i
  exact foldl_filter_ne_zero i.val sp 0

private lemma pentPairs_foldl_eq_sum (d B n : ℕ) (hn : n < B) :
    (pentPairs d B).foldl (fun acc p ↦ if p.1 = n then acc + p.2 else acc) 0 =
      ∑ j ∈ Finset.range 29,
        let k : ℤ := (j : ℤ) - 14
        if d * pentagonal k = n then (k.negOnePow : ℤ) else 0 := by
  have hfold : (pentPairs d B).foldl (fun acc p ↦ if p.1 = n then acc + p.2 else acc) 0 =
      ((pentPairs d B).map fun p ↦ if p.1 = n then p.2 else 0).sum := by
    have hfun : (fun acc (p : ℕ × ℤ) ↦ if p.1 = n then acc + p.2 else acc) =
        (fun acc p ↦ acc + if p.1 = n then p.2 else 0) := by
      ext acc p; split_ifs <;> ring
    rw [hfun, foldl_add_eq_add_sum, zero_add]
  have hf_eq : (fun j : ℕ ↦
      let k : ℤ := (j : ℤ) - 14
      (d * (k * (3 * k - 1) / 2).toNat, if k % 2 = 0 then (1 : ℤ) else -1)) =
      (fun j : ℕ ↦ let k : ℤ := (j : ℤ) - 14; (d * pentagonal k, (k.negOnePow : ℤ))) := by
    funext j; dsimp only
    rw [← pentagonal_def, ← negOnePow_int_eq_ite]
  rw [hfold, pentPairs, hf_eq, filter_map_sum_eq_map_sum (List.range 29)
    (fun j : ℕ ↦ let k : ℤ := (j : ℤ) - 14; (d * pentagonal k, (k.negOnePow : ℤ))) B n hn]
  exact (finset_sum_range_eq_list_sum 29
    (fun j : ℕ ↦ let k : ℤ := (j : ℤ) - 14
      if d * pentagonal k = n then (k.negOnePow : ℤ) else 0)).symm

/-- Truncation rule for `(X ^ d; X ^ d)_\infty` below `B ≤ 300`. -/
lemma trunc_pent_eq_lPent {d B : ℕ} (hd : 0 < d) (hB : B ≤ 300) :
    PowerSeries.trunc B (PowerSeries.expand d hd.ne' (PowerSeries.pentagonalSeries ℤ)) =
      PowerSeries.trunc B (seriesOfList (lPent d B)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  rw [pentPairs_foldl_eq_sum d B i.val i.isLt]
  have hinj : Function.Injective (fun j : ℕ ↦ d * pentagonal ((j : ℤ) - 14)) := fun j₁ j₂ h ↦ by
    have hp := pentagonal_injective (Nat.eq_of_mul_eq_mul_left hd h)
    omega
  by_cases hmem : ∃ j ∈ Finset.range 29, d * pentagonal ((j : ℤ) - 14) = i.val
  · obtain ⟨j₀, hj₀, hjeq⟩ := hmem
    rw [Finset.sum_eq_single j₀
      (fun j _ hne ↦ by dsimp only; rw [ite_eq_right (fun h ↦ hne (hinj (h.trans hjeq.symm)))])
      (fun hnot ↦ absurd hj₀ hnot)]
    dsimp only; rw [ite_eq_left hjeq, ← hjeq, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      dsimp only; rw [ite_eq_right (fun h ↦ hmem ⟨j, hj, h⟩)]]
    by_cases hdvd : d ∣ i.val
    · obtain ⟨m, hm⟩ := hdvd
      rw [hm, PowerSeries.coeff_expand_mul]
      refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ fun ⟨k, hk⟩ ↦ ?_
      have hk14 : -14 ≤ k ∧ k ≤ 14 := by
        by_contra hnot
        have h300 := pentagonal_ge_300_of_abs_ge_15 hnot
        have hdm : d * m < 300 := hm ▸ i.isLt.trans_le hB
        have : 1 * pentagonal k ≤ d * m := by rw [hk]; exact Nat.mul_le_mul_right _ hd
        omega
      let j : ℕ := (k + 14).toNat
      have hj29 : j ∈ Finset.range 29 := by rw [Finset.mem_range]; omega
      have hjk : (j : ℤ) - 14 = k := by omega
      exact hmem ⟨j, hj29, by rw [hjk, hk, ← hm]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd d hd.ne' _ hdvd

/-- Truncation rule for `(X ^ d; X ^ d)_\infty` using an equivalent sparse list `sp`. -/
lemma trunc_pent_eq_lOfSparse {d B : ℕ} (hd : 0 < d) (hB : B ≤ 300) (sp : List (ℕ × ℤ))
    (hsp : lOfSparse B sp = lPent d B) :
    PowerSeries.trunc B (PowerSeries.expand d hd.ne' (PowerSeries.pentagonalSeries ℤ)) =
      PowerSeries.trunc B (seriesOfList (lOfSparse B sp)) := by
  rw [hsp]; exact trunc_pent_eq_lPent hd hB

/-- Truncation rule for `(X; X)_\infty ^ 3` using an equivalent sparse list `sp` (`B ≤ 210`). -/
lemma trunc_pent_cube_eq_lOfSparse {B : ℕ} (hB : B ≤ 210) (sp : List (ℕ × ℤ))
    (hsp : lOfSparse B sp = lOfSparse B (jacobiCubePairs B)) :
    PowerSeries.trunc B (PowerSeries.pentagonalSeries ℤ ^ 3) =
      PowerSeries.trunc B (seriesOfList (lOfSparse B sp)) := by
  rw [hsp, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  have hfold : (jacobiCubePairs B).foldl (fun acc p ↦ if p.1 = i.val then acc + p.2 else acc) 0 =
      ∑ k ∈ Finset.range 20,
        if k * (k + 1) / 2 = i.val then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0 := by
    have hfun : (fun acc (p : ℕ × ℤ) ↦ if p.1 = i.val then acc + p.2 else acc) =
        (fun acc p ↦ acc + if p.1 = i.val then p.2 else 0) := by
      ext acc p; split_ifs <;> ring
    have hf_eq : (fun k : ℕ ↦
        let sgn : ℤ := if k % 2 = 0 then 1 else -1
        (k * (k + 1) / 2, sgn * (2 * (k : ℤ) + 1))) =
        (fun k : ℕ ↦ (k * (k + 1) / 2, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1))) := by
      funext k; dsimp only; rw [← negOnePow_nat_eq_ite]
    rw [hfun, foldl_add_eq_add_sum, zero_add, jacobiCubePairs, hf_eq,
      filter_map_sum_eq_map_sum (List.range 20)
        (fun k : ℕ ↦ (k * (k + 1) / 2, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1))) B i.val i.isLt]
    exact (finset_sum_range_eq_list_sum 20
      (fun k : ℕ ↦ if k * (k + 1) / 2 = i.val then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0)).symm
  rw [hfold]
  have hinj : Function.Injective (fun k : ℕ ↦ k * (k + 1) / 2) := fun a b h ↦ by
    have h2a : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
    have h2b : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self b))
    nlinarith
  by_cases hmem : ∃ k ∈ Finset.range 20, k * (k + 1) / 2 = i.val
  · obtain ⟨k₀, hk₀, hkeq⟩ := hmem
    rw [Finset.sum_eq_single k₀
      (fun k _ hne ↦ by rw [ite_eq_right (fun h ↦ hne (hinj (h.trans hkeq.symm)))])
      (fun hnot ↦ absurd hk₀ hnot)]
    rw [ite_eq_left hkeq, ← hkeq, PowerSeries.coeff_jacobiCubeSeries_tri]
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [ite_eq_right (fun h ↦ hmem ⟨k, hk, h⟩)]]
    refine PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ ?_
    have hk20 : k < 20 := by
      by_contra hge
      have h1 : 20 ≤ k := by omega
      have h210 : 210 ≤ k * (k + 1) / 2 := by
        have h2k : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        nlinarith
      omega
    exact hmem ⟨k, Finset.mem_range.mpr hk20, hk⟩

/-- Truncation rule for `PowerSeries.expand m _ F` via `expandPairs`. -/
lemma trunc_expand_eq_lOfSparse {m B N : ℕ} (hm : 0 < m) (hN : N = m * B)
    {F : ℤ⟦X⟧} {a : List ℤ} (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList a)) :
    PowerSeries.trunc N (PowerSeries.expand m hm.ne' F) =
      PowerSeries.trunc N (seriesOfList (lOfSparse N (expandPairs m B a))) := by
  subst hN
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  have hfold : (expandPairs m B a).foldl (fun acc p ↦ if p.1 = i.val then acc + p.2 else acc) 0 =
      ∑ k ∈ Finset.range B, if m * k = i.val then listCoeff a k else 0 := by
    have hfun : (fun acc (p : ℕ × ℤ) ↦ if p.1 = i.val then acc + p.2 else acc) =
        (fun acc p ↦ acc + if p.1 = i.val then p.2 else 0) := by
      ext acc p; split_ifs <;> ring
    rw [hfun, foldl_add_eq_add_sum, zero_add, expandPairs, List.map_map]
    exact (finset_sum_range_eq_list_sum B
      (fun k : ℕ ↦ if m * k = i.val then listCoeff a k else 0)).symm
  rw [hfold]
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hm h
  by_cases hdvd : m ∣ i.val
  · obtain ⟨k, hk⟩ := hdvd
    have hkB : k < B := by
      have : m * k < m * B := hk ▸ i.isLt
      exact Nat.lt_of_mul_lt_mul_left this
    rw [hk, PowerSeries.coeff_expand_mul, PowerSeries.coeff_eq_of_trunc_eq hF hkB,
      coeff_seriesOfList, Finset.sum_eq_single k
        (fun j _ hne ↦ by rw [ite_eq_right (fun h ↦ hne (hinj h))])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hkB) hnot)]
    rw [ite_eq_left rfl]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm.ne' F hdvd, Finset.sum_eq_zero]
    intro j _; rw [ite_eq_right (fun h ↦ hdvd ⟨j, h.symm⟩)]

/-- Truncation rule for multiplying a sparse list representation into `G`. -/
lemma trunc_mulSparse_eq_lMulSparse {B : ℕ} (sp : List (ℕ × ℤ)) {F G : ℤ⟦X⟧} {a : List ℤ}
    (hF : PowerSeries.trunc B F = PowerSeries.trunc B (seriesOfList (lOfSparse B sp)))
    (hG : PowerSeries.trunc B G = PowerSeries.trunc B (seriesOfList a)) :
    PowerSeries.trunc B (F * G) = PowerSeries.trunc B (seriesOfList (lMulSparse B sp a)) := by
  refine trunc_eq_seriesOfList_ofFn fun i ↦ ?_
  have h1 := PowerSeries.trunc_mul_eq_of_trunc_eq hF hG
  rw [PowerSeries.coeff_eq_of_trunc_eq h1 i.isLt, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∑ d ∈ Finset.range (i.val + 1),
      PowerSeries.coeff d (seriesOfList (lOfSparse B sp)) *
        PowerSeries.coeff (i.val - d) (seriesOfList a) =
      ∑ d ∈ Finset.range (i.val + 1),
        ((sp.map fun p ↦ if p.1 = d then p.2 * listCoeff a (i.val - d) else 0).sum) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdB : d < B := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans_lt i.isLt
    rw [coeff_seriesOfList, coeff_seriesOfList, listCoeff_lOfSparse sp hdB,
      list_sum_map_mul sp (fun p ↦ if p.1 = d then p.2 else 0) (listCoeff a (i.val - d))]
    congr 1; congr 1; ext p; split_ifs <;> simp
  change ∑ d ∈ Finset.range (i.val + 1),
      PowerSeries.coeff d (seriesOfList (lOfSparse B sp)) *
        PowerSeries.coeff (i.val - d) (seriesOfList a) =
    sp.foldl (fun acc p ↦ if p.1 ≤ i.val then acc + p.2 * listCoeff a (i.val - p.1) else acc) 0
  rw [hterm]
  have hswap : ∀ l : List (ℕ × ℤ),
      ∑ d ∈ Finset.range (i.val + 1),
        (l.map fun p ↦ if p.1 = d then p.2 * listCoeff a (i.val - d) else 0).sum =
      (l.map fun p ↦ if p.1 ≤ i.val then p.2 * listCoeff a (i.val - p.1) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd' tl ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      by_cases hle : hd'.1 ≤ i.val
      · have hmem : hd'.1 ∈ Finset.range (i.val + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [ite_eq_left hle, Finset.sum_eq_single hd'.1
          (fun d _ hne ↦ ite_eq_right (Ne.symm hne)) (fun hnot ↦ absurd hmem hnot),
          ite_eq_left rfl]
      · rw [ite_eq_right hle, Finset.sum_eq_zero fun d hd_mem ↦
          ite_eq_right fun (heq : hd'.1 = d) ↦
            hle (heq ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hd_mem))]
  rw [hswap]
  have hfun : (fun acc (p : ℕ × ℤ) ↦ if p.1 ≤ i.val then
        acc + p.2 * listCoeff a (i.val - p.1) else acc) =
      (fun acc p ↦ acc + if p.1 ≤ i.val then p.2 * listCoeff a (i.val - p.1) else 0) := by
    ext acc p; split_ifs <;> ring
  rw [hfun, foldl_add_eq_add_sum, zero_add]

private lemma trunc_pentPow_mul_eq_lMulSparsePow {B d : ℕ} (hd : 0 < d) (hB : B ≤ 300)
    (k : ℕ) {G : ℤ⟦X⟧} {a : List ℤ}
    (hG : PowerSeries.trunc B G = PowerSeries.trunc B (seriesOfList a)) :
    PowerSeries.trunc B
        ((PowerSeries.expand d hd.ne' (PowerSeries.pentagonalSeries ℤ)) ^ k * G) =
      PowerSeries.trunc B (seriesOfList (lMulSparsePow B d k a)) := by
  induction k generalizing G a with
  | zero => simpa only [pow_zero, one_mul, lMulSparsePow] using hG
  | succ k ih =>
    rw [pow_succ', mul_assoc, lMulSparsePow]
    exact trunc_mulSparse_eq_lMulSparse (pentPairs d B) (trunc_pent_eq_lPent hd hB) (ih hG)

private lemma trunc_pentPow_mul_eq_lMulSparsePowSp {B d : ℕ} (hd : 0 < d) (hB : B ≤ 300)
    (sp : List (ℕ × ℤ)) (hsp : lOfSparse B sp = lPent d B) (k : ℕ) {G : ℤ⟦X⟧} {a : List ℤ}
    (hG : PowerSeries.trunc B G = PowerSeries.trunc B (seriesOfList a)) :
    PowerSeries.trunc B
        ((PowerSeries.expand d hd.ne' (PowerSeries.pentagonalSeries ℤ)) ^ k * G) =
      PowerSeries.trunc B (seriesOfList (lMulSparsePowSp B sp k a)) := by
  induction k generalizing G a with
  | zero => simpa only [pow_zero, one_mul, lMulSparsePowSp] using hG
  | succ k ih =>
    rw [pow_succ', mul_assoc, lMulSparsePowSp]
    exact trunc_mulSparse_eq_lMulSparse sp (trunc_pent_eq_lOfSparse hd hB sp hsp) (ih hG)

private lemma etaQuotientSeries_clear_mul {N : ℕ} (hN : N ≠ 0) (d : Fin 4 → ℕ)
    (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N) (r : Fin 4 → ℤ) (s : ℕ) :
    let f : Fin 4 → ℤ⟦X⟧ := fun i ↦
      PowerSeries.expand (d i) (Nat.pos_of_dvd_of_pos (hd_dvd i) (Nat.pos_of_ne_zero hN)).ne'
        (PowerSeries.pentagonalSeries ℤ)
    let p : Fin 4 → ℕ := fun i ↦ if 0 ≤ r i then (r i).toNat else 0
    let q : Fin 4 → ℕ := fun i ↦ if r i < 0 then (-r i).toNat else 0
    IsUnit (∏ i : Fin 4, f i ^ q i) ∧
      (∏ i : Fin 4, f i ^ q i) * ModularForm.etaQuotientSeries (etaExp d r) N s =
        PowerSeries.X ^ s * (∏ i : Fin 4, f i ^ p i) := by
  intro f p q
  have hd : ∀ i : Fin 4, 0 < d i := fun i ↦ Nat.pos_of_dvd_of_pos (hd_dvd i) (Nat.pos_of_ne_zero hN)
  have hunit : ∀ i : Fin 4, IsUnit (f i ^ q i) := fun i ↦
    (PowerSeries.isUnit_expand_pentagonalSeries ℤ (hd i).ne').pow (q i)
  refine ⟨?_, ?_⟩
  · rw [Fin.prod_univ_four]
    exact (((hunit 0).mul (hunit 1)).mul (hunit 2)).mul (hunit 3)
  · rw [etaQuotientSeries_eval hN d hd_inj hd_dvd r s, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcc : PowerSeries.constantCoeff (f i) = 1 := by
      rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]
    by_cases hri : 0 ≤ r i
    · have hn : ¬ r i < 0 := not_lt.mpr hri
      simp only [hri, ↓reduceIte, hn, pow_zero, one_mul, p, q, f]
    · have hlt : r i < 0 := lt_of_not_ge hri
      simp only [hri, ↓reduceIte, hlt, pow_zero, p, q, f]
      rw [← mul_pow, PowerSeries.mul_invOfUnit _ 1 hcc, one_pow]

/-- Truncation certificate checker for `ModularForm.etaQuotientSeries (etaExp d r) N s` by
clearing denominators. -/
lemma trunc_etaQuotientSeries_of_clear {B N : ℕ} (hB : B ≤ 300) (hN : N ≠ 0)
    (d : Fin 4 → ℕ) (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N)
    (r : Fin 4 → ℤ) (s : ℕ) (target : List ℤ)
    (hcheck :
      lMulSparsePow B (d 0) (if r 0 < 0 then (-r 0).toNat else 0)
        (lMulSparsePow B (d 1) (if r 1 < 0 then (-r 1).toNat else 0)
          (lMulSparsePow B (d 2) (if r 2 < 0 then (-r 2).toNat else 0)
            (lMulSparsePow B (d 3) (if r 3 < 0 then (-r 3).toNat else 0) target))) =
      lShift B s
        (lMulSparsePow B (d 0) (if 0 ≤ r 0 then (r 0).toNat else 0)
          (lMulSparsePow B (d 1) (if 0 ≤ r 1 then (r 1).toNat else 0)
            (lMulSparsePow B (d 2) (if 0 ≤ r 2 then (r 2).toNat else 0)
              (lMulSparsePow B (d 3) (if 0 ≤ r 3 then (r 3).toNat else 0) (lOne B)))))) :
    PowerSeries.trunc B (ModularForm.etaQuotientSeries (etaExp d r) N s) =
      PowerSeries.trunc B (seriesOfList target) := by
  have hd : ∀ i : Fin 4, 0 < d i := fun i ↦ Nat.pos_of_dvd_of_pos (hd_dvd i) (Nat.pos_of_ne_zero hN)
  let f : Fin 4 → ℤ⟦X⟧ := fun i ↦
    PowerSeries.expand (d i) (hd i).ne' (PowerSeries.pentagonalSeries ℤ)
  let p : Fin 4 → ℕ := fun i ↦ if 0 ≤ r i then (r i).toNat else 0
  let q : Fin 4 → ℕ := fun i ↦ if r i < 0 then (-r i).toNat else 0
  let D : ℤ⟦X⟧ := ∏ i : Fin 4, f i ^ q i
  let M : ℤ⟦X⟧ := ∏ i : Fin 4, f i ^ p i
  obtain ⟨hD_unit, hDN⟩ := etaQuotientSeries_clear_mul hN d hd_inj hd_dvd r s
  have hL : PowerSeries.trunc B (D * seriesOfList target) =
      PowerSeries.trunc B (seriesOfList (lMulSparsePow B (d 0) (q 0)
        (lMulSparsePow B (d 1) (q 1) (lMulSparsePow B (d 2) (q 2)
          (lMulSparsePow B (d 3) (q 3) target))))) := by
    dsimp only [D]; rw [Fin.prod_univ_four, mul_assoc, mul_assoc, mul_assoc]
    exact trunc_pentPow_mul_eq_lMulSparsePow (hd 0) hB (q 0)
      (trunc_pentPow_mul_eq_lMulSparsePow (hd 1) hB (q 1)
        (trunc_pentPow_mul_eq_lMulSparsePow (hd 2) hB (q 2)
          (trunc_pentPow_mul_eq_lMulSparsePow (hd 3) hB (q 3) rfl)))
  have hR : PowerSeries.trunc B (PowerSeries.X ^ s * M) =
      PowerSeries.trunc B (seriesOfList (lShift B s
        (lMulSparsePow B (d 0) (p 0) (lMulSparsePow B (d 1) (p 1)
          (lMulSparsePow B (d 2) (p 2) (lMulSparsePow B (d 3) (p 3) (lOne B))))))) := by
    dsimp only [M]; rw [Fin.prod_univ_four]
    refine trunc_shift_eq_lShift ?_
    rw [← mul_one (f 3 ^ p 3), mul_assoc, mul_assoc]
    exact trunc_pentPow_mul_eq_lMulSparsePow (hd 0) hB (p 0)
      (trunc_pentPow_mul_eq_lMulSparsePow (hd 1) hB (p 1)
        (trunc_pentPow_mul_eq_lMulSparsePow (hd 2) hB (p 2)
          (trunc_pentPow_mul_eq_lMulSparsePow (hd 3) hB (p 3) (trunc_one_eq_lOne B))))
  have hEq : PowerSeries.trunc B (D * seriesOfList target) =
      PowerSeries.trunc B (D * ModularForm.etaQuotientSeries (etaExp d r) N s) := by
    rw [hL, hcheck, ← hR, hDN]
  obtain ⟨uD, huD⟩ := hD_unit
  have huD' : D = ↑uD := huD.symm
  have hu := PowerSeries.trunc_mul_eq_of_trunc_eq
    (rfl : PowerSeries.trunc B (↑uD⁻¹ : ℤ⟦X⟧) = PowerSeries.trunc B (↑uD⁻¹ : ℤ⟦X⟧)) hEq
  rw [huD', ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at hu
  exact hu.symm

/-- Precomputed-sparse variant of `trunc_etaQuotientSeries_of_clear`. -/
lemma trunc_etaQuotientSeries_of_clear_sp {B N : ℕ} (hB : B ≤ 300) (hN : N ≠ 0)
    (d : Fin 4 → ℕ) (hd_inj : Function.Injective d) (hd_dvd : ∀ i, d i ∣ N)
    (sp : Fin 4 → List (ℕ × ℤ))
    (hsp : ∀ i, lOfSparse B (sp i) = lPent (d i) B)
    (r : Fin 4 → ℤ) (s : ℕ) (target : List ℤ)
    (hcheck :
      lMulSparsePowSp B (sp 0) (if r 0 < 0 then (-r 0).toNat else 0)
        (lMulSparsePowSp B (sp 1) (if r 1 < 0 then (-r 1).toNat else 0)
          (lMulSparsePowSp B (sp 2) (if r 2 < 0 then (-r 2).toNat else 0)
            (lMulSparsePowSp B (sp 3) (if r 3 < 0 then (-r 3).toNat else 0) target))) =
      lShift B s
        (lMulSparsePowSp B (sp 0) (if 0 ≤ r 0 then (r 0).toNat else 0)
          (lMulSparsePowSp B (sp 1) (if 0 ≤ r 1 then (r 1).toNat else 0)
            (lMulSparsePowSp B (sp 2) (if 0 ≤ r 2 then (r 2).toNat else 0)
              (lMulSparsePowSp B (sp 3) (if 0 ≤ r 3 then (r 3).toNat else 0) (lOne B)))))) :
    PowerSeries.trunc B (ModularForm.etaQuotientSeries (etaExp d r) N s) =
      PowerSeries.trunc B (seriesOfList target) := by
  have hd : ∀ i : Fin 4, 0 < d i := fun i ↦ Nat.pos_of_dvd_of_pos (hd_dvd i) (Nat.pos_of_ne_zero hN)
  let f : Fin 4 → ℤ⟦X⟧ := fun i ↦
    PowerSeries.expand (d i) (hd i).ne' (PowerSeries.pentagonalSeries ℤ)
  let p : Fin 4 → ℕ := fun i ↦ if 0 ≤ r i then (r i).toNat else 0
  let q : Fin 4 → ℕ := fun i ↦ if r i < 0 then (-r i).toNat else 0
  let D : ℤ⟦X⟧ := ∏ i : Fin 4, f i ^ q i
  let M : ℤ⟦X⟧ := ∏ i : Fin 4, f i ^ p i
  obtain ⟨hD_unit, hDN⟩ := etaQuotientSeries_clear_mul hN d hd_inj hd_dvd r s
  have hL : PowerSeries.trunc B (D * seriesOfList target) =
      PowerSeries.trunc B (seriesOfList (lMulSparsePowSp B (sp 0) (q 0)
        (lMulSparsePowSp B (sp 1) (q 1) (lMulSparsePowSp B (sp 2) (q 2)
          (lMulSparsePowSp B (sp 3) (q 3) target))))) := by
    dsimp only [D]; rw [Fin.prod_univ_four, mul_assoc, mul_assoc, mul_assoc]
    exact trunc_pentPow_mul_eq_lMulSparsePowSp (hd 0) hB (sp 0) (hsp 0) (q 0)
      (trunc_pentPow_mul_eq_lMulSparsePowSp (hd 1) hB (sp 1) (hsp 1) (q 1)
        (trunc_pentPow_mul_eq_lMulSparsePowSp (hd 2) hB (sp 2) (hsp 2) (q 2)
          (trunc_pentPow_mul_eq_lMulSparsePowSp (hd 3) hB (sp 3) (hsp 3) (q 3) rfl)))
  have hR : PowerSeries.trunc B (PowerSeries.X ^ s * M) =
      PowerSeries.trunc B (seriesOfList (lShift B s
        (lMulSparsePowSp B (sp 0) (p 0) (lMulSparsePowSp B (sp 1) (p 1)
          (lMulSparsePowSp B (sp 2) (p 2) (lMulSparsePowSp B (sp 3) (p 3) (lOne B))))))) := by
    dsimp only [M]; rw [Fin.prod_univ_four]
    refine trunc_shift_eq_lShift ?_
    rw [← mul_one (f 3 ^ p 3), mul_assoc, mul_assoc]
    exact trunc_pentPow_mul_eq_lMulSparsePowSp (hd 0) hB (sp 0) (hsp 0) (p 0)
      (trunc_pentPow_mul_eq_lMulSparsePowSp (hd 1) hB (sp 1) (hsp 1) (p 1)
        (trunc_pentPow_mul_eq_lMulSparsePowSp (hd 2) hB (sp 2) (hsp 2) (p 2)
          (trunc_pentPow_mul_eq_lMulSparsePowSp (hd 3) hB (sp 3) (hsp 3) (p 3)
            (trunc_one_eq_lOne B))))
  have hEq : PowerSeries.trunc B (D * seriesOfList target) =
      PowerSeries.trunc B (D * ModularForm.etaQuotientSeries (etaExp d r) N s) := by
    rw [hL, hcheck, ← hR, hDN]
  obtain ⟨uD, huD⟩ := hD_unit
  have huD' : D = ↑uD := huD.symm
  have hu := PowerSeries.trunc_mul_eq_of_trunc_eq
    (rfl : PowerSeries.trunc B (↑uD⁻¹ : ℤ⟦X⟧) = PowerSeries.trunc B (↑uD⁻¹ : ℤ⟦X⟧)) hEq
  rw [huD', ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at hu
  exact hu.symm

end Papers.arxiv_2505_19991
