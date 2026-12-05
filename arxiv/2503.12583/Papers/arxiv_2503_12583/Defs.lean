module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Extending recent work of Nath, Saikia, and Sarma on $k$-tuple $\ell$-regular
   partitions", arXiv:2503.12583, https://arxiv.org/abs/2503.12583. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import Mathlib.Tactic.NormNum

/-!
# Definitions and Generating Functions for $k$-Tuple $\ell$-Regular Partitions

This module defines $k$-tuple $\ell$-regular partitions of $n$ (`RegularTuplePartition`),
establishes their canonical equivalence with colored partitions (`equivColoredPartition`) and
weighted partition counts (`regularTupleCount_eq_weightedPartitionCount`), defines the formal
$q$-series `fSeries`, `regularTupleSeries`, and `triRegularSeries`, and proves the generating
function identities
$\sum_{n \ge 0} T_{\ell,k}(n) q^n = f_\ell^k / f_1^k$ and
$\sum_{n \ge 0} T_\ell(n) q^n = f_\ell^3 / f_1^3$, together with concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2503_12583

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### $k$-tuple $\ell$-regular partitions -/

/-- A $k$-tuple $\ell$-regular partition of $n$: a $k$-tuple of sizes summing to $n$, together
with an ordinary integer partition of each size having no part divisible by $\ell$. -/
@[ext]
structure RegularTuplePartition (ℓ k n : ℕ) where
  /-- Component partition sizes. -/
  sizes : Fin k → ℕ
  /-- The component sizes sum to `n`. -/
  sum_sizes : ∑ i : Fin k, sizes i = n
  /-- Partition of each component size. -/
  parts : ∀ i : Fin k, (sizes i).Partition
  /-- Regularity: no part of any component partition is divisible by `ℓ`. -/
  parts_reg : ∀ (i : Fin k) {m : ℕ}, m ∈ (parts i).parts → ¬ ℓ ∣ m

/-- Extensionality for `RegularTuplePartition` via component part multisets. -/
theorem RegularTuplePartition.ext_parts {ℓ k n : ℕ} {Λ₁ Λ₂ : RegularTuplePartition ℓ k n}
    (h : ∀ i : Fin k, (Λ₁.parts i).parts = (Λ₂.parts i).parts) : Λ₁ = Λ₂ := by
  have hs : Λ₁.sizes = Λ₂.sizes := funext fun i ↦ by
    rw [← (Λ₁.parts i).parts_sum, h i, (Λ₂.parts i).parts_sum]
  cases Λ₁ with
  | mk s₁ hs₁ p₁ hr₁ =>
    cases Λ₂ with
    | mk s₂ hs₂ p₂ hr₂ =>
      dsimp only at hs h
      subst hs
      congr 1
      funext i
      exact Nat.Partition.ext (h i)

/-- Computable decidable equality on `RegularTuplePartition ℓ k n`. -/
instance instDecidableEqRegularTuplePartition (ℓ k n : ℕ) :
    DecidableEq (RegularTuplePartition ℓ k n) := fun Λ₁ Λ₂ ↦
  decidable_of_iff (∀ i : Fin k, (Λ₁.parts i).parts = (Λ₂.parts i).parts)
    ⟨RegularTuplePartition.ext_parts, fun h i ↦ by subst h; rfl⟩

private lemma sum_map_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma filter_finset_sum {ι α : Type*} (s : Finset ι) (p : α → Prop)
    [DecidablePred p] (f : ι → Multiset α) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma sum_filter_snd_eq (k : ℕ) (s : Multiset (ℕ × ℕ))
    (hs : ∀ p ∈ s, p.2 < k) :
    ∑ i : Fin k, s.filter (fun p ↦ p.2 = i.val) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp : p.2 < k := hs p (Multiset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q.2 < k := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    have hstep : ∀ i : Fin k,
        (p ::ₘ s).filter (fun q ↦ q.2 = i.val) =
          (if p.2 = i.val then ({p} : Multiset (ℕ × ℕ)) else 0) +
            s.filter (fun q ↦ q.2 = i.val) := fun i ↦ by
      by_cases hpi : p.2 = i.val
      · simp [Multiset.filter_cons_of_pos, hpi, Multiset.singleton_add]
      · simp [Multiset.filter_cons_of_neg, hpi]
    simp_rw [hstep, Finset.sum_add_distrib, ih hs']
    have hsingle :
        (∑ i : Fin k, if p.2 = i.val then ({p} : Multiset (ℕ × ℕ)) else 0) = {p} := by
      rw [Finset.sum_eq_single (⟨p.2, hp⟩ : Fin k)]
      · simp
      · intro i _ hi
        have hne : p.2 ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ (⟨p.2, hp⟩ : Fin k)) h
    rw [hsingle, Multiset.singleton_add]

private lemma colored_part_mem_bounds {ℓ k n : ℕ}
    {C : Combinatorics.ColoredPartition (fun m ↦ if ¬ ℓ ∣ m then k else 0) n}
    {p : ℕ × ℕ} (hp : p ∈ C.parts) : ¬ ℓ ∣ p.1 ∧ p.2 < k := by
  have hcol := C.parts_color hp
  by_cases hdiv : ℓ ∣ p.1
  · rw [ite_eq_right (not_not.mpr hdiv)] at hcol
    exact absurd hcol (Nat.not_lt_zero _)
  · rw [ite_eq_left hdiv] at hcol
    exact ⟨hdiv, hcol⟩

/-- Canonical equivalence between $k$-tuple $\ell$-regular partitions of `n` and colored
partitions of `n` with `k` colors on parts not divisible by `ℓ` and `0` colors on multiples
of `ℓ`. -/
def equivColoredPartition (ℓ k n : ℕ) :
    RegularTuplePartition ℓ k n ≃
      Combinatorics.ColoredPartition (fun m ↦ if ¬ ℓ ∣ m then k else 0) n where
  toFun Λ :=
    { parts := ∑ i : Fin k, (Λ.parts i).parts.map (·, i.val)
      parts_pos hp := by
        rw [Multiset.mem_sum] at hp
        obtain ⟨i, _, hp⟩ := hp
        rw [Multiset.mem_map] at hp
        obtain ⟨m, hm, rfl⟩ := hp
        exact (Λ.parts i).parts_pos hm
      parts_color hp := by
        rw [Multiset.mem_sum] at hp
        obtain ⟨i, _, hp⟩ := hp
        rw [Multiset.mem_map] at hp
        obtain ⟨m, hm, rfl⟩ := hp
        dsimp only
        rw [ite_eq_left (Λ.parts_reg i hm)]
        exact i.isLt
      parts_sum := by
        rw [sum_map_fst_finset_sum]
        calc ∑ i : Fin k, (((Λ.parts i).parts.map (·, i.val)).map Prod.fst).sum
            = ∑ i : Fin k, (Λ.parts i).parts.sum := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [Multiset.map_map]
          _ = ∑ i : Fin k, Λ.sizes i := by
              refine Finset.sum_congr rfl fun i _ ↦ (Λ.parts i).parts_sum
          _ = n := Λ.sum_sizes }
  invFun C :=
    { sizes := fun i ↦ ((C.parts.filter (fun p ↦ p.2 = i.val)).map Prod.fst).sum
      sum_sizes := by
        have hlt : ∀ p ∈ C.parts, p.2 < k := fun p hp ↦ (colored_part_mem_bounds hp).2
        have hsum := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
          (sum_filter_snd_eq k C.parts hlt)
        rw [sum_map_fst_finset_sum, C.parts_sum] at hsum
        exact hsum
      parts := fun i ↦
        { parts := (C.parts.filter (fun p ↦ p.2 = i.val)).map Prod.fst
          parts_pos hm := by
            rw [Multiset.mem_map] at hm
            obtain ⟨p, hp, rfl⟩ := hm
            exact C.parts_pos (Multiset.mem_of_mem_filter hp)
          parts_sum := rfl }
      parts_reg := fun i m hm ↦ by
        rw [Multiset.mem_map] at hm
        obtain ⟨p, hp, rfl⟩ := hm
        exact (colored_part_mem_bounds (Multiset.mem_of_mem_filter hp)).1 }
  left_inv Λ := by
    refine RegularTuplePartition.ext_parts fun i ↦ ?_
    change (((∑ j : Fin k, (Λ.parts j).parts.map (·, j.val)).filter
      (fun p ↦ p.2 = i.val)).map Prod.fst) = (Λ.parts i).parts
    rw [filter_finset_sum, Finset.sum_eq_single i]
    · have hfilt : ((Λ.parts i).parts.map (·, i.val)).filter (fun p ↦ p.2 = i.val) =
          (Λ.parts i).parts.map (·, i.val) :=
        Multiset.filter_eq_self.mpr fun p hp ↦ by
          obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hp
          rfl
      rw [hfilt, Multiset.map_map]
      simp
    · intro j _ hji
      exact Multiset.filter_eq_nil.mpr fun p hp ↦ by
        obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hp
        exact fun heq ↦ hji (Fin.ext heq)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right_inv C := by
    ext1
    change (∑ i : Fin k, ((C.parts.filter (fun p ↦ p.2 = i.val)).map Prod.fst).map
      (·, i.val)) = C.parts
    have hmap : ∀ i : Fin k,
        ((C.parts.filter (fun p ↦ p.2 = i.val)).map Prod.fst).map (·, i.val) =
          C.parts.filter (fun p ↦ p.2 = i.val) := fun i ↦ by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' (C.parts.filter (fun p ↦ p.2 = i.val))]
      exact Multiset.map_congr rfl fun p hp ↦
        Prod.ext rfl (Multiset.mem_filter.mp hp).2.symm
    simp_rw [hmap]
    exact sum_filter_snd_eq k C.parts fun p hp ↦ (colored_part_mem_bounds hp).2

/-- Projection of the multiset of colored parts under `equivColoredPartition`. -/
@[simp]
theorem equivColoredPartition_apply_parts (ℓ k n : ℕ) (Λ : RegularTuplePartition ℓ k n) :
    (equivColoredPartition ℓ k n Λ).parts =
      ∑ i : Fin k, (Λ.parts i).parts.map (·, i.val) := by rfl

/-- Projection of the `i`-th component parts under `(equivColoredPartition ℓ k n).symm`. -/
@[simp]
theorem equivColoredPartition_symm_apply_parts (ℓ k n : ℕ)
    (C : Combinatorics.ColoredPartition (fun m ↦ if ¬ ℓ ∣ m then k else 0) n) (i : Fin k) :
    (((equivColoredPartition ℓ k n).symm C).parts i).parts =
      (C.parts.filter (fun p ↦ p.2 = i.val)).map Prod.fst := by rfl

/-- `Fintype` instance on `RegularTuplePartition ℓ k n` transported along
`equivColoredPartition`. -/
noncomputable instance instFintypeRegularTuplePartition (ℓ k n : ℕ) :
    Fintype (RegularTuplePartition ℓ k n) :=
  Fintype.ofEquiv _ (equivColoredPartition ℓ k n).symm

/-! ### Partition counts $T_{\ell,k}(n)$ and $T_\ell(n)$ -/

/-- The number $T_{\ell,k}(n)$ of $k$-tuple $\ell$-regular partitions of $n$. -/
noncomputable def regularTupleCount (ℓ k n : ℕ) : ℕ :=
  Fintype.card (RegularTuplePartition ℓ k n)

/-- Definitional unfolding of `regularTupleCount`. -/
theorem regularTupleCount_def (ℓ k n : ℕ) :
    regularTupleCount ℓ k n = Fintype.card (RegularTuplePartition ℓ k n) := by rfl

/-- Identification of $T_{\ell,k}(n)$ with the weighted colored partition count
$p_\alpha(n)$ for $\alpha(m) = k$ if $\ell \nmid m$ and $0$ otherwise. -/
theorem regularTupleCount_eq_weightedPartitionCount (ℓ k n : ℕ) :
    regularTupleCount ℓ k n =
      Combinatorics.weightedPartitionCount (fun m ↦ if ¬ ℓ ∣ m then k else 0) n := by
  rw [regularTupleCount_def, Fintype.card_congr (equivColoredPartition ℓ k n),
    Combinatorics.card_coloredPartition]

/-- At `n = 0`, `regularTupleCount ℓ k 0 = 1`. -/
@[simp, grind =]
theorem regularTupleCount_zero (ℓ k : ℕ) : regularTupleCount ℓ k 0 = 1 := by
  rw [regularTupleCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero]

/-- At `n = 1`, `regularTupleCount ℓ k 1` equals `0` if `ℓ = 1` and `k` otherwise. -/
theorem regularTupleCount_one (ℓ k : ℕ) :
    regularTupleCount ℓ k 1 = if ℓ = 1 then 0 else k := by
  rw [regularTupleCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_one]
  by_cases h1 : ℓ = 1
  · subst h1; simp
  · have hndvd : ¬ ℓ ∣ 1 := fun hd ↦ h1 (Nat.dvd_one.mp hd)
    simp [h1, hndvd]

/-- The $3$-tuple $\ell$-regular partition count $T_\ell(n) := T_{\ell,3}(n)$. -/
noncomputable def triRegularCount (ℓ n : ℕ) : ℕ :=
  regularTupleCount ℓ 3 n

/-- Definitional unfolding of `triRegularCount`. -/
theorem triRegularCount_def (ℓ n : ℕ) :
    triRegularCount ℓ n = regularTupleCount ℓ 3 n := by rfl

/-- At `n = 0`, `triRegularCount ℓ 0 = 1`. -/
@[simp, grind =]
theorem triRegularCount_zero (ℓ : ℕ) : triRegularCount ℓ 0 = 1 := by
  rw [triRegularCount_def, regularTupleCount_zero]

/-- At `n = 1`, `triRegularCount ℓ 1` equals `0` if `ℓ = 1` and `3` otherwise. -/
theorem triRegularCount_one (ℓ : ℕ) :
    triRegularCount ℓ 1 = if ℓ = 1 then 0 else 3 := by
  rw [triRegularCount_def, regularTupleCount_one]

/-! ### Formal $q$-series $f_k$ and generating series -/

/-- The formal $q$-series $f_k := (q^k; q^k)_\infty = \prod_{j=1}^\infty (1 - q^{kj})$ in
`R⟦X⟧`, represented as `PowerSeries.expand k hk (PowerSeries.pentagonalSeries R)`. -/
noncomputable def fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) : R⟦X⟧ :=
  PowerSeries.expand k hk (PowerSeries.pentagonalSeries R)

/-- Definitional unfolding of `fSeries`. -/
theorem fSeries_def (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    fSeries R k hk = PowerSeries.expand k hk (PowerSeries.pentagonalSeries R) := by rfl

/-- At `k = 1`, `fSeries R 1 h1` equals `PowerSeries.pentagonalSeries R`. -/
@[simp]
theorem fSeries_one (R : Type*) [CommRing R] {h1 : 1 ≠ 0} :
    fSeries R 1 h1 = PowerSeries.pentagonalSeries R := by
  rw [fSeries_def, PowerSeries.expand_one_apply]

/-- Every `fSeries R k hk` is a unit in `R⟦X⟧`. -/
theorem isUnit_fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    IsUnit (fSeries R k hk) := by
  rw [fSeries_def]
  exact PowerSeries.isUnit_expand_pentagonalSeries R hk

/-- The constant coefficient of `fSeries R k hk` is `1`. -/
@[simp]
theorem constantCoeff_fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.constantCoeff (fSeries R k hk) = 1 := by
  rw [fSeries_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

/-- Coefficient of `fSeries R k hk` at a multiple `k * m`. -/
@[simp]
theorem coeff_fSeries_mul (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    PowerSeries.coeff (k * m) (fSeries R k hk) =
      PowerSeries.coeff m (PowerSeries.pentagonalSeries R) := by
  rw [fSeries_def, PowerSeries.coeff_expand_mul]

/-- Coefficient of `fSeries R k hk` vanishes at indices not divisible by `k`. -/
theorem coeff_fSeries_of_not_dvd (R : Type*) [CommRing R] {k m : ℕ} (hk : k ≠ 0)
    (hm : ¬ k ∣ m) :
    PowerSeries.coeff m (fSeries R k hk) = 0 := by
  rw [fSeries_def, PowerSeries.coeff_expand_of_not_dvd k hk _ hm]

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- Base change along any ring homomorphism preserves `fSeries`. -/
@[simp]
theorem map_fSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ)
    (hk : k ≠ 0) :
    PowerSeries.map φ (fSeries R k hk) = fSeries S k hk := by
  rw [fSeries_def, fSeries_def, PowerSeries.map_expand, map_pentagonalSeries]

/-- Composition of `PowerSeries.expand` with `fSeries`. -/
theorem expand_fSeries (R : Type*) [CommRing R] {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    PowerSeries.expand m hm (fSeries R k hk) = fSeries R (m * k) (mul_ne_zero hm hk) := by
  rw [fSeries_def, fSeries_def, ← PowerSeries.expand_mul]

/-- The formal generating series $\sum_{n=0}^\infty T_{\ell,k}(n) X^n \in R\llbracket X \rrbracket$.
-/
noncomputable def regularTupleSeries (R : Type*) [CommRing R] (ℓ k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (regularTupleCount ℓ k n : R)

/-- Definitional unfolding of `regularTupleSeries`. -/
theorem regularTupleSeries_def (R : Type*) [CommRing R] (ℓ k : ℕ) :
    regularTupleSeries R ℓ k = PowerSeries.mk fun n ↦ (regularTupleCount ℓ k n : R) := by rfl

/-- Identification of `regularTupleSeries` with `PowerSeries.weightedPartitionSeries`. -/
theorem regularTupleSeries_eq_weightedPartitionSeries (R : Type*) [CommRing R] (ℓ k : ℕ) :
    regularTupleSeries R ℓ k =
      PowerSeries.weightedPartitionSeries R (fun m ↦ if ¬ ℓ ∣ m then k else 0) := by
  ext n
  rw [regularTupleSeries_def, PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries,
    regularTupleCount_eq_weightedPartitionCount]

/-- The `n`-th coefficient of `regularTupleSeries R ℓ k` is `(regularTupleCount ℓ k n : R)`. -/
@[simp, grind =]
theorem coeff_regularTupleSeries (R : Type*) [CommRing R] (ℓ k n : ℕ) :
    PowerSeries.coeff n (regularTupleSeries R ℓ k) = (regularTupleCount ℓ k n : R) := by
  rw [regularTupleSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `regularTupleSeries R ℓ k` is `1`. -/
@[simp]
theorem constantCoeff_regularTupleSeries (R : Type*) [CommRing R] (ℓ k : ℕ) :
    PowerSeries.constantCoeff (regularTupleSeries R ℓ k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_regularTupleSeries,
    regularTupleCount_zero, Nat.cast_one]

/-- Base change along any ring homomorphism preserves `regularTupleSeries`. -/
@[simp]
theorem map_regularTupleSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (ℓ k : ℕ) :
    PowerSeries.map φ (regularTupleSeries R ℓ k) = regularTupleSeries S ℓ k := by
  ext n
  simp

/-- `regularTupleSeries R ℓ k` is a unit in `R⟦X⟧`. -/
theorem isUnit_regularTupleSeries (R : Type*) [CommRing R] (ℓ k : ℕ) :
    IsUnit (regularTupleSeries R ℓ k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_regularTupleSeries]; exact isUnit_one

/-- The formal generating series $\sum_{n=0}^\infty T_\ell(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def triRegularSeries (R : Type*) [CommRing R] (ℓ : ℕ) : R⟦X⟧ :=
  regularTupleSeries R ℓ 3

/-- Definitional unfolding of `triRegularSeries`. -/
theorem triRegularSeries_def (R : Type*) [CommRing R] (ℓ : ℕ) :
    triRegularSeries R ℓ = regularTupleSeries R ℓ 3 := by rfl

/-- The `n`-th coefficient of `triRegularSeries R ℓ` is `(triRegularCount ℓ n : R)`. -/
@[simp, grind =]
theorem coeff_triRegularSeries (R : Type*) [CommRing R] (ℓ n : ℕ) :
    PowerSeries.coeff n (triRegularSeries R ℓ) = (triRegularCount ℓ n : R) := by
  rw [triRegularSeries_def, triRegularCount_def, coeff_regularTupleSeries]

/-- The constant coefficient of `triRegularSeries R ℓ` is `1`. -/
@[simp]
theorem constantCoeff_triRegularSeries (R : Type*) [CommRing R] (ℓ : ℕ) :
    PowerSeries.constantCoeff (triRegularSeries R ℓ) = 1 := by
  rw [triRegularSeries_def, constantCoeff_regularTupleSeries]

/-- Base change along any ring homomorphism preserves `triRegularSeries`. -/
@[simp]
theorem map_triRegularSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : ℕ) :
    PowerSeries.map φ (triRegularSeries R ℓ) = triRegularSeries S ℓ := by
  rw [triRegularSeries_def, triRegularSeries_def, map_regularTupleSeries]

/-- `triRegularSeries R ℓ` is a unit in `R⟦X⟧`. -/
theorem isUnit_triRegularSeries (R : Type*) [CommRing R] (ℓ : ℕ) :
    IsUnit (triRegularSeries R ℓ) := by
  rw [triRegularSeries_def]; exact isUnit_regularTupleSeries R ℓ 3

/-! ### Generating function identities -/

private lemma regularTupleSeries_one_mul_pentagonal (R : Type*) [CommRing R] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) :
    regularTupleSeries R ℓ 1 * PowerSeries.pentagonalSeries R = fSeries R ℓ hℓ := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let α : ℕ → ℕ := fun m ↦ if ¬ ℓ ∣ m then 1 else 0
  have hreg : regularTupleSeries R ℓ 1 = PowerSeries.weightedPartitionSeries R α :=
    regularTupleSeries_eq_weightedPartitionSeries R ℓ 1
  have h1 : HasProd
      (fun m : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) :
          R⟦X⟧))
      (regularTupleSeries R ℓ 1) := by
    rw [hreg]; exact PowerSeries.hasProd_weightedPartitionSeries α
  have h2 : HasProd (fun m : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)))
      (PowerSeries.pentagonalSeries R) :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have hprod : HasProd
      (fun m : ℕ ↦
        ((((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) :
            R⟦X⟧) *
          (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))))
      (regularTupleSeries R ℓ 1 * PowerSeries.pentagonalSeries R) :=
    h1.mul h2
  have hsimp :
      (fun m : ℕ ↦
        ((((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) :
            R⟦X⟧) *
          (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)))) =
      fun m : ℕ ↦ if ℓ ∣ m + 1 then 1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1) else 1 := by
    funext m
    by_cases hd : ℓ ∣ m + 1
    · have hα : α (m + 1) = 0 := ite_eq_right (not_not.mpr hd)
      simp [hd, hα]
    · have hα : α (m + 1) = 1 := ite_eq_left hd
      simp only [hd, ↓reduceIte, hα, pow_one]
      rw [← PowerSeries.val_oneSubXPowUnit (m + 1) m.succ_ne_zero, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]
  rw [hsimp] at hprod
  let e : ℕ → ℕ := fun j ↦ ℓ * (j + 1) - 1
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
  have he_inj : Function.Injective e := fun j₁ j₂ hj ↦ by
    dsimp only [e] at hj
    have h1j : 1 ≤ ℓ * (j₁ + 1) := Nat.succ_le_of_lt (Nat.mul_pos hℓpos (Nat.succ_pos j₁))
    have h2j : 1 ≤ ℓ * (j₂ + 1) := Nat.succ_le_of_lt (Nat.mul_pos hℓpos (Nat.succ_pos j₂))
    have hmul : ℓ * (j₁ + 1) = ℓ * (j₂ + 1) := by omega
    exact Nat.succ_injective (Nat.mul_left_cancel hℓpos hmul)
  have he_off : ∀ m : ℕ, m ∉ Set.range e →
      (if ℓ ∣ m + 1 then (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) else 1) = 1 := fun m hm ↦ by
    have hnd : ¬ ℓ ∣ m + 1 := by
      rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      exact hm ⟨j, by dsimp only [e]; rw [← hq, Nat.add_sub_cancel]⟩
    simp [hnd]
  have hfprod : HasProd
      (fun m : ℕ ↦ if ℓ ∣ m + 1 then 1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1) else 1)
      (fSeries R ℓ hℓ) := by
    rw [← he_inj.hasProd_iff he_off]
    have hcomp :
        (fun j : ℕ ↦ if ℓ ∣ e j + 1 then 1 - (PowerSeries.X : R⟦X⟧) ^ (e j + 1) else 1) =
        fun j : ℕ ↦ PowerSeries.expand ℓ hℓ (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) := by
      funext j
      have h1j : 1 ≤ ℓ * (j + 1) := Nat.succ_le_of_lt (Nat.mul_pos hℓpos (Nat.succ_pos j))
      have hej : e j + 1 = ℓ * (j + 1) := Nat.sub_add_cancel h1j
      rw [hej, ite_eq_left ⟨j + 1, rfl⟩, map_sub, map_one, map_pow, PowerSeries.expand_X,
        ← pow_mul]
    change HasProd
      ((fun m : ℕ ↦
        if ℓ ∣ m + 1 then 1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1) else 1) ∘ e)
      (fSeries R ℓ hℓ)
    rw [Function.comp_def, hcomp, fSeries_def]
    exact PowerSeries.hasProd_expand_comp
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) ℓ hℓ
  exact hprod.unique hfprod

/-- Generating function identity for $k$-tuple $\ell$-regular partitions:
$\left(\sum_{n \ge 0} T_{\ell,k}(n) X^n\right) \cdot f_1^k = f_\ell^k$ in
$R\llbracket X \rrbracket$. -/
theorem regularTupleSeries_mul_fSeries_pow (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (k : ℕ) :
    regularTupleSeries R ℓ k * PowerSeries.pentagonalSeries R ^ k = fSeries R ℓ hℓ ^ k := by
  induction k with
  | zero =>
    have h0 : regularTupleSeries R ℓ 0 = 1 := by
      rw [regularTupleSeries_eq_weightedPartitionSeries]
      ext n
      rw [PowerSeries.coeff_weightedPartitionSeries]
      have hcongr :
          Combinatorics.weightedPartitionCount (fun m ↦ if ¬ ℓ ∣ m then 0 else 0) n =
            Combinatorics.weightedPartitionCount (fun _ ↦ 0) n :=
        Combinatorics.weightedPartitionCount_congr fun m _ _ ↦ by split_ifs <;> rfl
      rw [hcongr, Combinatorics.weightedPartitionCount_zero_fun, PowerSeries.coeff_one]
      split_ifs <;> simp
    simp [h0]
  | succ k ih =>
    have hsplit : regularTupleSeries R ℓ (k + 1) =
        regularTupleSeries R ℓ k * regularTupleSeries R ℓ 1 := by
      rw [regularTupleSeries_eq_weightedPartitionSeries,
        regularTupleSeries_eq_weightedPartitionSeries,
        regularTupleSeries_eq_weightedPartitionSeries,
        ← PowerSeries.weightedPartitionSeries_add]
      ext n
      rw [PowerSeries.coeff_weightedPartitionSeries, PowerSeries.coeff_weightedPartitionSeries]
      congr 1
      refine Combinatorics.weightedPartitionCount_congr fun m _ _ ↦ ?_
      split_ifs <;> simp
    calc regularTupleSeries R ℓ (k + 1) * PowerSeries.pentagonalSeries R ^ (k + 1)
        = (regularTupleSeries R ℓ k * PowerSeries.pentagonalSeries R ^ k) *
            (regularTupleSeries R ℓ 1 * PowerSeries.pentagonalSeries R) := by
          rw [hsplit, pow_succ]; ring
      _ = fSeries R ℓ hℓ ^ k * fSeries R ℓ hℓ := by
          rw [ih, regularTupleSeries_one_mul_pentagonal R hℓ]
      _ = fSeries R ℓ hℓ ^ (k + 1) := by rw [pow_succ]

/-- Explicit quotient form of the generating function:
$\sum_{n \ge 0} T_{\ell,k}(n) X^n = f_\ell^k \cdot f_1^{-k}$ in $R\llbracket X \rrbracket$. -/
theorem regularTupleSeries_eq_fSeries_pow_mul_inv (R : Type*) [CommRing R] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) (k : ℕ) :
    regularTupleSeries R ℓ k =
      fSeries R ℓ hℓ ^ k * (↑(PowerSeries.isUnit_pentagonalSeries R).unit⁻¹ : R⟦X⟧) ^ k := by
  let u : R⟦X⟧ˣ := (PowerSeries.isUnit_pentagonalSeries R).unit
  have hu : (u : R⟦X⟧) = PowerSeries.pentagonalSeries R :=
    (PowerSeries.isUnit_pentagonalSeries R).unit_spec
  have hmul := congrArg (· * (↑u⁻¹ : R⟦X⟧) ^ k) (regularTupleSeries_mul_fSeries_pow R hℓ k)
  rw [mul_assoc, ← mul_pow, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow,
    mul_one] at hmul
  exact hmul

/-- Generating function identity for $3$-tuple $\ell$-regular partitions:
$\left(\sum_{n \ge 0} T_\ell(n) X^n\right) \cdot f_1^3 = f_\ell^3$ in $R\llbracket X \rrbracket$. -/
theorem triRegularSeries_mul_fSeries_cube (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    triRegularSeries R ℓ * PowerSeries.pentagonalSeries R ^ 3 = fSeries R ℓ hℓ ^ 3 := by
  rw [triRegularSeries_def]
  exact regularTupleSeries_mul_fSeries_pow R hℓ 3

/-- Explicit quotient form of the $3$-tuple generating function:
$\sum_{n \ge 0} T_\ell(n) X^n = f_\ell^3 \cdot f_1^{-3}$ in $R\llbracket X \rrbracket$. -/
theorem triRegularSeries_eq_fSeries_cube_mul_inv (R : Type*) [CommRing R] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) :
    triRegularSeries R ℓ =
      fSeries R ℓ hℓ ^ 3 * (↑(PowerSeries.isUnit_pentagonalSeries R).unit⁻¹ : R⟦X⟧) ^ 3 := by
  rw [triRegularSeries_def]
  exact regularTupleSeries_eq_fSeries_pow_mul_inv R hℓ 3

/-! ### Concrete non-vacuity witnesses -/

private def part321 : Nat.Partition 6 where
  parts := {3, 2, 1}
  parts_pos {m} hm := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    omega
  parts_sum := by decide

private def part762 : Nat.Partition 15 where
  parts := {7, 6, 2}
  parts_pos {m} hm := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    omega
  parts_sum := by decide

private def exampleTupleSizes (i : Fin 2) : ℕ :=
  match i.val with
  | 0 => 6
  | _ => 15

private def exampleTupleParts : ∀ i : Fin 2, (exampleTupleSizes i).Partition
  | ⟨0, _⟩ => part321
  | ⟨1, _⟩ => part762

/-- Explicit $2$-tuple $5$-regular partition of $21$ given by $((3,2,1), (7,6,2))$. -/
def paperExamplePartition : RegularTuplePartition 5 2 21 where
  sizes := exampleTupleSizes
  sum_sizes := by decide
  parts := exampleTupleParts
  parts_reg i {m} hm := by
    rcases i with ⟨_ | _ | _, hi⟩
    · change m ∈ part321.parts at hm
      dsimp only [part321] at hm
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
      omega
    · change m ∈ part762.parts at hm
      dsimp only [part762] at hm
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
      omega
    · omega

/-- Explicit $2$-tuple partition of $21$ with $\ell = 0$ given by $((3,2,1), (7,6,2))$. -/
def paperExampleUnrestrictedPartition : RegularTuplePartition 0 2 21 where
  sizes := exampleTupleSizes
  sum_sizes := by decide
  parts := exampleTupleParts
  parts_reg i {m} hm := by
    rcases i with ⟨_ | _ | _, hi⟩
    · change m ∈ part321.parts at hm
      have hpos := part321.parts_pos hm
      rw [zero_dvd_iff]
      omega
    · change m ∈ part762.parts at hm
      have hpos := part762.parts_pos hm
      rw [zero_dvd_iff]
      omega
    · omega

/-- Concrete witness: $T_2(0) = 1$. -/
theorem triRegularCount_two_zero : triRegularCount 2 0 = 1 :=
  triRegularCount_zero 2

/-- Concrete witness: $T_2(1) = 3$. -/
theorem triRegularCount_two_one : triRegularCount 2 1 = 3 := by
  rw [triRegularCount_def, regularTupleCount_one]
  norm_num

end Papers.arxiv_2503_12583
