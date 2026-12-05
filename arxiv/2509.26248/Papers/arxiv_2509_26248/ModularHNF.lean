module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modulo-`D` Lower-Triangular Hermite Normal Form and Forward Substitution

This module implements the core Domich–Kannan–Trotter modulo-`D` Hermite Normal Form reduction
(`hnfModD`) using `BinaryGcd.modInv`-based Bézout combinations (`bezoutPos`), together with
lower-triangular integer forward substitution (`triSolveCheck`) and their exact lattice-preservation
specifications.

## Main definitions

* `bezoutPos`: polynomial-time extended GCD for positive integers via `BinaryGcd.modInv`.
* `hnfModD`: column-major modulo-`D` lower-triangular Hermite Normal Form.
* `triSolveCheck`: lower-triangular integer lattice membership check.

## Main results

* `hnfModD_spec`: `hnfModD r D cols` satisfies `HnfShape r D` and spans `hnfInit r D ++ cols`.
* `triSolveCheck_spec`: `triSolveCheck r H b = true ↔ InIntSpan r H b`.
-/

public section

namespace Papers.arxiv_2509_26248

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Extended GCD on Positive Integers via `BinaryGcd.modInv` -/

/-- Extended Euclidean coefficients `(g, s, t)` for `a > 0, b ≥ 0` satisfying `g = gcd(a, b)`
and `s * a + t * b = g`, computed in polynomial time from `Nat.gcd` and `BinaryGcd.modInv`. -/
@[expose] def bezoutPos (a b : ℤ) : ℤ × ℤ × ℤ :=
  let g : ℕ := Nat.gcd a.toNat b.toNat
  if g = 0 then (1, 1, 0)
  else
    let a' : ℕ := a.toNat / g
    let b' : ℕ := b.toNat / g
    let t : ℕ := if a' ≤ 1 then 0 else BinaryGcd.modInv b' a'
    let s : ℤ := (1 - (b' : ℤ) * (t : ℤ)) / (a' : ℤ)
    ((g : ℤ), s, (t : ℤ))

private theorem bezoutPos_spec {a b : ℤ} (ha : 0 < a) (hb : 0 ≤ b) :
    let res := bezoutPos a b
    0 < res.1 ∧ res.1 ≤ a ∧ res.1 ∣ a ∧ res.1 ∣ b ∧ res.2.1 * a + res.2.2 * b = res.1 := by
  dsimp only [bezoutPos]
  set an : ℕ := a.toNat
  set bn : ℕ := b.toNat
  have ha_eq : (an : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hb_eq : (bn : ℤ) = b := Int.toNat_of_nonneg hb
  have han_pos : 0 < an := by omega
  set g : ℕ := Nat.gcd an bn
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left bn han_pos
  have hg_ne : g ≠ 0 := hg_pos.ne'
  simp only [hg_ne, ↓reduceIte]
  set a' : ℕ := an / g
  set b' : ℕ := bn / g
  have hga : g ∣ an := Nat.gcd_dvd_left an bn
  have hgb : g ∣ bn := Nat.gcd_dvd_right an bn
  have ha'_mul : a' * g = an := Nat.div_mul_cancel hga
  have hb'_mul : b' * g = bn := Nat.div_mul_cancel hgb
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd han_pos hga) hg_pos
  have hgaZ : (g : ℤ) ∣ a := by rw [← ha_eq]; exact_mod_cast hga
  have hgbZ : (g : ℤ) ∣ b := by rw [← hb_eq]; exact_mod_cast hgb
  have hle : (g : ℤ) ≤ a := by rw [← ha_eq]; exact_mod_cast Nat.le_of_dvd han_pos hga
  refine ⟨by exact_mod_cast hg_pos, hle, hgaZ, hgbZ, ?_⟩
  set t : ℕ := if a' ≤ 1 then 0 else BinaryGcd.modInv b' a'
  have hdiv : (a' : ℤ) ∣ (1 - (b' : ℤ) * (t : ℤ)) := by
    by_cases ha1 : a' ≤ 1
    · have : a' = 1 := by omega
      simp [t, this]
    · simp only [t, ha1, ↓reduceIte]
      have hcop : Nat.Coprime b' a' := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
      have hmod : b' * BinaryGcd.modInv b' a' ≡ 1 [MOD a'] :=
        BinaryGcd.mul_modInv_modEq_one ha'_pos hcop
      have hmodZ : ((b' * BinaryGcd.modInv b' a' : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (a' : ℤ)] := by
        exact_mod_cast hmod
      simpa [Nat.cast_mul] using Int.modEq_iff_dvd.1 hmodZ
  have hs_mul : (1 - (b' : ℤ) * (t : ℤ)) / (a' : ℤ) * (a' : ℤ) = 1 - (b' : ℤ) * (t : ℤ) :=
    Int.ediv_mul_cancel hdiv
  have haZ : a = (a' : ℤ) * (g : ℤ) := by rw [← ha_eq, ← ha'_mul]; push_cast; ring
  have hbZ : b = (b' : ℤ) * (g : ℤ) := by rw [← hb_eq, ← hb'_mul]; push_cast; ring
  calc (1 - (b' : ℤ) * (t : ℤ)) / (a' : ℤ) * a + (t : ℤ) * b
      = ((1 - (b' : ℤ) * (t : ℤ)) / (a' : ℤ) * (a' : ℤ) + (t : ℤ) * (b' : ℤ)) * (g : ℤ) := by
        rw [haZ, hbZ]; ring
    _ = (1 - (b' : ℤ) * (t : ℤ) + (t : ℤ) * (b' : ℤ)) * (g : ℤ) := by rw [hs_mul]
    _ = (g : ℤ) := by ring

/-- Polynomial-time computability of `bezoutPos`. -/
@[fun_prop]
theorem bezoutPos_poly :
    ComputableInPolyTime (fun p : ℤ × ℤ ↦ bezoutPos p.1 p.2)
      (encPair encIntBin encIntBin) (encPair encIntBin (encPair encIntBin encIntBin)) := by
  unfold bezoutPos
  have ha0 : ComputableInPolyTime (fun p : ℤ × ℤ ↦ p.1.toNat)
      (encPair encIntBin encIntBin) encNat := intBin_toNat.comp (fst encIntBin encIntBin)
  have hb0 : ComputableInPolyTime (fun p : ℤ × ℤ ↦ p.2.toNat)
      (encPair encIntBin encIntBin) encNat := intBin_toNat.comp (snd encIntBin encIntBin)
  have hg : ComputableInPolyTime (fun p : ℤ × ℤ ↦ Nat.gcd p.1.toNat p.2.toNat)
      (encPair encIntBin encIntBin) encNat := binary_gcd' ha0 hb0
  have ha' : ComputableInPolyTime (fun p : ℤ × ℤ ↦ p.1.toNat / Nat.gcd p.1.toNat p.2.toNat)
      (encPair encIntBin encIntBin) encNat := binary_div' ha0 hg
  have hb' : ComputableInPolyTime (fun p : ℤ × ℤ ↦ p.2.toNat / Nat.gcd p.1.toNat p.2.toNat)
      (encPair encIntBin encIntBin) encNat := binary_div' hb0 hg
  have ht : ComputableInPolyTime
      (fun p : ℤ × ℤ ↦
        let g := Nat.gcd p.1.toNat p.2.toNat
        if p.1.toNat / g ≤ 1 then 0 else BinaryGcd.modInv (p.2.toNat / g) (p.1.toNat / g))
      (encPair encIntBin encIntBin) encNat :=
    (binary_le' ha' (const 1)).ite_decide (const 0) (binary_modInv' hb' ha')
  have hs : ComputableInPolyTime
      (fun p : ℤ × ℤ ↦
        let g := Nat.gcd p.1.toNat p.2.toNat
        let a' := p.1.toNat / g
        let b' := p.2.toNat / g
        let t := if a' ≤ 1 then 0 else BinaryGcd.modInv b' a'
        (1 - (b' : ℤ) * (t : ℤ)) / (a' : ℤ))
      (encPair encIntBin encIntBin) encIntBin :=
    intBin_ediv'
      (intBin_sub' (const 1) (intBin_mul' (intBin_natCast.comp hb') (intBin_natCast.comp ht)))
      (intBin_natCast.comp ha')
  exact (decide_eq' hg (const 0)).ite_decide (const (1, 1, 0))
    ((intBin_natCast.comp hg).prod (hs.prod (intBin_natCast.comp ht)))

/-! ### Part 2: Modulo-`D` Lower-Triangular Hermite Normal Form -/

/-- Column-major `r × r` matrix `D · I_r` initialized for modulo-`D` HNF. -/
@[expose] def hnfInit (r : ℕ) (D : ℤ) : List (List ℤ) :=
  tabulateTable r r fun j k ↦ if j = k then D else 0

/-- One row-elimination step `i` merging vector `v` into column `i` of lower-triangular `H`
modulo `D`. `H` is stored column-major (`H[j][k]` is row `k`, column `j`). -/
@[expose] def hnfReduceRow (r : ℕ) (D : ℤ) (st : List (List ℤ) × List ℤ) (i : ℕ) :
    List (List ℤ) × List ℤ :=
  let H := st.1
  let v := st.2
  let col := H.getD i []
  let a := col.getD i 0
  let b := v.getD i 0
  if D ≤ 0 then st
  else if a ≤ 0 then st
  else if b = 0 then st
  else
    let bz := bezoutPos a b
    let g := bz.1
    let s := bz.2.1
    let t := bz.2.2
    let a' := a / g
    let b' := b / g
    let col' := (List.range r).map fun k ↦
      if k < i then 0
      else if k = i then g
      else (s * col.getD k 0 + t * v.getD k 0) % D
    let v' := (List.range r).map fun k ↦
      if k ≤ i then 0
      else (-b' * col.getD k 0 + a' * v.getD k 0) % D
    let H' := (List.range r).map fun j ↦ if j = i then col' else H.getD j []
    (H', v')

/-- Fold one column `v` into lower-triangular `H` modulo `D`. -/
@[expose] def hnfInsertCol (r : ℕ) (D : ℤ) (H : List (List ℤ)) (v : List ℤ) : List (List ℤ) :=
  let v0 := (List.range r).map fun k ↦ if D ≤ 0 then 0 else v.getD k 0 % D
  ((List.range r).foldl (hnfReduceRow r D) (H, v0)).1

/-- Compute the modulo-`D` lower-triangular Hermite Normal Form of a list of `r`-vectors `cols`. -/
@[expose] def hnfModD (r : ℕ) (D : ℤ) (cols : List (List ℤ)) : List (List ℤ) :=
  cols.foldl (hnfInsertCol r D) (hnfInit r D)

/-- Membership in the `ℤ`-lattice spanned by `cols` using only columns at indices `≥ start`. -/
@[expose] def InIntSpanFrom (r start : ℕ) (cols : List (List ℤ)) (w : Fin r → ℤ) : Prop :=
  ∃ c : Fin cols.length → ℤ, (∀ j : Fin cols.length, j.1 < start → c j = 0) ∧
    ∀ k : Fin r, w k = ∑ j : Fin cols.length, c j * (cols[j.1]).getD k.1 0

/-- Membership in the `ℤ`-lattice spanned by all columns of `cols`. -/
abbrev InIntSpan (r : ℕ) (cols : List (List ℤ)) (w : Fin r → ℤ) : Prop :=
  InIntSpanFrom r 0 cols w

private lemma inIntSpanFrom_zero {r start : ℕ} (cols : List (List ℤ)) :
    InIntSpanFrom r start cols 0 :=
  ⟨0, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

private lemma inIntSpanFrom_add {r start : ℕ} {cols : List (List ℤ)} {u v : Fin r → ℤ}
    (hu : InIntSpanFrom r start cols u) (hv : InIntSpanFrom r start cols v) :
    InIntSpanFrom r start cols (u + v) := by
  obtain ⟨cu, hcu0, hcu⟩ := hu
  obtain ⟨cv, hcv0, hcv⟩ := hv
  refine ⟨cu + cv, fun j hj ↦ by simp [hcu0 j hj, hcv0 j hj], fun k ↦ ?_⟩
  simp only [Pi.add_apply, hcu k, hcv k, add_mul, Finset.sum_add_distrib]

private lemma inIntSpanFrom_smul {r start : ℕ} {cols : List (List ℤ)} {u : Fin r → ℤ} (c : ℤ)
    (hu : InIntSpanFrom r start cols u) : InIntSpanFrom r start cols (c • u) := by
  obtain ⟨cu, hcu0, hcu⟩ := hu
  refine ⟨c • cu, fun j hj ↦ by simp [hcu0 j hj], fun k ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hcu k, Finset.mul_sum, mul_assoc]

private lemma inIntSpanFrom_mono_start {r s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {cols : List (List ℤ)}
    {w : Fin r → ℤ} (hw : InIntSpanFrom r s₂ cols w) : InIntSpanFrom r s₁ cols w := by
  obtain ⟨c, hc0, hc⟩ := hw
  exact ⟨c, fun j hj ↦ hc0 j (hj.trans_le hs), hc⟩

/-- Every column lies in the integer span of `cols`. -/
theorem inIntSpan_getElem {r : ℕ} (cols : List (List ℤ)) (j : Fin cols.length) :
    InIntSpan r cols (fun k ↦ (cols[j.1]).getD k.1 0) :=
  ⟨fun idx ↦ if idx = j then 1 else 0, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun k ↦ by simp⟩

private lemma inIntSpanFrom_getElem {r start : ℕ} (cols : List (List ℤ)) (j : Fin cols.length)
    (hj : start ≤ j.1) : InIntSpanFrom r start cols (fun k ↦ (cols[j.1]).getD k.1 0) :=
  ⟨fun idx ↦ if idx = j then 1 else 0, fun idx hidx ↦ by
    have : idx ≠ j := fun h ↦ by subst h; omega
    simp [this], fun k ↦ by simp⟩

private lemma getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp

/-- Monotonicity of integer span under column containment. -/
theorem inIntSpan_mono_of_forall {r : ℕ} {cols₁ cols₂ : List (List ℤ)}
    (h : ∀ j : Fin cols₁.length, InIntSpan r cols₂ (fun k ↦ (cols₁[j.1]).getD k.1 0))
    {w : Fin r → ℤ} (hw : InIntSpan r cols₁ w) : InIntSpan r cols₂ w := by
  obtain ⟨c, -, hc⟩ := hw
  have hsum : ∀ s : Finset (Fin cols₁.length),
      InIntSpan r cols₂ (fun k ↦ ∑ j ∈ s, c j * (cols₁[j.1]).getD k.1 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact inIntSpanFrom_zero (r := r) (start := 0) cols₂
    | insert a s ha ih =>
      have : (fun k : Fin r ↦ ∑ j ∈ insert a s, c j * (cols₁[j.1]).getD k.1 0) =
          (c a • fun k : Fin r ↦ (cols₁[a.1]).getD k.1 0) +
          (fun k : Fin r ↦ ∑ j ∈ s, c j * (cols₁[j.1]).getD k.1 0) := by
        funext k; simp [Finset.sum_insert ha]
      rw [this]
      exact inIntSpanFrom_add (inIntSpanFrom_smul (c a) (h a)) ih
  have heq : w = fun k ↦ ∑ j : Fin cols₁.length, c j * (cols₁[j.1]).getD k.1 0 := funext hc
  rw [heq]; exact hsum Finset.univ

private lemma inIntSpan_append_left {r : ℕ} {L₁ L₂ : List (List ℤ)} {w : Fin r → ℤ}
    (hw : InIntSpan r L₁ w) : InIntSpan r (L₁ ++ L₂) w :=
  inIntSpan_mono_of_forall (fun j ↦ by
    have hlt : j.1 < (L₁ ++ L₂).length := by simp; omega
    simpa [List.getElem_append_left j.2] using inIntSpan_getElem (r := r) (L₁ ++ L₂) ⟨j.1, hlt⟩) hw

/-- Integer span monotonicity on the right of list append. -/
theorem inIntSpan_append_right {r : ℕ} {L₁ L₂ : List (List ℤ)} {w : Fin r → ℤ}
    (hw : InIntSpan r L₂ w) : InIntSpan r (L₁ ++ L₂) w :=
  inIntSpan_mono_of_forall (fun j ↦ by
    have hlt : L₁.length + j.1 < (L₁ ++ L₂).length := by simp
    simpa [List.getElem_append_right (Nat.le_add_right _ _)] using
      inIntSpan_getElem (r := r) (L₁ ++ L₂) ⟨L₁.length + j.1, hlt⟩) hw

private lemma inIntSpan_singleton {r : ℕ} (v : List ℤ) :
    InIntSpan r [v] (fun k ↦ v.getD k.1 0) :=
  inIntSpan_getElem [v] ⟨0, by simp⟩

private lemma inIntSpanFrom_of_dvdD_tail {r start : ℕ} {D : ℤ} {cols : List (List ℤ)}
    (hD : ∀ k : Fin r, start ≤ k.1 →
      InIntSpanFrom r start cols (fun t : Fin r ↦ if t = k then D else 0))
    (u : Fin r → ℤ) (hu : ∀ k : Fin r, k.1 < start → u k = 0) :
    InIntSpanFrom r start cols (fun t ↦ D * u t) := by
  classical
  have hsum : ∀ s : Finset (Fin r), (∀ k ∈ s, start ≤ k.1) →
      InIntSpanFrom r start cols (fun t : Fin r ↦ ∑ k ∈ s, u k * (if t = k then D else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact inIntSpanFrom_zero (r := r) (start := start) cols
    | insert a s ha ih =>
      intro hs
      have ha_ge : start ≤ a.1 := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ k ∈ s, start ≤ k.1 := fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have : (fun t : Fin r ↦ ∑ k ∈ insert a s, u k * (if t = k then D else 0)) =
          (u a • fun t : Fin r ↦ if t = a then D else 0) +
          (fun t : Fin r ↦ ∑ k ∈ s, u k * (if t = k then D else 0)) := by
        funext t; simp [Finset.sum_insert ha]
      rw [this]
      exact inIntSpanFrom_add (inIntSpanFrom_smul (u a) (hD a ha_ge)) (ih hs')
  let tailSet : Finset (Fin r) := Finset.univ.filter fun k : Fin r ↦ start ≤ k.1
  have heq : (fun t : Fin r ↦ D * u t) =
      fun t : Fin r ↦ ∑ k ∈ tailSet, u k * (if t = k then D else 0) := by
    funext t
    by_cases ht : start ≤ t.1
    · rw [Finset.sum_eq_single t]
      · simp [mul_comm]
      · intro k _ hkt; simp [Ne.symm hkt]
      · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩) h
    · rw [hu t (by omega), mul_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_ge : start ≤ k.1 := (Finset.mem_filter.1 hk).2
      have hne : t ≠ k := fun h ↦ by subst h; omega
      simp [hne]
  rw [heq]
  exact hsum tailSet fun k hk ↦ (Finset.mem_filter.1 hk).2

/-- Structural invariant of a column-major modulo-`D` lower-triangular HNF matrix `H`. -/
structure HnfShape (r : ℕ) (D : ℤ) (H : List (List ℤ)) : Prop where
  shape : IsTableShape r r H
  upper_zero : ∀ j < r, ∀ k < j, rowEntry H j k = 0
  diag_pos : ∀ j < r, 0 < rowEntry H j j
  diag_le : ∀ j < r, rowEntry H j j ≤ D
  lower_nonneg : ∀ j < r, ∀ k < r, j < k → 0 ≤ rowEntry H j k
  lower_lt : ∀ j < r, ∀ k < r, j < k → rowEntry H j k < D

/-- Entry bounds `[0, D]` for a modulo-`D` HNF matrix. -/
theorem hnfShape_entry_bounds {r : ℕ} {D : ℤ} {H : List (List ℤ)} (hH : HnfShape r D H)
    {j k : ℕ} (hj : j < r) (hk : k < r) : 0 ≤ rowEntry H j k ∧ rowEntry H j k ≤ D := by
  rcases lt_trichotomy k j with hlt | hkj | hgt
  · rw [hH.upper_zero j hj k hlt]
    exact ⟨le_rfl, (hH.diag_pos j hj).le.trans (hH.diag_le j hj)⟩
  · subst hkj; exact ⟨(hH.diag_pos k hk).le, hH.diag_le k hk⟩
  · exact ⟨hH.lower_nonneg j hj k hk hgt, (hH.lower_lt j hj k hk hgt).le⟩

/-- In a lower-triangular positive-diagonal `H`, any vector `w` in `span_ℤ(H)` that vanishes on
rows `< s` automatically lies in `span_ℤ` of columns `≥ s`. -/
private lemma inIntSpanFrom_of_hnfShape {r s : ℕ} {D : ℤ} {H : List (List ℤ)}
    (hH : HnfShape r D H) {w : Fin r → ℤ} (hw : InIntSpan r H w)
    (hzero : ∀ k : Fin r, k.1 < s → w k = 0) : InIntSpanFrom r s H w := by
  obtain ⟨c, -, hc⟩ := hw
  have hc0 : ∀ j : Fin H.length, j.1 < s → c j = 0 := by
    intro j hj
    induction hu : j.1 using Nat.strong_induction_on generalizing j with
    | ind u ih =>
      have hur : u < r := hH.shape.1 ▸ (hu ▸ j.2)
      have hrow := hc ⟨u, hur⟩
      rw [hzero ⟨u, hur⟩ (by dsimp; omega)] at hrow
      have hsum : ∑ p : Fin H.length, c p * (H[p.1]).getD u 0 = c j * rowEntry H u u := by
        rw [Finset.sum_eq_single j]
        · have hget : H.getD u [] = H[j.1] :=
            (congrArg (fun idx ↦ H.getD idx []) hu.symm).trans (List.getD_eq_getElem H [] j.2)
          rw [rowEntry, hget]
        · intro p _ hpj
          rcases lt_or_gt_of_ne (fun h ↦ hpj (Fin.ext h)) with hlt | hgt
          · rw [ih p.1 (by omega) p (by omega) rfl, zero_mul]
          · have hpr : p.1 < r := hH.shape.1 ▸ p.2
            have hz := hH.upper_zero p.1 hpr u (by omega)
            simp only [rowEntry, List.getD_eq_getElem _ _ p.2] at hz
            rw [hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum] at hrow
      exact (mul_eq_zero.1 hrow.symm).resolve_right (hH.diag_pos u hur).ne'
  exact ⟨c, hc0, hc⟩

/-- `hnfInit r D` satisfies `HnfShape r D`. -/
theorem hnfShape_init {r : ℕ} {D : ℤ} (hD : 0 < D) : HnfShape r D (hnfInit r D) where
  shape := isTableShape_tabulateTable r r _
  upper_zero j hj k hkj := by
    rw [hnfInit, rowEntry_tabulateTable_of_lt _ hj (hkj.trans hj)]; simp [Nat.ne_of_gt hkj]
  diag_pos j hj := by rw [hnfInit, rowEntry_tabulateTable_of_lt _ hj hj]; simp [hD]
  diag_le j hj := by rw [hnfInit, rowEntry_tabulateTable_of_lt _ hj hj]; simp
  lower_nonneg j hj k hk hjk := by
    rw [hnfInit, rowEntry_tabulateTable_of_lt _ hj hk]; simp [Nat.ne_of_lt hjk]
  lower_lt j hj k hk hjk := by
    rw [hnfInit, rowEntry_tabulateTable_of_lt _ hj hk]; simp [Nat.ne_of_lt hjk, hD]

/-- Inner-loop invariant for `hnfReduceRow`: exact lattice equivalence with `baseCols` plus
untouched trailing columns `{i, …, r - 1}` spanning `D • e_k` for all `k ≥ i`. -/
private structure ReduceInv (r : ℕ) (D : ℤ) (i : ℕ) (baseCols : List (List ℤ))
    (st : List (List ℤ) × List ℤ) : Prop where
  hnf : HnfShape r D st.1
  v_len : st.2.length = r
  v_zero : ∀ k < i, st.2.getD k 0 = 0
  v_nonneg : ∀ k < r, 0 ≤ st.2.getD k 0
  v_lt : ∀ k < r, st.2.getD k 0 < D
  in_base : ∀ w, InIntSpan r (st.1 ++ [st.2]) w → InIntSpan r baseCols w
  base_in : ∀ w, InIntSpan r baseCols w → InIntSpan r (st.1 ++ [st.2]) w
  divD_tail : ∀ k : Fin r, i ≤ k.1 →
    InIntSpanFrom r i st.1 (fun t : Fin r ↦ if t = k then D else 0)

private lemma hnfReduceRow_preserves {r : ℕ} {D : ℤ} (hD : 0 < D) {i : ℕ} (hi : i < r)
    {baseCols : List (List ℤ)} {st : List (List ℤ) × List ℤ}
    (hinv : ReduceInv r D i baseCols st) :
    ReduceInv r D (i + 1) baseCols (hnfReduceRow r D st i) := by
  rcases st with ⟨H, v⟩
  have hDnot : ¬ D ≤ 0 := not_le.2 hD
  have ha_pos : 0 < (H.getD i []).getD i 0 := hinv.hnf.diag_pos i hi
  have ha_not : ¬ (H.getD i []).getD i 0 ≤ 0 := not_le.2 ha_pos
  have htail_next_H : ∀ k : Fin r, i + 1 ≤ k.1 →
      InIntSpanFrom r (i + 1) H (fun t : Fin r ↦ if t = k then D else 0) := fun k hk ↦
    inIntSpanFrom_of_hnfShape hinv.hnf
      (inIntSpanFrom_mono_start (Nat.zero_le i) (hinv.divD_tail k (by omega)))
      (fun t ht ↦ by
        have : t ≠ k := fun h ↦ by subst h; omega
        simp [this])
  unfold hnfReduceRow
  simp only [hDnot, ha_not, ↓reduceIte]
  by_cases hb0 : v.getD i 0 = 0
  · simp only [hb0, ↓reduceIte]
    exact { hinv with
      v_zero := fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
        · exact hinv.v_zero k hlt
        · exact hb0
      divD_tail := htail_next_H }
  · simp only [hb0, ↓reduceIte]
    set col := H.getD i []
    set a := col.getD i 0
    set b := v.getD i 0
    have hb_nn : 0 ≤ b := hinv.v_nonneg i hi
    have hbz := bezoutPos_spec ha_pos hb_nn
    set g := (bezoutPos a b).1
    set s := (bezoutPos a b).2.1
    set t := (bezoutPos a b).2.2
    obtain ⟨hg_pos, hg_le_a, hga, hgb, hst⟩ := hbz
    set a' := a / g
    set b' := b / g
    have ha'_mul : a' * g = a := Int.ediv_mul_cancel hga
    have hb'_mul : b' * g = b := Int.ediv_mul_cancel hgb
    have hsab : s * a' + t * b' = 1 := by
      have : (s * a' + t * b') * g = 1 * g := by
        calc (s * a' + t * b') * g = s * (a' * g) + t * (b' * g) := by ring
          _ = s * a + t * b := by rw [ha'_mul, hb'_mul]
          _ = 1 * g := by rw [hst, one_mul]
      exact mul_right_cancel₀ hg_pos.ne' this
    set col' : List ℤ := (List.range r).map fun k ↦
      if k < i then 0 else if k = i then g else (s * col.getD k 0 + t * v.getD k 0) % D
    set v' : List ℤ := (List.range r).map fun k ↦
      if k ≤ i then 0 else (-b' * col.getD k 0 + a' * v.getD k 0) % D
    set H' : List (List ℤ) := (List.range r).map fun j ↦ if j = i then col' else H.getD j []
    have hcol'_len : col'.length = r := by simp [col']
    have hv'_len : v'.length = r := by simp [v']
    have hH'_shape : IsTableShape r r H' := by
      refine ⟨by simp [H'], fun row hrow ↦ ?_⟩
      simp only [H', List.mem_map, List.mem_range] at hrow
      obtain ⟨j, hj, rfl⟩ := hrow
      split_ifs
      · exact hcol'_len
      · rw [List.getD_eq_getElem _ _ (hinv.hnf.shape.1.symm ▸ hj)]
        exact hinv.hnf.shape.2 _ (List.getElem_mem _)
    have hH'_entry : ∀ j < r, ∀ k < r,
        rowEntry H' j k = if j = i then col'.getD k 0 else rowEntry H j k := by
      intro j hj k _
      simp only [rowEntry, H', getD_map_range _ [] hj]
      split_ifs <;> rfl
    have hcol'_get : ∀ k < r, col'.getD k 0 =
        if k < i then 0 else if k = i then g else (s * col.getD k 0 + t * v.getD k 0) % D :=
      fun k hk ↦ getD_map_range _ 0 hk
    have hv'_get : ∀ k < r, v'.getD k 0 =
        if k ≤ i then 0 else (-b' * col.getD k 0 + a' * v.getD k 0) % D :=
      fun k hk ↦ getD_map_range _ 0 hk
    have hhnf' : HnfShape r D H' :=
      { shape := hH'_shape
        upper_zero := fun j hj k hkj ↦ by
          rw [hH'_entry j hj k (hkj.trans hj)]
          split_ifs with hji
          · subst hji; rw [hcol'_get k (hkj.trans hj), ite_eq_left hkj]
          · exact hinv.hnf.upper_zero j hj k hkj
        diag_pos := fun j hj ↦ by
          rw [hH'_entry j hj j hj]
          split_ifs with hji
          · subst hji; rw [hcol'_get j hj, ite_eq_right (Nat.lt_irrefl j), ite_eq_left rfl]
            exact hg_pos
          · exact hinv.hnf.diag_pos j hj
        diag_le := fun j hj ↦ by
          rw [hH'_entry j hj j hj]
          split_ifs with hji
          · subst hji; rw [hcol'_get j hj, ite_eq_right (Nat.lt_irrefl j), ite_eq_left rfl]
            exact hg_le_a.trans (hinv.hnf.diag_le j hj)
          · exact hinv.hnf.diag_le j hj
        lower_nonneg := fun j hj k hk hjk ↦ by
          rw [hH'_entry j hj k hk]
          split_ifs with hji
          · subst hji
            rw [hcol'_get k hk, ite_eq_right (by omega), ite_eq_right (by omega)]
            exact Int.emod_nonneg _ hD.ne'
          · exact hinv.hnf.lower_nonneg j hj k hk hjk
        lower_lt := fun j hj k hk hjk ↦ by
          rw [hH'_entry j hj k hk]
          split_ifs with hji
          · subst hji
            rw [hcol'_get k hk, ite_eq_right (by omega), ite_eq_right (by omega)]
            exact Int.emod_lt_of_pos _ hD
          · exact hinv.hnf.lower_lt j hj k hk hjk }
    -- Columns `≥ i + 1` of `H'` equal those of `H`, so `D • e_k ∈ InIntSpanFrom r (i+1) H'`.
    have htail_H' : ∀ k : Fin r, i + 1 ≤ k.1 →
        InIntSpanFrom r (i + 1) H' (fun x : Fin r ↦ if x = k then D else 0) := by
      intro k hk
      obtain ⟨c, hc0, hc⟩ := htail_next_H k hk
      have hlen_eq : H'.length = H.length := hH'_shape.1.trans hinv.hnf.shape.1.symm
      refine ⟨fun j ↦ c (Fin.cast hlen_eq j), fun j hj ↦ hc0 (Fin.cast hlen_eq j) hj, fun x ↦ ?_⟩
      rw [hc x]
      refine (Fintype.sum_equiv (finCongr hlen_eq) _ _ fun j ↦ ?_).symm
      by_cases hj : j.1 < i + 1
      · simp only [finCongr_apply, hc0 (Fin.cast hlen_eq j) hj, zero_mul]
      · have hjr : j.1 < r := hH'_shape.1 ▸ j.2
        have hjne : j.1 ≠ i := by omega
        have he := hH'_entry j.1 hjr x.1 x.2
        rw [ite_eq_right hjne] at he
        have hjH : j.1 < H.length := hlen_eq ▸ j.2
        have he1 : rowEntry H' j.1 x.1 = (H'[j.1]).getD x.1 0 := by
          rw [rowEntry, List.getD_eq_getElem _ _ j.2]
        have he2 : rowEntry H j.1 x.1 = (H[j.1]).getD x.1 0 := by
          rw [rowEntry, List.getD_eq_getElem _ _ hjH]
        rw [he1, he2] at he
        simp only [finCongr_apply, Fin.val_cast, he]
    -- Modular remainder vectors `u₁, u₂` vanish on rows `≤ i`, so `D • u₁, D • u₂` lie in BOTH
    -- `InIntSpanFrom r (i + 1) H` and `InIntSpanFrom r (i + 1) H'`!
    have hcol_zero : ∀ k < i, col.getD k 0 = 0 := fun k hk ↦ hinv.hnf.upper_zero i hi k hk
    let u₁ : Fin r → ℤ := fun k ↦
      if k.1 ≤ i then 0 else -((s * col.getD k.1 0 + t * v.getD k.1 0) / D)
    let u₂ : Fin r → ℤ := fun k ↦
      if k.1 ≤ i then 0 else -((-b' * col.getD k.1 0 + a' * v.getD k.1 0) / D)
    have hu₁_zero : ∀ k : Fin r, k.1 < i + 1 → u₁ k = 0 := fun k hk ↦ by
      simp [u₁, show k.1 ≤ i by omega]
    have hu₂_zero : ∀ k : Fin r, k.1 < i + 1 → u₂ k = 0 := fun k hk ↦ by
      simp [u₂, show k.1 ≤ i by omega]
    have hcol'_eq : ∀ k : Fin r,
        col'.getD k.1 0 = s * col.getD k.1 0 + t * v.getD k.1 0 + D * u₁ k := fun k ↦ by
      rw [hcol'_get k.1 k.2]
      by_cases hlt : k.1 < i
      · rw [ite_eq_left hlt, hu₁_zero k (by omega), hcol_zero k.1 hlt, hinv.v_zero k.1 hlt]; ring
      · by_cases heq : k.1 = i
        · rw [ite_eq_right hlt, ite_eq_left heq, hu₁_zero k (by omega), heq]
          change g = s * a + t * b + D * 0; linarith [hst]
        · have hnotle : ¬ k.1 ≤ i := by omega
          simp only [u₁, hlt, heq, hnotle, ↓reduceIte]
          have := Int.emod_add_mul_ediv (s * col.getD k.1 0 + t * v.getD k.1 0) D
          linarith
    have hv'_eq : ∀ k : Fin r,
        v'.getD k.1 0 = -b' * col.getD k.1 0 + a' * v.getD k.1 0 + D * u₂ k := fun k ↦ by
      rw [hv'_get k.1 k.2]
      by_cases hle : k.1 ≤ i
      · simp only [u₂, hle, ↓reduceIte, mul_zero, add_zero]
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [hcol_zero k.1 hlt, hinv.v_zero k.1 hlt]; ring
        · rw [heq]; change 0 = -b' * a + a' * b
          have : -b' * a + a' * b = (-b' * a' + a' * b') * g := by
            rw [← ha'_mul, ← hb'_mul]; ring
          rw [this]; ring
      · simp only [u₂, hle, ↓reduceIte]
        have := Int.emod_add_mul_ediv (-b' * col.getD k.1 0 + a' * v.getD k.1 0) D
        linarith
    -- Forward direction: `InIntSpan r (H' ++ [v']) ⊆ InIntSpan r (H ++ [v])`.
    have hH'v'_in_Hv : ∀ w, InIntSpan r (H' ++ [v']) w → InIntSpan r (H ++ [v]) w := fun w ↦ by
      refine inIntSpan_mono_of_forall fun j ↦ ?_
      have hcol_in : InIntSpan r (H ++ [v]) (fun k ↦ col.getD k.1 0) := by
        have hlt : i < H.length := hinv.hnf.shape.1.symm ▸ hi
        have hcol_eq : col = H[i] := List.getD_eq_getElem H [] hlt
        rw [hcol_eq]
        exact inIntSpan_append_left (L₂ := [v]) (inIntSpan_getElem (r := r) H ⟨i, hlt⟩)
      have hv_in : InIntSpan r (H ++ [v]) (fun k ↦ v.getD k.1 0) :=
        inIntSpan_append_right (inIntSpan_singleton v)
      have hDu₁ : InIntSpan r (H ++ [v]) (fun k ↦ D * u₁ k) :=
        inIntSpan_append_left (inIntSpanFrom_mono_start (Nat.zero_le _)
          (inIntSpanFrom_of_dvdD_tail htail_next_H u₁ hu₁_zero))
      have hDu₂ : InIntSpan r (H ++ [v]) (fun k ↦ D * u₂ k) :=
        inIntSpan_append_left (inIntSpanFrom_mono_start (Nat.zero_le _)
          (inIntSpanFrom_of_dvdD_tail htail_next_H u₂ hu₂_zero))
      by_cases hj : j.1 < H'.length
      · have hjr : j.1 < r := hH'_shape.1 ▸ hj
        have hget : (H' ++ [v'])[j.1] = if j.1 = i then col' else H.getD j.1 [] := by
          rw [List.getElem_append_left hj]; simp [H']
        rw [hget]
        split_ifs
        · have heq : (fun k : Fin r ↦ col'.getD k.1 0) =
              (s • fun k : Fin r ↦ col.getD k.1 0) + (t • fun k : Fin r ↦ v.getD k.1 0) +
              (fun k : Fin r ↦ D * u₁ k) := funext fun k ↦ by simpa using hcol'_eq k
          rw [heq]
          exact inIntSpanFrom_add (inIntSpanFrom_add (inIntSpanFrom_smul s hcol_in)
            (inIntSpanFrom_smul t hv_in)) hDu₁
        · have hlt : j.1 < H.length := hinv.hnf.shape.1.symm ▸ hjr
          rw [List.getD_eq_getElem H [] hlt]
          exact inIntSpan_append_left (L₂ := [v]) (inIntSpan_getElem (r := r) H ⟨j.1, hlt⟩)
      · have hj_eq : j.1 = H'.length := by have := j.2; simp at this; omega
        have hget : (H' ++ [v'])[j.1] = v' := by simp [hj_eq]
        rw [hget]
        have heq : (fun k : Fin r ↦ v'.getD k.1 0) =
            ((-b') • fun k : Fin r ↦ col.getD k.1 0) + (a' • fun k : Fin r ↦ v.getD k.1 0) +
            (fun k : Fin r ↦ D * u₂ k) := funext fun k ↦ by simpa using hv'_eq k
        rw [heq]
        exact inIntSpanFrom_add (inIntSpanFrom_add (inIntSpanFrom_smul (-b') hcol_in)
          (inIntSpanFrom_smul a' hv_in)) hDu₂
    -- Reverse direction: `InIntSpan r (H ++ [v]) ⊆ InIntSpan r (H' ++ [v'])`.
    have hHv_in_H'v' : ∀ w, InIntSpan r (H ++ [v]) w → InIntSpan r (H' ++ [v']) w := fun w ↦ by
      refine inIntSpan_mono_of_forall fun j ↦ ?_
      have hcol'_in : InIntSpan r (H' ++ [v']) (fun k ↦ col'.getD k.1 0) := by
        have hlt : i < H'.length := hH'_shape.1.symm ▸ hi
        have hget : H'[i] = col' := by simp [H']
        simpa [hget] using inIntSpan_append_left (L₂ := [v'])
          (inIntSpan_getElem (r := r) H' ⟨i, hlt⟩)
      have hv'_in : InIntSpan r (H' ++ [v']) (fun k ↦ v'.getD k.1 0) :=
        inIntSpan_append_right (inIntSpan_singleton v')
      have hDu₁' : InIntSpan r (H' ++ [v']) (fun k ↦ D * u₁ k) :=
        inIntSpan_append_left (inIntSpanFrom_mono_start (Nat.zero_le _)
          (inIntSpanFrom_of_dvdD_tail htail_H' u₁ hu₁_zero))
      have hDu₂' : InIntSpan r (H' ++ [v']) (fun k ↦ D * u₂ k) :=
        inIntSpan_append_left (inIntSpanFrom_mono_start (Nat.zero_le _)
          (inIntSpanFrom_of_dvdD_tail htail_H' u₂ hu₂_zero))
      have hcol_rec : (fun k : Fin r ↦ col.getD k.1 0) =
          (a' • fun k ↦ col'.getD k.1 0) + ((-t) • fun k ↦ v'.getD k.1 0) +
          ((-a') • fun k ↦ D * u₁ k) + (t • fun k ↦ D * u₂ k) := by
        funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcol'_eq k, hv'_eq k]
        calc col.getD k.1 0
            = (s * a' + t * b') * col.getD k.1 0 := by rw [hsab, one_mul]
          _ = a' * (s * col.getD k.1 0 + t * v.getD k.1 0 + D * u₁ k) +
              -t * (-b' * col.getD k.1 0 + a' * v.getD k.1 0 + D * u₂ k) +
              -a' * (D * u₁ k) + t * (D * u₂ k) := by ring
      have hv_rec : (fun k : Fin r ↦ v.getD k.1 0) =
          (b' • fun k ↦ col'.getD k.1 0) + (s • fun k ↦ v'.getD k.1 0) +
          ((-b') • fun k ↦ D * u₁ k) + ((-s) • fun k ↦ D * u₂ k) := by
        funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcol'_eq k, hv'_eq k]
        calc v.getD k.1 0
            = (s * a' + t * b') * v.getD k.1 0 := by rw [hsab, one_mul]
          _ = b' * (s * col.getD k.1 0 + t * v.getD k.1 0 + D * u₁ k) +
              s * (-b' * col.getD k.1 0 + a' * v.getD k.1 0 + D * u₂ k) +
              -b' * (D * u₁ k) + -s * (D * u₂ k) := by ring
      by_cases hj : j.1 < H.length
      · have hjr : j.1 < r := hinv.hnf.shape.1 ▸ hj
        have hget : (H ++ [v])[j.1] = H[j.1] := List.getElem_append_left hj
        rw [hget]
        by_cases hji : j.1 = i
        · subst hji
          have hcol_eq : H[j.1] = col := (List.getD_eq_getElem H [] hj).symm
          rw [hcol_eq, hcol_rec]
          exact inIntSpanFrom_add
            (inIntSpanFrom_add (inIntSpanFrom_add (inIntSpanFrom_smul a' hcol'_in)
              (inIntSpanFrom_smul (-t) hv'_in)) (inIntSpanFrom_smul (-a') hDu₁'))
            (inIntSpanFrom_smul t hDu₂')
        · have hlt' : j.1 < H'.length := hH'_shape.1.symm ▸ hjr
          have hget' : H'[j.1] = H[j.1] := by
            simp only [H', List.getElem_map, List.getElem_range, hji, ↓reduceIte]
            exact List.getD_eq_getElem H [] hj
          simpa [hget'] using inIntSpan_append_left (L₂ := [v'])
            (inIntSpan_getElem (r := r) H' ⟨j.1, hlt'⟩)
      · have hj_eq : j.1 = H.length := by have := j.2; simp at this; omega
        have hget : (H ++ [v])[j.1] = v := by simp [hj_eq]
        rw [hget, hv_rec]
        exact inIntSpanFrom_add
          (inIntSpanFrom_add (inIntSpanFrom_add (inIntSpanFrom_smul b' hcol'_in)
            (inIntSpanFrom_smul s hv'_in)) (inIntSpanFrom_smul (-b') hDu₁'))
          (inIntSpanFrom_smul (-s) hDu₂')
    exact
      { hnf := hhnf'
        v_len := hv'_len
        v_zero := fun k hk ↦ by rw [hv'_get k (by omega), ite_eq_left (by omega)]
        v_nonneg := fun k hk ↦ by
          rw [hv'_get k hk]; split_ifs
          · exact le_rfl
          · exact Int.emod_nonneg _ hD.ne'
        v_lt := fun k hk ↦ by
          rw [hv'_get k hk]; split_ifs
          · exact hD
          · exact Int.emod_lt_of_pos _ hD
        in_base := fun w hw ↦ hinv.in_base w (hH'v'_in_Hv w hw)
        base_in := fun w hw ↦ hHv_in_H'v' w (hinv.base_in w hw)
        divD_tail := htail_H' }

/-- Inserting one column preserves `HnfShape`, span, and `D · ℤ^r`. -/
theorem hnfInsertCol_preserves {r : ℕ} {D : ℤ} (hD : 0 < D) {H : List (List ℤ)}
    (hH : HnfShape r D H)
    (hDivD : ∀ k : Fin r, InIntSpan r H (fun t : Fin r ↦ if t = k then D else 0))
    (v : List ℤ) :
    let H' := hnfInsertCol r D H v
    HnfShape r D H' ∧
      (∀ w, InIntSpan r H' w ↔ InIntSpan r (H ++ [v]) w) ∧
      (∀ k : Fin r, InIntSpan r H' (fun t : Fin r ↦ if t = k then D else 0)) := by
  dsimp only [hnfInsertCol]
  have hDnot : ¬ D ≤ 0 := not_le.2 hD
  set v0 : List ℤ := (List.range r).map fun k ↦ if D ≤ 0 then 0 else v.getD k 0 % D
  have hv0_get : ∀ k < r, v0.getD k 0 = v.getD k 0 % D := fun k hk ↦ by
    dsimp only [v0]; rw [getD_map_range _ 0 hk]; simp [hDnot]
  -- `v` and `v0` differ by a multiple of `D`, which lies in `InIntSpan r H`.
  have hbase_eq : ∀ w, InIntSpan r (H ++ [v0]) w ↔ InIntSpan r (H ++ [v]) w := by
    let q : Fin r → ℤ := fun k ↦ v.getD k.1 0 / D
    have hDq_H : InIntSpan r H (fun k ↦ D * q k) :=
      inIntSpanFrom_of_dvdD_tail (fun k _ ↦ hDivD k) q fun k hk ↦ absurd hk (Nat.not_lt_zero _)
    have hv0_in_Hv : InIntSpan r (H ++ [v]) (fun k ↦ v0.getD k.1 0) := by
      have heq : (fun k : Fin r ↦ v0.getD k.1 0) =
          (fun k ↦ v.getD k.1 0) + ((-1 : ℤ) • fun k ↦ D * q k) := by
        funext k; rw [hv0_get k.1 k.2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q]
        have := Int.emod_add_mul_ediv (v.getD k.1 0) D; linarith
      rw [heq]
      exact inIntSpanFrom_add (inIntSpan_append_right (inIntSpan_singleton v))
        (inIntSpanFrom_smul (-1) (inIntSpan_append_left hDq_H))
    have hv_in_Hv0 : InIntSpan r (H ++ [v0]) (fun k ↦ v.getD k.1 0) := by
      have heq : (fun k : Fin r ↦ v.getD k.1 0) =
          (fun k ↦ v0.getD k.1 0) + (fun k ↦ D * q k) := by
        funext k; simp only [Pi.add_apply, q]; rw [hv0_get k.1 k.2]
        have := Int.emod_add_mul_ediv (v.getD k.1 0) D; linarith
      rw [heq]
      exact inIntSpanFrom_add (inIntSpan_append_right (inIntSpan_singleton v0))
        (inIntSpan_append_left hDq_H)
    intro w
    constructor
    · refine inIntSpan_mono_of_forall fun j ↦ ?_
      by_cases hj : j.1 < H.length
      · rw [List.getElem_append_left hj]
        exact inIntSpan_append_left (inIntSpan_getElem H ⟨j.1, hj⟩)
      · have hj_eq : j.1 = H.length := by have := j.2; simp at this; omega
        simpa [hj_eq] using hv0_in_Hv
    · refine inIntSpan_mono_of_forall fun j ↦ ?_
      by_cases hj : j.1 < H.length
      · rw [List.getElem_append_left hj]
        exact inIntSpan_append_left (inIntSpan_getElem H ⟨j.1, hj⟩)
      · have hj_eq : j.1 = H.length := by have := j.2; simp at this; omega
        simpa [hj_eq] using hv_in_Hv0
  have hinit : ReduceInv r D 0 (H ++ [v]) (H, v0) :=
    { hnf := hH
      v_len := by simp [v0]
      v_zero := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
      v_nonneg := fun k hk ↦ by rw [hv0_get k hk]; exact Int.emod_nonneg _ hD.ne'
      v_lt := fun k hk ↦ by rw [hv0_get k hk]; exact Int.emod_lt_of_pos _ hD
      in_base := fun w hw ↦ (hbase_eq w).1 hw
      base_in := fun w hw ↦ (hbase_eq w).2 hw
      divD_tail := fun k _ ↦ hDivD k }
  have hfold : ∀ m ≤ r, ReduceInv r D m (H ++ [v])
      ((List.range m).foldl (hnfReduceRow r D) (H, v0)) := by
    intro m
    induction m with
    | zero => intro _; simpa using hinit
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hnfReduceRow_preserves hD (by omega) (ih (by omega))
  have hfin := hfold r le_rfl
  set stFin := (List.range r).foldl (hnfReduceRow r D) (H, v0)
  -- Since `stFin.2` is identically zero on `0, …, r - 1`, `InIntSpan r (stFin.1 ++ [stFin.2])`
  -- equals `InIntSpan r stFin.1`.
  have hspan_eq : ∀ w, InIntSpan r stFin.1 w ↔ InIntSpan r (H ++ [v]) w := fun w ↦ by
    constructor
    · intro hw; exact hfin.in_base w (inIntSpan_append_left hw)
    · intro hw
      have hw' := hfin.base_in w hw
      refine inIntSpan_mono_of_forall (fun j ↦ ?_) hw'
      by_cases hj : j.1 < stFin.1.length
      · rw [List.getElem_append_left hj]; exact inIntSpan_getElem stFin.1 ⟨j.1, hj⟩
      · have hj_eq : j.1 = stFin.1.length := by have := j.2; simp at this; omega
        have hzero : (fun k : Fin r ↦ ((stFin.1 ++ [stFin.2])[j.1]).getD k.1 0) = 0 := by
          funext k
          have hget : (stFin.1 ++ [stFin.2])[j.1] = stFin.2 := by simp [hj_eq]
          rw [hget, hfin.v_zero k.1 k.2]; rfl
        rw [hzero]; exact inIntSpanFrom_zero stFin.1
  exact ⟨hfin.hnf, hspan_eq, fun k ↦ (hspan_eq _).2 (inIntSpan_append_left (hDivD k))⟩

/-- Correctness of modulo-`D` lower-triangular Hermite Normal Form. -/
theorem hnfModD_spec {r : ℕ} {D : ℤ} (hD : 0 < D) (cols : List (List ℤ)) :
    let H := hnfModD r D cols
    HnfShape r D H ∧
      (∀ w, InIntSpan r H w ↔ InIntSpan r (hnfInit r D ++ cols) w) := by
  have haux : ∀ L : List (List ℤ),
      let H := L.foldl (hnfInsertCol r D) (hnfInit r D)
      HnfShape r D H ∧
        (∀ w, InIntSpan r H w ↔ InIntSpan r (hnfInit r D ++ L) w) ∧
        (∀ k : Fin r, InIntSpan r H (fun t : Fin r ↦ if t = k then D else 0)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨hnfShape_init hD, fun w ↦ by simp, fun k ↦ ?_⟩
      dsimp only [List.foldl_nil]
      have hlen : (hnfInit r D).length = r := (hnfShape_init hD).shape.1
      have := inIntSpan_getElem (r := r) (hnfInit r D) ⟨k.1, hlen.symm ▸ k.2⟩
      convert this using 1
      funext t
      have hget : ((hnfInit r D)[k.1]'(hlen.symm ▸ k.2)).getD t.1 0 =
          rowEntry (hnfInit r D) k.1 t.1 := by
        rw [rowEntry, List.getD_eq_getElem (hnfInit r D) [] (hlen.symm ▸ k.2)]
      rw [hget, hnfInit, rowEntry_tabulateTable_of_lt _ k.2 t.2]
      by_cases htk : t = k
      · subst htk; simp
      · have hne : k.1 ≠ t.1 := fun h ↦ htk (Fin.ext h.symm)
        simp [htk, hne]
    | append_singleton L v ih =>
      obtain ⟨hH, hspan, hdiv⟩ := ih
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hH', hspan', hdiv'⟩ := hnfInsertCol_preserves hD hH hdiv v
      refine ⟨hH', fun w ↦ ?_, hdiv'⟩
      rw [hspan' w]
      constructor
      · refine inIntSpan_mono_of_forall fun j ↦ ?_
        by_cases hj : j.1 < (L.foldl (hnfInsertCol r D) (hnfInit r D)).length
        · rw [List.getElem_append_left hj, ← List.append_assoc]
          exact inIntSpan_append_left ((hspan _).1 (inIntSpan_getElem _ ⟨j.1, hj⟩))
        · have hj_eq : j.1 = (L.foldl (hnfInsertCol r D) (hnfInit r D)).length := by
            have := j.2; simp at this; omega
          rw [← List.append_assoc]
          simpa [hj_eq] using
            inIntSpan_append_right (L₁ := hnfInit r D ++ L) (inIntSpan_singleton v)
      · intro hw
        rw [← List.append_assoc] at hw
        refine inIntSpan_mono_of_forall (fun j ↦ ?_) hw
        by_cases hj : j.1 < (hnfInit r D ++ L).length
        · rw [List.getElem_append_left hj]
          exact inIntSpan_append_left ((hspan _).2 (inIntSpan_getElem _ ⟨j.1, hj⟩))
        · have hj_eq : j.1 = (hnfInit r D ++ L).length := by
            have hlt : j.1 < (hnfInit r D ++ L).length + 1 := calc
              j.1 < (hnfInit r D ++ L ++ [v]).length := j.2
              _ = (hnfInit r D ++ L).length + 1 := by rw [List.length_append, List.length_singleton]
            omega
          simpa [hj_eq] using inIntSpan_append_right (inIntSpan_singleton v)
  exact ⟨(haux cols).1, (haux cols).2.1⟩

/-! ### Part 3: Lower-Triangular Forward Substitution -/

/-- One forward-substitution step `i` checking whether `H[i][i] ∣ rem[i]` and subtracting
`(rem[i] / H[i][i]) • col_i(H)` from `rem`. -/
@[expose] def triSolveStep (r : ℕ) (H : List (List ℤ)) (st : Bool × List ℤ) (i : ℕ) :
    Bool × List ℤ :=
  if !st.1 then st
  else
    let d := rowEntry H i i
    if d ≤ 0 then (false, st.2)
    else
      let rem_i := st.2.getD i 0
      if rem_i % d ≠ 0 then (false, st.2)
      else
        let q := rem_i / d
        let rem' := (List.range r).map fun k ↦ st.2.getD k 0 - q * rowEntry H i k
        (true, rem')

/-- Executable lower-triangular integer lattice membership check `b ∈ span_ℤ(H)`. -/
@[expose] def triSolveCheck (r : ℕ) (H : List (List ℤ)) (b : List ℤ) : Bool :=
  let b0 := (List.range r).map fun k ↦ b.getD k 0
  ((List.range r).foldl (triSolveStep r H) (true, b0)).1

/-- Correctness of lower-triangular integer forward substitution. -/
theorem triSolveCheck_spec {r : ℕ} {D : ℤ} {H : List (List ℤ)} (hH : HnfShape r D H)
    (b : List ℤ) :
    triSolveCheck r H b = true ↔ InIntSpan r H (fun k : Fin r ↦ b.getD k.1 0) := by
  set b0 : List ℤ := (List.range r).map fun k ↦ b.getD k 0
  let Inv (m : ℕ) (st : Bool × List ℤ) : Prop :=
    st.2.length = r ∧
    (st.1 = true →
      (∀ k < m, st.2.getD k 0 = 0) ∧
      InIntSpan r H (fun k : Fin r ↦ b.getD k.1 0 - st.2.getD k.1 0)) ∧
    (st.1 = false → ¬ InIntSpan r H (fun k : Fin r ↦ b.getD k.1 0))
  have hinit : Inv 0 (true, b0) := by
    refine ⟨by simp [b0], fun _ ↦ ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩,
      fun h ↦ Bool.noConfusion h⟩
    have h0 : (fun k : Fin r ↦ b.getD k.1 0 - b0.getD k.1 0) = 0 := by
      funext k; simp [b0]
    rw [h0]; exact inIntSpanFrom_zero H
  have hstep : ∀ m < r, ∀ st, Inv m st → Inv (m + 1) (triSolveStep r H st m) := by
    intro m hm ⟨ok, rem⟩ ⟨hlen, htrue, hfalse⟩
    unfold triSolveStep
    cases ok
    · simp only [Bool.not_false, ↓reduceIte]
      exact ⟨hlen, fun h ↦ Bool.noConfusion h, hfalse⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hd_pos : 0 < rowEntry H m m := hH.diag_pos m hm
      have hd_not : ¬ rowEntry H m m ≤ 0 := not_le.2 hd_pos
      simp only [hd_not, ↓reduceIte]
      obtain ⟨hrem0, hdiff⟩ := htrue rfl
      by_cases hmod : rem.getD m 0 % rowEntry H m m ≠ 0
      · rw [ite_eq_left hmod]
        refine ⟨hlen, fun h ↦ Bool.noConfusion h, fun _ hb ↦ ?_⟩
        have hrem_in : InIntSpan r H (fun k : Fin r ↦ rem.getD k.1 0) := by
          have heq : (fun k : Fin r ↦ rem.getD k.1 0) =
              (fun k ↦ b.getD k.1 0) + ((-1 : ℤ) • fun k ↦ b.getD k.1 0 - rem.getD k.1 0) := by
            funext k; simp
          rw [heq]; exact inIntSpanFrom_add hb (inIntSpanFrom_smul (-1) hdiff)
        obtain ⟨c, hc0, hc⟩ := inIntSpanFrom_of_hnfShape hH hrem_in (fun k hk ↦ hrem0 k.1 hk)
        have hrow := hc ⟨m, hm⟩
        have hml : m < H.length := hH.shape.1.symm ▸ hm
        have hsum : ∑ j : Fin H.length, c j * (H[j.1]).getD m 0 = c ⟨m, hml⟩ * rowEntry H m m := by
          rw [Finset.sum_eq_single ⟨m, hml⟩]
          · rw [rowEntry, List.getD_eq_getElem _ _ hml]
          · intro j _ hjm
            rcases lt_or_gt_of_ne (fun h ↦ hjm (Fin.ext h)) with hlt | hgt
            · rw [hc0 j hlt, zero_mul]
            · have hjr : j.1 < r := hH.shape.1 ▸ j.2
              have hz := hH.upper_zero j.1 hjr m hgt
              simp only [rowEntry, List.getD_eq_getElem _ _ j.2] at hz
              rw [hz, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum] at hrow
        have hdvd : rowEntry H m m ∣ rem.getD m 0 := ⟨c ⟨m, hml⟩, by linarith⟩
        exact hmod (Int.emod_eq_zero_of_dvd hdvd)
      · rw [ite_eq_right hmod]
        have hmod0 : rem.getD m 0 % rowEntry H m m = 0 := not_not.1 hmod
        set q := rem.getD m 0 / rowEntry H m m
        set rem' := (List.range r).map fun k ↦ rem.getD k 0 - q * rowEntry H m k
        refine ⟨by simp [rem'], fun _ ↦ ⟨fun k hk ↦ ?_, ?_⟩, fun h ↦ Bool.noConfusion h⟩
        · rw [getD_map_range _ 0 (by omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | hkm
          · rw [hrem0 k hlt, hH.upper_zero m hm k hlt]; ring
          · subst hkm
            have hmul : q * rowEntry H k k = rem.getD k 0 := by
              rw [mul_comm]; exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod0)
            linarith
        · have hml : m < H.length := hH.shape.1.symm ▸ hm
          have hcolm : InIntSpan r H (fun k : Fin r ↦ rowEntry H m k.1) := by
            have hcol_eq : (fun k : Fin r ↦ rowEntry H m k.1) =
                fun k : Fin r ↦ (H[m]).getD k.1 0 :=
              funext fun k ↦ by rw [rowEntry, List.getD_eq_getElem _ _ hml]
            rw [hcol_eq]
            exact inIntSpan_getElem (r := r) H ⟨m, hml⟩
          have heq : (fun k : Fin r ↦ b.getD k.1 0 - rem'.getD k.1 0) =
              (fun k ↦ b.getD k.1 0 - rem.getD k.1 0) + (q • fun k ↦ rowEntry H m k.1) := by
            funext k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rem']
            rw [getD_map_range _ 0 k.2]; ring
          rw [heq]; exact inIntSpanFrom_add hdiff (inIntSpanFrom_smul q hcolm)
  have hfold : ∀ m ≤ r, Inv m ((List.range m).foldl (triSolveStep r H) (true, b0)) := by
    intro m
    induction m with
    | zero => intro _; simpa using hinit
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep m (by omega) _ (ih (by omega))
  obtain ⟨_, htrue, hfalse⟩ := hfold r le_rfl
  dsimp only [triSolveCheck]
  cases hres : ((List.range r).foldl (triSolveStep r H) (true, b0)).1
  · simp only [Bool.false_eq_true, false_iff]; exact hfalse hres
  · simp only [true_iff]
    obtain ⟨hrem0, hdiff⟩ := htrue hres
    have heq : (fun k : Fin r ↦ b.getD k.1 0) =
        fun k : Fin r ↦ b.getD k.1 0 -
          ((List.range r).foldl (triSolveStep r H) (true, b0)).2.getD k.1 0 := by
      funext k; rw [hrem0 k.1 k.2, sub_zero]
    rw [heq]; exact hdiff

/-- For positive `a`, the GCD returned by `bezoutPos a b` has `natAbs ≤ a.natAbs`. -/
theorem bezoutPos_fst_natAbs_le {a b : ℤ} (ha : 0 < a) :
    (bezoutPos a b).1.natAbs ≤ a.natAbs := by
  unfold bezoutPos
  have ha_toNat : 0 < a.toNat := by omega
  have hg_pos : 0 < Nat.gcd a.toNat b.toNat := Nat.gcd_pos_of_pos_left _ ha_toNat
  simp only [hg_pos.ne', ↓reduceIte]
  have hle : Nat.gcd a.toNat b.toNat ≤ a.natAbs := (Nat.gcd_le_left _ ha_toNat).trans (by omega)
  simpa using hle

/-- `hnfInit r D` has `r` rows. -/
theorem hnfInit_length (r : ℕ) (D : ℤ) : (hnfInit r D).length = r := by
  unfold hnfInit; exact (isTableShape_tabulateTable r r _).1

/-- Entry `(j, k)` of `hnfInit r D` is `D` on the diagonal and `0` off-diagonal. -/
theorem hnfInit_rowEntry {r : ℕ} {D : ℤ} {j k : ℕ} (hj : j < r) (hk : k < r) :
    rowEntry (hnfInit r D) j k = if j = k then D else 0 := by
  unfold hnfInit; exact rowEntry_tabulateTable_of_lt _ hj hk

/-- `hnfInit` is computable in polynomial time. -/
theorem hnfInit_poly {α : Type} {encIn : α ↪ List Bool} {r : α → ℕ} {D : α → ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hD : ComputableInPolyTime D encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ hnfInit (r x) (D x)) encIn encIntTable := by
  unfold hnfInit
  refine computableInPolyTime_tabulateTable hr hr ?_
  have hD_p := hD.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary))
  have hi := (snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)
  have hj := snd (encPair encIn encUnary) encUnary
  exact (decide_eq' hi hj).ite_decide hD_p (const 0)

/-- Structural preservation of row predicates and entry bounds under `hnfReduceRow`. -/
theorem hnfReduceRow_mem_bounds {r : ℕ} {D : ℤ} {H : List (List ℤ)} {v : List ℤ} {i : ℕ}
    {P : List ℤ → Prop} {Q : ℤ → Prop}
    (hQ0 : Q 0)
    (hQmod : 0 < D → ∀ x : ℤ, Q (x % D))
    (hQle : ∀ a b : ℤ, 0 < a → Q a → Q (bezoutPos a b).1)
    (hP_nil : P [])
    (hP_new : ∀ row, row.length ≤ r → (∀ z ∈ row, Q z) → P row)
    (hP_Q : ∀ row, P row → ∀ z ∈ row, Q z)
    (hHrow : ∀ row ∈ H, P row)
    (hvlen : v.length = r) (hvQ : ∀ z ∈ v, Q z) :
    (∀ row ∈ (hnfReduceRow r D (H, v) i).1, P row) ∧
    (hnfReduceRow r D (H, v) i).1.length ≤ max H.length r ∧
    (hnfReduceRow r D (H, v) i).2.length = r ∧
    ∀ z ∈ (hnfReduceRow r D (H, v) i).2, Q z := by
  unfold hnfReduceRow
  dsimp only
  split_ifs with hD0 ha0 hb0
  · exact ⟨hHrow, le_max_left _ _, hvlen, hvQ⟩
  · exact ⟨hHrow, le_max_left _ _, hvlen, hvQ⟩
  · exact ⟨hHrow, le_max_left _ _, hvlen, hvQ⟩
  · have hDpos : 0 < D := not_le.1 hD0
    have hapos : 0 < (H.getD i []).getD i 0 := not_le.1 ha0
    have haQ : Q ((H.getD i []).getD i 0) := by
      by_cases hi : i < H.length
      · have hrow_mem : H.getD i [] ∈ H := List.getD_mem [] hi
        by_cases hi2 : i < (H.getD i []).length
        · exact hP_Q _ (hHrow _ hrow_mem) _ (List.getD_mem 0 hi2)
        · rw [List.getD_eq_default _ 0 (not_lt.1 hi2)]; exact hQ0
      · rw [List.getD_eq_default _ [] (not_lt.1 hi)]; exact hQ0
    have hgQ : Q (bezoutPos ((H.getD i []).getD i 0) (v.getD i 0)).1 :=
      hQle _ _ hapos haQ
    have hcol'_prop : ∀ z ∈ (List.range r).map (fun k ↦
        if k < i then 0
        else if k = i then (bezoutPos ((H.getD i []).getD i 0) (v.getD i 0)).1
        else ((bezoutPos ((H.getD i []).getD i 0) (v.getD i 0)).2.1 * (H.getD i []).getD k 0 +
          (bezoutPos ((H.getD i []).getD i 0) (v.getD i 0)).2.2 * v.getD k 0) % D), Q z := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
      split_ifs
      · exact hQ0
      · exact hgQ
      · exact hQmod hDpos _
    refine ⟨fun row hrow ↦ ?_, by simp, by simp, fun z hz ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hrow
      split_ifs
      · exact hP_new _ (by simp) hcol'_prop
      · by_cases hj : j < H.length
        · exact hHrow _ (List.getD_mem [] hj)
        · rw [List.getD_eq_default _ [] (not_lt.1 hj)]; exact hP_nil
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
      split_ifs
      · exact hQ0
      · exact hQmod hDpos _

private lemma intBin_decide_eq_hnf {α : Type} {encIn : α ↪ List Bool} {f g : α → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool := by
  have heq : (fun x ↦ decide (f x = g x)) = fun x ↦ f x == g x := by
    funext x; by_cases h : f x = g x <;> simp [h]
  rw [heq]
  exact ComputableInPolyTime.beq hf hg

/-- One step of `triSolveStep` is computable in polynomial time. -/
theorem triSolveStep_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦
        triSolveStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encIntTable) (encPair encBool (encList encIntBin)))
        encUnary)
      (encPair encBool (encList encIntBin)) := by
  unfold triSolveStep
  let encIn := encPair (encPair (encPair encUnary encIntTable)
    (encPair encBool (encList encIntBin))) encUnary
  have hr : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ p.1.1.1)
      encIn encUnary := by fun_prop
  have hH : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ p.1.1.2)
      encIn encIntTable := by fun_prop
  have hst : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ p.1.2)
      encIn (encPair encBool (encList encIntBin)) := by fun_prop
  have hok : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ p.1.2.1)
      encIn encBool := by fun_prop
  have hrem : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ p.1.2.2)
      encIn (encList encIntBin) := by fun_prop
  have hi : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ p.2)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ rowEntry p.1.1.2 p.2 p.2)
      encIn encIntBin := computableInPolyTime_rowEntry hH hi hi
  have hremi : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦ p.1.2.2.getD p.2 0)
      encIn encIntBin := by fun_prop
  have hq : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦
        p.1.2.2.getD p.2 0 / rowEntry p.1.1.2 p.2 p.2)
      encIn encIntBin := intBin_ediv' hremi hd
  have hrem' : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦
        let q := p.1.2.2.getD p.2 0 / rowEntry p.1.1.2 p.2 p.2
        (List.range p.1.1.1).map fun k ↦ p.1.2.2.getD k 0 - q * rowEntry p.1.1.2 p.2 k)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hr) ?_
    have hrem_p := hrem.comp (fst encIn encUnary)
    have hq_p := hq.comp (fst encIn encUnary)
    have hH_p := hH.comp (fst encIn encUnary)
    have hi_p := hi.comp (fst encIn encUnary)
    have hk := snd encIn encUnary
    exact intBin_sub' ((listGetD (encA := encIntBin) 0).comp (hrem_p.prod hk))
      (intBin_mul' hq_p (computableInPolyTime_rowEntry hH_p hi_p hk))
  have hinner : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦
        let rem_i := p.1.2.2.getD p.2 0
        if rem_i % rowEntry p.1.1.2 p.2 p.2 ≠ 0 then (false, p.1.2.2)
        else
          let q := rem_i / rowEntry p.1.1.2 p.2 p.2
          let rem' := (List.range p.1.1.1).map fun k ↦
            p.1.2.2.getD k 0 - q * rowEntry p.1.1.2 p.2 k
          (true, rem'))
      encIn (encPair encBool (encList encIntBin)) := by
    have heq : (fun p : ((ℕ × List (List ℤ)) × (Bool × List ℤ)) × ℕ ↦
        let rem_i := p.1.2.2.getD p.2 0
        if rem_i % rowEntry p.1.1.2 p.2 p.2 ≠ 0 then (false, p.1.2.2)
        else
          let q := rem_i / rowEntry p.1.1.2 p.2 p.2
          let rem' := (List.range p.1.1.1).map fun k ↦
            p.1.2.2.getD k 0 - q * rowEntry p.1.1.2 p.2 k
          (true, rem')) =
        fun p ↦
          if p.1.2.2.getD p.2 0 % rowEntry p.1.1.2 p.2 p.2 = 0 then
            (true,
              let q := p.1.2.2.getD p.2 0 / rowEntry p.1.1.2 p.2 p.2
              (List.range p.1.1.1).map fun k ↦ p.1.2.2.getD k 0 - q * rowEntry p.1.1.2 p.2 k)
          else (false, p.1.2.2) := by
      funext p
      dsimp only
      by_cases h : p.1.2.2.getD p.2 0 % rowEntry p.1.1.2 p.2 p.2 = 0
      · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte]
      · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
    rw [heq]
    exact (intBin_decide_eq_hnf (intBin_emod' hremi hd) (const 0)).ite_decide
      ((const true).prod hrem') ((const false).prod hrem)
  exact (bool_not.comp hok).ite hst
    ((intBin_le' hd (const 0)).ite_decide ((const false).prod hrem) hinner)

/-- One step of `triSolveStep` preserves remainder length `r` and increases entry bit-lengths by
at most `Hmax + 2`. -/
theorem triSolveStep_size_le {r B Hmax : ℕ} {H : List (List ℤ)} {st : Bool × List ℤ} {i : ℕ}
    (hlen : st.2.length = r)
    (hsz : ∀ z ∈ st.2, z.natAbs.size ≤ B)
    (hH : ∀ j k, (rowEntry H j k).natAbs.size ≤ Hmax) :
    (triSolveStep r H st i).2.length = r ∧
      ∀ z ∈ (triSolveStep r H st i).2, z.natAbs.size ≤ B + (Hmax + 2) := by
  unfold triSolveStep
  dsimp only
  split_ifs
  · exact ⟨hlen, fun z hz ↦ (hsz z hz).trans (Nat.le_add_right _ _)⟩
  · exact ⟨hlen, fun z hz ↦ (hsz z hz).trans (Nat.le_add_right _ _)⟩
  · exact ⟨hlen, fun z hz ↦ (hsz z hz).trans (Nat.le_add_right _ _)⟩
  · refine ⟨by simp, fun z hz ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
    have hrem_size : ∀ j : ℕ, (st.2.getD j 0).natAbs.size ≤ B := fun j ↦ by
      by_cases hj : j < st.2.length
      · exact hsz _ (List.getD_mem 0 hj)
      · rw [List.getD_eq_default _ 0 (not_lt.1 hj)]; simp
    have hq_size : (st.2.getD i 0 / rowEntry H i i).natAbs.size ≤ B :=
      (Int.size_natAbs_ediv_le _ _).trans (hrem_size i)
    have hprod_size : (st.2.getD i 0 / rowEntry H i i * rowEntry H i k).natAbs.size ≤ B + Hmax :=
      (Int.size_natAbs_mul_le _ _).trans (Nat.add_le_add hq_size (hH i k))
    have hsub_size := Int.size_natAbs_sub_le (st.2.getD k 0)
      (st.2.getD i 0 / rowEntry H i i * rowEntry H i k)
    have h1 := hrem_size k
    omega


end Papers.arxiv_2509_26248
